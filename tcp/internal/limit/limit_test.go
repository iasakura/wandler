package limit

import (
	"io"
	"net"
	"testing"
	"time"
)

// connect returns the two ends of a TCP connection. The server's has the given limits.
func connect(t *testing.T, read, request, write time.Duration) (client net.Conn, server *Conn) {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	client, err = net.Dial("tcp", l.Addr().String())
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { client.Close() })
	conn, err := l.Accept()
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { conn.Close() })
	return client, &Conn{Conn: conn, read: read, request: request, write: write}
}

// trickle sends one byte after each pause until the connection fails.
func trickle(client net.Conn, pause time.Duration) {
	for {
		if _, err := client.Write([]byte("x")); err != nil {
			return
		}
		time.Sleep(pause)
	}
}

// returns fails the test if f does not return.
func returns(t *testing.T, f func()) {
	t.Helper()
	done := make(chan struct{})
	go func() { f(); close(done) }()
	select {
	case <-done:
	case <-time.After(20 * time.Second):
		t.Fatal("still waiting")
	}
}

func isTimeout(err error) bool {
	e, ok := err.(net.Error)
	return ok && e.Timeout()
}

func TestIdleClient(t *testing.T) {
	t.Parallel()
	_, server := connect(t, 50*time.Millisecond, time.Hour, time.Hour)
	returns(t, func() {
		if n, err := server.Read(make([]byte, 100)); n != 0 || !isTimeout(err) {
			t.Errorf("Read = %d, %v", n, err)
		}
	})
}

// A client that sends a request byte by byte keeps each Read short, but not the request.
func TestSlowRequest(t *testing.T) {
	t.Parallel()
	const request = 200 * time.Millisecond
	client, server := connect(t, time.Hour, request, time.Hour)
	go trickle(client, 5*time.Millisecond)
	returns(t, func() {
		start := time.Now()
		_, err := io.Copy(io.Discard, struct{ io.Reader }{server})
		if d := time.Since(start); d < request || !isTimeout(err) {
			t.Errorf("gave up after %v, %v", d, err)
		}
	})
}

// The limit on a request starts again after a response, however long the connection is open.
func TestNextRequest(t *testing.T) {
	t.Parallel()
	const request = 500 * time.Millisecond
	client, server := connect(t, time.Hour, request, time.Hour)
	go trickle(client, 5*time.Millisecond)
	for start := time.Now(); time.Since(start) < 2*request; {
		if _, err := server.Read(make([]byte, 100)); err != nil {
			t.Fatal(err)
		}
		if _, err := server.Write([]byte("x")); err != nil {
			t.Fatal(err)
		}
	}
}

func TestClientThatDoesNotRead(t *testing.T) {
	t.Parallel()
	_, server := connect(t, time.Hour, time.Hour, 50*time.Millisecond)
	const size = 64 << 20
	returns(t, func() {
		if n, err := server.Write(make([]byte, size)); n == size || !isTimeout(err) {
			t.Errorf("Write = %d, %v", n, err)
		}
	})
}

// A client that reads slowly gets the whole response, though that takes longer than the limit.
func TestSlowReader(t *testing.T) {
	t.Parallel()
	const size, write = 16 << 20, 300 * time.Millisecond
	client, server := connect(t, time.Hour, time.Hour, write)
	received := make(chan int64)
	go func() {
		total := int64(0)
		for {
			n, err := io.CopyN(io.Discard, client, 128<<10)
			total += n
			if err != nil {
				received <- total
				return
			}
			time.Sleep(10 * time.Millisecond)
		}
	}()
	start := time.Now()
	if n, err := server.Write(make([]byte, size)); n != size || err != nil {
		t.Errorf("Write = %d, %v", n, err)
	}
	if d := time.Since(start); d < 2*write {
		t.Errorf("Write took only %v, so this test shows nothing", d)
	}
	server.Close()
	if n := <-received; n != size {
		t.Errorf("the client received %d bytes of %d", n, size)
	}
}
