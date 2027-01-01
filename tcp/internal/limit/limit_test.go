package limit

import (
	"errors"
	"io"
	"net"
	"testing"
	"time"
)

// connect returns the two ends of a TCP connection. The server's has the given limits.
func connect(t *testing.T, read, write time.Duration) (client net.Conn, server *Conn) {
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
	server, err = NewListener(l).Accept(1)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { server.Close() })
	server.read, server.write = read, write
	return client, server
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
	_, server := connect(t, 50*time.Millisecond, time.Hour)
	returns(t, func() {
		if n, err := server.Read(make([]byte, 100)); n != 0 || !isTimeout(err) {
			t.Errorf("Read = %d, %v", n, err)
		}
	})
}

// A client that sends byte by byte keeps each Read short. The deadline is for all of them, and the
// limit on a single Read holds with a deadline as well.
func TestReadDeadline(t *testing.T) {
	t.Parallel()
	const all = 200 * time.Millisecond
	client, server := connect(t, time.Hour, time.Hour)
	go trickle(client, 5*time.Millisecond)
	returns(t, func() {
		for range 2 {
			start := time.Now()
			server.SetReadDeadline(start.Add(all))
			_, err := io.Copy(io.Discard, struct{ io.Reader }{server})
			if d := time.Since(start); d < all || !isTimeout(err) {
				t.Errorf("gave up after %v, %v", d, err)
			}
		}
	})
	_, server = connect(t, 50*time.Millisecond, time.Hour)
	returns(t, func() {
		server.SetReadDeadline(time.Now().Add(time.Hour))
		if n, err := server.Read(make([]byte, 100)); n != 0 || !isTimeout(err) {
			t.Errorf("Read = %d, %v", n, err)
		}
	})
}

// A new deadline is also for a Read that is waiting.
func TestReadDeadlineWhileReading(t *testing.T) {
	t.Parallel()
	_, server := connect(t, time.Hour, time.Hour)
	time.AfterFunc(50*time.Millisecond, func() { server.SetReadDeadline(time.Now()) })
	returns(t, func() {
		if n, err := server.Read(make([]byte, 100)); n != 0 || !isTimeout(err) {
			t.Errorf("Read = %d, %v", n, err)
		}
	})
}

// While Close waits for the client, nothing else gets what the client sends, and no other deadline
// makes Close wait longer.
func TestCloseIsLast(t *testing.T) {
	t.Parallel()
	client, server := connect(t, time.Hour, time.Hour)
	go trickle(client, time.Millisecond)
	returns(t, func() {
		server.Write([]byte("answer"))
		start := time.Now()
		closed := make(chan struct{})
		go func() { server.Close(); close(closed) }()
		if got, err := io.ReadAll(client); string(got) != "answer" || err != nil {
			t.Errorf("the client received %q, %v", got, err)
		}
		server.SetReadDeadline(start.Add(time.Hour))
		server.SetIdleTimeout(time.Hour)
		if n, err := server.Read(make([]byte, 100)); n != 0 || !errors.Is(err, net.ErrClosed) {
			t.Errorf("Read = %d, %v", n, err)
		}
		if _, err := server.Write([]byte("more")); err == nil {
			t.Error("Write succeeded")
		}
		<-closed
		if d := time.Since(start); d < Close {
			t.Errorf("Close returned after %v", d)
		}
	})
}

func TestClientThatDoesNotRead(t *testing.T) {
	t.Parallel()
	_, server := connect(t, time.Hour, 50*time.Millisecond)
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
	client, server := connect(t, time.Hour, write)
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
