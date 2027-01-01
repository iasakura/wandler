package limit

import (
	"crypto/tls"
	"errors"
	"io"
	"net"
	"path/filepath"
	"testing"
	"time"

	"github.com/iasakura/wandler/internal/testcert"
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
	const write = 300 * time.Millisecond
	t.Run("TCP", func(t *testing.T) {
		t.Parallel()
		client, server := connect(t, time.Hour, write)
		testSlowReader(t, client, server, write, func(data []byte) error { _, err := server.Write(data); return err })
	})
	t.Run("buffers", func(t *testing.T) {
		t.Parallel()
		client, server := connect(t, time.Hour, write)
		testSlowReader(t, client, server, write, func(data []byte) error {
			return server.WriteBuffers(net.Buffers{data[:100], data[100:]})
		})
	})
	// The limit is under TLS: a connection of crypto/tls is of no use after a Write that took too long.
	t.Run("TLS", func(t *testing.T) {
		t.Parallel()
		client, server := connect(t, time.Hour, write)
		insideClient, insideServer := overTLS(t, client, server)
		testSlowReader(t, insideClient, insideServer, write, func(data []byte) error {
			_, err := insideServer.Write(data)
			return err
		})
	})
}

// overTLS returns the two ends of a connection inside TLS, on this connection.
func overTLS(t *testing.T, client, server net.Conn) (insideClient, insideServer net.Conn) {
	t.Helper()
	authority := testcert.NewAuthority(t)
	certificate, key := filepath.Join(t.TempDir(), "certificate.pem"), filepath.Join(t.TempDir(), "key.pem")
	authority.Write(certificate, key, "server")
	pair, err := tls.LoadX509KeyPair(certificate, key)
	if err != nil {
		t.Fatal(err)
	}
	return tls.Client(client, &tls.Config{RootCAs: authority.Roots(), ServerName: "server"}),
		tls.Server(server, &tls.Config{Certificates: []tls.Certificate{pair}})
}

func testSlowReader(t *testing.T, client, server net.Conn, write time.Duration, send func([]byte) error) {
	const size = 16 << 20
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
	if err := send(make([]byte, size)); err != nil {
		t.Error(err)
	}
	if d := time.Since(start); d < 2*write {
		t.Errorf("Write took only %v, so this test shows nothing", d)
	}
	server.Close()
	if n := <-received; n != size {
		t.Errorf("the client received %d bytes of %d", n, size)
	}
}

// Close waits for a client that may not have read an answer yet. What crypto/tls writes when it closes the
// connection is none, and has a deadline.
func TestSetWriteDeadline(t *testing.T) {
	t.Parallel()
	for _, answer := range []bool{false, true} {
		_, server := connect(t, time.Hour, time.Hour)
		if answer {
			server.Write([]byte("answer"))
		}
		server.SetWriteDeadline(time.Now().Add(time.Hour))
		if _, err := server.Write([]byte("end")); err != nil {
			t.Error(err)
		}
		start := time.Now()
		server.Close()
		if waited := time.Since(start) >= Close; waited != answer {
			t.Errorf("answer %v: Close returned after %v", answer, time.Since(start))
		}
	}
	_, server := connect(t, time.Hour, time.Hour)
	returns(t, func() {
		server.SetWriteDeadline(time.Now().Add(50 * time.Millisecond))
		if n, err := server.Write(make([]byte, 64<<20)); n == 64<<20 || !isTimeout(err) {
			t.Errorf("Write = %d, %v", n, err)
		}
	})
}

// A client that takes nothing does not hold up the end of a connection inside TLS for long, also if the
// server wants to tell it about the end.
func TestCloseTLS(t *testing.T) {
	t.Parallel()
	client, server := connect(t, time.Hour, 50*time.Millisecond)
	insideClient, insideServer := overTLS(t, client, server)
	go insideClient.Write([]byte("request"))
	returns(t, func() {
		if _, err := insideServer.Read(make([]byte, 100)); err != nil {
			t.Error(err)
		}
		if _, err := insideServer.Write(make([]byte, 64<<20)); !isTimeout(err) {
			t.Errorf("Write: %v", err)
		}
		insideServer.Close()
	})
}
