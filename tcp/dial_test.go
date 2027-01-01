package tcp

import (
	"net"
	"strings"
	"testing"
	"testing/synctest"
	"time"

	"github.com/iasakura/wandler/tcp/internal/text"
)

// echo is a server that sends back what it receives, until the other side closes.
func echo(t *testing.T) (addr string) {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { l.Close() })
	go func() {
		for {
			conn, err := l.Accept()
			if err != nil {
				return
			}
			go func() {
				defer conn.Close()
				buf := make([]byte, 1000)
				for {
					n, err := conn.Read(buf)
					if err != nil {
						return
					}
					conn.Write(buf[:n])
				}
			}()
		}
	}()
	return l.Addr().String()
}

// readAll calls ReadDialed until it has size bytes.
func readAll(t *testing.T, c uint64, max uint64, size int) string {
	t.Helper()
	var all strings.Builder
	for all.Len() < size {
		data, ok := ReadDialed(c, max)
		if !ok {
			t.Fatalf("no more data after %q", all.String())
		}
		if data == "" || uint64(len(data)) > max {
			t.Fatalf("ReadDialed(c, %d) = %q", max, data)
		}
		all.WriteString(data)
	}
	return all.String()
}

func TestDial(t *testing.T) {
	addr := echo(t)
	first, ok := Dial(addr)
	if !ok {
		t.Fatal("cannot connect")
	}
	defer CloseDialed(first)
	second, ok := Dial(addr)
	if !ok || second == first {
		t.Fatalf("Dial = %d, %v after %d", second, ok, first)
	}
	defer CloseDialed(second)
	for c, message := range map[uint64]string{first: "one\x00\xff", second: strings.Repeat("two", 1000)} {
		if !WriteDialed(c, message) {
			t.Fatal("cannot send")
		}
		if got := readAll(t, c, 7, len(message)); got != message {
			t.Errorf("got %q back for %q", got, message)
		}
	}
}

func TestDialFails(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	l.Close()
	for _, addr := range []string{"", "no port", "127.0.0.1:99999", l.Addr().String()} {
		if c, ok := Dial(addr); ok {
			t.Errorf("Dial(%q) = %d", addr, c)
		}
	}
}

// After CloseDialed nothing is sent or received, as the model says. What had arrived is lost.
func TestCloseDialed(t *testing.T) {
	c, ok := Dial(echo(t))
	if !ok || !WriteDialed(c, "hello") {
		t.Fatal("cannot connect and send")
	}
	readAll(t, c, 1, 1)
	CloseDialed(c)
	CloseDialed(c)
	if data, ok := ReadDialed(c, 10); ok {
		t.Errorf("ReadDialed = %q after CloseDialed", data)
	}
	if WriteDialed(c, "x") {
		t.Error("WriteDialed succeeded after CloseDialed")
	}
}

// The functions for the connections of clients do not know those that Dial opened, and the other way
// round. In the model they are in different histories.
func TestTwoKindsOfConnections(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	listener := AddListener(l)
	defer CloseListener(listener)
	dialed, ok := Dial(l.Addr().String())
	if !ok {
		t.Fatal("cannot connect")
	}
	defer CloseDialed(dialed)
	accepted, ok := Accept(listener, 1)
	if !ok || accepted == dialed {
		t.Fatalf("Accept = %d, %v, and Dial = %d", accepted, ok, dialed)
	}
	defer Close(accepted)
	if !WriteDialed(dialed, "x") || !Write(accepted, "y") {
		t.Fatal("cannot send")
	}
	if data, ok := Read(dialed, 1); ok {
		t.Errorf("Read = %q on a connection of Dial", data)
	}
	if data, ok := ReadDialed(accepted, 1); ok {
		t.Errorf("ReadDialed = %q on a connection of Accept", data)
	}
	if Write(dialed, "z") || WriteDialed(accepted, "z") {
		t.Error("sent on a connection of the other kind")
	}
	Close(dialed)
	CloseDialed(accepted)
	if data, ok := Read(accepted, 1); !ok || data != "x" {
		t.Errorf("Read = %q, %v", data, ok)
	}
	if data, ok := ReadDialed(dialed, 1); !ok || data != "y" {
		t.Errorf("ReadDialed = %q, %v", data, ok)
	}
}

// A server that says nothing, or takes nothing, does not keep the program waiting for longer than
// patience.
func TestPatience(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		ours, theirs := net.Pipe()
		defer theirs.Close()
		c := dialed.Add(text.NewConn(ours))
		defer CloseDialed(c)
		for name, call := range map[string]func() bool{
			"ReadDialed":  func() bool { _, ok := ReadDialed(c, 1); return ok },
			"WriteDialed": func() bool { return WriteDialed(c, "x") },
		} {
			start := time.Now()
			if call() {
				t.Errorf("%s succeeded", name)
			}
			if d := time.Since(start); d != patience {
				t.Errorf("%s gave up after %v", name, d)
			}
		}
	})
}

// LimitDialed ends the calls that wait, also those of a server that sends something from time to time.
func TestLimitDialed(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		ours, theirs := net.Pipe()
		stopped := make(chan bool)
		go func() {
			defer close(stopped)
			for {
				if _, err := theirs.Write([]byte("x")); err != nil {
					return
				}
				time.Sleep(10 * time.Second)
			}
		}()
		defer func() { <-stopped }()
		defer theirs.Close()
		c := dialed.Add(text.NewConn(ours))
		defer CloseDialed(c)
		LimitDialed(c, 95)
		start := time.Now()
		pieces := 0
		for {
			if _, ok := ReadDialed(c, 1); !ok {
				break
			}
			pieces++
		}
		if d := time.Since(start); d != 95*time.Second || pieces != 10 {
			t.Errorf("%d pieces in %v", pieces, d)
		}
		if EndedDialed(c) {
			t.Error("EndedDialed after the limit")
		}
		if WriteDialed(c, "x") {
			t.Error("WriteDialed succeeded after the limit")
		}
		if d := time.Since(start); d != 95*time.Second {
			t.Errorf("WriteDialed waited until %v", d)
		}
		LimitDialed(0, 1) // no connection: nothing happens
	})
}

// EndedDialed tells a server that has sent everything from one whose connection was lost.
func TestEndedDialed(t *testing.T) {
	for _, reset := range []bool{false, true} {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		defer l.Close()
		c, ok := Dial(l.Addr().String())
		if !ok {
			t.Fatal("cannot connect")
		}
		defer CloseDialed(c)
		server, err := l.Accept()
		if err != nil {
			t.Fatal(err)
		}
		server.Write([]byte("abc"))
		readAll(t, c, 2, 3)
		if EndedDialed(c) {
			t.Error("EndedDialed while the server may send more")
		}
		if reset {
			server.(*net.TCPConn).SetLinger(0) // so that Close resets the connection
		}
		server.Close()
		if data, ok := ReadDialed(c, 1); ok {
			t.Errorf("ReadDialed = %q after the end", data)
		}
		if EndedDialed(c) == reset {
			t.Errorf("EndedDialed = %v, reset = %v", !reset, reset)
		}
	}
	if EndedDialed(0) {
		t.Error("EndedDialed without a connection")
	}
}
