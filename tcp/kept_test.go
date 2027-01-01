package tcp_test

import (
	"crypto/tls"
	"io"
	"net"
	"path/filepath"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"github.com/iasakura/wandler/tcp"
)

// orders is a server that answers each byte with the same in upper case. After 'm' it sends more than
// that, and after 'c' it closes the connection. connections is how many it has accepted.
func orders(t *testing.T, config *tls.Config) (addr string, connections *atomic.Int64) {
	l := listen(t)
	connections = new(atomic.Int64)
	go func() {
		for {
			conn, err := l.Accept()
			if err != nil {
				return
			}
			connections.Add(1)
			if config != nil {
				conn = tls.Server(conn, config)
			}
			go func() {
				defer conn.Close()
				order := make([]byte, 1)
				for {
					if _, err := io.ReadFull(conn, order); err != nil {
						return
					}
					answer := strings.ToUpper(string(order))
					if answer == "M" {
						answer += " and more"
					}
					io.WriteString(conn, answer)
					if answer == "C" {
						return
					}
				}
			}()
		}
	}()
	return l.Addr().String(), connections
}

// order sends one byte on c, and says whether the answer to it came first.
func order(c uint64, what string) bool {
	if !tcp.WriteDialed(c, what) {
		return false
	}
	data, ok := tcp.ReadDialed(c, 1)
	return ok && data == strings.ToUpper(what)
}

// TestKeepDialed is for connections inside TLS and for others.
func TestKeepDialed(t *testing.T) {
	dir := t.TempDir()
	certificate, key := filepath.Join(dir, "certificate.pem"), filepath.Join(dir, "key.pem")
	trust(t).Write(certificate, key, "127.0.0.1")
	pair, err := tls.LoadX509KeyPair(certificate, key)
	if err != nil {
		t.Fatal(err)
	}
	with := func(version uint16) *tls.Config {
		return &tls.Config{Certificates: []tls.Certificate{pair}, MaxVersion: version}
	}
	for name, config := range map[string]*tls.Config{
		"TCP": nil, "TLS 1.2": with(tls.VersionTLS12), "TLS 1.3": with(tls.VersionTLS13),
	} {
		t.Run(name, func(t *testing.T) { testKeepDialed(t, config) })
	}
}

func testKeepDialed(t *testing.T, config *tls.Config) {
	dial, inside := tcp.Dial, config != nil
	if inside {
		dial = tcp.DialTLS
	}

	t.Run("used again", func(t *testing.T) {
		addr, connections := orders(t, config)
		if c, ok := tcp.DialKept(addr, inside); ok {
			t.Fatalf("DialKept = %d before KeepDialed", c)
		}
		c, ok := dial(addr)
		if !ok {
			t.Fatal("no connection")
		}
		for range 5 {
			if !order(c, "x") {
				t.Fatal("no answer")
			}
			tcp.KeepDialed(c)
			if data, ok := tcp.ReadDialed(c, 1); ok || tcp.WriteDialed(c, "x") || tcp.LostDialed(c) {
				t.Errorf("the connection goes on after KeepDialed: %q", data)
			}
			if c, ok := tcp.DialKept(addr, !inside); ok {
				t.Fatalf("DialKept(addr, %v) = %d", !inside, c)
			}
			next, ok := tcp.DialKept(addr, inside)
			if !ok || next <= c {
				t.Fatalf("DialKept = %d, %v after %d", next, ok, c)
			}
			tcp.CloseDialed(c)
			tcp.KeepDialed(c)
			c = next
		}
		tcp.CloseDialed(c)
		if c, ok := tcp.DialKept(addr, inside); ok {
			t.Errorf("DialKept = %d after CloseDialed", c)
		}
		if n := connections.Load(); n != 1 {
			t.Errorf("the server has accepted %d connections", n)
		}
	})

	t.Run("more than the answer", func(t *testing.T) {
		addr, _ := orders(t, config)
		c, ok := dial(addr)
		if !ok || !order(c, "m") {
			t.Fatal("no answer")
		}
		tcp.KeepDialed(c)
		if c, ok := tcp.DialKept(addr, inside); ok {
			data, _ := tcp.ReadDialed(c, 100)
			t.Errorf("DialKept = %d, and there %q is waiting", c, data)
		}
	})

	// If DialKept has not seen that the server closes the connection, LostDialed says so.
	t.Run("closed", func(t *testing.T) {
		addr, _ := orders(t, config)
		for range 20 {
			c, ok := dial(addr)
			if !ok || !order(c, "c") {
				t.Fatal("no answer")
			}
			tcp.KeepDialed(c)
			if c, ok := tcp.DialKept(addr, inside); ok {
				if order(c, "x") || !tcp.LostDialed(c) {
					t.Errorf("LostDialed = %v on a connection that the server has closed", tcp.LostDialed(c))
				}
				tcp.CloseDialed(c)
			}
		}
	})
}

// A connection that did not come from Dial is not kept: nobody knows where it leads.
func TestKeepAddDialed(t *testing.T) {
	ours, theirs := net.Pipe()
	defer theirs.Close()
	tcp.KeepDialed(tcp.AddDialed(ours))
	if c, ok := tcp.DialKept("", false); ok {
		t.Errorf("DialKept = %d", c)
	}
	theirs.SetReadDeadline(time.Now().Add(time.Minute))
	if _, err := theirs.Read(make([]byte, 1)); err != io.EOF {
		t.Errorf("the connection is not closed: %v", err)
	}
}
