package tcp_test

import (
	"io"
	"math/rand"
	"net"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/iasakura/wandler/tcp"
)

// randomText is size bytes, which depend on seed.
func randomText(seed int, size int) string {
	b := make([]byte, size)
	rand.New(rand.NewSource(int64(seed))).Read(b)
	return string(b)
}

// startsWith says whether text starts with the strings of a and b, in some order that keeps the order of
// a and that of b.
func startsWith(text string, a, b []string) bool {
	return len(a)+len(b) == 0 ||
		len(a) > 0 && strings.HasPrefix(text, a[0]) && startsWith(text[len(a[0]):], a[1:], b) ||
		len(b) > 0 && strings.HasPrefix(text, b[0]) && startsWith(text[len(b[0]):], a, b[1:])
}

// Goroutines read, write and close each connection at the same time. Whenever it is closed, the strings
// that Read has returned are the start of what the client has sent, and stay so, and what the client
// receives is the start of what was written. When Close has returned, nothing is received or sent.
func TestReadWriteClose(t *testing.T) {
	t.Run("TCP", func(t *testing.T) {
		l := listen(t)
		testReadWriteClose(t, tcp.AddListener(l), func() (net.Conn, error) {
			return net.Dial("tcp", l.Addr().String())
		})
	})
	t.Run("TLS", func(t *testing.T) {
		n, addr, config := listenTLS(t)
		testReadWriteClose(t, n, func() (net.Conn, error) { return dialRaw(addr, config) })
	})
}

// testReadWriteClose is TestReadWriteClose for the clients that dial makes of the listener n.
func testReadWriteClose(t *testing.T, n uint64, dial func() (net.Conn, error)) {
	defer tcp.CloseListener(n)
	const connections, size = 64, 300_000
	var all sync.WaitGroup
	for i := range connections {
		client, err := dial()
		if err != nil {
			t.Fatal(err)
		}
		c, ok := tcp.Accept(n, connections)
		if !ok {
			t.Fatal("Accept failed")
		}
		sent, written := randomText(2*i, size), randomText(2*i+1, size)
		var received []byte
		all.Go(func() { io.WriteString(client, sent) })
		var calls sync.WaitGroup
		calls.Go(func() {
			received, _ = io.ReadAll(client)
			client.Close()
		})
		var read [2][]string // what each of two goroutines has read
		for k := range read {
			calls.Go(func() {
				for {
					var data string
					var ok bool
					if k == 0 {
						data, ok = tcp.Read(c, 20_000)
					} else {
						data, ok = tcp.ReadFull(c, 30_000)
					}
					if !ok {
						return
					}
					read[k] = append(read[k], data)
				}
			})
		}
		calls.Go(func() {
			for rest := written; rest != ""; rest = rest[10_000:] {
				if !tcp.Write(c, rest[:1000]) || !tcp.WriteParts(c, rest[1000:1200], rest[1200:9000], rest[9000:10_000]) {
					return
				}
			}
		})
		for range 2 {
			calls.Go(func() {
				time.Sleep(time.Duration(i) * 100 * time.Microsecond)
				tcp.Close(c)
				if data, ok := tcp.Read(c, 100); ok {
					t.Errorf("Read = %q after Close", data)
				}
				if data, ok := tcp.ReadFull(c, 100); ok {
					t.Errorf("ReadFull = %q after Close", data)
				}
				if tcp.Write(c, "x") || tcp.WriteParts(c, "x", randomText(0, 10_000), "x") {
					t.Error("Write succeeded after Close")
				}
			})
		}
		all.Go(func() {
			calls.Wait()
			if !startsWith(sent, read[0], read[1]) {
				t.Error("Read returned what the client has not sent")
			}
			if !strings.HasPrefix(written, string(received)) {
				t.Error("the client received what was not written")
			}
			if written != randomText(2*i+1, size) {
				t.Error("Write changed its data")
			}
		})
	}
	all.Wait()
}
