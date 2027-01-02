package tcp_test

import (
	"io"
	"net"
	"testing"

	"github.com/iasakura/wandler/tcp"
)

// The client gets head, body and tail, whether WriteParts joins them or not, and without TLS and with it.
func TestWriteParts(t *testing.T) {
	check := func(t *testing.T, n uint64, client net.Conn, err error) {
		if err != nil {
			t.Fatal(err)
		}
		defer client.Close()
		c, ok := tcp.Accept(n, 1)
		if !ok {
			t.Fatal("Accept failed")
		}
		defer tcp.Close(c)
		for i, sizes := range [][3]int{{100, 0, 0}, {0, 0, 0}, {0, 100, 7}, {100, 4096, 0}, {100, 4097, 2},
			{0, 5000, 0}, {100, 16_384, 0}, {100, 16_384, 7}, {20_000, 20_000, 20_000}, {100, 16_284, 0}, {100, 16_284, 7},
			{100, 16_285, 7}, {100, 1_000_000, 0}, {0, 1_000_000, 7}} {
			head, body, tail := randomText(3*i, sizes[0]), randomText(3*i+1, sizes[1]), randomText(3*i+2, sizes[2])
			sent := make(chan bool)
			go func() { sent <- tcp.WriteParts(c, head, body, tail) }()
			got := make([]byte, len(head)+len(body)+len(tail))
			if _, err := io.ReadFull(client, got); err != nil || string(got) != head+body+tail {
				t.Errorf("sizes %d: not what was sent, %v", sizes, err)
			}
			if !<-sent {
				t.Errorf("sizes %d: WriteParts failed", sizes)
			}
		}
	}
	t.Run("TCP", func(t *testing.T) {
		l := listen(t)
		n := tcp.AddListener(l)
		defer tcp.CloseListener(n)
		client, err := net.Dial("tcp", l.Addr().String())
		check(t, n, client, err)
	})
	t.Run("TLS", func(t *testing.T) {
		n, addr, config := listenTLS(t)
		defer tcp.CloseListener(n)
		client, err := dialRaw(addr, config)
		check(t, n, client, err)
	})
}
