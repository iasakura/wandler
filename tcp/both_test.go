package tcp_test

import (
	"io"
	"net"
	"testing"

	"github.com/iasakura/wandler/tcp"
)

// The client gets head and then body, whether WriteBoth joins them or not, and without TLS and with it.
func TestWriteBoth(t *testing.T) {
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
		for i, sizes := range [][2]int{{100, 0}, {0, 0}, {0, 100}, {100, 4096}, {100, 4097}, {0, 5000}, {100, 16_384},
			{20_000, 20_000}, {100, 16_284}, {100, 16_285}, {100, 1_000_000}} {
			head, body := randomText(2*i, sizes[0]), randomText(2*i+1, sizes[1])
			sent := make(chan bool)
			go func() { sent <- tcp.WriteBoth(c, head, body) }()
			got := make([]byte, len(head)+len(body))
			if _, err := io.ReadFull(client, got); err != nil || string(got) != head+body {
				t.Errorf("sizes %d: not what was sent, %v", sizes, err)
			}
			if !<-sent {
				t.Errorf("sizes %d: WriteBoth failed", sizes)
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
