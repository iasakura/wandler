package tcp_test

import (
	"math"
	"net"
	"strings"
	"testing"
	"time"

	"github.com/iasakura/wandler/tcp"
)

// The model (Wandler/Net/Impl.lean, Wandler/Dial/Impl.lean) has an answer for every value of the
// arguments. So no value may make the package panic, or ask for more memory than there is.

// most is what Read and ReadDialed return at most, however much the caller asks for.
const most = 64 << 10

// readAll calls read with a max that no memory has, until it has got size bytes.
func readAll(t *testing.T, read func(c uint64, max uint64) (string, bool), c uint64, size int) string {
	t.Helper()
	var all strings.Builder
	for all.Len() < size {
		data, ok := read(c, math.MaxUint64)
		if !ok || data == "" || len(data) > most {
			t.Fatalf("%d bytes, %v, after %d bytes", len(data), ok, all.Len())
		}
		all.WriteString(data)
	}
	return all.String()
}

func TestReadMax(t *testing.T) {
	l := listen(t)
	n := tcp.AddListener(l)
	client, err := net.Dial("tcp", l.Addr().String())
	if err != nil {
		t.Fatal(err)
	}
	defer client.Close()
	c, _ := tcp.Accept(n, 1)
	defer tcp.Close(c)
	sent := strings.Repeat("0123456789", most/2)
	go client.Write([]byte(sent))
	if data, ok := tcp.Read(c, 0); ok {
		t.Errorf("Read(c, 0) = %q", data)
	}
	if got := readAll(t, tcp.Read, c, len(sent)); got != sent {
		t.Error("not the data that the client sent")
	}
}

// ReadFull takes no memory for what the client has not sent.
func TestReadFullMax(t *testing.T) {
	l := listen(t)
	n := tcp.AddListener(l)
	defer tcp.CloseListener(n)
	client, err := net.Dial("tcp", l.Addr().String())
	if err != nil {
		t.Fatal(err)
	}
	c, _ := tcp.Accept(n, 1)
	defer tcp.Close(c)
	if data, ok := tcp.ReadFull(c, 0); ok {
		t.Errorf("ReadFull(c, 0) = %q", data)
	}
	sent := strings.Repeat("0123456789", most/2)
	go func() {
		client.Write([]byte(sent))
		client.Close()
	}()
	if data, ok := tcp.ReadFull(c, math.MaxUint64); ok {
		t.Errorf("ReadFull returned %d bytes", len(data))
	}
	if got := readAll(t, tcp.Read, c, len(sent)); got != sent {
		t.Error("not the data that the client sent")
	}
	if data, ok := tcp.Read(c, 1); ok {
		t.Errorf("Read after the end = %q", data)
	}
}

func TestReadDialedMax(t *testing.T) {
	l := listen(t)
	c, ok := tcp.Dial(l.Addr().String())
	if !ok {
		t.Fatal("cannot connect")
	}
	defer tcp.CloseDialed(c)
	server, err := l.Accept()
	if err != nil {
		t.Fatal(err)
	}
	defer server.Close()
	sent := strings.Repeat("0123456789", most/2)
	go server.Write([]byte(sent))
	if data, ok := tcp.ReadDialed(c, 0); ok {
		t.Errorf("ReadDialed(c, 0) = %q", data)
	}
	if got := readAll(t, tcp.ReadDialed, c, len(sent)); got != sent {
		t.Error("not the data that the server sent")
	}
}

// At most max connections may be open: all, or none.
func TestAcceptMax(t *testing.T) {
	l := listen(t)
	n := tcp.AddListener(l)
	client, err := net.Dial("tcp", l.Addr().String())
	if err != nil {
		t.Fatal(err)
	}
	defer client.Close()
	accepted := make(chan bool, 1)
	go func() { _, ok := tcp.Accept(n, 0); accepted <- ok }()
	select {
	case ok := <-accepted:
		t.Fatalf("Accept(l, 0) returned %v", ok)
	case <-time.After(50 * time.Millisecond):
	}
	c, ok := tcp.Accept(n, math.MaxUint64)
	if !ok {
		t.Error("Accept failed")
	}
	tcp.Close(c)
	tcp.CloseListener(n)
	if <-accepted {
		t.Error("Accept(l, 0) accepted a connection")
	}
}

// Numbers that are no connection and no listener, and addresses that are none.
func TestOtherArguments(t *testing.T) {
	for _, number := range []uint64{0, math.MaxUint64} {
		if c, ok := tcp.Accept(number, math.MaxUint64); ok {
			t.Errorf("Accept(%d) = %d", number, c)
		}
		if data, ok := tcp.Read(number, math.MaxUint64); ok {
			t.Errorf("Read(%d) = %q", number, data)
		}
		if data, ok := tcp.ReadDialed(number, math.MaxUint64); ok {
			t.Errorf("ReadDialed(%d) = %q", number, data)
		}
		if tcp.Write(number, "x") || tcp.WriteDialed(number, "x") {
			t.Errorf("sent something on %d", number)
		}
		if addr := tcp.RemoteAddr(number); addr != "" {
			t.Errorf("RemoteAddr(%d) = %q", number, addr)
		}
		tcp.SetReadDeadline(number, math.MaxUint64)
		tcp.SetIdleTimeout(number, math.MaxUint64)
		tcp.Close(number)
		tcp.LimitDialed(number, math.MaxUint64)
		if tcp.EndedDialed(number) {
			t.Errorf("EndedDialed(%d)", number)
		}
		if tcp.LostDialed(number) {
			t.Errorf("LostDialed(%d)", number)
		}
		tcp.CloseDialed(number)
		tcp.KeepDialed(number)
		tcp.CloseListener(number)
	}
	for _, addr := range []string{"x", "127.0.0.1:99999", "\x00:80", strings.Repeat("x", 1<<20) + ":80"} {
		if _, ok := tcp.Listen(addr); ok {
			t.Errorf("Listen(%.20q) succeeded", addr)
		}
		if _, ok := tcp.Dial(addr); ok {
			t.Errorf("Dial(%.20q) succeeded", addr)
		}
		if _, ok := tcp.DialTLS(addr); ok {
			t.Errorf("DialTLS(%.20q) succeeded", addr)
		}
		if _, ok := tcp.DialKept(addr, true); ok {
			t.Errorf("DialKept(%.20q) succeeded", addr)
		}
	}
}
