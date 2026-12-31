package tcp_test

import (
	"errors"
	"io"
	"net"
	"sync/atomic"
	"syscall"
	"testing"
	"time"

	"github.com/iasakura/wandler/tcp"
)

// failing is a listener whose first calls of Accept fail with errs, one after the other.
type failing struct {
	net.Listener
	errs  []error
	calls atomic.Int64
}

func (l *failing) Accept() (net.Conn, error) {
	if i := l.calls.Add(1) - 1; i < int64(len(l.errs)) {
		return nil, l.errs[i]
	}
	return l.Listener.Accept()
}

func listen(t *testing.T) net.Listener {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { l.Close() })
	return l
}

// Accept returns the next connection after errors that pass.
func TestAcceptTriesAgain(t *testing.T) {
	l := listen(t)
	tooMany := &net.OpError{Op: "accept", Net: "tcp", Err: syscall.EMFILE}
	n := tcp.AddListener(&failing{Listener: l, errs: []error{tooMany, errors.New("some error"), tooMany}})
	client, err := net.Dial("tcp", l.Addr().String())
	if err != nil {
		t.Fatal(err)
	}
	defer client.Close()
	accepted := make(chan uint64, 1)
	go func() { accepted <- tcp.Accept(n) }()
	select {
	case c := <-accepted:
		defer tcp.Close(c)
		if !tcp.Write(c, "hello") {
			t.Error("cannot write on the connection")
		}
		got := make([]byte, 5)
		if _, err := io.ReadFull(client, got); err != nil || string(got) != "hello" {
			t.Errorf("read %q, %v", got, err)
		}
	case <-time.After(10 * time.Second):
		t.Fatal("Accept did not return")
	}
}

// Accept does not try again after the listener is closed.
func TestAcceptClosed(t *testing.T) {
	l := &failing{Listener: listen(t)}
	n := tcp.AddListener(l)
	accepted := make(chan uint64, 1)
	go func() { accepted <- tcp.Accept(n) }()
	l.Close()
	select {
	case <-accepted:
		t.Error("Accept returned after the listener was closed")
	case <-time.After(100 * time.Millisecond):
	}
	if calls := l.calls.Load(); calls > 1 {
		t.Errorf("Accept called the listener %d times", calls)
	}
}
