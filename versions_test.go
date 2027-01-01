package wandler_test

import (
	"io"
	"net"
	"strings"
	"testing"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/tcp"
)

// serveAll is serve with ServeAll.
func serveAll(t *testing.T, h wandler.HandlerFunc) string {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go wandler.ServeAll(tcp.AddListener(l), h, wandler.Config{})
	return l.Addr().String()
}

// The preface of a client that speaks HTTP/2 (RFC 9113, 3.4), and an empty SETTINGS frame.
const (
	preface  = "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"
	settings = "\x00\x00\x00\x04\x00\x00\x00\x00\x00"
)

// ServeAll answers a client that speaks HTTP/1.1 as Serve does, however its bytes are cut.
func TestServeAllHTTP1(t *testing.T) {
	addr := serveAll(t, echo)
	post := "POST /first HTTP/1.1\r\nHost: x\r\nContent-Length: 2\r\n\r\nhi"
	postResponse := "HTTP/1.1 200 \r\nContent-Length: 14\r\n" + textType + "\r\nPOST /first hi"
	for _, pieces := range [][]string{
		{post + last},
		{post, last},
		// The first byte is that of the preface of HTTP/2, so it does not say the version.
		{post[:1], post[1:] + last},
		{post[:1], post[1:2], post[2:], last},
		strings.Split(post+last, ""),
	} {
		if got := talk(t, addr, pieces...); got != postResponse+lastResponse {
			t.Errorf("%d pieces: the client received %q", len(pieces), got)
		}
	}
}

// What starts as the preface of HTTP/2 and goes on otherwise is HTTP/1.1, and no request.
func TestServeAllNoPreface(t *testing.T) {
	addr := serveAll(t, echo)
	for _, pieces := range [][]string{
		{"PRI * HTTP/2.0\r\n\r\nGET / HTTP/1.1\r\nHost: x\r\n\r\n"},
		{preface[:18], "x"},
		{preface[:23], "x"},
	} {
		if got := talk(t, addr, pieces...); !strings.HasPrefix(got, "HTTP/1.1 400 ") {
			t.Errorf("%q: the client received %q", pieces, got)
		}
	}
}

// ServeAll does not serve HTTP/2 yet. It sends nothing to a client that speaks it, and closes the
// connection. The handler is not called.
func TestServeAllHTTP2(t *testing.T) {
	called := make(chan struct{}, 1)
	addr := serveAll(t, func(w *wandler.ResponseWriter, r *wandler.Request) { called <- struct{}{} })
	for _, pieces := range [][]string{
		{preface + settings},
		{preface[:18], preface[18:], settings},
		strings.Split(preface, ""),
	} {
		c, err := net.Dial("tcp", addr)
		if err != nil {
			t.Fatal(err)
		}
		c.SetDeadline(time.Now().Add(10 * time.Second))
		for _, piece := range pieces {
			if _, err := io.WriteString(c, piece); err != nil {
				break // the server may have closed the connection
			}
			time.Sleep(5 * time.Millisecond)
		}
		got, _ := io.ReadAll(c)
		if len(got) != 0 {
			t.Errorf("%d pieces: the client received %q", len(pieces), got)
		}
		c.Close()
	}
	select {
	case <-called:
		t.Error("the handler was called")
	default:
	}
}
