package main

import (
	"bytes"
	"fmt"
	"io"
	"math/rand"
	"net"
	"net/http"
	"runtime"
	"strings"
	"testing"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/tcp"
)

// start serves the program's handler and returns its address.
func start(t *testing.T) string {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go wandler.ServeUploads(tcp.AddListener(l), &counter{path: "/count"}, wandler.Config{MaxBody: 1 << 40})
	return l.Addr().String()
}

// onlyReader hides the length of a body, so that net/http sends it in chunks.
type onlyReader struct{ io.Reader }

func send(t *testing.T, method, url string, body io.Reader) (status int, answer string) {
	t.Helper()
	r, err := http.NewRequest(method, url, body)
	if err != nil {
		t.Fatal(err)
	}
	response, err := http.DefaultClient.Do(r)
	if err != nil {
		t.Fatal(err)
	}
	defer response.Body.Close()
	got, err := io.ReadAll(response.Body)
	if err != nil {
		t.Fatal(err)
	}
	return response.StatusCode, string(got)
}

// The numbers are those of the bytes that net/http sent, with a length and in chunks.
func TestCount(t *testing.T) {
	url := "http://" + start(t) + "/count"
	random := rand.New(rand.NewSource(1))
	for _, size := range []int{0, 1, 4095, 4096, 4097, 100_000, 3_000_000} {
		body := make([]byte, size)
		random.Read(body)
		want := fmt.Sprintf("%d lines, %d bytes\n", bytes.Count(body, []byte("\n")), size)
		for _, method := range []string{"PUT", "POST"} {
			if status, got := send(t, method, url, bytes.NewReader(body)); status != 200 || got != want {
				t.Errorf("%s of %d bytes: %d %q, want %q", method, size, status, got, want)
			}
			if status, got := send(t, method, url, onlyReader{bytes.NewReader(body)}); status != 200 || got != want {
				t.Errorf("%s of %d bytes in chunks: %d %q, want %q", method, size, status, got, want)
			}
		}
	}
}

func TestRefused(t *testing.T) {
	address := start(t)
	for _, c := range []struct {
		method, path string
		status       int
	}{{"GET", "/count", 405}, {"DELETE", "/count", 405}, {"POST", "/", 404}, {"GET", "/other", 404}} {
		if status, got := send(t, c.method, "http://"+address+c.path, nil); status != c.status {
			t.Errorf("%s %s: %d %q, want %d", c.method, c.path, status, got, c.status)
		}
	}
}

// raw sends text on a new connection and returns all that comes back. With end, the client sends
// nothing more.
func raw(t *testing.T, address, text string, end bool) string {
	t.Helper()
	c, err := net.Dial("tcp", address)
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	c.SetDeadline(time.Now().Add(5 * time.Second))
	if _, err := io.WriteString(c, text); err != nil {
		t.Fatal(err)
	}
	if end {
		c.(*net.TCPConn).CloseWrite()
	}
	got, _ := io.ReadAll(c)
	return string(got)
}

// A client that sends less than it announced gets no numbers.
func TestCut(t *testing.T) {
	address := start(t)
	for _, text := range []string{
		"PUT /count HTTP/1.1\r\nHost: a\r\nContent-Length: 10\r\n\r\na\nb\n",
		"PUT /count HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n4\r\na\nb\n\r\n",
	} {
		if got := raw(t, address, text, true); got != "" {
			t.Errorf("after %q the server sent %q", text, got)
		}
	}
}

// A request that the server does not count is answered although its body does not arrive.
func TestRefusedEarly(t *testing.T) {
	head := "PUT /other HTTP/1.1\r\nHost: a\r\nContent-Length: 1000000000\r\n\r\n"
	got := raw(t, start(t), head, false)
	if !strings.HasPrefix(got, "HTTP/1.1 404 ") || !strings.HasSuffix(got, "\r\n\r\nNot Found\n") {
		t.Errorf("the server sent %q", got)
	}
}

// pattern is an endless body.
type pattern struct{}

func (pattern) Read(p []byte) (int, error) {
	for i := range p {
		p[i] = 'a'
	}
	p[len(p)-1] = '\n'
	return len(p), nil
}

// The server does not keep the body: 256 MB need less than 32 MB of memory, those of the client
// included.
func TestMemory(t *testing.T) {
	const size = 1 << 28
	done := make(chan struct{})
	most := make(chan uint64)
	go func() {
		peak := uint64(0)
		for {
			var now runtime.MemStats
			runtime.ReadMemStats(&now)
			peak = max(peak, now.HeapInuse)
			select {
			case <-done:
				most <- peak
				return
			case <-time.After(5 * time.Millisecond):
			}
		}
	}()
	status, got := send(t, "PUT", "http://"+start(t)+"/count", io.LimitReader(pattern{}, size))
	close(done)
	if status != 200 || !strings.HasSuffix(got, fmt.Sprintf(" lines, %d bytes\n", size)) {
		t.Errorf("%d %q", status, got)
	}
	if peak := <-most; peak > 32<<20 {
		t.Errorf("%d bytes of memory are in use", peak)
	}
}
