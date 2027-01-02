package main

import (
	"bufio"
	"fmt"
	"io"
	"net"
	"net/http"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/tcp"
)

// start serves b and returns its address.
func start(t *testing.T, b *board) string {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go wandler.ServeAll(tcp.AddListener(l), b, wandler.Config{})
	return "http://" + l.Addr().String()
}

// post posts message and returns the status and the answer.
func post(t *testing.T, url string, message string) (int, string) {
	t.Helper()
	resp, err := http.Post(url+"/messages", "text/plain", strings.NewReader(message))
	if err != nil {
		t.Error(err)
		return 0, ""
	}
	defer resp.Body.Close()
	answer, err := io.ReadAll(resp.Body)
	if err != nil {
		t.Error(err)
	}
	return resp.StatusCode, string(answer)
}

// follow has client ask for the events after the message with this number, or for all if it is "".
func follow(t *testing.T, client *http.Client, url string, last string) *bufio.Reader {
	t.Helper()
	req, err := http.NewRequest("GET", url+"/events", nil)
	if err != nil {
		t.Fatal(err)
	}
	if last != "" {
		req.Header.Set("Last-Event-ID", last)
	}
	resp, err := client.Do(req)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { resp.Body.Close() })
	if got := resp.Header.Get("Content-Type"); resp.StatusCode != 200 || got != "text/event-stream" {
		t.Fatalf("%s, %q", resp.Status, got)
	}
	return bufio.NewReader(resp.Body)
}

// next reads one event, and returns its number and its message.
func next(t *testing.T, events *bufio.Reader) (string, string) {
	t.Helper()
	var lines [3]string
	for i := range lines {
		line, err := events.ReadString('\n')
		if err != nil {
			t.Errorf("after %q: %v", lines[:i], err)
			return "", ""
		}
		lines[i] = strings.TrimSuffix(line, "\n")
	}
	id, isID := strings.CutPrefix(lines[0], "id: ")
	message, isData := strings.CutPrefix(lines[1], "data: ")
	if !isID || !isData || lines[2] != "" {
		t.Errorf("not an event: %q", lines)
	}
	return id, message
}

func expect(t *testing.T, events *bufio.Reader, id string, message string) {
	t.Helper()
	if gotID, got := next(t, events); gotID != id || got != message {
		t.Errorf("got event %s, %q, want %s, %q", gotID, got, id, message)
	}
}

func TestNews(t *testing.T) {
	t.Run("HTTP/1.1", func(t *testing.T) { testNews(t, http.DefaultClient) })
	t.Run("HTTP/2.0", func(t *testing.T) { testNews(t, http2Client(t)) })
}

func testNews(t *testing.T, client *http.Client) {
	b := newBoard()
	url := start(t, b)
	early := follow(t, client, url, "") // the response begins before there is a message
	for i, message := range []string{"one", "two", ""} {
		if status, answer := post(t, url, message); status != 201 || answer != fmt.Sprintln(i+1) {
			t.Fatalf("POST: %d, %q", status, answer)
		}
		// the message arrives while the response goes on
		expect(t, early, fmt.Sprint(i+1), message)
	}
	expect(t, follow(t, client, url, "1"), "2", "two")
	expect(t, follow(t, client, url, "0"), "1", "one")
	expect(t, follow(t, client, url, "no number"), "1", "one")
	expect(t, follow(t, client, url, "99999999999999999999"), "1", "one")
	expect(t, follow(t, client, url, "4"), "1", "one") // of another run of the server

	current := follow(t, client, url, "3")
	for _, message := range []string{"two\nlines", "a\r"} {
		if status, _ := post(t, url, message); status != 400 {
			t.Errorf("POST %q: %d", message, status)
		}
	}
	post(t, url, "four")
	expect(t, current, "4", "four")
	expect(t, early, "4", "four")

	// The responses end when no message comes for some time. Time has to go on until both have ended: a response
	// that has just sent a message may begin to wait for the next one later than here.
	ended := make(chan struct{})
	var ticks sync.WaitGroup
	ticks.Go(func() {
		for {
			select {
			case <-ended:
				return
			case <-time.After(time.Millisecond):
				b.tick()
			}
		}
	})
	for _, events := range []*bufio.Reader{early, current} {
		if _, err := events.ReadByte(); err != io.EOF {
			t.Errorf("the response goes on: %v", err)
		}
	}
	close(ended)
	ticks.Wait()
}

// All clients see the same messages in the same order, whoever posts them.
func TestNewsOrder(t *testing.T) {
	t.Run("HTTP/1.1", func(t *testing.T) { testNewsOrder(t, http.DefaultClient) })
	t.Run("HTTP/2.0", func(t *testing.T) { testNewsOrder(t, http2Client(t)) })
}

func testNewsOrder(t *testing.T, client *http.Client) {
	url := start(t, newBoard())
	const writers, each, readers = 4, 50, 4
	var wg sync.WaitGroup
	seen := make([][]string, readers)
	for i := range seen {
		events := follow(t, client, url, "")
		wg.Go(func() {
			for n := range writers * each {
				id, message := next(t, events)
				if id != fmt.Sprint(n+1) {
					t.Errorf("event %s after %d events", id, n)
					return
				}
				seen[i] = append(seen[i], message)
			}
		})
	}
	for writer := range writers {
		wg.Go(func() {
			for n := range each {
				post(t, url, fmt.Sprintf("%d of writer %d", n, writer))
			}
		})
	}
	wg.Wait()
	for i := range seen {
		if strings.Join(seen[i], "\n") != strings.Join(seen[0], "\n") {
			t.Errorf("readers 0 and %d have seen %q and %q", i, seen[0], seen[i])
		}
	}
}

// http2Client is a client of the standard library that speaks HTTP/2 without TLS.
func http2Client(t *testing.T) *http.Client {
	var protocols http.Protocols
	protocols.SetUnencryptedHTTP2(true)
	transport := &http.Transport{Protocols: &protocols}
	t.Cleanup(transport.CloseIdleConnections)
	return &http.Client{Transport: transport, Timeout: 20 * time.Second}
}

func TestPages(t *testing.T) {
	url := start(t, newBoard())
	t.Run("HTTP/1.1", func(t *testing.T) { testPages(t, url, http.DefaultClient) })
	t.Run("HTTP/2.0", func(t *testing.T) { testPages(t, url, http2Client(t)) })
}

func testPages(t *testing.T, url string, client *http.Client) {
	for _, test := range []struct {
		method, path string
		status       int
		contentType  string
	}{
		{"GET", "/", 200, "text/html; charset=utf-8"},
		{"HEAD", "/", 200, "text/html; charset=utf-8"},
		{"HEAD", "/events", 200, "text/event-stream"}, // does not wait for messages
		{"POST", "/events", 404, "text/plain; charset=utf-8"},
		{"GET", "/messages", 404, "text/plain; charset=utf-8"},
		{"GET", "/other", 404, "text/plain; charset=utf-8"},
	} {
		req, err := http.NewRequest(test.method, url+test.path, nil)
		if err != nil {
			t.Fatal(err)
		}
		resp, err := client.Do(req)
		if err != nil {
			t.Fatal(err)
		}
		resp.Body.Close()
		if t.Name() != "TestPages/"+resp.Proto {
			t.Errorf("%s %s: the response is %s", test.method, test.path, resp.Proto)
		}
		if got := resp.Header.Get("Content-Type"); resp.StatusCode != test.status || got != test.contentType {
			t.Errorf("%s %s: %s, %q", test.method, test.path, resp.Status, got)
		}
		// nothing is known of the length of the events
		if test.path == "/events" && test.status == 200 && resp.ContentLength != -1 {
			t.Errorf("%s %s: length %d", test.method, test.path, resp.ContentLength)
		}
	}
}
