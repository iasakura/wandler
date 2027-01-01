package main

import (
	"bufio"
	"io"
	"net"
	"net/http"
	"strings"
	"testing"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/tcp"
)

// checker answers every line with what answer returns for it, and closes the connection if that is "".
// It sends the lines that it got to asked.
func checker(t *testing.T, answer func(line string) string) (address string, asked chan string) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { l.Close() })
	asked = make(chan string, 100)
	go func() {
		for {
			c, err := l.Accept()
			if err != nil {
				return
			}
			go func() {
				defer c.Close()
				line, err := bufio.NewReader(c).ReadString('\n')
				if err != nil {
					return
				}
				asked <- line
				io.WriteString(c, answer(line))
				io.Copy(io.Discard, c) // until the gate closes the connection
			}()
		}
	}()
	return l.Addr().String(), asked
}

func serve(t *testing.T, g *gate) (url string) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go wandler.Serve(tcp.AddListener(l), g, wandler.Config{})
	return "http://" + l.Addr().String()
}

func get(t *testing.T, url string, tokens ...string) (status int, body string) {
	t.Helper()
	r, err := http.NewRequest("GET", url, nil)
	if err != nil {
		t.Fatal(err)
	}
	r.Header["Token"] = tokens
	resp, err := http.DefaultClient.Do(r)
	if err != nil {
		t.Fatal(err)
	}
	defer resp.Body.Close()
	got, err := io.ReadAll(resp.Body)
	if err != nil {
		t.Fatal(err)
	}
	return resp.StatusCode, string(got)
}

func TestGate(t *testing.T) {
	address, asked := checker(t, func(line string) string {
		switch line {
		case "let-me-in\n":
			return "yes\n"
		case "talker\n":
			return strings.Repeat("ab", 100)
		default:
			return "no\n"
		}
	})
	url := serve(t, &gate{checker: address, content: "the plan"})
	for _, c := range []struct {
		tokens []string
		status int
		body   string
	}{
		{[]string{"let-me-in"}, 200, "the plan"},
		{[]string{"guess"}, 403, "Forbidden\n"},
		{[]string{"talker"}, 502, "Bad Gateway\n"},
		{[]string{"let-me-in"}, 200, "the plan"},
	} {
		if status, body := get(t, url, c.tokens...); status != c.status || body != c.body {
			t.Errorf("%q: %d %q, not %d %q", c.tokens, status, body, c.status, c.body)
		}
		if line := <-asked; line != c.tokens[0]+"\n" {
			t.Errorf("the checker got %q for %q", line, c.tokens)
		}
	}
	for _, tokens := range [][]string{nil, {"let-me-in", "let-me-in"}} {
		if status, body := get(t, url, tokens...); status != 401 || body != "Unauthorized\n" {
			t.Errorf("%q: %d %q, not 401", tokens, status, body)
		}
	}
	if len(asked) != 0 {
		t.Errorf("the checker got %q for a request without a token", <-asked)
	}
}

// With no answer, or with no checker at all, nobody gets the document.
func TestNoChecker(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	nobody := l.Addr().String()
	l.Close()
	url := serve(t, &gate{checker: nobody, content: "the plan"})
	if status, body := get(t, url, "let-me-in"); status != 502 || body != "Bad Gateway\n" {
		t.Errorf("%d %q, not 502", status, body)
	}
	closes, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer closes.Close()
	go func() {
		for {
			c, err := closes.Accept()
			if err != nil {
				return
			}
			c.Close()
		}
	}()
	url = serve(t, &gate{checker: closes.Addr().String(), content: "the plan"})
	if status, body := get(t, url, "let-me-in"); status != 502 || body != "Bad Gateway\n" {
		t.Errorf("%d %q, not 502", status, body)
	}
}
