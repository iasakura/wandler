package main

import (
	"io"
	"net"
	"net/http"
	"sync"
	"testing"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/tcp"
)

func TestExpiry(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	d := &document{content: "the plan", mu: new(sync.Mutex)}
	go wandler.Serve(tcp.AddListener(l), d, wandler.Config{})
	check := func(status int, body string) {
		t.Helper()
		resp, err := http.Get("http://" + l.Addr().String())
		if err != nil {
			t.Fatal(err)
		}
		defer resp.Body.Close()
		got, err := io.ReadAll(resp.Body)
		if err != nil {
			t.Fatal(err)
		}
		if resp.StatusCode != status || string(got) != body {
			t.Fatalf("%d %q, not %d %q", resp.StatusCode, got, status, body)
		}
	}
	check(200, "the plan")
	check(200, "the plan")
	d.expire()
	check(410, "Gone\n")
	check(410, "Gone\n")
}
