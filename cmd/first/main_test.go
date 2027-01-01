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

func TestOneIsFirst(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go wandler.ServeAll(tcp.AddListener(l), &door{mu: new(sync.Mutex)}, wandler.Config{})
	const visitors = 50
	answers := make(chan string, visitors)
	for range visitors {
		go func() {
			resp, err := http.Get("http://" + l.Addr().String())
			if err != nil {
				answers <- err.Error()
				return
			}
			defer resp.Body.Close()
			body, _ := io.ReadAll(resp.Body)
			answers <- string(body)
		}()
	}
	count := map[string]int{}
	for range visitors {
		count[<-answers]++
	}
	if count["You are the first.\n"] != 1 || count["Somebody was here before you.\n"] != visitors-1 {
		t.Errorf("the answers are %v", count)
	}
}
