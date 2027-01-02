package wandler_test

import (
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

// BenchmarkHTTP2Handlers measures requests of the client of net/http on one connection of HTTP/2: one after
// the other, and several at a time, to a handler that answers at once and to one that takes a
// millisecond. Handlers that run at the same time answer as many requests in a millisecond as the
// client has open.
//
//	go test -run '^$' -bench HTTP2Handlers .
func BenchmarkHTTP2Handlers(b *testing.B) {
	for _, pause := range []time.Duration{0, time.Millisecond} {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			b.Fatal(err)
		}
		number := tcp.AddListener(l)
		go wandler.ServeAll(number, wandler.HandlerFunc(func(w *wandler.ResponseWriter, r *wandler.Request) {
			if pause > 0 {
				time.Sleep(pause)
			}
			w.Write("hello\n")
		}), wandler.Config{})
		var protocols http.Protocols
		protocols.SetUnencryptedHTTP2(true)
		transport := &http.Transport{Protocols: &protocols}
		client := &http.Client{Transport: transport}
		url := "http://" + l.Addr().String() + "/"
		get := func() error {
			response, err := client.Get(url)
			if err != nil {
				return err
			}
			_, err = io.Copy(io.Discard, response.Body)
			response.Body.Close()
			return err
		}
		if err := get(); err != nil { // opens the connection
			b.Fatal(err)
		}
		for _, open := range []int{1, 8, 64} {
			b.Run(fmt.Sprintf("handler=%v/open=%d", pause, open), func(b *testing.B) {
				var group sync.WaitGroup
				todo := make(chan struct{}, open)
				for range open {
					group.Go(func() {
						for range todo {
							if err := get(); err != nil {
								b.Error(err)
							}
						}
					})
				}
				for b.Loop() {
					todo <- struct{}{}
				}
				close(todo)
				group.Wait()
			})
		}
		transport.CloseIdleConnections()
		tcp.CloseListener(number)
	}
}

// BenchmarkHTTP2LargeBodies measures requests with a body of 256 KiB, four at a time on one connection of
// HTTP/2, to a handler that takes a millisecond: with Config.MaxLarge 1, where the rest of each body waits
// for the handler of the request before, and with 4, where the four bodies arrive at the same time.
//
//	go test -run '^$' -bench HTTP2LargeBodies .
func BenchmarkHTTP2LargeBodies(b *testing.B) {
	body := strings.Repeat("x", 1<<18)
	for _, large := range []uint64{1, 4} {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			b.Fatal(err)
		}
		number := tcp.AddListener(l)
		go wandler.ServeAll(number, wandler.HandlerFunc(func(w *wandler.ResponseWriter, r *wandler.Request) {
			time.Sleep(time.Millisecond)
			w.Write("ok\n")
		}), wandler.Config{MaxLarge: large})
		var protocols http.Protocols
		protocols.SetUnencryptedHTTP2(true)
		transport := &http.Transport{Protocols: &protocols}
		client := &http.Client{Transport: transport}
		url := "http://" + l.Addr().String() + "/"
		post := func() error {
			response, err := client.Post(url, "text/plain", strings.NewReader(body))
			if err != nil {
				return err
			}
			_, err = io.Copy(io.Discard, response.Body)
			response.Body.Close()
			return err
		}
		if err := post(); err != nil { // opens the connection
			b.Fatal(err)
		}
		b.Run(fmt.Sprintf("large=%d", large), func(b *testing.B) {
			var group sync.WaitGroup
			todo := make(chan struct{}, 4)
			for range 4 {
				group.Go(func() {
					for range todo {
						if err := post(); err != nil {
							b.Error(err)
						}
					}
				})
			}
			for b.Loop() {
				todo <- struct{}{}
			}
			close(todo)
			group.Wait()
		})
		transport.CloseIdleConnections()
		tcp.CloseListener(number)
	}
}
