// Command balance sends orders to several servers of cmd/shop as a load balancer does, and counts the
// requests that get no response. It is for demonstrations and tests, and nothing is proved about it.
//
//	balance -login alice:alice-secret localhost:8080 localhost:8082
//
// It asks each server GET /healthz every -every, and sends requests only to those that last answered
// 200. Its clients log in, and then send a PUT of a new order, and the same PUT again, until SIGTERM or
// Ctrl-C. A PUT that gets no response is counted and not sent again. Then it prints the counts. Its exit
// status is 1 if a request got no response, or if the clients found no server that is ready.
package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"log"
	"maps"
	"math/rand/v2"
	"net/http"
	"os"
	"os/signal"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"time"
)

type server struct {
	address string
	ready   atomic.Bool
	client  *http.Client
}

// check asks the server whether it wants requests, until ctx ends.
func (s *server) check(ctx context.Context, every time.Duration) {
	checker := &http.Client{Timeout: time.Second, Transport: &http.Transport{DisableKeepAlives: true}}
	for ctx.Err() == nil {
		resp, err := checker.Get("http://" + s.address + "/healthz")
		ready := err == nil && resp.StatusCode == 200
		if err == nil {
			resp.Body.Close()
		}
		if s.ready.Swap(ready) != ready {
			log.Printf("%s: ready %v", s.address, ready)
		}
		time.Sleep(every)
	}
}

// counts is what the clients have seen.
type counts struct {
	mu       sync.Mutex
	statuses map[int]int
	lost     int // requests without a response
	idle     int // times that no server was ready
}

// send sends a request to a server that is ready. The status is 0 if there is no response.
func (c *counts) send(servers []*server, method, path, token, body string) (status int, cookie string) {
	var ready []*server
	for _, s := range servers {
		if s.ready.Load() {
			ready = append(ready, s)
		}
	}
	if len(ready) == 0 {
		c.mu.Lock()
		c.idle++
		c.mu.Unlock()
		time.Sleep(10 * time.Millisecond)
		return 0, ""
	}
	s := ready[rand.N(len(ready))]
	// The http package sends neither a POST nor a PUT again by itself.
	r, err := http.NewRequest(method, "http://"+s.address+path, strings.NewReader(body))
	if err != nil {
		log.Fatal(err)
	}
	if token != "" {
		r.AddCookie(&http.Cookie{Name: "token", Value: token})
	}
	resp, err := s.client.Do(r)
	if err == nil {
		_, err = io.Copy(io.Discard, resp.Body)
		resp.Body.Close()
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	if err != nil {
		c.lost++
		if c.lost <= 10 {
			log.Printf("no response: %v", err)
		}
		return 0, ""
	}
	c.statuses[resp.StatusCode]++
	for _, cookie := range resp.Cookies() {
		if cookie.Name == "token" {
			return resp.StatusCode, cookie.Value
		}
	}
	return resp.StatusCode, ""
}

func main() {
	login := flag.String("login", "alice:alice-secret", "the user and the password")
	clients := flag.Int("clients", 16, "how many clients send requests at once")
	every := flag.Duration("every", 50*time.Millisecond, "the time between two questions to a server whether it is ready")
	flag.Parse()
	user, password, ok := strings.Cut(*login, ":")
	if !ok || flag.NArg() == 0 {
		log.Fatal(errors.New("usage: balance [flags] ADDRESS..."))
	}
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer stop()

	var servers []*server
	checks, endChecks := context.WithCancel(context.Background())
	for _, address := range flag.Args() {
		s := &server{address: address, client: &http.Client{
			Timeout: 30 * time.Second, Transport: &http.Transport{MaxIdleConnsPerHost: *clients}}}
		servers = append(servers, s)
		go s.check(checks, *every)
	}
	for !slices.ContainsFunc(servers, func(s *server) bool { return s.ready.Load() }) && ctx.Err() == nil {
		time.Sleep(*every)
	}

	c := &counts{statuses: map[int]int{}}
	run := time.Now().UnixNano() // so that the orders are new
	var wg sync.WaitGroup
	for n := range *clients {
		wg.Go(func() {
			token := ""
			for i := 0; ctx.Err() == nil; i++ {
				if token == "" {
					_, token = c.send(servers, "POST", "/login/"+user, "", password)
					continue
				}
				path := fmt.Sprintf("/orders/%d-%d-%d", run, n, i/2)
				if status, _ := c.send(servers, "PUT", path, token, "100"); status == 403 {
					token = ""
				}
			}
		})
	}
	wg.Wait()
	endChecks()

	answered := 0
	for _, status := range slices.Sorted(maps.Keys(c.statuses)) {
		fmt.Printf("status %d: %d\n", status, c.statuses[status])
		answered += c.statuses[status]
	}
	fmt.Printf("requests: %d, without a response: %d\n", answered+c.lost, c.lost)
	if c.idle > 0 {
		fmt.Printf("no server was ready: %d times\n", c.idle)
	}
	if c.lost > 0 || c.idle > 0 || answered == 0 {
		os.Exit(1)
	}
}
