package shop_test

import (
	"bufio"
	"crypto/rand"
	"fmt"
	"io"
	"net"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/examples/shop"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/store"
)

// server makes a server without a listener: only its jobs run.
func server(provider string, stop func()) (*shop.Server, *wandler.Health) {
	health := wandler.NewHealth()
	return shop.New(provider, lifetime, rand.Text, stop, health), health
}

// unsettled returns the rows of the table unsettled.
func unsettled() []string {
	t := kv.Begin()
	defer kv.Abort(t)
	keys := []string{}
	for _, row := range kv.List(t, "unsettled", "", 1000) {
		keys = append(keys, row.Key+"="+row.Value)
	}
	return keys
}

// A server settles the orders of all tenants that wait for the provider, and no client asks again.
func TestResumeAll(t *testing.T) {
	db, p, send := start(t, rand.Text, unexpected(t))
	check := checker(t, send)
	alice := check("POST", "/login/alice", "", "alice-secret", 200, "Logged in\n")
	carol := check("POST", "/login/carol", "", "carol-secret", 200, "Logged in\n")
	check("PUT", "/orders/done", alice, "1", 200, "paid\n")
	if got := unsettled(); len(got) != 0 {
		t.Errorf("no order waits, and the table has %q", got)
	}

	var rows, lines []string
	for i := range 10 {
		for _, c := range [][2]string{{"north", alice}, {"south", carol}} {
			key := fmt.Sprint("k", i)
			line := fmt.Sprintf("charge %s %s %d\n", c[0], key, i)
			p.answer(line, "")
			check("PUT", "/orders/"+key, c[1], fmt.Sprint(i), 202, "pending\n")
			rows = append(rows, key+" "+c[0]+"=")
			lines = append(lines, line)
		}
	}
	p.calls()
	asked := func(want []string) {
		t.Helper()
		got := p.calls()
		slices.Sort(got)
		if !slices.Equal(got, want) {
			t.Errorf("the provider was asked %q, not %q", got, want)
		}
	}
	slices.Sort(lines)
	if got := unsettled(); !slices.Equal(got, rows) {
		t.Errorf("the table has %q, not %q", got, rows)
	}

	s, health := server(p.address, unexpected(t))
	s.ResumeAll(0)
	asked([]string{})
	// Without an answer all of them go on waiting.
	s.ResumeAll(3)
	asked(lines)
	check("GET", "/orders/k4", alice, "", 200, "placed 4\n")

	for i, line := range lines {
		p.answer(line, []string{"paid\n", "declined\n"}[i%2])
	}
	p.answer(lines[0], "")
	health.Stop()
	s.ResumeAll(3) // the program is about to end: it begins with no more orders
	asked([]string{})
	s, _ = server(p.address, unexpected(t))
	s.ResumeAll(3)
	asked(lines)
	for i, line := range lines {
		words := strings.Fields(line)
		want := []string{"paid", "declined"}[i%2]
		if i == 0 {
			want = "placed"
		}
		if got := db.get("states/"+words[1], words[2]); got != want {
			t.Errorf("%q is %s, not %s", line, got, want)
		}
	}
	if got := unsettled(); !slices.Equal(got, []string{"k0 north="}) {
		t.Errorf("the table has %q", got)
	}
	p.answer(lines[0], "paid\n")
	s.ResumeAll(3)
	asked(lines[:1])
	check("GET", "/orders/k0", alice, "", 200, "paid 0\n")
	check("GET", "/orders/done", alice, "", 200, "paid 1\n")
	s.ResumeAll(3)
	asked([]string{})
	if got := unsettled(); len(got) != 0 {
		t.Errorf("no order waits, and the table has %q", got)
	}
}

// Rows that do not name an order that waits are no reason to ask the provider. Those of settled orders, which
// a program of before the table may leave, are removed.
func TestResumeOtherRows(t *testing.T) {
	db, p, send := start(t, rand.Text, unexpected(t))
	check := checker(t, send)
	alice := check("POST", "/login/alice", "", "alice-secret", 200, "Logged in\n")
	check("PUT", "/orders/a", alice, "5", 200, "paid\n")
	p.calls()
	for _, row := range []string{"a north", "a south", "no-space", "x  y z"} {
		db.Set("unsettled", row, "")
	}
	s, _ := server(p.address, unexpected(t))
	db.failCommits(store.Failed, 0, tries)
	s.ResumeAll(1) // one of them stays
	s.ResumeAll(1)
	if got := p.calls(); len(got) != 0 {
		t.Errorf("the provider was asked %q", got)
	}
	if got := unsettled(); !slices.Equal(got, []string{"no-space="}) {
		t.Errorf("the table has %q", got)
	}
	if got := db.get("states/north", "a"); got != "paid" {
		t.Errorf("the order is %s", got)
	}
}

// ResumeAll(n) has n calls at once, and not more.
func TestResumeAtOnce(t *testing.T) {
	_, _, send := start(t, rand.Text, unexpected(t))
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { l.Close() })
	var mu sync.Mutex
	now, most := 0, 0
	go func() {
		for {
			c, err := l.Accept()
			if err != nil {
				return
			}
			go func() {
				defer c.Close()
				bufio.NewReader(c).ReadString('\n')
				mu.Lock()
				now++
				most = max(most, now)
				mu.Unlock()
				time.Sleep(50 * time.Millisecond)
				mu.Lock()
				now--
				mu.Unlock()
				io.WriteString(c, "paid\n")
			}()
		}
	}()
	check := checker(t, send)
	alice := check("POST", "/login/alice", "", "alice-secret", 200, "Logged in\n")
	nobody, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	nobody.Close()
	check = checker(t, serve(t, nobody.Addr().String(), rand.Text, unexpected(t)))
	for i := range 10 {
		check("PUT", fmt.Sprint("/orders/k", i), alice, "5", 202, "pending\n")
	}
	s, _ := server(l.Addr().String(), unexpected(t))
	s.ResumeAll(4)
	if most != 4 {
		t.Errorf("the provider was asked about %d orders at once", most)
	}
	for i := range 10 {
		check("GET", fmt.Sprint("/orders/k", i), alice, "", 200, "paid 5\n")
	}
}

// Requests and the jobs of two servers ask about the same orders at the same time. Everybody gets the same answers,
// and the provider the same message about an order each time.
func TestResumeConcurrent(t *testing.T) {
	db, p, send := start(t, rand.Text, unexpected(t))
	_, _, alice := send("POST", "/login/alice", "", "alice-secret")
	const orders = 50
	var requests, jobs sync.WaitGroup
	done := make(chan bool)
	for range 2 {
		s, _ := server(p.address, unexpected(t))
		jobs.Go(func() {
			for {
				s.ResumeAll(8)
				select {
				case <-done:
					return
				default:
				}
			}
		})
	}
	for client := range 4 {
		requests.Go(func() {
			for order := range orders {
				status, answer, _ := send("PUT", fmt.Sprint("/orders/k", order), alice, fmt.Sprint(1+client%2))
				if !(status == 200 && answer == "paid\n" || status == 409 && answer == "Conflict\n") {
					t.Errorf("k%d: %d %q", order, status, answer)
				}
			}
		})
	}
	requests.Wait()
	close(done)
	jobs.Wait()
	messages := map[string]bool{}
	for _, line := range p.calls() {
		messages[line] = true
	}
	if len(messages) != orders {
		t.Errorf("%d messages for %d orders", len(messages), orders)
	}
	for order := range orders {
		key := fmt.Sprint("k", order)
		asked := messages["charge north "+key+" "+db.get("amounts/north", key)+"\n"]
		if got := db.get("states/north", key); got != "paid" || !asked {
			t.Errorf("%s is %s", key, got)
		}
	}
	if got := unsettled(); len(got) != 0 {
		t.Errorf("no order waits, and the table has %q", got)
	}
}

// A job that does not know whether its transaction was committed calls stop, as a request does.
func TestResumeUnknownOutcome(t *testing.T) {
	db, p, send := start(t, rand.Text, unexpected(t))
	check := checker(t, send)
	alice := check("POST", "/login/alice", "", "alice-secret", 200, "Logged in\n")
	p.answer("charge north k 5\n", "")
	check("PUT", "/orders/k", alice, "5", 202, "pending\n")
	p.answer("charge north k 5\n", "paid\n")
	stopped := make(chan bool)
	s, _ := server(p.address, func() {
		stopped <- true
		select {}
	})
	db.failCommits(store.Unknown, 1, 1) // the first is that of find, which writes nothing
	returned := make(chan bool)
	go func() {
		s.ResumeAll(1)
		close(returned)
	}()
	select {
	case <-stopped:
	case <-returned:
		t.Fatal("ResumeAll returned")
	case <-time.After(10 * time.Second):
		t.Fatal("stop was not called")
	}
	check("GET", "/orders/k", alice, "", 200, "paid 5\n")
}
