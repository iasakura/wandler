// Command news shows messages on localhost:8080 to everybody who reads along, as they are posted:
//
//	curl -N localhost:8080/events
//	curl -d 'The plan has changed.' localhost:8080/messages
//
// A browser shows the same at http://localhost:8080/. The messages are Server-Sent Events
// (https://html.spec.whatwg.org/multipage/server-sent-events.html): the response to GET /events
// goes on while messages come, and each message is sent as soon as it is posted. The response ends
// if no message comes for some time. Then the client asks again, and says in Last-Event-ID which
// message was the last that it got, so it misses none and gets none twice.
//
// The messages are in the memory of the server, all of them, until it ends.
// Wandler/Examples/NewsServer.lean has theorems about every run of this program.
package main

import (
	"log"
	"sync"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/tcp"
)

// A board has the messages. It is a wandler.Handler.
type board struct {
	mu       *sync.Mutex // protects messages and ticks
	changed  *sync.Cond  // says that one of them has changed
	messages []string
	ticks    uint64 // how often time has passed (tick)
}

func newBoard() *board {
	mu := new(sync.Mutex)
	return &board{mu: mu, changed: sync.NewCond(mu)}
}

// ServeHTTP answers r.
func (b *board) ServeHTTP(w *wandler.ResponseWriter, r *wandler.Request) {
	if r.Target == "/messages" && r.Method == "POST" {
		b.post(w, r.Body)
		return
	}
	if r.Target == "/events" && (r.Method == "GET" || r.Method == "HEAD") {
		w.AddHeader("Content-Type", "text/event-stream")
		w.AddHeader("Cache-Control", "no-store")
		if r.Method == "GET" {
			id, _ := r.Header("Last-Event-ID")
			b.follow(w, number(id))
		}
		return
	}
	if r.Target == "/" && (r.Method == "GET" || r.Method == "HEAD") {
		w.AddHeader("Content-Type", "text/html; charset=utf-8")
		w.Write(page)
		return
	}
	w.WriteHeader(404)
	w.Write("Not Found\n")
}

// post adds a message, and answers with its number. A message is one line: an event of a stream ends
// with an empty line, so a message with one could look like two.
func (b *board) post(w *wandler.ResponseWriter, message string) {
	if !isLine(message) {
		w.WriteHeader(400)
		w.Write("A message is one line.\n")
		return
	}
	b.mu.Lock()
	b.messages = append(b.messages, message)
	count := uint64(len(b.messages))
	b.mu.Unlock()
	b.changed.Broadcast()
	w.WriteHeader(201)
	w.Write(decimal(count) + "\n")
}

// maxParts is how often follow sends messages in one response.
const maxParts uint64 = 1000

// follow sends the messages after the first seen ones, and then each message that comes.
func (b *board) follow(w *wandler.ResponseWriter, seen uint64) {
	for parts := uint64(0); parts < maxParts; parts++ {
		// The first time, this tells the client that the response has begun.
		if !w.Flush() {
			return
		}
		count := b.read(w, seen)
		if count == seen {
			return
		}
		seen = count
	}
}

// read writes the messages after the first seen ones, as soon as there is one, and returns how many
// messages there are. If none comes for some time, it returns seen. A client that has seen more
// messages than there are has seen those of another run of the server, and gets all of this one.
func (b *board) read(w *wandler.ResponseWriter, seen uint64) uint64 {
	b.mu.Lock()
	began := b.ticks
	for uint64(len(b.messages)) == seen && b.ticks-began < 2 {
		b.changed.Wait()
	}
	count := uint64(len(b.messages))
	if count < seen {
		seen = 0
	}
	for i := seen; i < count; i++ {
		w.Write("id: " + decimal(i+1) + "\ndata: " + b.messages[i] + "\n\n")
	}
	b.mu.Unlock()
	return count
}

// tick says that time has passed. A response ends when this has happened twice since its last message.
func (b *board) tick() {
	b.mu.Lock()
	b.ticks++
	b.mu.Unlock()
	b.changed.Broadcast()
}

// isLine says whether s is one line: it has no line feed and no carriage return.
func isLine(s string) bool {
	for i := uint64(0); i < uint64(len(s)); i++ {
		if s[i] == '\n' || s[i] == '\r' {
			return false
		}
	}
	return true
}

// decimal writes n in decimal.
func decimal(n uint64) string {
	digits := "0123456789"
	if n < 10 {
		return digits[n : n+1]
	}
	return decimal(n/10) + digits[n%10:n%10+1]
}

// number returns the number that s is in decimal, or 0 if it is none or has more than 18 digits.
func number(s string) uint64 {
	if uint64(len(s)) > 18 {
		return 0
	}
	n := uint64(0)
	for i := uint64(0); i < uint64(len(s)); i++ {
		if s[i] < '0' || s[i] > '9' {
			return 0
		}
		n = n*10 + uint64(s[i]-'0')
	}
	return n
}

// page shows the messages in a browser.
const page = `<!DOCTYPE html>
<title>News</title>
<form><input name="message" autofocus><button>Post</button></form>
<ul></ul>
<script>
new EventSource("/events").onmessage = event => {
  const item = document.createElement("li")
  item.textContent = event.data
  document.querySelector("ul").append(item)
}
document.querySelector("form").onsubmit = event => {
  event.preventDefault()
  fetch("/messages", {method: "POST", body: event.target.message.value})
  event.target.reset()
}
</script>
`

func main() {
	l, ok := tcp.Listen("localhost:8080")
	if !ok {
		fail("cannot listen on localhost:8080")
		return
	}
	b := newBoard()
	go func() {
		for {
			waitAWhile()
			b.tick()
		}
	}()
	wandler.ServeAll(l, b, wandler.Config{})
}

// The rest is trusted: its model is in Wandler/TrustedCode.

// waitAWhile returns after fifteen seconds. In the model it may return at any time.
func waitAWhile() {
	time.Sleep(15 * time.Second)
}

// fail ends the program with a message.
func fail(message string) {
	log.Fatal(message)
}
