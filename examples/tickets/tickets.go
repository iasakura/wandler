// Package tickets is an example application whose tokens expire: tickets that let their holder in
// for a fixed time.
//
//	POST /ticket     issues a ticket: the response sets the cookie "ticket"
//	GET  /show       lets the holder of a ticket in, until its time has passed
//
// Its handlers are proved to follow the model in Wandler/Examples/Tickets.lean, for any lifetime and
// source of tickets.
package tickets

import (
	"sync"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/clock"
)

// An Office is the application. It is a wandler.Handler.
type Office struct {
	newTicket func() string
	lifetime  time.Duration
	clock     *clock.Clock

	mu       *sync.Mutex              // protects issuedAt
	issuedAt map[string]time.Duration // every ticket ever issued, and the time on clock
}

// New makes an office whose tickets are good for lifetime. newTicket must return a string of
// letters, digits and other characters of a header field's name. That nobody can guess it is up to
// newTicket: use rand.Text of crypto/rand.
func New(newTicket func() string, lifetime time.Duration) *Office {
	return &Office{
		newTicket: newTicket,
		lifetime:  lifetime,
		clock:     clock.New(),
		mu:        new(sync.Mutex),
		issuedAt:  make(map[string]time.Duration),
	}
}

// ServeHTTP answers r.
func (o *Office) ServeHTTP(w *wandler.ResponseWriter, r *wandler.Request) {
	afterTicket, isTicket := r.Match("POST", "/ticket")
	if isTicket && afterTicket == "" {
		o.issue(w)
		return
	}
	afterShow, isShow := r.Match("GET", "/show")
	if isShow && afterShow == "" {
		o.enter(w, r.Cookie("ticket"))
		return
	}
	w.WriteHeader(404)
	w.Write("Not Found\n")
}

func (o *Office) issue(w *wandler.ResponseWriter) {
	o.mu.Lock()
	ticket := o.unusedTicket()
	o.issuedAt[ticket] = o.clock.Now()
	o.mu.Unlock()
	w.AddHeader("Set-Cookie", "ticket="+ticket+"; Path=/; HttpOnly; SameSite=Strict")
	w.Write("Here is your ticket\n")
}

// unusedTicket returns a ticket that was never issued. The caller holds o.mu.
func (o *Office) unusedTicket() string {
	for {
		ticket := o.newTicket()
		_, isUsed := o.issuedAt[ticket]
		if !isUsed {
			return ticket
		}
	}
}

func (o *Office) enter(w *wandler.ResponseWriter, ticket string) {
	o.mu.Lock()
	since, isIssued := o.issuedAt[ticket]
	now := o.clock.Now()
	o.mu.Unlock()
	if !isIssued || now-since >= o.lifetime {
		w.WriteHeader(403)
		w.Write("Forbidden\n")
		return
	}
	w.Write("Welcome\n")
}
