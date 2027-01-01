package wandler

import "sync"

// A Health is what a server says to a load balancer that asks whether to send it requests. It says yes
// until Stop is called. A handler answers the question with Serving, for example with the status 200 or
// 503.
//
// To end without losing a request, a program calls Stop, waits until the load balancers have asked
// again, and then closes the listener (tcp.CloseListener). A connection that a client opens at the
// moment when the listener closes may end without a response. With Health, no client opens one then.
type Health struct {
	mu       sync.Mutex
	stopping bool
}

func NewHealth() *Health {
	return &Health{}
}

// Stop makes Serving return false from now on.
func (h *Health) Stop() {
	h.mu.Lock()
	h.stopping = true
	h.mu.Unlock()
}

// Serving says whether load balancers should send requests here.
func (h *Health) Serving() bool {
	h.mu.Lock()
	stopping := h.stopping
	h.mu.Unlock()
	return !stopping
}
