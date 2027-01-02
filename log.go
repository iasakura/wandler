package wandler

import (
	"sync"
	"time"
)

// A LogEntry is what Config.Log gets to know of one response.
//
// It has nothing that is there to be secret: no header fields, no bodies, and of the target only what
// is before the first ?, as queries often carry tokens. What a client puts into the path is in it.
type LogEntry struct {
	// Method, Path and Proto are of the request: "GET", "/docs/plan", and "HTTP/1.1", "HTTP/1.0" or
	// "HTTP/2.0". Path is the target of the request up to the first ?. They are empty for a request that
	// the server refused, but for a Proto that is "HTTP/2.0".
	Method string
	Path   string
	Proto  string
	// Status is that of the response.
	Status uint64
	// Bytes is how much of the body of the response the server has sent, without its transfer coding.
	Bytes uint64
	// Nanos is how many nanoseconds passed from when the whole request had arrived, or the server had
	// refused it, until the server had sent the response.
	Nanos uint64
	// Refused says that the handler did not see the request: the server answered 400, 413 or 431 itself.
	Refused bool
	// Cut says that the client did not get the whole response: the connection was lost, or a handler
	// panicked after Flush, or the client or the server has reset the stream (HTTP/2). That a client got
	// the response if it is false is not certain: the server has given all of it to the network.
	Cut bool
}

// startup is when the program started.
var startup = time.Now()

// ticks returns how many nanoseconds have passed since the program started. It is trusted, and the
// model lets it return any number (Wandler/TrustedCode).
func ticks() uint64 {
	return uint64(time.Since(startup))
}

// startEntry returns what log will hear of a request that has arrived. Until conclude, Nanos is the
// time at which it arrived. If log is nil, the clock is not read.
func startEntry(log func(LogEntry), method string, target string, proto string) LogEntry {
	if log == nil {
		return LogEntry{}
	}
	return LogEntry{Method: method, Path: pathOf(target), Proto: proto, Nanos: ticks()}
}

// refusedEntry is startEntry for a message that the server refuses.
func refusedEntry(log func(LogEntry), proto string) LogEntry {
	if log == nil {
		return LogEntry{}
	}
	return LogEntry{Proto: proto, Refused: true, Nanos: ticks()}
}

// pathOf returns what is before the first ? of a target.
func pathOf(target string) string {
	path, _, found := cutByte(target, '?')
	if !found {
		return target
	}
	return path
}

// conclude has log hear of the response to the request of e, which startEntry or refusedEntry has returned.
// sent is how much of its body the server has sent.
func conclude(log func(LogEntry), e LogEntry, status uint64, sent uint64, cut bool) {
	if log == nil {
		return
	}
	e.Status = status
	e.Bytes = sent
	e.Cut = cut
	e.Nanos = ticks() - e.Nanos
	log(e)
}

// sentBytes is how much of a body with size bytes has been sent, with a response that renderResponse
// has written. sent says that the response has been sent.
func sentBytes(sent bool, status uint64, size uint64, headOnly bool) uint64 {
	if !sent || headOnly || noBody(status) {
		return 0
	}
	return size
}

// An h2Log tells Config.Log of the responses on a connection of HTTP/2. Several of them may be on
// their way at a time, each on its stream.
type h2Log struct {
	log func(LogEntry)
	mu  sync.Mutex // protects what follows
	// open has the responses on their way, by their streams. Bytes is how much has been sent.
	open map[uint64]LogEntry
	// over has the responses of which log has to hear.
	over []LogEntry
	// calls is how many handlers have let go of the lock of the connection to have log hear of over.
	calls uint64
}

// maxCalls is the greatest value of calls. If log is slow, and so many handlers wait for it, the next one
// keeps the lock. So the connection waits until log has returned, and there are not ever more of them.
const maxCalls uint64 = 100

func newH2Log(log func(LogEntry)) *h2Log {
	return &h2Log{log: log, open: make(map[uint64]LogEntry)}
}

// begin notes that the response to the request of e, which startEntry or refusedEntry has returned, is on its
// way.
func (g *h2Log) begin(stream uint64, e LogEntry, status uint64) {
	if g.log == nil {
		return
	}
	e.Status = status
	g.mu.Lock()
	g.open[stream] = e
	g.mu.Unlock()
}

// sent notes that size more bytes of the body have been sent.
func (g *h2Log) sent(stream uint64, size uint64) {
	if g.log == nil {
		return
	}
	g.mu.Lock()
	e, ok := g.open[stream]
	if ok {
		e.Bytes = e.Bytes + size
		g.open[stream] = e
	}
	g.mu.Unlock()
}

// end notes that nothing more is sent of the response on stream, if one is on its way. Whoever holds
// the lock of the connection has log hear of it after that (take).
func (g *h2Log) end(stream uint64, cut bool) {
	if g.log == nil {
		return
	}
	g.mu.Lock()
	e, ok := g.open[stream]
	delete(g.open, stream)
	if ok {
		e.Cut = cut
		e.Nanos = ticks() - e.Nanos
		g.over = append(g.over, e)
	}
	g.mu.Unlock()
}

// take returns the responses of which log has to hear. The caller gives them to tell when it has given
// up the lock of the connection, so that the others do not wait for log.
func (g *h2Log) take() []LogEntry {
	if g.log == nil {
		return nil
	}
	g.mu.Lock()
	over := g.over
	g.over = nil
	g.mu.Unlock()
	return over
}

// tell has log hear of the responses over, which take has returned.
func (g *h2Log) tell(over []LogEntry) {
	for _, e := range over {
		g.log(e)
	}
}

// enter says whether a handler may let go of the lock of the connection while it calls tell. If so, it
// calls leave when it has the lock again.
func (g *h2Log) enter() bool {
	g.mu.Lock()
	ok := g.calls < maxCalls
	if ok {
		g.calls = g.calls + 1
	}
	g.mu.Unlock()
	return ok
}

func (g *h2Log) leave() {
	g.mu.Lock()
	g.calls = g.calls - 1
	g.mu.Unlock()
}

// inside is how many handlers have called enter, and not yet leave.
func (g *h2Log) inside() uint64 {
	g.mu.Lock()
	calls := g.calls
	g.mu.Unlock()
	return calls
}

// endAll has log hear of all responses that are left, also of those that are still on their way: the
// connection has ended.
func (g *h2Log) endAll() {
	g.tell(g.take())
	if g.log == nil {
		return
	}
	g.mu.Lock()
	open := g.open
	g.open = make(map[uint64]LogEntry)
	g.mu.Unlock()
	for _, e := range open {
		conclude(g.log, e, e.Status, e.Bytes, true)
	}
}
