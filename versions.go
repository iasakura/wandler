package wandler

import "github.com/iasakura/wandler/tcp"

// clientPreface is what a client that speaks HTTP/2 sends first (RFC 9113, 3.4).
const clientPreface = "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"

// The version of HTTP that a connection speaks, as far as the bytes of its client say.
const (
	// The bytes are the start of clientPreface, and not all of it.
	undecided uint64 = 0
	http1     uint64 = 1
	http2     uint64 = 2
)

// versionOf computes versionOf of Wandler/Http/Versions.lean: the version of a connection on which
// received has arrived. Without TLS, a client that speaks HTTP/2 starts with clientPreface, and
// no request of HTTP/1.1 does.
func versionOf(received string) uint64 {
	n := uint64(len(received))
	whole := uint64(len(clientPreface))
	if n < whole {
		if received == clientPreface[:n] {
			return undecided
		}
		return http1
	}
	if received[:whole] == clientPreface {
		return http2
	}
	return http1
}

// ServeAll is Serve for clients that speak HTTP/1.1 or HTTP/2. Each client chooses with the first
// bytes that it sends.
//
// On a connection of HTTP/2, the handler is called for each request on a goroutine of its own, so it
// runs for several requests of one connection at the same time. What is not a request is refused with
// the same status as in HTTP/1.1, and the connection goes on. When ServeAll returns, no handler is
// running, as for Serve.
func ServeAll(l uint64, h Handler, config Config) {
	limits := config.withDefaults()
	s := newServer()
	for {
		number, ok := tcp.Accept(l, limits.MaxConns)
		if !ok {
			break
		}
		c := s.start(number)
		go s.serveAnyConn(c, h, limits)
	}
	s.stop()
}

// serveAnyConn serves c in the version that its client speaks.
func (s *server) serveAnyConn(c *conn, h Handler, config Config) {
	defer s.finish(c)
	tcp.SetReadDeadline(c.number, config.RequestSeconds)
	// received is what has arrived on c. Until it says the version, the server reads nothing of it
	// and sends nothing.
	received := ""
	version := undecided
	for version == undecided {
		data, ok := s.read(c, received == "")
		if !ok {
			break
		}
		received = received + data
		version = versionOf(received)
	}
	if version == http1 {
		reader := newReader(config)
		reader.add(received)
		s.serveRequests(c, h, config, reader)
	}
	if version == http2 {
		s.serveHTTP2(c, h, config, received[uint64(len(clientPreface)):])
	}
}
