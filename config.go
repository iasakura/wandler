package wandler

// A Config holds what a program chooses for a server. A field that is 0 stands for its default, so
// Config{} is a server with all defaults.
type Config struct {
	// Limits on a request. A request that exceeds one of them is refused.

	// MaxHead is the length of the longest head, in bytes: the start line, the header fields and the
	// empty line after them. The default is 65536 (64 KiB).
	MaxHead uint64
	// MaxBody is the length of the longest body, in bytes, without its transfer coding. The default is
	// 1048576 (1 MiB). A handler is called when the whole body has arrived, and until then the server
	// keeps it in memory.
	MaxBody uint64
	// MaxOverhead is the largest number of bytes of a chunked body that are not its data: the sizes of
	// the chunks, chunk extensions, trailer fields and CRLFs. The default is 1048576 (1 MiB). The
	// server does not keep them, except for the line that is arriving.
	MaxOverhead uint64

	// Limits on clients, which package tcp keeps. Package limit in tcp/internal has those on a single
	// Read or Write, which are constants.

	// MaxConns is how many connections of one call of Serve are open at most. Other clients wait
	// until one of them ends. The default is 1000. Each connection may hold a request of the size that
	// MaxHead, MaxBody and MaxOverhead allow. A connection of HTTP/2 may hold 100 requests: MaxLarge of
	// them of that size, and each of the others with header fields of the size MaxHead and 65535 bytes of
	// its body (h2conn.go).
	MaxConns uint64
	// MaxLarge is how many requests on one connection of HTTP/2 may have more than 65535 bytes of body
	// in the server's memory at the same time, from when they arrive until their handlers return. The
	// bodies of other requests on the connection wait at the client after their first 65535 bytes, or go
	// on with at most 65535 bytes that the handler has not read (ServeAllUploads). The default is 4.
	MaxLarge uint64
	// MaxWindow is how many bytes of the body of such a request the client can send before the server, or the
	// handler that reads the body while it arrives (ServeAllUploads), has read any of them. The default is 1048576
	// (1 MiB). A client sends at most this much while a packet goes to the server and back, so more is faster
	// for clients that are far away. A handler that does not read makes the server keep as much. Less than
	// 65535 stands for 65535, which is what the client can send of every request, and more than 2147483647 for
	// that.
	MaxWindow uint64
	// RequestSeconds is how many seconds the server waits for a whole request, from the start of the
	// connection or the end of the response before it. The default is 300. On a connection of HTTP/2,
	// it is for the oldest request that is arriving, from when its header fields have arrived and it is
	// the oldest (h2conn.go).
	RequestSeconds uint64

	// Log, if it is not nil, hears of each response when the server has sent it, or has found that it
	// cannot send all of it: also of a 500 after a panic, and of the responses to requests that the
	// server refuses. It hears nothing where there is no response: of a connection that ends before a
	// request has arrived, and, over HTTP/2, of an error of the connection and of a stream that the server
	// resets because there are too many.
	//
	// The server calls it on the goroutine that sends the response, so for several responses at the same
	// time, and waits until it returns. Nothing else happens on a connection of HTTP/1.1 meanwhile.
	// On one of HTTP/2 the others go on, until 100 calls have not returned. But if the response has ended
	// because of a frame of the client, the server reads the next frame only when Log has returned. So Log
	// should be quick. It must not panic. Package observe has functions for it.
	Log func(LogEntry)
}

// The defaults of the limits on a request are those of Limits in Wandler/Http/Message.lean.
const (
	defaultMaxHead        uint64 = 65536
	defaultMaxBody        uint64 = 1048576
	defaultMaxOverhead    uint64 = 1048576
	defaultMaxConns       uint64 = 1000
	defaultMaxLarge       uint64 = 4
	defaultMaxWindow      uint64 = 1048576
	defaultRequestSeconds uint64 = 300
)

// withDefaults returns config with each 0 replaced by the default that it stands for.
func (config Config) withDefaults() Config {
	return Config{
		MaxHead:        orDefault(config.MaxHead, defaultMaxHead),
		MaxBody:        orDefault(config.MaxBody, defaultMaxBody),
		MaxOverhead:    orDefault(config.MaxOverhead, defaultMaxOverhead),
		MaxConns:       orDefault(config.MaxConns, defaultMaxConns),
		MaxLarge:       orDefault(config.MaxLarge, defaultMaxLarge),
		MaxWindow:      orDefault(config.MaxWindow, defaultMaxWindow),
		RequestSeconds: orDefault(config.RequestSeconds, defaultRequestSeconds),
		Log:            config.Log,
	}
}

// orDefault returns value, or byDefault if value is 0.
func orDefault(value uint64, byDefault uint64) uint64 {
	if value == 0 {
		return byDefault
	}
	return value
}
