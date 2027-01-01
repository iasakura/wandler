// Package tcp is what the verified server knows of the network: TCP connections, named by
// numbers.
//
// It is trusted. Proofs use the model in Wandler/Net/Impl.lean instead of this code, so this
// code must do nothing the model does not allow. The model is generous: any call may fail,
// Accept and Read may wait forever, Read returns whatever a client may have sent, and a
// failed Write may have sent any part of its data.
//
// Connections are numbers and data are strings so that both are plain values in the proofs,
// with no ownership to track. The numbers start again when the process starts again, and
// another process gives out the same numbers. The model names a connection by the process, by
// how often it had started before, and by the number, so these are different connections.
package tcp

import (
	"errors"
	"log"
	"net"
	"sync"
	"time"

	"github.com/iasakura/wandler/tcp/internal/limit"
)

var (
	mu        sync.Mutex
	last      uint64 // the last number given out
	listeners = map[uint64]*limit.Listener{}
	conns     = map[uint64]*limit.Conn{}
)

// Listen listens on the TCP address addr ("host:port"). It returns the listener and whether
// it succeeded.
func Listen(addr string) (uint64, bool) {
	l, err := net.Listen("tcp", addr)
	if err != nil {
		return 0, false
	}
	return AddListener(l), true
}

// AddListener gives l a number. It is for callers that already have a listener (tests, socket
// activation) and is not part of the model.
func AddListener(l net.Listener) uint64 {
	mu.Lock()
	defer mu.Unlock()
	last++
	listeners[last] = limit.NewListener(l)
	return last
}

// CloseListener closes l. Closing it again does nothing.
func CloseListener(l uint64) {
	mu.Lock()
	lis := listeners[l]
	delete(listeners, l)
	mu.Unlock()
	if lis != nil {
		lis.Close()
	}
}

// Accept waits for a connection on l. The number it returns has never been used before. It returns
// false if l is closed.
//
// At most max connections from l are open at once, until Close closes them: while there are so many,
// Accept waits, and new clients wait in the queue of the operating system.
//
// Any other error may pass (the process may have too many files open, for example), so Accept logs
// it and tries again after a pause.
func Accept(l uint64, max uint64) (uint64, bool) {
	const minPause, maxPause = 5 * time.Millisecond, time.Second // as in net/http
	pause := minPause
	for {
		mu.Lock()
		lis := listeners[l]
		mu.Unlock()
		if lis == nil {
			return 0, false
		}
		conn, err := lis.Accept(max)
		if errors.Is(err, net.ErrClosed) {
			return 0, false
		}
		if err != nil {
			log.Printf("tcp: %v; trying again in %v", err, pause)
			time.Sleep(pause)
			pause = min(2*pause, maxPause)
			continue
		}
		mu.Lock()
		last++
		c := last
		conns[c] = conn
		mu.Unlock()
		return c, true
	}
}

func get(c uint64) *limit.Conn {
	mu.Lock()
	defer mu.Unlock()
	return conns[c]
}

// maxRead is the most that one call of Read or ReadDialed returns. The caller may pass any max, also
// one for which there is no memory.
const maxRead = 64 << 10

// Read waits for data on c and returns some of it: at least one byte, at most max, and never more than
// 64 KiB. It returns false when there will be no more data, the client takes too long (SetIdleTimeout
// and SetReadDeadline), or the connection failed or is closed.
func Read(c uint64, max uint64) (string, bool) {
	conn := get(c)
	if conn == nil || max == 0 {
		return "", false
	}
	size := int(min(max, maxRead))
	if data, ok := conn.Ahead(size); ok {
		return data, true // what Wait has read
	}
	buf := make([]byte, size)
	for {
		n, err := conn.Read(buf)
		if n > 0 {
			return string(buf[:n]), true
		}
		if err != nil {
			return "", false
		}
	}
}

// Wait waits until Read on c does not have to wait: until data has come, or until Read would fail. It
// reads at most max bytes ahead, and never more than 64 KiB, which the next Read returns first.
//
// It is for a caller that shares c with other goroutines under a lock: it waits without the lock, and
// calls Read with it. In the model Wait does nothing, and Read waits as before.
func Wait(c uint64, max uint64) {
	if conn := get(c); conn != nil {
		conn.Wait(int(min(max, maxRead)))
	}
}

// SetReadDeadline gives the client on c this many seconds from now: then Read fails, however much
// the client sends. It replaces the deadline of the call before. Without a call, only the limit of
// SetIdleTimeout holds.
//
// Package tcp does not know what the client sends. The caller says with this that it waits for
// something new, such as the next request.
func SetReadDeadline(c uint64, seconds uint64) {
	if conn := get(c); conn != nil {
		conn.SetReadDeadline(time.Now().Add(duration(seconds)))
	}
}

// SetIdleTimeout says for how many seconds the client on c may send nothing: then Read fails. Until
// the first call it is a minute. The deadline of SetReadDeadline holds as well.
//
// It is for a caller that reads while the client has a reason to be silent, such as waiting for a
// response. If another goroutine waits in Read, the client has this many seconds from now, so the
// caller can return to a short limit when the reason is gone. A client whose computer or network is
// gone is found out by TCP keep-alive, also if seconds is very large.
func SetIdleTimeout(c uint64, seconds uint64) {
	if conn := get(c); conn != nil {
		conn.SetIdleTimeout(duration(seconds))
	}
}

func duration(seconds uint64) time.Duration {
	const most = 1 << 32 // over a century; more would be too much for time.Duration
	return time.Duration(min(seconds, most)) * time.Second
}

// Write sends data on c. It returns false if the client takes no data for too long, or the
// connection failed or is closed; part of data may have been sent.
func Write(c uint64, data string) bool {
	conn := get(c)
	if conn == nil {
		return data == ""
	}
	_, err := conn.Write([]byte(data))
	return err == nil
}

// RemoteAddr returns the address of the client on c ("host:port"), or "" if it is not known. The
// model says nothing about the result: it may be any string.
func RemoteAddr(c uint64) string {
	conn := get(c)
	if conn == nil {
		return ""
	}
	addr := conn.RemoteAddr()
	if addr == nil {
		return ""
	}
	return addr.String()
}

// Close closes c. Closing it again does nothing.
//
// If the client may not have read yet what was written last, Close first ends only what the server
// sends, and drops what the client still sends, until the client closes too or half a second is over.
// Otherwise a client that is still sending may not get the end of the last response (RFC 9112, 9.6).
// Until Close returns, c counts for Accept.
//
// Close does not wait if nothing was written since the last Read that failed, or if another goroutine
// waits in Read on c. To end a connection on which another goroutine reads, it is better to call
// SetReadDeadline(c, 0): then Read fails, and that goroutine can close c.
func Close(c uint64) {
	mu.Lock()
	conn := conns[c]
	delete(conns, c)
	mu.Unlock()
	if conn != nil {
		conn.Close()
	}
}
