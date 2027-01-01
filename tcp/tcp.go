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
//
// In the model the steps of all goroutines come one after the other. Here calls for one connection may
// run at the same time. The steps are these, each at a moment between the start and the end of its call:
//   - Accept gives out a number when the table has the connection. Nobody knows the number before.
//   - Read receives at a moment when the data has arrived, and Write sends when the operating system takes
//     the data.
//   - Close closes when the operating system has closed the connection. After that nothing arrives, and
//     nothing is taken. A Read or a Write that has not returned then has found the connection before Close
//     took it out of the table, so what it receives or sends has its moment before. A call that starts
//     after Close has returned finds no connection and fails.
//
// What Read returns is a copy that nothing writes to, and nothing writes to the data of Write.
package tcp

import (
	"errors"
	"log"
	"net"
	"time"

	"github.com/iasakura/wandler/tcp/internal/client"
	"github.com/iasakura/wandler/tcp/internal/table"
)

var (
	listeners table.Table[client.Listener]
	conns     table.Table[client.Conn]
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
	return listeners.Add(client.NewListener(l))
}

// CloseListener closes l. Closing it again does nothing.
func CloseListener(l uint64) {
	if lis := listeners.Remove(l); lis != nil {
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
		lis := listeners.Get(l)
		if lis == nil {
			return 0, false
		}
		c, err := lis.Accept(max)
		if errors.Is(err, net.ErrClosed) {
			return 0, false
		}
		if err != nil {
			log.Printf("tcp: %v; trying again in %v", err, pause)
			time.Sleep(pause)
			pause = min(2*pause, maxPause)
			continue
		}
		return conns.Add(c), true
	}
}

// CountConns returns how many connections that Accept has returned are open. It is for package observe,
// and not part of the model.
func CountConns() uint64 {
	return conns.Len()
}

// Read waits for data on c and returns some of it: at least one byte, at most max, and never more than
// 64 KiB. It returns false when there will be no more data, the client takes too long (SetIdleTimeout
// and SetReadDeadline), or the connection failed or is closed.
func Read(c uint64, max uint64) (string, bool) {
	conn := conns.Get(c)
	if conn == nil || max == 0 {
		return "", false
	}
	data, err := conn.Read(max)
	return data, err == nil
}

// ReadFull waits until n bytes have come on c, and returns them. It returns false in the cases in which Read
// does, and then the next Read returns the bytes that have come.
//
// It is for a caller that knows how much is coming, as from a Content-Length. It copies less than calls of
// Read do. It takes the memory for n bytes only as the client sends them: n may come from the client, who
// may not send as much.
//
// In the model ReadFull is Read with the limit n: what has come is received at the moment at which ReadFull
// returns it. So the model does not say that it is n bytes, and a caller has to look.
func ReadFull(c uint64, n uint64) (string, bool) {
	conn := conns.Get(c)
	if conn == nil || n == 0 {
		return "", false
	}
	data, err := conn.ReadFull(n)
	return data, err == nil
}

// Wait waits until Read on c does not have to wait: until data has come, or until Read would fail. It
// reads at most max bytes ahead, and never more than 64 KiB, which the next Read returns first.
//
// It is for a caller that shares c with other goroutines under a lock: it waits without the lock, and
// calls Read with it. In the model Wait does nothing, and Read waits as before: what Wait has read
// ahead is received at the moment at which Read returns it.
func Wait(c uint64, max uint64) {
	if conn := conns.Get(c); conn != nil {
		conn.Wait(max)
	}
}

// SetReadDeadline gives the client on c this many seconds from now: then Read fails, however much
// the client sends. It replaces the deadline of the call before. Without a call, only the limit of
// SetIdleTimeout holds.
//
// Package tcp does not know what the client sends. The caller says with this that it waits for
// something new, such as the next request.
func SetReadDeadline(c uint64, seconds uint64) {
	if conn := conns.Get(c); conn != nil {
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
	if conn := conns.Get(c); conn != nil {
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
	conn := conns.Get(c)
	if conn == nil {
		return data == ""
	}
	return conn.Write(data) == nil
}

// WriteParts sends head, body and tail on c, one after the other. It is Write(c, head+body+tail), also in
// the model, but it does not copy a large body to join them.
func WriteParts(c uint64, head string, body string, tail string) bool {
	conn := conns.Get(c)
	if conn == nil {
		return head == "" && body == "" && tail == ""
	}
	return conn.WriteParts(head, body, tail) == nil
}

// RemoteAddr returns the address of the client on c ("host:port"), or "" if it is not known. The
// model says nothing about the result: it may be any string.
func RemoteAddr(c uint64) string {
	conn := conns.Get(c)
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
	if conn := conns.Remove(c); conn != nil {
		conn.Close()
	}
}
