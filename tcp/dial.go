package tcp

import (
	"net"
	"time"

	"github.com/iasakura/wandler/tcp/internal/dial"
	"github.com/iasakura/wandler/tcp/internal/table"
)

// This file is for the connections that the program opens itself, to other servers. Everything else
// in the package is for the connections of clients. The two are kept apart, here and in the model
// (Wandler/Dial/Impl.lean): what happens on a connection that the program opened is not in the
// history of which the theorems about the server speak, but in one of its own. So the numbers that
// Dial returns are for the functions of this file only. To the others they are connections that are
// closed, and the other way round.
//
// A connection in the sense of these functions and of the model is not always a TCP connection. It is
// the use of one for one request and its response. KeepDialed ends the connection c, and lets DialKept
// use the same TCP connection, with the same TLS, as another connection with another number. So the
// history has an opening for each of them, though there was one on the network, and it does not have
// that they were the same. See DialEvent in Wandler/Dial/History.lean.

// patience is how long each call of Dial, ReadDialed and WriteDialed waits for the other server.
const patience = time.Minute

// dialed has the connections that were opened and not closed. kept has the TCP connections that no
// connection uses, and that DialKept may use.
var (
	dialed table.Table[dial.Conn]
	kept   dial.Pool
)

// Dial connects to the server at the TCP address addr ("host:port"). It returns the connection and
// whether it succeeded. The number has never been used before.
//
// Nothing says that the server is the one that the program means: the connection is not encrypted,
// and whoever controls the network or the names of hosts can answer in its place.
func Dial(addr string) (uint64, bool) {
	conn, err := dial.TCP(addr, patience)
	if err != nil {
		return 0, false
	}
	return dialed.Add(conn), true
}

// DialKept is Dial, or DialTLS if tls is true, on a TCP connection that KeepDialed has kept. addr is the
// same string with which that was opened. It returns false at once if there is none. The TCP connection
// was there a moment ago, but the other server may just have closed it: LostDialed says so then.
//
// No data that arrived before belongs to the new connection: a TCP connection on which something has
// arrived that no connection has read is closed here. But what was under way at this moment cannot be told
// from what the server sends later. So a program has to know, when it calls KeepDialed, that the server
// will not send more without being asked.
func DialKept(addr string, tls bool) (uint64, bool) {
	conn := kept.Take(addr, tls)
	if conn == nil {
		return 0, false
	}
	return dialed.Add(conn), true
}

// AddDialed gives conn a number, as Dial does. It is for callers that already have a connection (tests),
// and is not part of the model. KeepDialed closes such a connection.
func AddDialed(conn net.Conn) uint64 {
	return dialed.Add(dial.On(conn))
}

// LimitDialed gives everything that is still to happen on c this many seconds from now: after that,
// ReadDialed and WriteDialed fail, however much the other server sends. Each call alone still waits
// for a minute at most.
func LimitDialed(c uint64, seconds uint64) {
	if conn := dialed.Get(c); conn != nil {
		conn.SetEnd(time.Now().Add(duration(seconds)))
	}
}

// ReadDialed waits for data on c and returns some of it: at least one byte, at most max, and never more
// than 64 KiB. It returns false when there will be no more data, the server takes too long, or the
// connection failed or is closed. EndedDialed says whether it was the first.
func ReadDialed(c uint64, max uint64) (string, bool) {
	conn := dialed.Get(c)
	if conn == nil || max == 0 {
		return "", false
	}
	data, err := conn.Read(max, patience)
	return data, err == nil
}

// EndedDialed says why ReadDialed returned false: the other server has ended what it sends, and
// ReadDialed has returned all of it. If it is false, there may have been more, which was lost or late.
//
// It is for messages that end with the connection, where a part of a message looks like a whole one.
// The model says nothing about the result: it may be true or false at any time.
func EndedDialed(c uint64) bool {
	conn := dialed.Get(c)
	return conn != nil && conn.Ended()
}

// LostDialed says whether c has ended or broken without any data from the other server: ReadDialed or
// WriteDialed has failed for that reason, and ReadDialed has never returned data. It is false if they
// failed because it took too long, and after CloseDialed and KeepDialed.
//
// It is for connections of DialKept, which the other server may close at the moment when they are used
// again. It may have acted on what was sent nevertheless. The model says nothing about the result.
func LostDialed(c uint64) bool {
	conn := dialed.Get(c)
	return conn != nil && conn.Lost()
}

// WriteDialed sends data on c. It returns false if that takes too long, or the connection failed or
// is closed; part of data may have been sent. If it returns true, the other server need not have
// received the data: only its answer tells.
func WriteDialed(c uint64, data string) bool {
	conn := dialed.Get(c)
	if conn == nil {
		return data == ""
	}
	return conn.Write(data, patience) == nil
}

// CloseDialed closes c. Closing it again does nothing.
func CloseDialed(c uint64) {
	if conn := dialed.Remove(c); conn != nil {
		conn.Close()
	}
}

// KeepDialed ends c, as CloseDialed does, but keeps its TCP connection for DialKept. It is for a program
// that has sent one whole request and read one whole response, and knows that the other server waits for
// the next request. In the model it is CloseDialed: what the program does not know, or gets wrong, the
// model does not show. tcp.wp_KeepDialed in Wandler/Proof/Keep.lean is the rule that asks for it.
//
// The TCP connection is closed when it has not been used for 30 seconds, or when there are more than 64 to
// one server or 256 in all (then the one that has not been used for the longest time). It is closed at once
// if ReadDialed or WriteDialed has failed on c, or has not returned yet.
func KeepDialed(c uint64) {
	if conn := dialed.Remove(c); conn != nil {
		conn.Keep(&kept)
	}
}
