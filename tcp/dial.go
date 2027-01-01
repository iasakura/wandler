package tcp

import (
	"net"
	"time"

	"github.com/iasakura/wandler/tcp/internal/table"
	"github.com/iasakura/wandler/tcp/internal/text"
)

// This file is for the connections that the program opens itself, to other servers. Everything else
// in the package is for the connections of clients. The two are kept apart, here and in the model
// (Wandler/Dial/Impl.lean): what happens on a connection that the program opened is not in the
// history of which the theorems about the server speak, but in one of its own. So the numbers that
// Dial returns are for the functions of this file only. To the others they are connections that are
// closed, and the other way round.

// patience is how long each call of Dial, ReadDialed and WriteDialed waits for the other server.
const patience = time.Minute

// dialed has the connections that Dial opened and CloseDialed has not closed.
var dialed table.Table[text.Conn]

// Dial connects to the server at the TCP address addr ("host:port"). It returns the connection and
// whether it succeeded. The number has never been used before.
//
// Nothing says that the server is the one that the program means: the connection is not encrypted,
// and whoever controls the network or the names of hosts can answer in its place.
func Dial(addr string) (uint64, bool) {
	conn, err := net.DialTimeout("tcp", addr, patience)
	if err != nil {
		return 0, false
	}
	return AddDialed(conn), true
}

// AddDialed gives conn a number, as Dial does. It is for callers that already have a connection (tests),
// and is not part of the model.
func AddDialed(conn net.Conn) uint64 {
	return dialed.Add(text.NewConn(conn))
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
	conn.SetReadDeadline(conn.Within(patience))
	data, err := conn.Read(max)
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

// WriteDialed sends data on c. It returns false if that takes too long, or the connection failed or
// is closed; part of data may have been sent. If it returns true, the other server need not have
// received the data: only its answer tells.
func WriteDialed(c uint64, data string) bool {
	conn := dialed.Get(c)
	if conn == nil {
		return data == ""
	}
	conn.SetWriteDeadline(conn.Within(patience))
	return conn.Write(data) == nil
}

// CloseDialed closes c. Closing it again does nothing.
func CloseDialed(c uint64) {
	if conn := dialed.Remove(c); conn != nil {
		conn.Close()
	}
}
