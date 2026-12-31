// Package tcp is what the verified server knows of the network: TCP connections, named by
// numbers.
//
// It is trusted. Proofs use the model in Wandler/Net/Impl.lean instead of this code, so this
// code must do nothing the model does not allow. The model is generous: any call may fail,
// Accept and Read may wait forever, Read returns whatever a client may have sent, and a
// failed Write may have sent any part of its data.
//
// Connections are numbers and data are strings so that both are plain values in the proofs,
// with no ownership to track.
package tcp

import (
	"net"
	"sync"
)

var (
	mu        sync.Mutex
	last      uint64 // the last number given out
	listeners = map[uint64]net.Listener{}
	conns     = map[uint64]net.Conn{}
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
	listeners[last] = l
	return last
}

// Accept waits for a connection on l. The number it returns has never been used before.
func Accept(l uint64) uint64 {
	mu.Lock()
	lis := listeners[l]
	mu.Unlock()
	if lis == nil {
		select {} // the model's Accept may wait forever
	}
	for {
		conn, err := lis.Accept()
		if err != nil {
			if ne, ok := err.(net.Error); ok && ne.Timeout() {
				continue
			}
			select {} // the listener is closed: no connection will ever come
		}
		mu.Lock()
		last++
		c := last
		conns[c] = conn
		mu.Unlock()
		return c
	}
}

func get(c uint64) net.Conn {
	mu.Lock()
	defer mu.Unlock()
	return conns[c]
}

// Read waits for data on c and returns some of it: at least one byte, at most max. It returns
// false when there will be no more data, or the connection failed or is closed.
func Read(c uint64, max uint64) (string, bool) {
	conn := get(c)
	if conn == nil || max == 0 {
		return "", false
	}
	buf := make([]byte, max)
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

// Write sends data on c. It returns false if the connection failed or is closed; part of data
// may have been sent.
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
func Close(c uint64) {
	mu.Lock()
	conn := conns[c]
	delete(conns, c)
	mu.Unlock()
	if conn != nil {
		conn.Close()
	}
}
