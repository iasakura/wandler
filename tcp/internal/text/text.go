// Package text reads and writes connections in strings. Package net takes slices of bytes, and package
// tcp takes and returns strings. It is part of what is trusted in package tcp.
//
// In the model a string is a value, which never changes. So no string that leaves this package shares
// memory with anything that is written later.
package text

import (
	"net"
	"sync"
	"unsafe"
)

// largest is the most that one call of Read returns. The caller may pass any max, also one for which
// there is no memory.
const largest = 64 << 10

// smallest is the size of the first buffer of a connection: that of net/http.
const smallest = 4 << 10

// A Conn is a connection that is read and written in strings. It keeps the buffer into which it reads
// from one call to the next. The buffer starts small, since most connections wait most of the time, and
// doubles when a read fills it.
type Conn struct {
	net.Conn
	mu  sync.Mutex // protects buf, from the start of a read until the data is copied
	buf []byte
}

func NewConn(c net.Conn) *Conn {
	return &Conn{Conn: c}
}

// Read waits for data and returns it: at least one byte, at most max and never more than largest. max is
// not 0. The string is a copy, so the next Read, which writes into the same buffer, does not change it.
//
// Data that comes together with an error is returned without the error. The next Read gets the error.
func (c *Conn) Read(max uint64) (string, error) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.buf == nil {
		c.buf = make([]byte, smallest)
	}
	for {
		n, err := c.Conn.Read(c.buf[:min(max, uint64(len(c.buf)))])
		if n > 0 {
			data := string(c.buf[:n])
			if n == len(c.buf) && n < largest {
				c.buf = make([]byte, 2*n)
			}
			return data, nil
		}
		if err != nil {
			return "", err
		}
	}
}

// Write sends data. If it fails, a part of data may have been sent.
//
// It passes on the bytes of data without a copy, and a string must not change. io.Writer demands of
// net.Conn that Write "must not modify the slice data, even temporarily".
func (c *Conn) Write(data string) error {
	_, err := c.Conn.Write(unsafe.Slice(unsafe.StringData(data), len(data)))
	return err
}
