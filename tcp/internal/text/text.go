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
	mu  sync.Mutex // protects buf, ahead and failed, from the start of a read until the data is copied
	buf []byte
	// ahead is what Wait has read and Read has not returned yet. It is a part of a buffer that nothing
	// else writes to.
	ahead []byte
	// failed is the error that Wait has found, which the next Read returns.
	failed error
}

func NewConn(c net.Conn) *Conn {
	return &Conn{Conn: c}
}

// Read waits for data and returns it: at least one byte, at most max and never more than largest. max is
// not 0. The string is a copy, so the next Read, which writes into the same buffer, does not change it.
//
// Data that comes together with an error is returned without the error. The next Read gets the error.
// What Wait has read comes first.
func (c *Conn) Read(max uint64) (string, error) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if len(c.ahead) == 0 && c.failed == nil {
		c.fill(max)
	}
	if len(c.ahead) > 0 {
		n := min(max, uint64(len(c.ahead)))
		data := string(c.ahead[:n])
		c.ahead = c.ahead[n:]
		return data, nil
	}
	err := c.failed
	c.failed = nil
	return "", err
}

// Wait waits until Read does not have to wait: until data has come, of which Wait reads at most max
// bytes and never more than largest, or until a Read would fail. The next Read returns that data, or
// fails, at once. max is not 0.
//
// It is for a caller that must not wait while it holds a lock. The limits on Read are limits on Wait.
func (c *Conn) Wait(max uint64) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if len(c.ahead) == 0 && c.failed == nil {
		c.fill(max)
	}
}

// fill waits for data and reads it into ahead: at least one byte, at most max. If there will be none,
// it sets failed. Its caller has locked mu, and ahead is empty.
func (c *Conn) fill(max uint64) {
	if c.buf == nil {
		c.buf = make([]byte, smallest)
	}
	for {
		n, err := c.Conn.Read(c.buf[:min(max, uint64(len(c.buf)))])
		if n > 0 {
			c.ahead = c.buf[:n]
			if n == len(c.buf) && n < largest {
				c.buf = make([]byte, 2*n) // ahead keeps the buffer that it is a part of
			}
			return
		}
		if err != nil {
			c.failed = err
			return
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
