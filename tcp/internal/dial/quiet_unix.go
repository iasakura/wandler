//go:build unix

package dial

import (
	"net"
	"syscall"
	"time"
)

// quiet says whether nothing has arrived on c that was not read: no data, and not the end of it. It does
// not wait. If it returns false, a byte may be missing from what arrives.
func quiet(c *net.TCPConn) bool {
	raw, err := c.SyscallConn()
	if err != nil || c.SetReadDeadline(time.Time{}) != nil { // after the deadline raw.Read would not look
		return false
	}
	var result error
	err = raw.Read(func(fd uintptr) bool {
		var b [1]byte
		_, result = syscall.Read(int(fd), b[:])
		return true
	})
	return err == nil && result == syscall.EAGAIN
}
