//go:build !unix

package dial

import "net"

// quiet cannot look without waiting on this system. So no line is used again.
func quiet(c *net.TCPConn) bool {
	return false
}
