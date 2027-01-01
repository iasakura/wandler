//go:build unix

package wandler

import (
	"bufio"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"runtime"
	"strings"
	"testing"

	"github.com/iasakura/wandler/tcp"
)

// The benchmarks in this file have many clients, or clients that speak HTTP/2. Like those of
// bench_test.go they compare Wandler with net/http, over real connections. The time and the memory of
// the client are counted too, and are the same for both servers. cpu-ns/op is the time that the process
// has used of all processors, and depends less than ns/op on what else the computer does.

// A benchServer starts to serve the connections to l, and answers every request with body.
type benchServer struct {
	name  string
	serve func(l net.Listener, body string)
}

// benchServers are servers for clients that speak HTTP/1.1, or HTTP/2 without TLS.
var benchServers = []benchServer{
	{"wandler", func(l net.Listener, body string) {
		ServeAll(tcp.AddListener(l), HandlerFunc(func(w *ResponseWriter, r *Request) { w.Write(body) }), Config{})
	}},
	{"nethttp", func(l net.Listener, body string) {
		var protocols http.Protocols
		protocols.SetHTTP1(true)
		protocols.SetUnencryptedHTTP2(true)
		server := &http.Server{
			Protocols: &protocols,
			Handler:   http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { io.WriteString(w, body) }),
		}
		server.Serve(l)
	}},
}

// benchmarkClients runs a benchmark for each server. Each goroutine has a connection of its own, and
// there are at least connections of them. client returns what a goroutine does in each step. bytes is
// the size of a step to report.
func benchmarkClients(b *testing.B, connections int, responseSize int, bytes int,
	client func(c net.Conn) (step func() error)) {
	for _, server := range benchServers {
		b.Run("server="+server.name, func(b *testing.B) {
			l, err := net.Listen("tcp", "127.0.0.1:0")
			if err != nil {
				b.Fatal(err)
			}
			defer l.Close()
			go server.serve(l, strings.Repeat("x", responseSize))
			b.ReportAllocs()
			b.SetBytes(int64(bytes))
			procs := runtime.GOMAXPROCS(0)
			b.SetParallelism((connections + procs - 1) / procs)
			b.ResetTimer()
			start := cpuTime(b)
			b.RunParallel(func(pb *testing.PB) {
				c, err := net.Dial("tcp", l.Addr().String())
				if err != nil {
					b.Error(err)
					return
				}
				defer c.Close()
				for step := client(c); pb.Next(); {
					if err := step(); err != nil {
						b.Error(err)
						return
					}
				}
			})
			b.ReportMetric(float64(cpuTime(b)-start)/float64(b.N), "cpu-ns/op")
		})
	}
}

// BenchmarkConnections has many connections at once. Each sends a request when it has the response to
// the one before.
func BenchmarkConnections(b *testing.B) {
	const get = "GET /documents/plan HTTP/1.1\r\nHost: localhost\r\n\r\n"
	for _, connections := range []int{1, 64, 512} {
		b.Run(fmt.Sprintf("connections=%d", connections), func(b *testing.B) {
			benchmarkClients(b, connections, 100, 100, func(c net.Conn) func() error {
				in := bufio.NewReader(c)
				return func() error {
					closed, err := exchange(c, in, get)
					if err == nil && closed {
						err = errors.New("the server closes the connection")
					}
					return err
				}
			})
		})
	}
}

// BenchmarkHTTP2 has clients that speak HTTP/2. Each sends as many requests at once as it has streams,
// and then reads all responses. The time is for one such step, so for all its requests.
func BenchmarkHTTP2(b *testing.B) {
	for _, c := range []struct{ connections, streams, size int }{
		{1, 1, 100}, {1, 32, 100}, {1, 1, 100_000}, {512, 1, 100},
	} {
		b.Run(fmt.Sprintf("connections=%d/streams=%d/response=%d", c.connections, c.streams, c.size),
			func(b *testing.B) {
				benchmarkClients(b, c.connections, c.size, c.streams*c.size, func(conn net.Conn) func() error {
					client := &h2BenchClient{conn: conn, in: bufio.NewReader(conn), stream: 1}
					client.out = clientPreface + h2Settings(h2InitialWindow, h2MaxWindow) +
						windowUpdate(0, h2MaxWindow-65535)
					return func() error { return client.exchange(c.streams, c.size) }
				})
			})
	}
}

const (
	h2InitialWindow = 4 // SETTINGS_INITIAL_WINDOW_SIZE
	h2MaxWindow     = 1<<31 - 1
)

// An h2BenchClient does little beside what the protocol asks for, so that the benchmark measures the
// server.
type h2BenchClient struct {
	conn     net.Conn
	in       *bufio.Reader
	out      string // what it sends before the next requests
	stream   uint32 // of the next request
	received uint32 // the octets of content for which the server has no WINDOW_UPDATE yet
}

// exchange sends as many requests as streams says, and reads the responses, each with size octets of
// content.
func (c *h2BenchClient) exchange(streams int, size int) error {
	block := h2Block(":method", "GET", ":scheme", "http", ":authority", "localhost", ":path", "/documents/plan")
	out := []byte(c.out)
	c.out = ""
	for range streams {
		out = append(out, h2Frame(1, 5, c.stream, block)...) // HEADERS with END_STREAM and END_HEADERS
		c.stream += 2
	}
	if _, err := c.conn.Write(out); err != nil {
		return err
	}
	content := 0
	for ended := 0; ended < streams; {
		var header [9]byte
		if _, err := io.ReadFull(c.in, header[:]); err != nil {
			return err
		}
		length := binary.BigEndian.Uint32(header[:]) >> 8
		if _, err := c.in.Discard(int(length)); err != nil {
			return err
		}
		endStream := header[4]&1 != 0
		switch header[3] {
		case 0, 1: // DATA, HEADERS
			if header[3] == 0 {
				content += int(length)
				c.received += length
			}
			if endStream {
				ended++
			}
		case 3, 7: // RST_STREAM, GOAWAY
			return fmt.Errorf("a frame of the type %d", header[3])
		case h2SettingsType:
			if !endStream { // the flag ACK
				c.out += settingsAck
			}
		}
	}
	if content != streams*size {
		return fmt.Errorf("%d octets of content, not %d", content, streams*size)
	}
	if c.received >= 1<<20 {
		c.out += windowUpdate(0, c.received)
		c.received = 0
	}
	return nil
}

// BenchmarkIdleConnections reports the memory that a connection keeps while its client sends nothing.
// Each client has sent a request and read the response. What the client keeps is counted too.
func BenchmarkIdleConnections(b *testing.B) {
	const connections = 500
	const get = "GET /documents/plan HTTP/1.1\r\nHost: localhost\r\n\r\n"
	for _, server := range benchServers {
		b.Run("server="+server.name, func(b *testing.B) {
			memory := func() uint64 {
				var stats runtime.MemStats
				runtime.GC()
				runtime.ReadMemStats(&stats)
				return stats.HeapAlloc + stats.StackInuse
			}
			total := uint64(0)
			for b.Loop() {
				l, err := net.Listen("tcp", "127.0.0.1:0")
				if err != nil {
					b.Fatal(err)
				}
				before := memory()
				go server.serve(l, "hello")
				var clients []net.Conn
				for range connections {
					c, err := net.Dial("tcp", l.Addr().String())
					if err != nil {
						b.Fatal(err)
					}
					clients = append(clients, c)
					if _, err := io.WriteString(c, get); err != nil {
						b.Fatal(err)
					}
				}
				var answer [200]byte
				for _, c := range clients {
					if _, err := c.Read(answer[:]); err != nil {
						b.Fatal(err)
					}
				}
				total += max(memory(), before) - before
				for _, c := range clients {
					c.Close()
				}
				l.Close()
			}
			b.ReportMetric(float64(total)/float64(b.N)/connections, "B/connection")
		})
	}
}
