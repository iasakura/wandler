package wandler

import (
	"bufio"
	"fmt"
	"io"
	"net"
	"net/http"
	"runtime"
	"strings"
	"testing"

	"github.com/iasakura/wandler/tcp"
)

// The benchmarks report MB/s of bodies. Where the time grows faster than the size, MB/s falls from
// one size to the next.
//
//	go test -run '^$' -bench . .
//
// The names have the form key=value, so benchstat can compare the servers: benchstat -col /server.

var bodySizes = []int{100, 10_000, 1_000_000}

func postRequest(fields int, body string) string {
	return "POST /documents/plan HTTP/1.1\r\nHost: localhost\r\n" +
		strings.Repeat("Accept-Language: en,ja;q=0.8\r\n", fields) +
		fmt.Sprintf("Content-Length: %d\r\n\r\n", len(body)) + body
}

func BenchmarkParseRequest(b *testing.B) {
	parse := func(b *testing.B, in string) {
		b.ReportAllocs()
		b.SetBytes(int64(len(in)))
		for b.Loop() {
			if verdict, _, _ := parseRequest(in); verdict != complete {
				b.Fatal("not parsed")
			}
		}
	}
	for _, fields := range []int{0, 10, 100, 1000} {
		b.Run(fmt.Sprintf("fields=%d", fields), func(b *testing.B) { parse(b, postRequest(fields, "")) })
	}
	for _, size := range bodySizes {
		b.Run(fmt.Sprintf("body=%d", size), func(b *testing.B) {
			parse(b, postRequest(10, strings.Repeat("x", size)))
		})
	}
}

func BenchmarkRenderResponse(b *testing.B) {
	render := func(b *testing.B, fields int, body string) {
		w := &ResponseWriter{status: 200}
		for range fields {
			w.AddHeader("Set-Cookie", "token=0123456789abcdef")
		}
		w.Write(body)
		date := dateLine(784111777)
		b.ReportAllocs()
		head, _ := renderResponse(w.status, w.fields, body, false, false, date)
		b.SetBytes(int64(len(head) + len(body)))
		for b.Loop() {
			renderResponse(w.status, w.fields, w.content(), false, false, date)
		}
	}
	for _, fields := range []int{0, 10, 100, 1000} {
		b.Run(fmt.Sprintf("fields=%d", fields), func(b *testing.B) { render(b, fields, "") })
	}
	for _, size := range bodySizes {
		b.Run(fmt.Sprintf("body=%d", size), func(b *testing.B) { render(b, 0, strings.Repeat("x", size)) })
	}
}

// BenchmarkWrite builds one body from many pieces.
func BenchmarkWrite(b *testing.B) {
	piece := strings.Repeat("x", 100)
	for _, pieces := range []int{1, 10, 100, 1000, 10_000} {
		b.Run(fmt.Sprintf("pieces=%d", pieces), func(b *testing.B) {
			b.ReportAllocs()
			b.SetBytes(int64(pieces * len(piece)))
			for b.Loop() {
				w := &ResponseWriter{status: 200}
				for range pieces {
					w.Write(piece)
				}
			}
		})
	}
}

// BenchmarkServe sends requests to Wandler and to net/http over real connections, one for each of
// GOMAXPROCS goroutines. The client is the same, and its time is counted too.
func BenchmarkServe(b *testing.B) {
	const get = "GET /documents/plan HTTP/1.1\r\nHost: localhost\r\n\r\n"
	for _, size := range bodySizes {
		b.Run(fmt.Sprintf("response=%d", size), func(b *testing.B) { benchmarkServers(b, get, size, size) })
	}
	for _, size := range bodySizes {
		b.Run(fmt.Sprintf("request=%d", size), func(b *testing.B) {
			benchmarkServers(b, postRequest(0, strings.Repeat("x", size)), 2, size)
		})
	}
	b.Run("connections=new", func(b *testing.B) {
		const last = "GET /documents/plan HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n"
		benchmarkServers(b, last, 100, 100)
	})
}

// benchmarkServers sends request to a server of each kind, which receives the whole request and
// answers with responseSize bytes. bytes is the size to report.
func benchmarkServers(b *testing.B, request string, responseSize int, bytes int) {
	body := strings.Repeat("x", responseSize)
	b.Run("server=wandler", func(b *testing.B) {
		// Serve returns when send closes the listener.
		send(b, request, bytes, func(l net.Listener) {
			Serve(tcp.AddListener(l), HandlerFunc(func(w *ResponseWriter, r *Request) { w.Write(body) }), Config{})
		})
	})
	b.Run("server=nethttp", func(b *testing.B) {
		send(b, request, bytes, func(l net.Listener) {
			http.Serve(l, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				if _, err := io.ReadAll(r.Body); err != nil {
					return
				}
				io.WriteString(w, body)
			}))
		})
	})
}

func send(b *testing.B, request string, bytes int, serve func(net.Listener)) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		b.Fatal(err)
	}
	defer l.Close()
	go serve(l)
	b.ReportAllocs()
	b.SetBytes(int64(bytes))
	b.ResetTimer()
	b.RunParallel(func(pb *testing.PB) {
		var c net.Conn
		var in *bufio.Reader
		for pb.Next() {
			if c == nil {
				var err error
				if c, err = net.Dial("tcp", l.Addr().String()); err != nil {
					b.Error(err)
					return
				}
				in = bufio.NewReader(c)
			}
			closed, err := exchange(c, in, request)
			if err != nil {
				b.Error(err)
				return
			}
			if closed {
				c.Close()
				c = nil
			}
		}
		if c != nil {
			c.Close()
		}
	})
}

// exchange sends request on c and reads the response. It says whether the server closes c.
func exchange(c net.Conn, in *bufio.Reader, request string) (closed bool, err error) {
	if _, err := io.WriteString(c, request); err != nil {
		return false, err
	}
	resp, err := http.ReadResponse(in, nil)
	if err != nil {
		return false, err
	}
	defer resp.Body.Close()
	if resp.StatusCode != 200 {
		return false, fmt.Errorf("status %d", resp.StatusCode)
	}
	_, err = io.Copy(io.Discard, resp.Body)
	return resp.Close, err
}

// Times vary with the machine, but the number of bytes that a function allocates does not. So this
// can be checked: a large body that arrives in one piece is copied twice by requestReader, into its
// buffer and into the request. If its end arrives in one piece, as from tcp.ReadFull, it is copied once. What
// a handler writes at once is not copied.
func TestAllocatedBytes(t *testing.T) {
	const size = 1_000_000
	body := strings.Repeat("x", size)
	request := postRequest(10, body)
	for _, c := range []struct {
		name  string
		limit uint64
		run   func()
	}{
		{"requestReader", 2*size + size/10, func() { parseRequest(request) }},
		{"requestReader, with the end in one piece", size + size/10, func() {
			in := newReader(Config{}.withDefaults())
			cut := len(request) - size + 10
			in.add(request[:cut])
			in.next()
			in.add(request[cut:])
			if verdict, r := in.next(); verdict != complete || r.Body != body {
				t.Error("not read")
			}
		}},
		{"ResponseWriter", size / 10, func() {
			w := &ResponseWriter{status: 200}
			w.Write(body)
			renderResponse(w.status, w.fields, w.content(), false, false, "")
		}},
	} {
		var before, after runtime.MemStats
		runtime.ReadMemStats(&before)
		c.run()
		runtime.ReadMemStats(&after)
		if n := after.TotalAlloc - before.TotalAlloc; n > c.limit {
			t.Errorf("%s allocates %d bytes for a body of %d, more than %d", c.name, n, size, c.limit)
		}
	}
}

// The date of a response: as it was sent before in the same second, and written again.
func BenchmarkDate(b *testing.B) {
	for name, step := range map[string]uint64{"same": 0, "new": 1} {
		b.Run(name, func(b *testing.B) {
			var dates dateCache
			b.ReportAllocs()
			for now := uint64(1798790400); b.Loop(); now += step {
				unixTime()
				dates.at(now)
			}
		})
	}
}

// BenchmarkLog is what the record of one response costs the server, without the function that gets it.
func BenchmarkLog(b *testing.B) {
	for _, c := range []struct {
		name string
		log  func(LogEntry)
	}{{"log=none", nil}, {"log=empty", func(LogEntry) {}}} {
		b.Run(c.name, func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				e := startEntry(c.log, "GET", "/documents/plan?x=1", "HTTP/1.1")
				conclude(c.log, e, 200, sentBytes(true, 200, 5, false), false)
			}
		})
	}
}
