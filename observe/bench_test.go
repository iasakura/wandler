package observe

import (
	"bufio"
	"io"
	"net"
	"net/http"
	"os"
	"testing"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/tcp"
)

// BenchmarkLog sends requests over real connections, one for each of GOMAXPROCS goroutines, to servers
// that do more and more for each response. The time of the client is counted too, and standard error is
// /dev/null.
func BenchmarkLog(b *testing.B) {
	null, err := os.OpenFile(os.DevNull, os.O_WRONLY, 0)
	if err != nil {
		b.Fatal(err)
	}
	defer null.Close()
	defer func(stderr *os.File) { os.Stderr = stderr }(os.Stderr)
	os.Stderr = null

	for _, c := range []struct {
		name string
		log  func(wandler.LogEntry)
	}{
		{"log=none", nil},
		{"log=empty", func(wandler.LogEntry) {}},
		{"log=Count", Count},
		{"log=Count+Print", func(e wandler.LogEntry) { Count(e); Print(e) }},
	} {
		b.Run(c.name, func(b *testing.B) { benchmarkLog(b, c.log) })
	}
}

func benchmarkLog(b *testing.B, log func(wandler.LogEntry)) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		b.Fatal(err)
	}
	defer l.Close()
	h := wandler.HandlerFunc(func(w *wandler.ResponseWriter, r *wandler.Request) { w.Write("hello") })
	go wandler.Serve(tcp.AddListener(l), h, wandler.Config{Log: log})
	b.ReportAllocs()
	b.RunParallel(func(pb *testing.PB) {
		c, err := net.Dial("tcp", l.Addr().String())
		if err != nil {
			b.Error(err)
			return
		}
		defer c.Close()
		in := bufio.NewReader(c)
		for pb.Next() {
			io.WriteString(c, "GET /documents/plan?x=1 HTTP/1.1\r\nHost: localhost\r\n\r\n")
			response, err := http.ReadResponse(in, nil)
			if err != nil {
				b.Error(err)
				return
			}
			io.Copy(io.Discard, response.Body)
		}
	})
}

// BenchmarkOne calls a function for one response, or Event for one event in many goroutines.
func BenchmarkOne(b *testing.B) {
	null, err := os.OpenFile(os.DevNull, os.O_WRONLY, 0)
	if err != nil {
		b.Fatal(err)
	}
	defer null.Close()
	defer func(stderr *os.File) { os.Stderr = stderr }(os.Stderr)
	os.Stderr = null

	e := wandler.LogEntry{
		Method: "GET", Path: "/documents/plan", Proto: "HTTP/1.1", Status: 200, Bytes: 5, Nanos: 153_000,
	}
	b.Run("Count", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			Count(e)
		}
	})
	b.Run("Event", func(b *testing.B) {
		b.ReportAllocs()
		b.RunParallel(func(pb *testing.PB) {
			for pb.Next() {
				Event("benchmark")
			}
		})
	})
	b.Run("Print", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			Print(e)
		}
	})
}
