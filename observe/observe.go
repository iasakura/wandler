// Package observe shows the operators of a server what it does: a line for each response, and counters
// in the text format of Prometheus. A program gives its functions to wandler.Config:
//
//	wandler.Serve(l, h, wandler.Config{Log: observe.Count})
//
// or a function of its own that calls them:
//
//	func record(e wandler.LogEntry) {
//		observe.Count(e)
//		observe.Print(e)
//	}
//
// The package is trusted. In the model its functions return and do nothing else
// (Wandler/TrustedCode/github_com/iasakura/wandler/observe.lean), so the theorems about a program do not
// depend on what it observes, and say nothing about the lines and the counters. They do not say either
// that Serve opens another port: its connections are in no history.
package observe

import (
	"io"
	"net"
	"net/http"
	"os"
	"strconv"
	"sync/atomic"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/tcp"
)

// bounds are the upper bounds of the buckets of the histogram of times, in nanoseconds.
var bounds = [...]uint64{
	100_000, 250_000, 500_000, 1_000_000, 2_500_000, 5_000_000, 10_000_000, 25_000_000, 50_000_000,
	100_000_000, 250_000_000, 500_000_000, 1_000_000_000, 2_500_000_000, 5_000_000_000, 10_000_000_000,
}

// What Count counts, of all servers of the process.
var (
	responses [600]atomic.Uint64 // by status
	refused   atomic.Uint64
	cut       atomic.Uint64
	sent      atomic.Uint64 // bytes of bodies
	times     [len(bounds) + 1]atomic.Uint64
	total     atomic.Uint64 // nanoseconds
)

// Count counts the response e.
func Count(e wandler.LogEntry) {
	if e.Status < uint64(len(responses)) {
		responses[e.Status].Add(1)
	}
	if e.Refused {
		refused.Add(1)
	}
	if e.Cut {
		cut.Add(1)
	}
	sent.Add(e.Bytes)
	i := 0
	for i < len(bounds) && e.Nanos > bounds[i] {
		i++
	}
	times[i].Add(1)
	total.Add(e.Nanos)
}

// Print writes one line about the response e to standard error, such as
//
//	2027-01-02T03:04:05.678Z method="GET" path="/docs/plan" proto="HTTP/1.1" status=200 bytes=21 ms=0.153
//
// with "refused" or "cut" at the end if the field of e is true. What the client has chosen is quoted, so
// it cannot make a line of its own.
func Print(e wandler.LogEntry) {
	os.Stderr.Write(line(time.Now(), e))
}

func line(now time.Time, e wandler.LogEntry) []byte {
	b := make([]byte, 0, 160+len(e.Path))
	b = now.UTC().AppendFormat(b, "2006-01-02T15:04:05.000Z")
	b = append(b, " method="...)
	b = strconv.AppendQuoteToASCII(b, e.Method)
	b = append(b, " path="...)
	b = strconv.AppendQuoteToASCII(b, e.Path)
	b = append(b, " proto="...)
	b = strconv.AppendQuoteToASCII(b, e.Proto)
	b = append(b, " status="...)
	b = strconv.AppendUint(b, e.Status, 10)
	b = append(b, " bytes="...)
	b = strconv.AppendUint(b, e.Bytes, 10)
	b = append(b, " ms="...)
	b = strconv.AppendFloat(b, float64(e.Nanos)/1e6, 'f', 3, 64)
	if e.Refused {
		b = append(b, " refused"...)
	}
	if e.Cut {
		b = append(b, " cut"...)
	}
	return append(b, '\n')
}

// Serve answers GET /metrics on the TCP address addr ("host:port") with what Count has counted and the
// number of open connections, in the text format of Prometheus. It returns whether it could listen, and
// goes on in the background until the process ends. addr should not be one that clients can reach.
//
// This server is that of net/http, and not verified.
func Serve(addr string) bool {
	l, err := net.Listen("tcp", addr)
	if err != nil {
		return false
	}
	mux := http.NewServeMux()
	mux.HandleFunc("GET /metrics", func(w http.ResponseWriter, _ *http.Request) {
		w.Header().Set("Content-Type", "text/plain; version=0.0.4; charset=utf-8")
		io.WriteString(w, metrics())
	})
	server := &http.Server{Handler: mux, ReadHeaderTimeout: 10 * time.Second}
	go server.Serve(l)
	return true
}

// metrics returns what Serve answers. The counters are read one after the other, while the server goes
// on, so the sums of two of them may differ by what happens meanwhile.
func metrics() string {
	var b []byte
	head := func(name, kind, help string) {
		b = append(b, "# HELP "+name+" "+help+"\n# TYPE "+name+" "+kind+"\n"...)
	}
	sample := func(name string, value uint64) {
		b = append(b, name...)
		b = append(b, ' ')
		b = strconv.AppendUint(b, value, 10)
		b = append(b, '\n')
	}
	seconds := func(nanos uint64) string {
		return strconv.FormatFloat(float64(nanos)/1e9, 'g', -1, 64)
	}
	head("wandler_responses_total", "counter", "Responses to requests, by status, also those that refuse a request.")
	for status := range responses {
		if n := responses[status].Load(); n != 0 {
			sample(`wandler_responses_total{code="`+strconv.Itoa(status)+`"}`, n)
		}
	}
	head("wandler_refused_total", "counter", "Requests that the server refused, so that no handler saw them.")
	sample("wandler_refused_total", refused.Load())
	head("wandler_cut_total", "counter", "Responses of which the client did not get all.")
	sample("wandler_cut_total", cut.Load())
	head("wandler_body_bytes_total", "counter", "Bytes of the bodies of responses.")
	sample("wandler_body_bytes_total", sent.Load())
	head("wandler_response_seconds", "histogram", "Time from the arrival of a request until its response was sent.")
	n := uint64(0)
	for i, bound := range bounds {
		n += times[i].Load()
		sample(`wandler_response_seconds_bucket{le="`+seconds(bound)+`"}`, n)
	}
	n += times[len(bounds)].Load()
	sample(`wandler_response_seconds_bucket{le="+Inf"}`, n)
	b = append(b, "wandler_response_seconds_sum "+seconds(total.Load())+"\n"...)
	sample("wandler_response_seconds_count", n)
	head("wandler_open_connections", "gauge", "Open connections of clients.")
	sample("wandler_open_connections", tcp.CountConns())
	return string(b)
}
