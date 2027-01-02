// Package counts is an example application that takes files which may be larger than its memory. It says how many
// lines and bytes a file has, and keeps these numbers in a database, not the file. Responses are JSON.
//
//	PUT /files/NAME    counts the body: {"lines": 3, "bytes": 20}
//	GET /files/NAME    the same numbers, for the file that was last put there
//	GET /health        200 if a load balancer should send requests here, and 503 if not
//
// A PUT reads the body while it arrives and keeps none of it. If the client goes away before the end, nothing
// changes. A client that got no answer or a 503 may send the file again. The other answers:
//
//	400   the name in a PUT is not 1 to 64 letters, digits, "-" and "_". The server answers this when the head
//	      of the request has arrived, so the client need not send the file
//	404   no file was put there
//	413   the file has more than 1 TiB
//	503   the database has failed
//
// Errors are {"error": MESSAGE}. A line ends with "\n". What follows the last one is not counted as a line.
//
// The database is that of package kv. Its table is
//
//	files    NAME    "LINES BYTES"
//
// Its handlers are proved to follow the model in Wandler/Examples/Counts.lean.
package counts

import (
	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/json"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/retry"
)

// A server answers the requests. It keeps nothing in memory.
type server struct {
	stop   func()
	health *wandler.Health
}

// maxBody is the length of the longest body of the requests that are not a PUT of a file. None needs one.
const maxBody uint64 = 1024

// New makes the handler of the application, for wandler.ServeUploads.
//
// stop is called when the database cannot say whether it has the numbers of a file. Then the server does not know
// what to answer, so stop must not return: it should end the process.
//
// health answers GET /health. The program calls its Stop before it ends.
func New(stop func(), health *wandler.Health) *wandler.UploadMux {
	s := &server{stop: stop, health: health}
	m := wandler.NewUploadMux(maxBody)
	m.HandleUpload("PUT", "/files/{name}", s.putFile)
	m.Handle("GET", "/files/{name}", s.getFile)
	m.Handle("GET", "/health", s.getHealth)
	return m
}

// tries is how many times the server tries to write the numbers of a file, if the database refuses the transaction
// because of others.
const tries uint64 = 4

func (s *server) putFile(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param, body *wandler.Upload) {
	name, _ := wandler.Lookup(values, "name")
	if !isName(name) {
		respondError(w, 400, "a name has 1 to 64 letters, digits, - and _")
		return
	}
	n, fits, ok := count(body)
	if !ok {
		return
	}
	if !fits {
		respondError(w, 413, "a file has at most 1 TiB")
		return
	}
	outcome := retry.Do(tries, func(t uint64) bool {
		kv.Put(t, "files", name, n.row())
		return true
	})
	if outcome == kv.Unknown {
		s.stop()
	}
	if outcome != kv.Committed {
		unavailable(w)
		return
	}
	json.Respond(w, 200, n.value())
}

func (s *server) getFile(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	name, _ := wandler.Lookup(values, "name")
	v := kv.BeginView()
	row, found := v.Get("files", name)
	if !v.End() {
		unavailable(w)
		return
	}
	if !found {
		respondError(w, 404, "no file was put there")
		return
	}
	json.Respond(w, 200, numbersIn(row).value())
}

func (s *server) getHealth(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	if !s.health.Serving() {
		unavailable(w)
		return
	}
	json.Respond(w, 200, json.Object([]json.Member{{Name: "healthy", Value: json.Bool(true)}}))
}

// respondError answers with the status and {"error": message}.
func respondError(w *wandler.ResponseWriter, status uint64, message string) {
	json.Respond(w, status, json.Object([]json.Member{{Name: "error", Value: json.String(message)}}))
}

func unavailable(w *wandler.ResponseWriter) {
	respondError(w, 503, "try again")
}

// numbers are those of a file.
type numbers struct {
	lines uint64
	bytes uint64
}

// maxFile is the length of the longest file: 1 TiB.
const maxFile uint64 = 1 << 40

// count reads the body. fits is false if it is longer than maxFile: then count has not read the rest. ok is
// false if the end does not come.
func count(body *wandler.Upload) (n numbers, fits bool, ok bool) {
	lines := uint64(0)
	size := uint64(0)
	for {
		part, more := body.Read()
		if !more {
			return numbers{}, false, false
		}
		if part == "" {
			return numbers{lines: lines, bytes: size}, true, true
		}
		if uint64(len(part)) > maxFile-size {
			return numbers{}, false, true
		}
		lines += newlines(part)
		size += uint64(len(part))
	}
}

// newlines returns how often s has the byte "\n".
func newlines(s string) uint64 {
	n := uint64(0)
	for i := uint64(0); i < uint64(len(s)); i++ {
		if s[i] == '\n' {
			n++
		}
	}
	return n
}

// row is how the numbers are in the database.
func (n numbers) row() string {
	return wandler.FormatUint(n.lines) + " " + wandler.FormatUint(n.bytes)
}

// numbersIn reads a row that row has written.
func numbersIn(row string) numbers {
	lines, bytes, _ := wandler.Cut(row, ' ')
	n, _ := wandler.ParseUint(lines, maxFile)
	size, _ := wandler.ParseUint(bytes, maxFile)
	return numbers{lines: n, bytes: size}
}

// value is the numbers as they are in responses.
func (n numbers) value() json.Value {
	return json.Object([]json.Member{
		{Name: "lines", Value: json.Int(int64(n.lines))},
		{Name: "bytes", Value: json.Int(int64(n.bytes))},
	})
}

// isName says whether name may be the name of a file.
func isName(name string) bool {
	for i := uint64(0); i < uint64(len(name)); i++ {
		if !isNameByte(name[i]) {
			return false
		}
	}
	return name != "" && uint64(len(name)) <= 64
}

func isNameByte(b byte) bool {
	return 'A' <= b && b <= 'Z' || 'a' <= b && b <= 'z' || '0' <= b && b <= '9' || b == '-' || b == '_'
}
