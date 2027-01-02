package wandler_test

import (
	"fmt"
	"strings"
	"testing"

	"github.com/iasakura/wandler"
)

// One server has a route that reads its body while it arrives, and one that gets it when it is complete. The
// body of the second has a limit of its own.
func TestUploadMux(t *testing.T) {
	m := wandler.NewUploadMux(5)
	m.HandleUpload("PUT", "/files/{name}", func(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param, body *wandler.Upload) {
		name, _ := wandler.Lookup(values, "name")
		if name == "secret" {
			w.WriteHeader(403)
			w.Write("no")
			return
		}
		if r.Body != "" {
			t.Error("a body before Read")
		}
		size := 0
		for {
			part, ok := body.Read()
			if !ok {
				return
			}
			if part == "" {
				break
			}
			size += len(part)
		}
		w.Write(fmt.Sprint(name, " ", size))
	})
	m.Handle("PUT", "/notes/{name}", func(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
		name, _ := wandler.Lookup(values, "name")
		w.Write(name + " " + r.Body)
	})
	addr, _ := serveUploads(t, m.ServeUpload, wandler.Config{MaxBody: 1 << 20})
	answer := func(status, body, more string) string {
		return fmt.Sprintf("HTTP/1.1 %s \r\nContent-Length: %d\r\n%s\r\n%s", status, len(body), textType+more, body)
	}
	const closes = "Connection: close\r\n"
	put := func(target, body string) string {
		return fmt.Sprintf("PUT %s HTTP/1.1\r\nHost: x\r\nContent-Length: %d\r\n\r\n%s", target, len(body), body)
	}
	chunked := func(target string, chunks ...string) string {
		var s strings.Builder
		s.WriteString("PUT " + target + " HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n")
		for _, chunk := range chunks {
			fmt.Fprintf(&s, "%x\r\n%s\r\n", len(chunk), chunk)
		}
		return s.String()
	}
	const end = "0\r\n\r\n"
	for _, test := range []struct {
		name, request, want string
		last                bool
	}{
		{"upload", put("/files/a", strings.Repeat("x", 100000)), answer("200", "a 100000", ""), false},
		{"upload in chunks", chunked("/files/a", "abc", "defg") + end, answer("200", "a 7", ""), false},
		{"upload refused at the head", "PUT /files/secret HTTP/1.1\r\nHost: x\r\nContent-Length: 1000\r\n\r\n",
			answer("403", "no", closes), true},
		{"whole", put("/notes/b", "12345"), answer("200", "b 12345", ""), false},
		{"whole, empty", put("/notes/b", ""), answer("200", "b ", ""), false},
		{"whole in chunks", chunked("/notes/b", "12", "3", "45") + end, answer("200", "b 12345", ""), false},
		{"too long", put("/notes/b", "123456"), answer("413", "Content Too Large\n", ""), false},
		{"too long, not all sent", "PUT /notes/b HTTP/1.1\r\nHost: x\r\nContent-Length: 1000\r\n\r\n123456",
			answer("413", "Content Too Large\n", closes), true},
		{"too long in chunks", chunked("/notes/b", "12345", "6") + end, answer("413", "Content Too Large\n", ""), false},
		{"no route", "PUT /other HTTP/1.1\r\nHost: x\r\nContent-Length: 1000\r\n\r\n", answer("404", "Not Found\n", closes), true},
		{"not a target", "PUT /files/% HTTP/1.1\r\nHost: x\r\nContent-Length: 1000\r\n\r\n",
			answer("400", "Bad Request\n", closes), true},
	} {
		t.Run(test.name, func(t *testing.T) {
			c := connect(t, addr)
			c.send(test.request)
			c.expect(test.want, test.last)
			if !test.last {
				c.send(put("/notes/c", "ok"))
				c.expect(answer("200", "c ok", ""), false)
			}
		})
	}
	if got := talk(t, addr, "GET /notes/b HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n"); !strings.HasPrefix(got, "HTTP/1.1 405 ") ||
		!strings.Contains(got, "allow: PUT\r\n") {
		t.Errorf("GET: %q", got)
	}
}
