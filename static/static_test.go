package static_test

import (
	"crypto/sha256"
	"fmt"
	"io"
	"net"
	"net/http"
	"testing"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/static"
	"github.com/iasakura/wandler/tcp"
)

const content = "p { color: #222; }\n"

// start starts a server with one file, and returns its URL.
func start(t *testing.T, content string) string {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	file := static.New("text/css; charset=utf-8", content, 3600)
	m := wandler.NewMux()
	m.Handle("GET", "/style.css", file.ServeRoute)
	m.Handle("HEAD", "/style.css", file.ServeRoute)
	h := tcp.AddListener(l)
	go wandler.Serve(h, m, wandler.Config{})
	t.Cleanup(func() { tcp.CloseListener(h) })
	return "http://" + l.Addr().String() + "/style.css"
}

// ask sends a request with the field If-None-Match, unless it is "", and returns the response and its body.
func ask(t *testing.T, method, url, ifNoneMatch string) (*http.Response, string) {
	t.Helper()
	r, err := http.NewRequest(method, url, nil)
	if err != nil {
		t.Fatal(err)
	}
	if ifNoneMatch != "" {
		r.Header.Set("If-None-Match", ifNoneMatch)
	}
	resp, err := http.DefaultClient.Do(r)
	if err != nil {
		t.Fatal(err)
	}
	defer resp.Body.Close()
	body, err := io.ReadAll(resp.Body)
	if err != nil {
		t.Fatal(err)
	}
	return resp, string(body)
}

func TestServe(t *testing.T) {
	url := start(t, content)
	tag := fmt.Sprintf(`"%x"`, sha256.Sum256([]byte(content)))
	for _, test := range []struct {
		method, ifNoneMatch string
		status              int
	}{
		{"GET", "", 200},
		{"HEAD", "", 200},
		{"GET", tag, 304},
		{"HEAD", tag, 304},
		{"GET", "W/" + tag, 304},
		{"GET", "*", 304},
		{"GET", `"a", ` + tag, 304},
		{"GET", tag + `,W/"a"`, 304},
		{"GET", `"a",W/` + tag + `  , "b,c"`, 304},
		{"GET", `"a"`, 200},
		{"GET", `"*"`, 200},
		{"GET", tag[1 : len(tag)-1], 200},
		{"GET", tag[:len(tag)-1], 200},
		{"GET", tag[1:], 200},
		{"GET", `"x` + tag[1:], 200},
		{"GET", `""`, 200},
	} {
		resp, body := ask(t, test.method, url, test.ifNoneMatch)
		if resp.StatusCode != test.status {
			t.Errorf("%s with %q: %d, want %d", test.method, test.ifNoneMatch, resp.StatusCode, test.status)
			continue
		}
		want, kind, sniff := "", "", ""
		if test.status == 200 {
			kind, sniff = "text/css; charset=utf-8", "nosniff"
			if test.method == "GET" {
				want = content
			}
			if resp.ContentLength != int64(len(content)) {
				t.Errorf("%s with %q: the length is %d", test.method, test.ifNoneMatch, resp.ContentLength)
			}
		}
		if body != want {
			t.Errorf("%s with %q: %q", test.method, test.ifNoneMatch, body)
		}
		for name, value := range map[string]string{"Etag": tag, "Cache-Control": "max-age=3600", "Content-Type": kind,
			"X-Content-Type-Options": sniff} {
			if got := resp.Header.Get(name); got != value {
				t.Errorf("%s with %q: %s is %q, want %q", test.method, test.ifNoneMatch, name, got, value)
			}
		}
	}
}

// A client that has an older content gets the new one.
func TestOtherContent(t *testing.T) {
	old, _ := ask(t, "GET", start(t, content), "")
	for _, other := range []string{"", "p{}", string([]byte{0, 255, '\n'})} {
		resp, body := ask(t, "GET", start(t, other), old.Header.Get("ETag"))
		if resp.StatusCode != 200 || body != other || resp.Header.Get("ETag") == old.Header.Get("ETag") {
			t.Errorf("%q: %d %q", other, resp.StatusCode, body)
		}
	}
}

func TestInvalidType(t *testing.T) {
	for _, contentType := range []string{"text/css\r\nx: y", " text/css", "a\x00"} {
		func() {
			defer func() {
				if recover() == nil {
					t.Errorf("no panic for the type %q", contentType)
				}
			}()
			static.New(contentType, "", 0)
		}()
	}
}
