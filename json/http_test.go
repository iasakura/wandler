package json_test

import (
	"io"
	"net"
	"net/http"
	"strings"
	"testing"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/json"
	"github.com/iasakura/wandler/tcp"
)

// A handler that answers with the value it gets, over the network.
func TestBodyAndRespond(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go wandler.Serve(tcp.AddListener(l), wandler.HandlerFunc(func(w *wandler.ResponseWriter, r *wandler.Request) {
		v, ok := json.Body(r)
		if !ok {
			json.Respond(w, 400, json.Null())
			return
		}
		w.AddHeader("X-Kind", "echo")
		json.Respond(w, 201, v)
	}), wandler.Config{})
	for _, test := range []struct {
		contentType, body string
		status            int
		want              string
	}{
		{"application/json", ` {"a": [1, "\u00e9"]} `, 201, `{"a":[1,"é"]}`},
		{"application/json;charset=UTF-8", `null`, 201, `null`},
		{"application/json", ``, 400, `null`},
		{"application/json", `{`, 400, `null`},
		{"text/plain", `{}`, 400, `null`},
		{"application/x-www-form-urlencoded", `{}`, 400, `null`},
	} {
		resp, err := http.Post("http://"+l.Addr().String(), test.contentType, strings.NewReader(test.body))
		if err != nil {
			t.Fatal(err)
		}
		got, err := io.ReadAll(resp.Body)
		resp.Body.Close()
		if err != nil {
			t.Fatal(err)
		}
		if resp.StatusCode != test.status || string(got) != test.want {
			t.Errorf("%s %q: %d %q, want %d %q", test.contentType, test.body, resp.StatusCode, got, test.status, test.want)
		}
		if got := resp.Header.Values("Content-Type"); len(got) != 1 || got[0] != "application/json" {
			t.Errorf("%s %q: the response has the types %q", test.contentType, test.body, got)
		}
	}
}

func TestRespondError(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go wandler.Serve(tcp.AddListener(l), wandler.HandlerFunc(func(w *wandler.ResponseWriter, r *wandler.Request) {
		json.RespondError(w, 404, `no "x"`)
	}), wandler.Config{})
	resp, err := http.Get("http://" + l.Addr().String())
	if err != nil {
		t.Fatal(err)
	}
	defer resp.Body.Close()
	got, err := io.ReadAll(resp.Body)
	if err != nil || resp.StatusCode != 404 || string(got) != `{"error":"no \"x\""}` {
		t.Errorf("RespondError gives %d %q, %v", resp.StatusCode, got, err)
	}
	if kind := resp.Header.Get("Content-Type"); kind != "application/json" {
		t.Errorf("RespondError says that the body is %q", kind)
	}
}
