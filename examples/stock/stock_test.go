package stock_test

import (
	"encoding/json"
	"io"
	"net"
	"net/http"
	"strings"
	"testing"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/examples/stock"
	"github.com/iasakura/wandler/tcp"
)

type item struct {
	Name     string `json:"name"`
	Quantity int64  `json:"quantity"`
}

// start starts a store. It returns a function that sends a request with a body of the type contentType,
// and returns the status and the body of the response, which must be JSON.
func start(t *testing.T) func(method, path, contentType, body string) (int, string) {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go wandler.ServeAll(tcp.AddListener(l), stock.New(), wandler.Config{})
	return func(method, path, contentType, body string) (int, string) {
		t.Helper()
		req, err := http.NewRequest(method, "http://"+l.Addr().String()+path, strings.NewReader(body))
		if err != nil {
			t.Fatal(err)
		}
		if contentType != "" {
			req.Header.Set("Content-Type", contentType)
		}
		resp, err := http.DefaultClient.Do(req)
		if err != nil {
			t.Fatal(err)
		}
		defer resp.Body.Close()
		got, err := io.ReadAll(resp.Body)
		if err != nil {
			t.Fatal(err)
		}
		if got := resp.Header.Get("Content-Type"); got != "application/json" {
			t.Errorf("%s %s: the response has the type %q", method, path, got)
		}
		if !json.Valid(got) {
			t.Errorf("%s %s: the response is not JSON: %q", method, path, got)
		}
		return resp.StatusCode, string(got)
	}
}

func TestStock(t *testing.T) {
	send := start(t)
	if status, body := send("GET", "/items", "", ""); status != 200 || body != "[]" {
		t.Errorf("GET /items at the start: %d %s", status, body)
	}
	status, body := send("POST", "/items", "application/json; charset=utf-8",
		`{"quantity": 2, "name": "\u725b\u4e73 \"1 l\"", "color": "white"}`)
	if want := `{"name":"牛乳 \"1 l\"","quantity":2}`; status != 201 || body != want {
		t.Errorf("POST /items: %d %s, want %s", status, body, want)
	}
	send("POST", "/items", "application/json", `{"name": "", "quantity": 9223372036854775807}`)

	status, body = send("GET", "/items", "", "")
	var items []item
	if err := json.Unmarshal([]byte(body), &items); err != nil {
		t.Fatal(err)
	}
	want := []item{{`牛乳 "1 l"`, 2}, {"", 1<<63 - 1}}
	if status != 200 || len(items) != 2 || items[0] != want[0] || items[1] != want[1] {
		t.Errorf("GET /items: %d %s", status, body)
	}
}

func TestRefused(t *testing.T) {
	send := start(t)
	for _, test := range []struct {
		method, path, contentType, body string
		want                            int
	}{
		{"POST", "/items", "", `{"name": "a", "quantity": 1}`, 400},
		{"POST", "/items", "text/plain", `{"name": "a", "quantity": 1}`, 400},
		{"POST", "/items", "application/json", ``, 400},
		{"POST", "/items", "application/json", `{"name": "a", "quantity": 1`, 400},
		{"POST", "/items", "application/json", `["a", 1]`, 400},
		{"POST", "/items", "application/json", `{"name": "a"}`, 400},
		{"POST", "/items", "application/json", `{"name": 1, "quantity": 1}`, 400},
		{"POST", "/items", "application/json", `{"name": "a", "quantity": "1"}`, 400},
		{"POST", "/items", "application/json", `{"name": "a", "quantity": -1}`, 400},
		{"POST", "/items", "application/json", `{"name": "a", "quantity": 1.5}`, 400},
		{"POST", "/items", "application/json", `{"name": "a", "quantity": 9223372036854775808}`, 400},
		{"POST", "/items", "application/json", `{"name": "a", "quantity": 1, "name": "b"}`, 400},
		{"PUT", "/items", "application/json", `{"name": "a", "quantity": 1}`, 404},
		{"GET", "/items/1", "", "", 404},
		{"GET", "/", "", "", 404},
	} {
		if got, _ := send(test.method, test.path, test.contentType, test.body); got != test.want {
			t.Errorf("%s %s with %s %q: %d, want %d", test.method, test.path, test.contentType, test.body,
				got, test.want)
		}
	}
	if _, body := send("GET", "/items", "", ""); body != "[]" {
		t.Errorf("after refused requests there are items: %s", body)
	}
}
