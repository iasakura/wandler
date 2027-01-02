package starter_test

import (
	"io"
	"net"
	"net/http"
	"strings"
	"testing"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/examples/starter"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/store"
	"github.com/iasakura/wandler/tcp"
)

func TestStarter(t *testing.T) {
	kv.Use(store.NewMemory())
	health := wandler.NewHealth()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	stop := func() { t.Error("the database in memory does not know whether it committed") }
	go wandler.Serve(tcp.AddListener(l), starter.New(stop, health), wandler.Config{})

	check := func(method, path, body string, status int, answer string) {
		t.Helper()
		request, err := http.NewRequest(method, "http://"+l.Addr().String()+path, strings.NewReader(body))
		if err != nil {
			t.Fatal(err)
		}
		request.Header.Set("Content-Type", "application/json")
		response, err := http.DefaultClient.Do(request)
		if err != nil {
			t.Fatal(err)
		}
		defer response.Body.Close()
		got, err := io.ReadAll(response.Body)
		if err != nil || response.StatusCode != status || string(got) != answer {
			t.Errorf("%s %s %s: %d %s %v, want %d %s", method, path, body, response.StatusCode, got, err, status, answer)
		}
	}
	const wrong = `{"error":"the body must be a JSON object with a text as value, and the name letters and digits"}`
	check("GET", "/items/a", "", 404, `{"error":"there is no such item"}`)
	check("PUT", "/items/a", `{"value": "red"}`, 200, `{"value":"red"}`)
	check("GET", "/items/a", "", 200, `{"value":"red"}`)
	check("PUT", "/items/a", `{"value": "a \"blue\" one", "more": 1}`, 200, `{"value":"a \"blue\" one"}`)
	check("PUT", "/items/b", `{"value": ""}`, 200, `{"value":""}`)
	check("GET", "/items/a", "", 200, `{"value":"a \"blue\" one"}`)
	check("GET", "/items/b", "", 200, `{"value":""}`)
	check("PUT", "/items/a", `{"value": 5}`, 400, wrong)
	check("PUT", "/items/a", `{}`, 400, wrong)
	check("PUT", "/items/a", `{`, 400, wrong)
	check("PUT", "/items/a%20b", `{"value": "red"}`, 400, wrong)
	check("GET", "/health", "", 200, `{"healthy":true}`)
	health.Stop()
	check("GET", "/health", "", 503, `{"error":"try again"}`)
}
