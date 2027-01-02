package relay_test

import (
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/examples/relay"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/store"
	"github.com/iasakura/wandler/tcp"
)

func TestRelay(t *testing.T) {
	// The other server: it notes what it gets, and answers 200, or 500 for the item "late" at first.
	var mu sync.Mutex
	got := map[string][]string{}
	refuse := true
	target := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		body, _ := io.ReadAll(r.Body)
		mu.Lock()
		defer mu.Unlock()
		got[r.Method+" "+r.URL.Path] = append(got[r.Method+" "+r.URL.Path], string(body))
		if r.URL.Path == "/items/late" && refuse {
			w.WriteHeader(500)
		}
	}))
	defer target.Close()

	kv.Use(store.NewMemory())
	// An item that an earlier run of the server took, and did not deliver.
	early := kv.Begin()
	kv.Put(early, "items", "early", "kept")
	kv.Put(early, "waiting", "early", "")
	if state := kv.Commit(early); state != kv.Committed {
		t.Fatalf("the first commit: %v", state)
	}
	health := wandler.NewHealth()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	stop := func() { t.Error("the database in memory does not know whether it committed") }
	go wandler.Serve(tcp.AddListener(l), relay.New(strings.TrimPrefix(target.URL, "http://"), 10, 8, stop, health),
		wandler.Config{})

	ask := func(method, path, body string) (int, string) {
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
		answer, err := io.ReadAll(response.Body)
		if err != nil {
			t.Fatal(err)
		}
		return response.StatusCode, string(answer)
	}
	check := func(method, path, body string, status int, answer string) {
		t.Helper()
		if gotStatus, gotAnswer := ask(method, path, body); gotStatus != status || gotAnswer != answer {
			t.Errorf("%s %s %s: %d %s, want %d %s", method, path, body, gotStatus, gotAnswer, status, answer)
		}
	}
	// until waits for the answer to GET path.
	until := func(path string, answer string) {
		t.Helper()
		for i := 0; i < 500; i++ {
			if _, gotAnswer := ask("GET", path, ""); gotAnswer == answer {
				return
			}
			time.Sleep(10 * time.Millisecond)
		}
		t.Errorf("GET %s did not become %s", path, answer)
	}
	const wrong = `{"error":"the body must be a JSON object with a text as value, and the name letters and digits"}`
	until("/items/early", `{"value":"delivered"}`)
	check("GET", "/items/a", "", 404, `{"error":"there is no such item"}`)
	check("PUT", "/items/a", `{"value": "red"}`, 202, `{"value":"accepted"}`)
	until("/items/a", `{"value":"delivered"}`)
	check("PUT", "/items/a", `{"value": "red", "more": 1}`, 202, `{"value":"accepted"}`)
	check("PUT", "/items/a", `{"value": "blue"}`, 409, `{"error":"the name has another value"}`)
	check("PUT", "/items/a", `{"value": 5}`, 400, wrong)
	check("PUT", "/items/a", `{}`, 400, wrong)
	check("PUT", "/items/a", `{`, 400, wrong)
	check("PUT", "/items/a%20b", `{"value": "red"}`, 400, wrong)

	// An item that the other server does not take stays pending, and a second PUT delivers it again.
	check("PUT", "/items/late", `{"value": "x"}`, 202, `{"value":"accepted"}`)
	time.Sleep(100 * time.Millisecond)
	check("GET", "/items/late", "", 200, `{"value":"pending"}`)
	mu.Lock()
	refuse = false
	mu.Unlock()
	check("PUT", "/items/late", `{"value": "x"}`, 202, `{"value":"accepted"}`)
	until("/items/late", `{"value":"delivered"}`)

	mu.Lock()
	for _, body := range got["POST /items/a"] {
		if body != "red" {
			t.Errorf("the other server got %q for a", body)
		}
	}
	if len(got["POST /items/a"]) != 1 || len(got["POST /items/late"]) < 2 || len(got["POST /items/early"]) != 1 {
		t.Errorf("the other server got %v", got)
	}
	mu.Unlock()

	check("GET", "/health", "", 200, `{"healthy":true}`)
	health.Stop()
	check("GET", "/health", "", 503, `{"error":"try again"}`)
}

// put hands in an item with this name, and the server takes it.
func put(t *testing.T, address, name string) {
	t.Helper()
	request, err := http.NewRequest("PUT", "http://"+address+"/items/"+name, strings.NewReader(`{"value":"v"}`))
	if err != nil {
		t.Fatal(err)
	}
	request.Header.Set("Content-Type", "application/json")
	response, err := http.DefaultClient.Do(request)
	if err != nil {
		t.Fatal(err)
	}
	response.Body.Close()
	if response.StatusCode != 202 {
		t.Fatalf("PUT %s: %d", name, response.StatusCode)
	}
}

// waiting returns the names of the table waiting.
func waiting() []string {
	t := kv.Begin()
	defer kv.Abort(t)
	names := []string{}
	for _, row := range kv.List(t, "waiting", "", 1000) {
		names = append(names, row.Key)
	}
	return names
}

// Items that the other server did not take are delivered when it is there again, without another PUT or another start.
func TestRedeliver(t *testing.T) {
	const atOnce = 3
	// The other server: while it is down it closes each connection without an answer. It never takes an item whose
	// name begins with "a".
	var mu sync.Mutex
	down := true
	asked, now, most := 0, 0, 0
	target := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		mu.Lock()
		isDown := down
		asked++
		now++
		most = max(most, now)
		mu.Unlock()
		time.Sleep(10 * time.Millisecond)
		mu.Lock()
		now--
		mu.Unlock()
		if isDown {
			panic(http.ErrAbortHandler)
		}
		if strings.HasPrefix(r.URL.Path, "/items/a") {
			w.WriteHeader(400)
		}
	}))
	defer target.Close()
	set := func(isDown bool) int {
		mu.Lock()
		defer mu.Unlock()
		down = isDown
		return asked
	}

	kv.Use(store.NewMemory())
	health := wandler.NewHealth()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	stop := func() { t.Error("the database in memory does not know whether it committed") }
	go wandler.Serve(tcp.AddListener(l), relay.New(strings.TrimPrefix(target.URL, "http://"), 1, atOnce, stop, health),
		wandler.Config{})
	address := l.Addr().String()

	never := []string{"a0", "a1", "a2", "a3"}
	all := slices.Clone(never)
	for i := range 20 {
		all = append(all, fmt.Sprintf("b%02d", i))
	}
	for _, name := range all {
		put(t, address, name)
	}
	if got := waiting(); !slices.Equal(got, all) {
		t.Errorf("%q wait, not %q", got, all)
	}
	// It tries again, but not all items, and less often each time: after 1, 2 and 4 seconds, and after an interval.
	time.Sleep(2500 * time.Millisecond)
	if count := set(false); count > len(all)+5*atOnce {
		t.Errorf("the other server was asked %d times while it was down", count)
	}
	for end := time.Now().Add(20 * time.Second); !slices.Equal(waiting(), never); time.Sleep(20 * time.Millisecond) {
		if time.Now().After(end) {
			t.Fatalf("%q still wait", waiting())
		}
	}
	mu.Lock()
	if most > 2*atOnce {
		t.Errorf("%d deliveries ran at the same time", most)
	}
	mu.Unlock()

	// After Stop it begins with no more.
	health.Stop()
	time.Sleep(1500 * time.Millisecond)
	before := set(false)
	time.Sleep(1500 * time.Millisecond)
	if after := set(false); after != before {
		t.Errorf("the other server was asked %d times after Stop", after-before)
	}
}
