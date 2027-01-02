package counts_test

import (
	"bufio"
	"fmt"
	"io"
	"net"
	"net/http"
	"strings"
	"sync"
	"testing"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/examples/counts"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/store"
	"github.com/iasakura/wandler/tcp"
)

// A flaky database is a store.Memory whose next commits can be made to fail.
type flaky struct {
	*store.Memory
	mu       sync.Mutex
	outcomes []uint64 // of the next calls of Commit
}

func (f *flaky) Commit(reads []store.Read, pages []store.Page, writes []store.Write) uint64 {
	f.mu.Lock()
	next := store.Committed
	if len(f.outcomes) > 0 {
		next, f.outcomes = f.outcomes[0], f.outcomes[1:]
	}
	f.mu.Unlock()
	if next != store.Committed {
		return next
	}
	return f.Memory.Commit(reads, pages, writes)
}

func (f *flaky) nextCommits(outcomes ...uint64) {
	f.mu.Lock()
	defer f.mu.Unlock()
	f.outcomes = outcomes
}

// start starts a server on a new database, and returns its address.
func start(t *testing.T, stop func()) (*flaky, *wandler.Health, string) {
	t.Helper()
	db := &flaky{Memory: store.NewMemory()}
	kv.Use(db)
	health := wandler.NewHealth()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	added := tcp.AddListener(l)
	t.Cleanup(func() { tcp.CloseListener(added) })
	go wandler.ServeAllUploads(added, counts.New(stop, health), wandler.Config{MaxBody: 1 << 40})
	return db, health, l.Addr().String()
}

func unexpected(t *testing.T) func() {
	return func() {
		t.Error("stop was called")
		select {}
	}
}

// http2Client returns a client that speaks HTTP/2, as the server expects it without TLS.
func http2Client(t *testing.T) *http.Client {
	protocols := new(http.Protocols)
	protocols.SetUnencryptedHTTP2(true)
	transport := &http.Transport{Protocols: protocols}
	t.Cleanup(transport.CloseIdleConnections)
	return &http.Client{Transport: transport}
}

// send sends a request, whose body has a known length if it is a *strings.Reader.
func send(t *testing.T, client *http.Client, addr, method, path string, body io.Reader) (int, string) {
	t.Helper()
	request, err := http.NewRequest(method, "http://"+addr+path, body)
	if err != nil {
		t.Fatal(err)
	}
	response, err := client.Do(request)
	if err != nil {
		t.Fatal(err)
	}
	defer response.Body.Close()
	got, err := io.ReadAll(response.Body)
	if err != nil {
		t.Fatal(err)
	}
	return response.StatusCode, string(got)
}

func TestFiles(t *testing.T) {
	t.Run("HTTP/1.1", func(t *testing.T) { testFiles(t, http.DefaultClient) })
	t.Run("HTTP/2", func(t *testing.T) { testFiles(t, http2Client(t)) })
}

func testFiles(t *testing.T, client *http.Client) {
	db, health, addr := start(t, unexpected(t))
	check := func(method, path string, body io.Reader, status int, want string) {
		t.Helper()
		if got, text := send(t, client, addr, method, path, body); got != status || text != want {
			t.Errorf("%s %s: %d %s, not %d %s", method, path, got, text, status, want)
		}
	}
	const missing = `{"error":"no file was put there"}`
	large := strings.Repeat("0123456\n", 1<<20)
	check("GET", "/files/a", nil, 404, missing)
	check("PUT", "/files/a", strings.NewReader("x\ny\nz"), 200, `{"lines":2,"bytes":5}`)
	check("GET", "/files/a", nil, 200, `{"lines":2,"bytes":5}`)
	check("PUT", "/files/b", strings.NewReader(large), 200, `{"lines":1048576,"bytes":8388608}`)
	check("PUT", "/files/c", io.MultiReader(strings.NewReader(large), strings.NewReader("\n")), 200,
		`{"lines":1048577,"bytes":8388609}`)
	check("PUT", "/files/a", nil, 200, `{"lines":0,"bytes":0}`)
	check("GET", "/files/a", nil, 200, `{"lines":0,"bytes":0}`)
	check("GET", "/files/b", nil, 200, `{"lines":1048576,"bytes":8388608}`)
	check("GET", "/files/d", nil, 404, missing)
	check("PUT", "/files/a%20b", strings.NewReader("x"), 400, `{"error":"a name has 1 to 64 letters, digits, - and _"}`)
	check("PUT", "/files/"+strings.Repeat("a", 65), nil, 400, `{"error":"a name has 1 to 64 letters, digits, - and _"}`)
	check("GET", "/files/a", strings.NewReader(strings.Repeat("x", 1025)), 413, "Content Too Large\n")
	check("DELETE", "/files/a", nil, 405, "Method Not Allowed\n")
	check("GET", "/files", nil, 404, "Not Found\n")

	check("GET", "/health", nil, 200, `{"healthy":true}`)
	health.Stop()
	check("GET", "/health", nil, 503, `{"error":"try again"}`)

	db.nextCommits(store.Failed, store.Failed, store.Failed)
	check("PUT", "/files/a", strings.NewReader("1\n"), 200, `{"lines":1,"bytes":2}`)
	db.nextCommits(store.Failed, store.Failed, store.Failed, store.Failed)
	check("PUT", "/files/a", strings.NewReader("1\n2\n"), 503, `{"error":"try again"}`)
	check("GET", "/files/a", nil, 200, `{"lines":1,"bytes":2}`)
}

// A name that is not one is refused when the head has arrived. A file whose end does not come changes nothing.
func TestCut(t *testing.T) {
	_, _, addr := start(t, unexpected(t))
	if status, text := send(t, http.DefaultClient, addr, "PUT", "/files/a", strings.NewReader("1\n")); status != 200 {
		t.Fatal(status, text)
	}
	connect := func(request string) net.Conn {
		t.Helper()
		c, err := net.Dial("tcp", addr)
		if err != nil {
			t.Fatal(err)
		}
		if _, err := io.WriteString(c, request); err != nil {
			t.Fatal(err)
		}
		return c
	}
	const head = " HTTP/1.1\r\nHost: x\r\nContent-Length: 1000000000\r\n\r\n"
	c := connect("PUT /files/a+b" + head)
	line, err := bufio.NewReader(c).ReadString('\n')
	if err != nil || !strings.HasPrefix(line, "HTTP/1.1 400 ") {
		t.Errorf("%q, %v", line, err)
	}
	c.Close()
	c = connect("PUT /files/a" + head + "1\n2\n3\n")
	if err := c.(*net.TCPConn).CloseWrite(); err != nil {
		t.Fatal(err)
	}
	if rest, err := io.ReadAll(c); err != nil || len(rest) != 0 {
		t.Errorf("an answer to half a file: %q, %v", rest, err)
	}
	c.Close()
	if status, text := send(t, http.DefaultClient, addr, "GET", "/files/a", nil); text != `{"lines":1,"bytes":2}` {
		t.Error("half a file was counted:", status, text)
	}
}

// If the database cannot say whether it has committed, nobody gets an answer.
func TestUnknown(t *testing.T) {
	stopped := make(chan struct{})
	db, _, addr := start(t, func() {
		close(stopped)
		select {}
	})
	db.nextCommits(store.Unknown)
	c, err := net.Dial("tcp", addr)
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	fmt.Fprint(c, "PUT /files/a HTTP/1.1\r\nHost: x\r\nContent-Length: 1\r\n\r\nx")
	<-stopped
}
