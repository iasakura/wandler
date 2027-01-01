package observe

import (
	"io"
	"net"
	"net/http"
	"regexp"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/tcp"
)

func TestLine(t *testing.T) {
	at := time.Date(2027, 1, 2, 12, 4, 5, 678_900_000, time.FixedZone("JST", 9*3600))
	for _, test := range []struct {
		e    wandler.LogEntry
		want string
	}{
		{wandler.LogEntry{Method: "GET", Path: "/docs", Proto: "HTTP/1.1", Status: 200, Bytes: 21, Nanos: 153_400},
			`method="GET" path="/docs" proto="HTTP/1.1" status=200 bytes=21 ms=0.153`},
		{wandler.LogEntry{Status: 400, Refused: true}, `method="" path="" proto="" status=400 bytes=0 ms=0.000 refused`},
		{wandler.LogEntry{Method: "GET", Path: "/a\n\"\x1b\xff", Proto: "HTTP/2.0", Status: 200, Cut: true},
			`method="GET" path="/a\n\"\x1b\xff" proto="HTTP/2.0" status=200 bytes=0 ms=0.000 cut`},
	} {
		if got, want := string(line(at, test.e)), "2027-01-02T03:04:05.678Z "+test.want+"\n"; got != want {
			t.Errorf("got  %swant %s", got, want)
		}
	}
}

// The counters after some requests, as another server shows them.
func TestMetrics(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	h := wandler.HandlerFunc(func(w *wandler.ResponseWriter, r *wandler.Request) {
		if r.Target == "/missing" {
			w.WriteHeader(404)
		}
		w.Write("hello")
	})
	go wandler.ServeAll(tcp.AddListener(l), h, wandler.Config{MaxBody: 10, Log: Count})
	addr := l.Addr().String()
	client := &http.Client{Transport: &http.Transport{}}
	for _, path := range []string{"/", "/", "/missing"} {
		resp, err := client.Get("http://" + addr + path)
		if err != nil {
			t.Fatal(err)
		}
		io.Copy(io.Discard, resp.Body)
		resp.Body.Close()
	}
	resp, err := http.Post("http://"+addr, "text/plain", strings.NewReader(strings.Repeat("a", 11)))
	if err != nil {
		t.Fatal(err)
	}
	resp.Body.Close()

	Event("asked")
	Event("asked")
	Event("a \"b\" \\\n")
	if !Serve("") {
		t.Error("Serve fails without an address")
	}
	free, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	if Serve(free.Addr().String()) {
		t.Error("Serve has taken an address that is in use")
	}
	free.Close()
	if !Serve(free.Addr().String()) {
		t.Fatal("cannot listen")
	}
	// The server closes the connection of the refused request in its own time.
	deadline := time.Now().Add(10 * time.Second)
	for {
		resp, err := http.Get("http://" + free.Addr().String() + "/metrics")
		if err != nil {
			t.Fatal(err)
		}
		text, _ := io.ReadAll(resp.Body)
		resp.Body.Close()
		missing := ""
		for _, want := range []string{
			`wandler_responses_total{code="200"} 2`, `wandler_responses_total{code="404"} 1`,
			`wandler_responses_total{code="413"} 1`, `wandler_refused_total 1`, `wandler_cut_total 0`,
			`wandler_body_bytes_total 33`, `wandler_response_seconds_bucket{le="+Inf"} 4`,
			`wandler_response_seconds_count 4`, `wandler_open_connections 1`,
			`wandler_events_total{event="asked"} 2`, `wandler_events_total{event="a \"b\" \\\n"} 1`,
		} {
			if !strings.Contains(string(text), "\n"+want+"\n") {
				missing += want + "\n"
			}
		}
		if missing == "" {
			// The format: comments, and samples with a name, labels and a number.
			valid := regexp.MustCompile(`^(# (HELP|TYPE) wandler_\w+ .+|wandler_\w+(\{\w+="([^"\\]|\\["\\n])+"\})? [0-9.e+-]+)$`)
			for _, line := range strings.Split(strings.TrimSuffix(string(text), "\n"), "\n") {
				if !valid.MatchString(line) {
					t.Errorf("the line %q", line)
				}
			}
			return
		}
		if time.Now().After(deadline) {
			t.Fatalf("not there:\n%s\nin\n%s", missing, text)
		}
		time.Sleep(10 * time.Millisecond)
	}
}

// Many different names do not make many counters.
func TestEventNames(t *testing.T) {
	eventsMu.Lock()
	before := events
	events = map[string]uint64{}
	eventsMu.Unlock()
	defer func() {
		eventsMu.Lock()
		events = before
		eventsMu.Unlock()
	}()
	var calls sync.WaitGroup
	for range 4 {
		calls.Go(func() {
			for i := range 200 {
				Event(strconv.Itoa(i))
			}
		})
	}
	calls.Wait()
	total := uint64(0)
	for _, n := range events {
		total += n
	}
	if len(events) != 101 || total != 800 || events["other"] != 400 {
		t.Errorf("%d names, %d events, %d of them other", len(events), total, events["other"])
	}
}
