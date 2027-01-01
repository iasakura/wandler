package wandler

import (
	"bufio"
	"fmt"
	"io"
	"log"
	"math/rand"
	"net"
	"net/http"
	"net/url"
	"strings"
	"testing"
	"time"

	"github.com/iasakura/wandler/hpack"
	"github.com/iasakura/wandler/tcp"
)

// Targets in absolute-form (RFC 9112, section 3.2.2): "GET http://host/path HTTP/1.1".

// bothServers starts this server and that of net/http. Both answer with the target and the host that
// the handler gets, "/path of host".
func bothServers(t *testing.T) (ours string, theirs string) {
	t.Helper()
	listen := func() net.Listener {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		return l
	}
	l := listen()
	number := tcp.AddListener(l)
	t.Cleanup(func() { tcp.CloseListener(number) })
	go Serve(number, HandlerFunc(func(w *ResponseWriter, r *Request) {
		host, hosts := lookup(r.Fields, "host")
		if hosts != 1 {
			host = fmt.Sprintf("%d hosts", hosts)
		}
		w.Write(r.Target + " of " + host)
	}), Config{})
	m := listen()
	server := &http.Server{
		ErrorLog: log.New(io.Discard, "", 0),
		Handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			target := r.URL.RequestURI()
			if r.URL.Path == "*" {
				target = "*"
			}
			fmt.Fprintf(w, "%s of %s", target, r.Host)
		}),
	}
	// Otherwise net/http answers OPTIONS * itself.
	server.DisableGeneralOptionsHandler = true
	go server.Serve(m)
	t.Cleanup(func() { server.Close() })
	return l.Addr().String(), m.Addr().String()
}

// roundTrip sends a request, and returns the body of the response, or its status if that is not 200.
func roundTrip(t *testing.T, addr string, request string) string {
	t.Helper()
	conn, err := net.Dial("tcp", addr)
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	conn.SetDeadline(time.Now().Add(10 * time.Second))
	io.WriteString(conn, request)
	response, err := http.ReadResponse(bufio.NewReader(conn), nil)
	if err != nil {
		t.Fatalf("%q: %v", request, err)
	}
	body, err := io.ReadAll(response.Body)
	if err != nil {
		t.Fatalf("%q: %v", request, err)
	}
	if response.StatusCode != 200 {
		return fmt.Sprint(response.StatusCode)
	}
	return string(body)
}

// What a handler gets for a target, here and in net/http. The client sends "Host: other".
func TestAbsoluteForm(t *testing.T) {
	ours, theirs := bothServers(t)
	for _, c := range []struct {
		method, target string
		want           string
		theirs         string // if net/http does something else
	}{
		{"GET", "/a?b", "/a?b of other", ""},
		{"GET", "http://x/a?b", "/a?b of x", ""},
		{"GET", "http://x:80/a%2Fb?b=%20", "/a%2Fb?b=%20 of x:80", ""},
		{"GET", "HTTPS://X/a//b", "/a//b of X", ""},
		{"GET", "http://x//a", "//a of x", ""},
		{"GET", "http://[::1]:8080/?", "/? of [::1]:8080", ""},
		{"GET", "http://x", "/ of x", ""},
		{"GET", "http://x?b/c", "/?b/c of x", ""},
		{"GET", "http://other/", "/ of other", ""},
		{"OPTIONS", "*", "* of other", ""},
		{"OPTIONS", "http://x/", "/ of x", ""},
		{"OPTIONS", "http://x?b", "/?b of x", ""},
		// RFC 9112, section 3.2.4: this is a request for the server as a whole.
		{"OPTIONS", "http://x", "* of x", "/ of x"},
		// RFC 9110, section 4.2.1: a URI without a host must be refused. net/http takes Host.
		{"GET", "http:///a", "400", "/a of other"},
		{"GET", "http://:80/a", "400", "/a of :80"},
		// RFC 9110, section 4.2.4: a server should refuse user information.
		{"GET", "http://x@y/a", "400", "/a of y"},
		// Other schemes.
		{"GET", "ftp://x/a", "400", "/a of x"},
		{"GET", "http:/a", "400", "/a of other"},
		{"GET", "urn:a:b", "400", "a:b of other"},
		// No URI.
		{"GET", "http://x:y/", "400", ""},
		{"GET", "x/a", "400", ""},
	} {
		if c.theirs == "" {
			c.theirs = c.want
		}
		request := c.method + " " + c.target + " HTTP/1.1\r\nHost: other\r\nConnection: close\r\n\r\n"
		if got := roundTrip(t, ours, request); got != c.want {
			t.Errorf("%s %s: %q, want %q", c.method, c.target, got, c.want)
		}
		if got := roundTrip(t, theirs, request); got != c.theirs {
			t.Errorf("%s %s: net/http says %q, not %q", c.method, c.target, got, c.theirs)
		}
	}
}

// randomURL is a URL, valid or nearly so.
func randomURL(rng *rand.Rand) string {
	pick := func(s ...string) string {
		if rng.Intn(8) > 0 {
			return s[rng.Intn((len(s)+1)/2)]
		}
		return s[rng.Intn(len(s))]
	}
	return pick("http", "https", "HTTP", "hTTps", "ftp", "http ", "", "httpx") +
		pick("://", "://", ":/", ":", "//", ":///") +
		pick("", "", "", "u@", "u:p@", "@") +
		pick("x", "a.example", "X-y", "127.0.0.1", "[::1]", "", "[::1", "a_b", "%41", "x y", "a@b") +
		pick("", "", ":80", ":8080", ":", ":y", ":80:80") +
		pick("", "/", "/a", "/a//b", "//", "/a;b=c/@:", "/%2F%20", "a", "/%4", "/[", "/\\", "/*") +
		pick("", "", "?", "?a=b", "?/?&=", "#a", "?[", "?%zz")
}

// randomAbsolute is a request for randomURL, whose other parts are valid.
func randomAbsolute(rng *rand.Rand) (method string, target string, request string) {
	method = []string{"GET", "POST", "OPTIONS"}[rng.Intn(3)]
	target = randomURL(rng)
	return method, target, method + " " + target + " HTTP/1.1\r\nA: b\r\nHOST: other\r\nC: d\r\n\r\n"
}

func TestAbsoluteFormAgreesWithModel(t *testing.T) {
	rng := rand.New(rand.NewSource(5))
	inputs := make([]string, 50000)
	queries := make([]string, len(inputs))
	for i := range inputs {
		_, _, inputs[i] = randomAbsolute(rng)
		queries[i] = parseQuery(Config{}, inputs[i])
	}
	verdicts := map[string]int{}
	for i, want := range askModel(t, queries) {
		if got := describe(Config{}, inputs[i]); got != want {
			t.Fatalf("parseRequest(%q)\n   Go: %s\n Lean: %s", inputs[i], got, want)
		}
		verdicts[verdictOf(want)]++
	}
	t.Log("verdicts:", verdicts)
	for _, v := range []string{"bad 400", "done"} {
		if verdicts[v] < len(inputs)/5 {
			t.Errorf("only %d inputs are %q: the comparison says little about it", verdicts[v], v)
		}
	}
}

// Every URL that this server serves has the same path and host in net/http, and in the request of
// HTTP/2 for the same URL.
func TestAbsoluteFormMeansTheSame(t *testing.T) {
	rng := rand.New(rand.NewSource(6))
	served := 0
	for range 50000 {
		method, target, raw := randomAbsolute(rng)
		verdict, r, _ := parseRequest(raw)
		if verdict != complete || target[0] == '/' {
			continue // refused, or a path, such as "//x/a"
		}
		served++
		host, hosts := lookup(r.Fields, "host")
		if hosts != 1 {
			t.Fatalf("%q: %d hosts", raw, hosts)
		}

		theirs, err := http.ReadRequest(bufio.NewReader(strings.NewReader(raw)))
		if err != nil {
			// net/http allows no percent-encoded ASCII in a host (RFC 3986, section 3.2.2, does).
			if !strings.Contains(host, "%") {
				t.Fatalf("%q: net/http says %v", raw, err)
			}
			continue
		}
		path := theirs.URL.RequestURI()
		if method == "OPTIONS" && theirs.URL.Path == "" && path == "/" {
			path = "*" // section 3.2.4, which net/http leaves to its caller
		}
		if r.Target != path || host != theirs.Host {
			t.Fatalf("%q: %q of %q, and in net/http %q of %q", raw, r.Target, host, path, theirs.Host)
		}

		u, err := url.Parse(target)
		if err != nil {
			t.Fatal(err)
		}
		verdict, two := readH2Request([]hpack.Field{
			{Name: ":method", Value: method}, {Name: ":scheme", Value: u.Scheme},
			{Name: ":authority", Value: u.Host}, {Name: ":path", Value: path},
			{Name: "a", Value: "b"}, {Name: "c", Value: "d"},
		}, false, "", 0)
		if verdict != complete {
			t.Fatalf("%q: HTTP/2 says %d", raw, verdict)
		}
		if r.Target != two.Target || !strings.EqualFold(fieldsText(r.Fields), fieldsText(two.Fields)) {
			t.Fatalf("%q: %q %q, and in HTTP/2 %q %q", raw, r.Target, fieldsText(r.Fields),
				two.Target, fieldsText(two.Fields))
		}
	}
	if served < 10000 {
		t.Errorf("only %d URLs are served", served)
	}
}
