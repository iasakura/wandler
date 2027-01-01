package wandler_test

import (
	"bytes"
	"io"
	"net/http"
	"strings"
	"testing"
	"time"
)

const goOn = "HTTP/1.1 100 Continue\r\n\r\n"

// expectBytes reads want, which has no date.
func (c client) expectBytes(want string) {
	c.t.Helper()
	got := make([]byte, len(want))
	if n, err := io.ReadFull(c, got); err != nil || string(got) != want {
		c.t.Fatalf("got %q, %v, not %q", got[:n], err, want)
	}
}

// A client that waits for 100 Continue gets it once for each request, before the response.
func TestExpectContinue(t *testing.T) {
	c := connect(t, serve(t, echo))
	const head = "POST /a HTTP/1.1\r\nHost: x\r\nexpect: 100-Continue\r\n"
	const response = "HTTP/1.1 200 \r\nContent-Length: 11\r\n" + textType + "\r\nPOST /a abc"
	for range 2 {
		c.send(head + "Content-Length: 3\r\n\r\n")
		c.expectBytes(goOn)
		c.send("a")
		c.send("bc")
		c.expect(response, false)
		c.send(head + "Transfer-Encoding: chunked\r\n\r\n")
		c.expectBytes(goOn)
		c.send("2\r\nab\r\n1\r\n")
		c.send("c\r\n0\r\n\r\n")
		c.expect(response, false)
		// a client that does not wait, before one that does
		c.send(head + "Content-Length: 3\r\n\r\nabc")
		c.expect(response, false)
	}
	// The body is refused after all.
	c.send(head + "Transfer-Encoding: chunked\r\n\r\n")
	c.expectBytes(goOn)
	c.send("x\r\n")
	c.expect("HTTP/1.1 400 \r\nContent-Length: 12\r\n"+textType+"Connection: close\r\n\r\nBad Request\n", true)
}

// The server does not say 100 Continue to a client that does not expect it, that speaks HTTP/1.0, or
// whose body it does not take.
func TestNoContinue(t *testing.T) {
	addr := serve(t, echo)
	const response = "HTTP/1.1 200 \r\nContent-Length: 11\r\n" + textType + "Connection: close\r\n\r\nPOST /a abc"
	for _, head := range []string{
		"POST /a HTTP/1.1\r\nHost: x\r\nConnection: close\r\n",
		"POST /a HTTP/1.1\r\nHost: x\r\nConnection: close\r\nExpect: 200-ok\r\n",
		"POST /a HTTP/1.0\r\nExpect: 100-continue\r\n",
	} {
		if got := talk(t, addr, head+"Content-Length: 3\r\n\r\n", "a", "bc"); got != response {
			t.Errorf("after %q: %q", head, got)
		}
	}
	c := connect(t, addr)
	c.send("POST /a HTTP/1.1\r\nHost: x\r\nExpect: 100-continue\r\nContent-Length: 1048577\r\n\r\n")
	c.expect("HTTP/1.1 413 \r\nContent-Length: 18\r\n"+textType+"Connection: close\r\n\r\nContent Too Large\n", true)
}

// The client of net/http does not have to wait for its timeout.
func TestExpectContinueOfNetHTTP(t *testing.T) {
	addr := serve(t, echo)
	transport := &http.Transport{ExpectContinueTimeout: time.Minute}
	defer transport.CloseIdleConnections()
	httpClient := http.Client{Transport: transport, Timeout: 10 * time.Second}
	body := strings.Repeat("a", 100000)
	for range 3 {
		request, err := http.NewRequest("POST", "http://"+addr+"/a", strings.NewReader(body))
		if err != nil {
			t.Fatal(err)
		}
		request.Header.Set("Expect", "100-continue")
		response, err := httpClient.Do(request)
		if err != nil {
			t.Fatal(err)
		}
		got, err := io.ReadAll(response.Body)
		response.Body.Close()
		if err != nil || !bytes.Equal(got, []byte("POST /a "+body)) {
			t.Fatalf("%d bytes, %v", len(got), err)
		}
	}
}
