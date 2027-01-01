package wandler_test

import (
	"fmt"
	"io"
	"strings"
	"testing"
	"time"

	"github.com/iasakura/wandler"
)

// A client that is still sending when the server closes the connection gets the whole answer, and then
// the end of the connection, not a reset. It begins to read late, so most of a large answer waits on
// the server's side.
func TestAnswerToClientThatSends(t *testing.T) {
	large := strings.Repeat("a", 1<<20)
	for _, test := range []struct {
		name, request, more string
		stop                bool // the server stops while the handler runs
		status, body        string
	}{
		{"close", "GET / HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n", "more", false, "200", large},
		{"stop", "GET / HTTP/1.1\r\nHost: a\r\n\r\n", "GET / HTTP/1.1\r\nHost: a\r\n\r\n", true, "200", large},
		{"bad request", "GET\r\n\r\n", "more", false, "400", ""},
		{"long head", "GET / HTTP/1.1\r\nX: " + strings.Repeat("a", 1<<16), "a", false, "431", ""},
		{"long body", fmt.Sprintf("POST / HTTP/1.1\r\nHost: a\r\nContent-Length: %d\r\n\r\n", 1<<30),
			strings.Repeat("a", 1<<16), false, "413", ""},
	} {
		t.Run(test.name, func(t *testing.T) {
			called, answer := make(chan struct{}, 1), make(chan struct{})
			addr, stop, returned := stoppable(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
				called <- struct{}{}
				<-answer
				w.Write(large)
			})
			c := connect(t, addr)
			c.send(test.request)
			if test.stop {
				<-called
				stop()
			}
			close(answer)
			for range 20 {
				c.send(test.more)
				time.Sleep(time.Millisecond)
			}
			got, err := io.ReadAll(c)
			if err != nil {
				t.Error(err)
			}
			if !strings.HasPrefix(string(got), "HTTP/1.1 "+test.status) || !strings.HasSuffix(string(got), test.body) {
				t.Errorf("the client received %d bytes: %.50q", len(got), got)
			}
			c.Close()
			stop()
			<-returned
		})
	}
}
