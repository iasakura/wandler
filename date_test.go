package wandler

import (
	"bufio"
	"io"
	"math/rand"
	"net/http"
	"testing"
	"testing/synctest"
	"time"
)

// A date is the one that net/http writes: at the first and the last second of every month that a
// date can say, and at any other time.
func TestHTTPDate(t *testing.T) {
	var times []uint64
	for month := time.Unix(0, 0).UTC(); month.Year() < 10000; month = month.AddDate(0, 1, 0) {
		times = append(times, uint64(month.Unix()), uint64(month.AddDate(0, 1, 0).Unix())-1)
	}
	if last := times[len(times)-1]; last != endOfDates-1 {
		t.Fatalf("the last date is at %d", last)
	}
	rng := rand.New(rand.NewSource(1))
	for range 10000 {
		times = append(times, uint64(rng.Int63n(int64(endOfDates))))
	}
	for _, now := range times {
		if got, want := FormatDate(now), time.Unix(int64(now), 0).UTC().Format(http.TimeFormat); got != want {
			t.Fatalf("FormatDate(%d) = %q, not %q", now, got, want)
		}
	}
}

// A clock that shows no time that a date can say gives no date.
func TestNoDate(t *testing.T) {
	beforeDates := time.Date(1969, 12, 31, 23, 59, 59, 0, time.UTC).Unix()
	for _, now := range []uint64{endOfDates, uint64(beforeDates), 1 << 63} {
		if got := dateLine(now); got != "" {
			t.Errorf("dateLine(%d) = %q", now, got)
		}
		if got := FormatDate(now); got != "" {
			t.Errorf("FormatDate(%d) = %q", now, got)
		}
	}
}

// A connection writes the date again when the second changes, and only then.
func TestDateCache(t *testing.T) {
	var dates dateCache
	for _, now := range []uint64{0, 0, 1, 784111777, 784111777, endOfDates, endOfDates, 1} {
		if got, want := dates.at(now), dateLine(now); got != want {
			t.Errorf("at(%d) = %q, not %q", now, got, want)
		}
	}
	dates.at(784111777)
	if n := testing.AllocsPerRun(100, func() { dates.at(784111777) }); n != 0 {
		t.Errorf("%v allocations for a date that was written before", n)
	}
}

// Every response has the date at which it is sent, and nothing else of the clock is in it.
func TestDateOfResponses(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		p, stop, returned := serve(Config{}, func(w *ResponseWriter, r *Request) {
			time.Sleep(2 * time.Second)
			switch r.Target {
			case "/empty":
				w.WriteHeader(204)
			case "/cached":
				w.WriteHeader(304)
			case "/fails":
				panic("fails")
			default:
				w.Write("ok")
			}
		})
		// sent is one response, which the server sends after the given time.
		c := p.dial()
		in := bufio.NewReader(c)
		ask := func(request string, status int, after time.Duration) {
			t.Helper()
			want := time.Now().Add(after).UTC().Format(http.TimeFormat)
			if _, err := io.WriteString(c, request); err != nil {
				t.Fatal(err)
			}
			resp, err := http.ReadResponse(in, nil)
			if err != nil {
				t.Fatal(err)
			}
			if _, err := io.ReadAll(resp.Body); err != nil {
				t.Fatal(err)
			}
			if got := resp.Header["Date"]; resp.StatusCode != status || len(got) != 1 || got[0] != want {
				t.Errorf("%q: %d at %q, not %d at %q", request, resp.StatusCode, got, status, want)
			}
		}
		for _, target := range []string{"/", "/", "/empty", "/cached"} {
			ask("GET "+target+" HTTP/1.1\r\nHost: x\r\n\r\n", map[string]int{"/": 200, "/empty": 204, "/cached": 304}[target], 2*time.Second)
			time.Sleep(time.Minute / 2)
		}
		ask("GET /fails HTTP/1.1\r\nHost: x\r\n\r\n", 500, 2*time.Second)
		c.Close()
		c = p.dial()
		in = bufio.NewReader(c)
		ask("nonsense\r\n\r\n", 400, 0)
		c.Close()
		stop()
		<-returned
	})
}
