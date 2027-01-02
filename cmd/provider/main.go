// Command provider stands in for the payment provider of cmd/shop, on localhost:8081. It charges
// nobody. It is for demonstrations and tests, and nothing is proved about it. It uses the HTTP of Go's
// library, not that of Wandler.
//
// Its API is the one that the type Provider of examples/shop describes:
//
//	curl -i -X PUT -H 'Authorization: Bearer demo' -d '{"amount":"100"}' localhost:8081/charges/north/k1
//
// The answer is {"id":"ch_1","amount":"100","state":"paid"}, with another id for each order.
//
// It decides once about each order, which is a tenant and a key, and answers the same whenever it is asked
// again. So an order is charged at most once. The status is 201 when it decides, and 200 after that. The last two
// digits of the amount choose what happens:
//
//	01    declined
//	02    charged, but the first response is cut off in the middle
//	03    not charged, and 503, the first time; later as any other amount
//	04    charged, and the response comes after -delay the first time
//	05    charged, but the first time the connection closes without a response
//	other paid
//
// With -record it writes a line to a file each time that it is asked and each time that it charges:
//
//	asked TENANT KEY AMOUNT
//	charged TENANT KEY AMOUNT
//
// TENANT is as in the path, so that it has no spaces.
//
// An order that is sent with another amount than the first time gets a 409, and a line
// "mismatch TENANT KEY AMOUNT" in the record. A request without the key of -key gets a 401.
//
// With -certificate and -private-key, which name two PEM files, it speaks HTTPS.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"log"
	"net/http"
	"net/url"
	"os"
	"strings"
	"sync"
	"time"
)

// An order is what the provider knows of an order that it has been asked about.
type order struct {
	id     string
	amount string
	state  string // "" if it has not decided
}

type provider struct {
	key    string
	delay  time.Duration
	record io.Writer

	mu     sync.Mutex
	orders map[[2]string]*order // by tenant and key
}

// An answer is what the provider does with a request.
type answer struct {
	status int
	id     string        // that of the order
	state  string        // that of the charge, or "" if the status is an error
	delay  time.Duration // before the response
	lost   string        // "cut" if the response is cut off, "all" if there is none, and "" if it arrives
}

func (p *provider) note(format string, args ...any) {
	if _, err := fmt.Fprintf(p.record, format+"\n", args...); err != nil {
		log.Fatal(err)
	}
}

// decide returns the answer to a request to charge the order key of tenant with amount.
func (p *provider) decide(tenant, key, amount string) answer {
	p.mu.Lock()
	defer p.mu.Unlock()
	p.note("asked %s %s %s", url.PathEscape(tenant), key, amount)
	o, known := p.orders[[2]string{tenant, key}]
	if !known {
		o = &order{id: fmt.Sprint("ch_", len(p.orders)+1), amount: amount}
		p.orders[[2]string{tenant, key}] = o
	}
	if o.amount != amount {
		p.note("mismatch %s %s %s", url.PathEscape(tenant), key, amount)
		return answer{status: http.StatusConflict}
	}
	if o.state != "" {
		return answer{status: http.StatusOK, id: o.id, state: o.state}
	}
	if !known && strings.HasSuffix(amount, "03") {
		return answer{status: http.StatusServiceUnavailable}
	}
	if strings.HasSuffix(amount, "01") {
		o.state = "declined"
		return answer{status: http.StatusCreated, id: o.id, state: o.state}
	}
	o.state = "paid"
	p.note("charged %s %s %s", url.PathEscape(tenant), key, amount)
	a := answer{status: http.StatusCreated, id: o.id, state: o.state}
	switch {
	case strings.HasSuffix(amount, "02"):
		a.lost = "cut"
	case strings.HasSuffix(amount, "04"):
		a.delay = p.delay
	case strings.HasSuffix(amount, "05"):
		a.lost = "all"
	}
	return a
}

func (p *provider) charge(w http.ResponseWriter, r *http.Request) {
	if r.Header.Get("Authorization") != "Bearer "+p.key {
		http.Error(w, `{"error":"the key is wrong"}`, http.StatusUnauthorized)
		return
	}
	var order struct{ Amount string }
	if err := json.NewDecoder(io.LimitReader(r.Body, 1000)).Decode(&order); err != nil || order.Amount == "" {
		http.Error(w, `{"error":"there is no amount"}`, http.StatusBadRequest)
		return
	}
	a := p.decide(r.PathValue("tenant"), r.PathValue("key"), order.Amount)
	time.Sleep(a.delay)
	if a.lost == "all" {
		panic(http.ErrAbortHandler)
	}
	if a.state == "" {
		http.Error(w, fmt.Sprintf(`{"error":%q}`, http.StatusText(a.status)), a.status)
		return
	}
	body, err := json.Marshal(struct {
		ID     string `json:"id"`
		Amount string `json:"amount"`
		State  string `json:"state"`
	}{a.id, order.Amount, a.state})
	if err != nil {
		log.Fatal(err)
	}
	w.Header().Set("Content-Type", "application/json")
	w.Header().Set("Content-Length", fmt.Sprint(len(body)))
	w.WriteHeader(a.status)
	if a.lost == "cut" {
		w.Write(body[:len(body)/2])
		http.NewResponseController(w).Flush()
		panic(http.ErrAbortHandler)
	}
	w.Write(body)
}

// handler returns the handler for the requests of shops.
func (p *provider) handler() http.Handler {
	mux := http.NewServeMux()
	mux.HandleFunc("PUT /charges/{tenant}/{key}", p.charge)
	return mux
}

func main() {
	address := flag.String("listen", "localhost:8081", "the address to listen on")
	key := flag.String("key", "demo", "the secret that the shop has to send")
	delay := flag.Duration("delay", 3*time.Second, "how long an answer that is late takes")
	path := flag.String("record", "", "the file for the record")
	certificate := flag.String("certificate", "", "the file with the certificate, for HTTPS")
	privateKey := flag.String("private-key", "", "the file with its private key")
	flag.Parse()
	p := &provider{key: *key, delay: *delay, record: io.Discard, orders: map[[2]string]*order{}}
	if *path != "" {
		f, err := os.OpenFile(*path, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o644)
		if err != nil {
			log.Fatal(err)
		}
		p.record = f
	}
	if *certificate != "" {
		log.Fatal(http.ListenAndServeTLS(*address, *certificate, *privateKey, p.handler()))
	}
	log.Fatal(http.ListenAndServe(*address, p.handler()))
}
