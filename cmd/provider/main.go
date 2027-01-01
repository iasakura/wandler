// Command provider stands in for the payment provider of cmd/shop, on localhost:8081. It charges
// nobody. It is for demonstrations and tests, and nothing is proved about it.
//
// It gets one line on each connection, "charge TENANT KEY AMOUNT", and answers "paid" or "declined". It
// decides once about each order, which is a tenant and a key, and answers the same whenever it is asked
// again. So an order is charged at most once. The last two digits of the amount choose what happens:
//
//	01    declined
//	02    charged, but the connection closes without an answer the first time
//	03    not charged, and no answer, the first time; later as any other amount
//	04    charged, and the answer comes after -delay the first time
//	other paid
//
// With -record it writes a line to a file each time that it is asked and each time that it charges:
//
//	asked TENANT KEY AMOUNT
//	charged TENANT KEY AMOUNT
//
// An order that is sent with another amount than the first time gets the answer "error", and a line
// "mismatch TENANT KEY AMOUNT" in the record.
package main

import (
	"bufio"
	"flag"
	"fmt"
	"io"
	"log"
	"net"
	"os"
	"strings"
	"sync"
	"time"
)

// An order is what the provider knows of an order that it has been asked about.
type order struct {
	amount string
	answer string // "" if it has not decided
}

type provider struct {
	delay  time.Duration
	record io.Writer

	mu     sync.Mutex
	orders map[[2]string]*order // by tenant and key
}

func (p *provider) note(format string, args ...any) {
	if _, err := fmt.Fprintf(p.record, format+"\n", args...); err != nil {
		log.Fatal(err)
	}
}

// decide returns the answer to a message and how long to wait with it. The answer "" is none.
func (p *provider) decide(line string) (string, time.Duration) {
	words := strings.Split(strings.TrimSuffix(line, "\n"), " ")
	if len(words) != 4 || words[0] != "charge" {
		return "error\n", 0
	}
	id, amount := [2]string{words[1], words[2]}, words[3]
	p.mu.Lock()
	defer p.mu.Unlock()
	p.note("asked %s %s %s", id[0], id[1], amount)
	o, known := p.orders[id]
	if !known {
		o = &order{amount: amount}
		p.orders[id] = o
	}
	if o.amount != amount {
		p.note("mismatch %s %s %s", id[0], id[1], amount)
		return "error\n", 0
	}
	if o.answer != "" {
		return o.answer, 0
	}
	if !known && strings.HasSuffix(amount, "03") {
		return "", 0
	}
	if strings.HasSuffix(amount, "01") {
		o.answer = "declined\n"
		return o.answer, 0
	}
	o.answer = "paid\n"
	p.note("charged %s %s %s", id[0], id[1], amount)
	switch {
	case strings.HasSuffix(amount, "02"):
		return "", 0
	case strings.HasSuffix(amount, "04"):
		return o.answer, p.delay
	}
	return o.answer, 0
}

func (p *provider) serve(c net.Conn) {
	defer c.Close()
	c.SetDeadline(time.Now().Add(time.Minute))
	line, err := bufio.NewReader(io.LimitReader(c, 1000)).ReadString('\n')
	if err != nil {
		return
	}
	answer, delay := p.decide(line)
	time.Sleep(delay)
	io.WriteString(c, answer)
}

func main() {
	address := flag.String("listen", "localhost:8081", "the address to listen on")
	delay := flag.Duration("delay", 3*time.Second, "how long an answer that is late takes")
	path := flag.String("record", "", "the file for the record")
	flag.Parse()
	p := &provider{delay: *delay, record: io.Discard, orders: map[[2]string]*order{}}
	if *path != "" {
		f, err := os.OpenFile(*path, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o644)
		if err != nil {
			log.Fatal(err)
		}
		p.record = f
	}
	l, err := net.Listen("tcp", *address)
	if err != nil {
		log.Fatal(err)
	}
	for {
		c, err := l.Accept()
		if err != nil {
			log.Fatal(err)
		}
		go p.serve(c)
	}
}
