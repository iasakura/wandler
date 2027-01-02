// Command shopload sends requests to servers of examples/shop, as fast as they answer, and prints how fast that is. It
// was made to compare cmd/shop with internal/plainshop:
//
//	shopload -what=get|list|put|login -clients=16 -time=3s -nodes=localhost:8080,localhost:8082 \
//		-shop=PID,PID -postgres=PID
//
// prints one line, with these columns:
//
//	requests per second, the time in which half of the requests and 99 of 100 were answered (ms),
//	the CPU time of the servers and of PostgreSQL for one request (µs), the load average of the computer, errors
//
// Each client has a connection of its own to one of the nodes, and sends a request when the last one is
// answered. Client I is the user uN with the token tokenN, where N is I modulo 100: these sessions must be in the
// database, with the orders o0 to o999 of each user's tenant.
//
// With -proxy=ADDRESS -to=ADDRESS it stands between servers and PostgreSQL instead, and counts the round trips: how
// many times PostgreSQL says that it is ready for more. Each connection to the address -count gets the number. With
// -delay each round trip takes longer, as over a network.
package main

import (
	"bufio"
	"bytes"
	"encoding/binary"
	"flag"
	"fmt"
	"io"
	"log"
	"math/rand/v2"
	"net"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

func main() {
	what := flag.String("what", "get", "the requests: get, list, put or login")
	clients := flag.Int("clients", 16, "how many clients")
	duration := flag.Duration("time", 3*time.Second, "how long to measure")
	requests := flag.Int64("requests", 0, "end after so many requests, if it is not 0")
	nodes := flag.String("nodes", "localhost:8080", "the servers")
	shops := flag.String("shop", "", "the process IDs of the servers")
	postgres := flag.String("postgres", "", "the process ID of PostgreSQL")
	proxy := flag.String("proxy", "", "stand between servers and PostgreSQL: the address to listen on")
	to := flag.String("to", "", "with -proxy, the address of PostgreSQL")
	count := flag.String("count", "", "with -proxy, the address that tells the count")
	delay := flag.Duration("delay", 0, "with -proxy, how much longer a round trip takes")
	flag.Parse()
	if *proxy != "" {
		log.Fatal(between(*proxy, *to, *count, *delay))
	}
	makeRequest, known := kinds[*what]
	if !known {
		log.Fatalf("-what=%s", *what)
	}
	addresses := strings.Split(*nodes, ",")
	var shopIDs []string
	if *shops != "" {
		shopIDs = strings.Split(*shops, ",")
	}

	// Names of orders that no other run has.
	run := strconv.FormatInt(time.Now().UnixNano(), 36)
	var next, sent atomic.Int64
	var isOver atomic.Bool
	times := make([][]time.Duration, *clients)
	errors := make([]int, *clients)
	var ready, done sync.WaitGroup
	start := make(chan struct{})
	for i := range *clients {
		ready.Add(1)
		done.Add(1)
		go func() {
			defer done.Done()
			c := dial(addresses[i%len(addresses)])
			c.do(makeRequest(i, run, 0)) // the first one may open connections
			ready.Done()
			<-start
			for !isOver.Load() {
				if *requests != 0 && sent.Add(1) > *requests {
					return
				}
				request := makeRequest(i, run, next.Add(1))
				begin := time.Now()
				if !c.do(request) {
					errors[i]++
				}
				times[i] = append(times[i], time.Since(begin))
			}
		}()
	}
	ready.Wait()
	shopBefore, postgresBefore := ticks(shopIDs), ticksBelow(*postgres)
	begin := time.Now()
	close(start)
	if *requests == 0 {
		time.Sleep(*duration)
		isOver.Store(true)
	}
	done.Wait()
	elapsed := time.Since(begin)
	shopAfter, postgresAfter := ticks(shopIDs), ticksBelow(*postgres)

	var all []time.Duration
	failed := 0
	for i := range *clients {
		all = append(all, times[i]...)
		failed += errors[i]
	}
	slices.Sort(all)
	ms := func(d time.Duration) float64 { return d.Seconds() * 1000 }
	load, _ := os.ReadFile("/proc/loadavg")
	each := func(n int64) float64 { return float64(n) * 10000 / float64(len(all)) } // a tick is 10 ms
	fmt.Printf("%.0f\t%.2f\t%.2f\t%.0f\t%.0f\t%s\t%d\n", float64(len(all))/elapsed.Seconds(), ms(all[len(all)/2]),
		ms(all[len(all)*99/100]), each(shopAfter-shopBefore), each(postgresAfter-postgresBefore),
		strings.Fields(string(load))[0], failed)
}

// kinds makes request number n of client i.
var kinds = map[string]func(i int, run string, n int64) []byte{
	"get": func(i int, _ string, _ int64) []byte {
		return fmt.Appendf(nil, "GET /orders/o%d HTTP/1.1\r\nHost: shop\r\nCookie: token=token%d\r\n\r\n", rand.IntN(1000), i%100)
	},
	"list": func(i int, _ string, _ int64) []byte {
		return fmt.Appendf(nil, "GET /orders?after=o%d HTTP/1.1\r\nHost: shop\r\nCookie: token=token%d\r\n\r\n", rand.IntN(800), i%100)
	},
	"put": func(i int, run string, n int64) []byte {
		return fmt.Appendf(nil, "PUT /orders/%s-%d-%d HTTP/1.1\r\nHost: shop\r\nCookie: token=token%d\r\nContent-Length: 3\r\n\r\n100",
			run, i, n, i%100)
	},
	"login": func(i int, _ string, _ int64) []byte {
		return fmt.Appendf(nil, "POST /login/u%d HTTP/1.1\r\nHost: shop\r\nContent-Length: 8\r\n\r\npassword", i%100)
	},
}

// A client is a connection to a server.
type client struct {
	conn net.Conn
	in   *bufio.Reader
}

func dial(address string) *client {
	conn, err := net.Dial("tcp", address)
	if err != nil {
		log.Fatal(err)
	}
	return &client{conn, bufio.NewReaderSize(conn, 16<<10)}
}

// do sends request, reads the response, and says whether its status is 200.
func (c *client) do(request []byte) bool {
	if _, err := c.conn.Write(request); err != nil {
		log.Fatal(err)
	}
	status, length, isChunked := "", 0, false
	for {
		line, err := c.in.ReadSlice('\n')
		if err != nil {
			log.Fatal(err)
		}
		line = bytes.TrimRight(line, "\r\n")
		if len(line) == 0 {
			break
		}
		if status == "" {
			status = string(line[9:12])
			continue
		}
		name, value, _ := bytes.Cut(line, []byte(":"))
		if bytes.EqualFold(name, []byte("Content-Length")) {
			length, _ = strconv.Atoi(string(bytes.TrimSpace(value)))
		}
		if bytes.EqualFold(name, []byte("Transfer-Encoding")) {
			isChunked = true
		}
	}
	for isChunked {
		line, err := c.in.ReadSlice('\n')
		if err != nil {
			log.Fatal(err)
		}
		size, err := strconv.ParseInt(string(bytes.TrimRight(line, "\r\n")), 16, 64)
		if err != nil {
			log.Fatal(err)
		}
		c.in.Discard(int(size) + 2)
		isChunked = size != 0
	}
	if _, err := c.in.Discard(length); err != nil {
		log.Fatal(err)
	}
	return status == "200"
}

// ticks returns the CPU time that processes have used, in hundredths of a second.
func ticks(ids []string) int64 {
	sum := int64(0)
	for _, id := range ids {
		_, fields := stat(id)
		for _, field := range fields[11:15] { // utime, stime, and those of children that have ended
			n, _ := strconv.ParseInt(field, 10, 64)
			sum += n
		}
	}
	return sum
}

// ticksBelow is ticks of a process and its children.
func ticksBelow(id string) int64 {
	if id == "" {
		return 0
	}
	ids := []string{id}
	paths, _ := filepath.Glob("/proc/[0-9]*")
	for _, path := range paths {
		if child, fields := stat(filepath.Base(path)); fields != nil && fields[1] == id {
			ids = append(ids, child)
		}
	}
	return ticks(ids)
}

// stat returns id and what /proc/ID/stat has after the name of the program: the state, the parent and so on.
func stat(id string) (string, []string) {
	text, err := os.ReadFile("/proc/" + id + "/stat")
	if err != nil {
		return id, nil
	}
	return id, strings.Fields(string(text[bytes.LastIndexByte(text, ')')+1:]))
}

// between passes everything on between servers and PostgreSQL, and counts the round trips.
func between(address, to, count string, delay time.Duration) error {
	l, err := net.Listen("tcp", address)
	if err != nil {
		return err
	}
	tell, err := net.Listen("tcp", count)
	if err != nil {
		return err
	}
	var trips atomic.Int64
	go func() {
		for {
			conn, err := tell.Accept()
			if err != nil {
				log.Fatal(err)
			}
			fmt.Fprintln(conn, trips.Load())
			conn.Close()
		}
	}()
	for {
		shop, err := l.Accept()
		if err != nil {
			return err
		}
		postgres, err := net.Dial("tcp", to)
		if err != nil {
			return err
		}
		go func() {
			io.Copy(postgres, shop)
			postgres.Close()
		}()
		go func() {
			defer shop.Close()
			// A message of PostgreSQL is a letter, and a length that counts itself. Z is ReadyForQuery.
			in, out := bufio.NewReaderSize(postgres, 64<<10), bufio.NewWriterSize(shop, 64<<10)
			for {
				head := make([]byte, 5)
				if _, err := io.ReadFull(in, head); err != nil {
					return
				}
				if head[0] == 'Z' {
					trips.Add(1)
				}
				out.Write(head)
				if _, err := io.CopyN(out, in, int64(binary.BigEndian.Uint32(head[1:]))-4); err != nil {
					return
				}
				if in.Buffered() > 0 {
					continue
				}
				if head[0] == 'Z' {
					time.Sleep(delay)
				}
				if out.Flush() != nil {
					return
				}
			}
		}()
	}
}
