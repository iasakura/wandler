// Command shop serves the example application of examples/shop, with its data in a database. It has
// orders charged by the payment provider on localhost:8081; cmd/provider is one to try it with.
//
// Without -driver the database is in memory. Then alice and bob, of the tenant north, and carol, of the
// tenant south, can log in:
//
//	go run ./cmd/provider &
//	go run ./cmd/shop &
//	curl -i -d alice-secret localhost:8080/login/alice
//	curl -b token=TOKEN -X PUT -d 100 localhost:8080/orders/k1
//	curl -b token=TOKEN localhost:8080/orders/k1
//
// With -driver and -dsn it is a table of a database/sql database, which must exist and be filled
// (kv/store says how, and what the database has to be). The driver has to be linked in: for PostgreSQL
// build with the tag pgx (pgx.go). Any number of these servers can use one database:
//
//	go build -tags pgx ./cmd/shop
//	./shop -driver pgx -dsn postgres://localhost/shop -numbered -listen localhost:8080
//	./shop -driver pgx -dsn postgres://localhost/shop -numbered -listen localhost:8082
//
// scripts/demo-shop.sh does this, and kills and restarts a server while it waits for the provider.
//
// A load balancer asks GET /healthz whether to send requests to a server. On SIGTERM the server answers
// 503 there, goes on for the time of -drain, closes its listener, answers the requests that have begun
// to arrive, and ends. Set -drain to more than the time in which the load balancer notices the 503.
// scripts/update-shop.sh restarts two servers one after the other in this way, under load.
package main

import (
	"crypto/rand"
	"database/sql"
	"encoding/binary"
	"flag"
	"log"
	"os"
	"os/signal"
	"syscall"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/examples/shop"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/store"
	"github.com/iasakura/wandler/tcp"
)

func main() {
	address := connect()
	l, ok := tcp.Listen(address)
	if !ok {
		fail("cannot listen on " + address)
		return
	}
	health := wandler.NewHealth()
	go func() {
		waitForSignal()
		health.Stop()
		waitForBalancers()
		tcp.CloseListener(l)
	}()
	wandler.Serve(l, shop.New("localhost:8081", newToken, halt, health), wandler.Config{})
}

// newToken returns 128 random bits in hexadecimal.
func newToken() string {
	return hex(random()) + hex(random())
}

func hex(n uint64) string {
	const digits = "0123456789abcdef"
	s := ""
	for i := uint64(0); i < 16; i++ {
		s = digits[n%16:n%16+1] + s
		n = n / 16
	}
	return s
}

// The rest is trusted: its model is in Wandler/TrustedCode.

// random returns a random number. In the model it is any number.
func random() uint64 {
	var b [8]byte
	rand.Read(b[:])
	return binary.LittleEndian.Uint64(b[:])
}

// waitForSignal returns when the program is asked to end. Asked again, the program ends at once.
func waitForSignal() {
	c := make(chan os.Signal, 1)
	signal.Notify(c, os.Interrupt, syscall.SIGTERM)
	<-c
	signal.Stop(c)
}

// drain is the flag -drain. Only connect writes it, before main starts the goroutine that reads it.
var drain time.Duration

// waitForBalancers returns when the load balancers have noticed that the server is about to end.
func waitForBalancers() {
	time.Sleep(drain)
}

// fail ends the program with a message.
func fail(message string) {
	log.Fatal(message)
}

// halt ends the program. The server calls it when the database cannot say whether it committed
// a transaction: whoever starts the program again finds out from the database. In the model it
// never returns and does nothing.
func halt() {
	log.Fatal("the database did not say whether it committed: stopping")
}

// connect reads the flags. It chooses the database of package kv, and returns the address to listen
// on. In the model it does nothing and returns any string: the model has one database, which holds
// anything when the program starts.
func connect() string {
	listen := flag.String("listen", "localhost:8080", "the address to listen on")
	driver := flag.String("driver", "", "the database/sql driver; without it, a database in memory")
	dsn := flag.String("dsn", "", "the data source name for the driver")
	table := flag.String("table", "kv", "the table")
	numbered := flag.Bool("numbered", false, "parameters are written $1, $2 (PostgreSQL), not ?")
	connections := flag.Int("connections", 20, "how many connections to the database may be open")
	flag.DurationVar(&drain, "drain", 0, "on SIGTERM, how long to answer 503 to GET /healthz before the listener closes")
	flag.Parse()
	if *driver == "" {
		m := store.NewMemory()
		for user, tenant := range map[string]string{"alice": "north", "bob": "north", "carol": "south"} {
			m.Set("passwords", user, user+"-secret")
			m.Set("tenants", user, tenant)
		}
		kv.Use(m)
		return *listen
	}
	db, err := sql.Open(*driver, *dsn)
	if err != nil {
		log.Fatal(err)
	}
	// Without these, database/sql opens a connection for every transaction that runs, keeps two, and
	// gets errors when the database has no more.
	db.SetMaxOpenConns(*connections)
	db.SetMaxIdleConns(*connections)
	kv.Use(&store.SQL{DB: db, Table: *table, Numbered: *numbered})
	return *listen
}
