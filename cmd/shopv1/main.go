// Command shopv1 is the first version of cmd/shop, without package settings. Its payment provider is
// always on localhost:8081, without TLS and with the key "demo", and a session always lasts 12 hours. It is
// kept as an example of an update: a service that runs it can be updated to cmd/shop one process at a time,
// while the other processes go on, and the theorems of Wandler/Examples/ShopGuarantees.lean hold all the time.
// Wandler/Examples/ShopNodes.lean says which processes may run together. This one does not look for orders that
// wait for the provider; the processes of cmd/shop do that for its orders too.
//
//	go build -tags pgx ./cmd/shopv1
//	./shopv1 -driver pgx -dsn postgres://localhost/shop -postgres -listen localhost:8080
//
// Its flags are some of the settings of cmd/shop, which says what they mean.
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
	"github.com/iasakura/wandler/observe"
	"github.com/iasakura/wandler/secret"
	"github.com/iasakura/wandler/tcp"
)

func main() {
	address, metrics := connect()
	l, ok := tcp.Listen(address)
	if !ok {
		fail("cannot listen on " + address)
		return
	}
	if !observe.Serve(metrics) {
		fail("cannot listen on " + metrics)
		return
	}
	health := wandler.NewHealth()
	go func() {
		waitForSignal()
		health.Stop()
		waitForBalancers()
		tcp.CloseListener(l)
	}()
	provider := shop.Provider{Address: "localhost:8081", Key: "demo"}
	wandler.Serve(l, shop.New(provider, 43200, newToken, halt, health), wandler.Config{Log: observe.Count})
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
// on and that for metrics. In the model it does nothing and returns any two strings: the model has one database,
// which holds anything when the program starts.
func connect() (string, string) {
	listen := flag.String("listen", "localhost:8080", "the address to listen on")
	driver := flag.String("driver", "", "the database/sql driver; without it, a database in memory")
	dsn := flag.String("dsn", "", "the data source name for the driver")
	table := flag.String("table", "kv", "the table")
	numbered := flag.Bool("numbered", false, "the database is PostgreSQL: its level SERIALIZABLE finds conflicts")
	postgres := flag.Bool("postgres", false, "the database is PostgreSQL: lock the keys of a transaction. "+
		"Servers that use one table must all have this flag, or none")
	connections := flag.Int("connections", 20, "how many connections to the database may be open")
	metrics := flag.String("metrics", "", "the address to answer GET /metrics on; without it, no such port")
	flag.DurationVar(&drain, "drain", 0, "on SIGTERM, how long to answer 503 to GET /healthz before the listener closes")
	flag.Parse()
	if *driver == "" {
		m := store.NewMemory()
		for user, tenant := range map[string]string{"alice": "north", "bob": "north", "carol": "south"} {
			m.Set("passwords", user, secret.Hash(user+"-secret"))
			m.Set("tenants", user, tenant)
		}
		kv.Use(m)
		return *listen, *metrics
	}
	var db *sql.DB
	switch {
	case *postgres:
		s, err := store.OpenPostgres(*driver, *dsn, *table)
		if err != nil {
			log.Fatal(err)
		}
		db = s.DB
		kv.Use(s)
	case *numbered:
		s, err := store.OpenSerializable(*driver, *dsn, *table)
		if err != nil {
			log.Fatal(err)
		}
		db = s.DB
		kv.Use(s)
	default:
		var err error
		if db, err = sql.Open(*driver, *dsn); err != nil {
			log.Fatal(err)
		}
		kv.Use(&store.SQL{DB: db, Table: *table})
	}
	// Without these, database/sql opens a connection for every transaction that runs, keeps two, and
	// gets errors when the database has no more.
	db.SetMaxOpenConns(*connections)
	db.SetMaxIdleConns(*connections)
	return *listen, *metrics
}
