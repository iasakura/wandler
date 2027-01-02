// Command booking serves the example application of examples/booking, with its data in a database.
//
// Without flags it listens on localhost:8080 and the database is in memory:
//
//	go run ./cmd/booking &
//	curl -X PUT -H 'Content-Type: application/json' \
//		-d '{"start": 900, "end": 1000, "name": "Anna", "secret": "0123456789abcdef"}' \
//		localhost:8080/rooms/blue/bookings/b1
//	curl 'localhost:8080/rooms/blue/bookings?limit=10'
//	curl -X DELETE -H 'Content-Type: application/json' -d '{"secret": "0123456789abcdef"}' \
//		localhost:8080/rooms/blue/bookings/b1
//
// With -driver and -dsn it is a table of a database/sql database, which must exist and may be empty (kv/store says how,
// and what the database has to be). The driver has to be linked in: for PostgreSQL build with the tag pgx (pgx.go). Any
// number of these servers can use one database:
//
//	go build -tags pgx ./cmd/booking
//	./booking -driver pgx -dsn postgres://localhost/booking -postgres -listen localhost:8080
//	./booking -driver pgx -dsn postgres://localhost/booking -postgres -listen localhost:8082
//
// On SIGTERM the server answers 503 to GET /health, goes on for the time -drain, closes its listener, answers the
// requests that have begun to arrive, and ends.
//
// Wandler/Examples/BookingGuarantees.lean has theorems about every run of these servers.
package main

import (
	"database/sql"
	"flag"
	"log"
	"os"
	"os/signal"
	"syscall"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/examples/booking"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/store"
	"github.com/iasakura/wandler/tcp"
)

func main() {
	address := configure()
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
	wandler.Serve(l, booking.New(halt, health), wandler.Config{})
}

// The rest is trusted: its model is in Wandler/TrustedCode.

// waitForSignal returns when the program is asked to end. Asked again, the program ends at once.
func waitForSignal() {
	c := make(chan os.Signal, 1)
	signal.Notify(c, os.Interrupt, syscall.SIGTERM)
	<-c
	signal.Stop(c)
}

// drain is the flag -drain. Only configure writes it, before main starts the goroutine that reads it.
var drain time.Duration

// waitForBalancers returns when the load balancers have noticed that the server is about to end.
func waitForBalancers() {
	time.Sleep(drain)
}

// fail ends the program with a message.
func fail(message string) {
	log.Fatal(message)
}

// halt ends the program. The server calls it when the database cannot say whether it made or cancelled a booking:
// whoever starts the program again finds out from the database. In the model it never returns and does nothing.
func halt() {
	log.Fatal("the database did not say whether it committed: stopping")
}

// configure reads the flags. It chooses the database of package kv, before any transaction, and returns the address
// to listen on. In the model it returns any string: the model has one database, which is empty when the program first
// starts.
func configure() string {
	listen := flag.String("listen", "localhost:8080", "the address to listen on")
	flag.DurationVar(&drain, "drain", 0, "how long to answer 503 to GET /health before the listener closes")
	driver := flag.String("driver", "", "the database/sql driver; without it, a database in memory")
	dsn := flag.String("dsn", "", "the data source name for the driver")
	table := flag.String("table", "kv", "the table")
	postgres := flag.Bool("postgres", false, "the database is PostgreSQL: lock the keys of a transaction. "+
		"Servers that use one table must all have this flag, or none")
	connections := flag.Int("connections", 20, "how many connections to the database may be open")
	flag.Parse()
	if flag.NArg() != 0 {
		log.Fatalf("%q is not a flag", flag.Arg(0))
	}
	if *driver == "" {
		kv.Use(store.NewMemory())
		return *listen
	}
	var db *sql.DB
	if *postgres {
		s, err := store.OpenPostgres(*driver, *dsn, *table)
		if err != nil {
			log.Fatal(err)
		}
		db = s.DB
		kv.Use(s)
	} else {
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
	return *listen
}
