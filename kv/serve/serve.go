// Package serve has the main function of a program that serves an application whose data is all in a database of
// package kv. Any number of such processes can use one database, and each can be killed at any time.
//
//	func main() {
//		serve.Run(ledger.New, nil)
//	}
//
// The program has these flags. Without any, it listens on localhost:8080 and the database is in memory.
//
//	-listen ADDRESS     the address to listen on
//	-drain TIME         how long to answer 503 to GET /health before the listener closes
//	-driver, -dsn       a database/sql database (kv/store says what it has to be), with the table -table
//	-postgres           the database is PostgreSQL
//	-connections N      how many connections to the database may be open
//
// The driver has to be linked in: for PostgreSQL build with the tag pgx (pgx.go), and use -driver pgx.
//
// On SIGTERM the program answers 503 to GET /health, goes on for the time -drain, closes its listener, answers the
// requests that have begun to arrive, and ends.
//
// Run is verified: Wandler/Proof/KvServe.lean has what it does. The functions that it calls here are trusted: their
// model is in Wandler/TrustedCode.
package serve

import (
	"database/sql"
	"flag"
	"log"
	"os"
	"os/signal"
	"syscall"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/store"
	"github.com/iasakura/wandler/tcp"
)

// A Row is a row of the database.
type Row struct {
	Table string
	Key   string
	Value string
}

// Run serves the handler that newMux makes, until the program is asked to end. Only main calls it, and once.
//
// newMux gets two arguments. stop ends the process: the handler calls it when the database cannot say whether it
// committed a transaction (see package kv/retry). health is for the handler of GET /health (json.RespondHealth).
//
// first has the rows that the database in memory begins with. Another database is used as it is.
func Run(newMux func(stop func(), health *wandler.Health) *wandler.Mux, first []Row) {
	address := configure(first)
	l, ok := tcp.Listen(address)
	if !ok {
		Fail("cannot listen on " + address)
		return
	}
	health := wandler.NewHealth()
	go func() {
		waitForSignal()
		health.Stop()
		waitForBalancers()
		tcp.CloseListener(l)
	}()
	wandler.Serve(l, newMux(halt, health), wandler.Config{})
}

// The rest is trusted.

// waitForSignal returns when the program is asked to end. Asked again, the program ends at once.
func waitForSignal() {
	c := make(chan os.Signal, 1)
	signal.Notify(c, os.Interrupt, syscall.SIGTERM)
	<-c
	signal.Stop(c)
}

// drain is the flag -drain. Only configure writes it, before Run starts the goroutine that reads it.
var drain time.Duration

// waitForBalancers returns when the load balancers have noticed that the server is about to end.
func waitForBalancers() {
	time.Sleep(drain)
}

// Fail ends the program with a message. It is for main too, for example if a setting is not as it has to be.
func Fail(message string) {
	log.Fatal(message)
}

// halt ends the program. The handlers call it when the database cannot say whether it committed: whoever starts the
// program again finds out from the database. In the model it never returns and does nothing.
func halt() {
	log.Fatal("the database did not say whether it committed: stopping")
}

// configure reads the flags. It chooses the database of package kv, before any transaction, and returns the address
// to listen on. In the model it returns any string: the model has one database, and a theorem about the program says
// what it has when the program first starts.
func configure(first []Row) string {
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
		m := store.NewMemory()
		for _, row := range first {
			m.Set(row.Table, row.Key, row.Value)
		}
		kv.Use(m)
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
