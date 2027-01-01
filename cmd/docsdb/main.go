// Command docsdb serves the example application of examples/docsdb on localhost:8080, with its
// data in a database.
//
// Without flags the database is in memory, and alice may read the document "plan":
//
//	curl -i -d a-secret localhost:8080/login/alice
//	curl -b token=TOKEN localhost:8080/docs/plan
//
// With -driver and -dsn it is a table of a database/sql database, which must exist and be filled
// (kv/store says how, and what the database has to be). The driver has to be linked in: add a
// file that imports it to this package. For PostgreSQL with pgx:
//
//	docsdb -driver pgx -dsn postgres://localhost/docs -numbered
//
// Ctrl-C or SIGTERM ends the program after the requests that have begun to arrive are answered.
//
// Wandler/Examples/DocsDbServer.lean has theorems about every run of this program, whatever the
// database holds when it starts. Wandler/Examples/DocsDbNodes.lean has the same theorems about
// several processes of it that use one database, which a database in memory is not.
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

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/examples/docsdb"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/store"
	"github.com/iasakura/wandler/tcp"
)

func main() {
	connect()
	l, ok := tcp.Listen("localhost:8080")
	if !ok {
		fail("cannot listen on localhost:8080")
		return
	}
	go func() {
		waitForSignal()
		tcp.CloseListener(l)
	}()
	wandler.Serve(l, docsdb.New(newToken, halt), wandler.Config{})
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

// connect chooses the database of package kv from the flags. In the model it does nothing: the
// model has one database, which holds anything when the program starts.
func connect() {
	driver := flag.String("driver", "", "the database/sql driver; without it, a database in memory")
	dsn := flag.String("dsn", "", "the data source name for the driver")
	table := flag.String("table", "kv", "the table")
	numbered := flag.Bool("numbered", false, "parameters are written $1, $2 (PostgreSQL), not ?")
	flag.Parse()
	if *driver == "" {
		m := store.NewMemory()
		m.Set("passwords", "alice", "a-secret")
		m.Set("passwords", "bob", "b-secret")
		m.Set("contents", "plan", "The plan is secret.\n")
		m.Set("readers/plan", "alice", "")
		kv.Use(m)
		return
	}
	db, err := sql.Open(*driver, *dsn)
	if err != nil {
		log.Fatal(err)
	}
	kv.Use(&store.SQL{DB: db, Table: *table, Numbered: *numbered})
}
