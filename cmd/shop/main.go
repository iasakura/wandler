// Command shop serves the example application of examples/shop, with its data in a database. It has
// orders charged by a payment provider; cmd/provider is one to try it with.
//
// Without a driver the database is in memory. Then alice and bob, of the tenant north, and carol, of the
// tenant south, can log in:
//
//	go run ./cmd/provider &
//	go run ./cmd/shop &
//	curl -i -d alice-secret localhost:8080/login/alice
//	curl -b token=TOKEN -X PUT -d 100 localhost:8080/orders/k1
//	curl -b token=TOKEN localhost:8080/orders/k1
//
// Its settings (package settings) are arguments -name=value or variables NAME of the environment:
//
//	listen         the address to listen on; localhost:8080 if it is not set
//	provider       the address of the payment provider; localhost:8081 if it is not set
//	driver         the database/sql driver; without it, a database in memory
//	dsn            the data source name for the driver
//	table          the table; kv if it is not set
//	numbered       true if parameters are written $1, $2 (PostgreSQL), not ?
//	connections    how many connections to the database may be open; 20 if it is not set
//
// With a driver the data are in a table of a database/sql database, which must exist and be filled
// (kv/store says how, and what the database has to be). The driver has to be linked in: for PostgreSQL
// build with the tag pgx (pgx.go). Any number of these servers can use one database, if they have the
// same provider:
//
//	go build -tags pgx ./cmd/shop
//	./shop -driver=pgx -dsn=postgres://localhost/shop -numbered=true -listen=localhost:8080
//	./shop -driver=pgx -dsn=postgres://localhost/shop -numbered=true -listen=localhost:8082
//
// scripts/demo-shop.sh does this, and kills and restarts a server while it waits for the provider.
//
// Wandler/Examples/ShopGuarantees.lean has theorems about every run of these servers.
package main

import (
	"crypto/rand"
	"database/sql"
	"encoding/binary"
	"log"
	"os"
	"slices"
	"strconv"
	"strings"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/examples/shop"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/store"
	"github.com/iasakura/wandler/settings"
	"github.com/iasakura/wandler/tcp"
)

func main() {
	connect()
	address := setting("listen", "localhost:8080")
	l, ok := tcp.Listen(address)
	if !ok {
		fail("cannot listen on " + address)
		return
	}
	provider := setting("provider", "localhost:8081")
	wandler.Serve(l, shop.New(provider, newToken, halt), wandler.Config{})
}

// setting returns the setting name, or otherwise if it is not set.
func setting(name string, otherwise string) string {
	value := settings.Get(name)
	if value == "" {
		return otherwise
	}
	return value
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

// connect tells package kv which database to use, before any transaction. In the model it does nothing:
// the model has one database, which holds anything when the program starts.
func connect() {
	names := []string{"listen", "provider", "driver", "dsn", "table", "numbered", "connections"}
	if argument, found := unknown(os.Args[1:], names); found {
		log.Fatalf("%q is not an argument of this program: write -name=value, with a name of %q", argument, names)
	}
	driver := settings.Get("driver")
	if driver == "" {
		m := store.NewMemory()
		for user, tenant := range map[string]string{"alice": "north", "bob": "north", "carol": "south"} {
			m.Set("passwords", user, user+"-secret")
			m.Set("tenants", user, tenant)
		}
		kv.Use(m)
		return
	}
	numbered, err := strconv.ParseBool(setting("numbered", "false"))
	if err != nil {
		log.Fatal("numbered: ", err)
	}
	connections, err := strconv.Atoi(setting("connections", "20"))
	if err != nil {
		log.Fatal("connections: ", err)
	}
	db, err := sql.Open(driver, settings.Get("dsn"))
	if err != nil {
		log.Fatal(err)
	}
	// Without these, database/sql opens a connection for every transaction that runs, keeps two, and
	// gets errors when the database has no more.
	db.SetMaxOpenConns(connections)
	db.SetMaxIdleConns(connections)
	kv.Use(&store.SQL{DB: db, Table: setting("table", "kv"), Numbered: numbered})
}

// unknown returns an argument that does not set one of names, if there is one. Package settings would
// pass over it, and the program would run with another database or another provider than was meant.
func unknown(arguments []string, names []string) (string, bool) {
	for _, argument := range arguments {
		name, _, found := strings.Cut(strings.TrimPrefix(strings.TrimPrefix(argument, "-"), "-"), "=")
		if !found || !strings.HasPrefix(argument, "-") || !slices.Contains(names, name) {
			return argument, true
		}
	}
	return "", false
}
