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
//	curl -b token=TOKEN 'localhost:8080/orders?limit=10'
//
// Its settings (package settings) are arguments -name=value or variables NAME of the environment:
//
//	listen         the address to listen on; localhost:8080 if it is not set
//	provider       the address of the payment provider; localhost:8081 if it is not set
//	provider-scheme
//	               http, or https if the provider speaks TLS; http if it is not set. With https the certificate must
//	               be for the host in provider, and from an authority that the computer trusts
//	provider-key   the secret that the shop sends to the provider, in the field Authorization: Bearer; demo, which
//	               cmd/provider takes, if it is not set. Others can see the arguments of a process, so set the
//	               variable PROVIDER_KEY
//	lifetime       how long a session lasts, in seconds; 43200 (12 hours) if it is not set
//	driver         the database/sql driver; without it, a database in memory
//	dsn            the data source name for the driver
//	table          the table; kv if it is not set
//	numbered       true if the database is PostgreSQL, and its level SERIALIZABLE is to find conflicts
//	postgres       true if the database is PostgreSQL, and the keys of a transaction are to be locked. A server
//	               does not start while others use the table without this setting, and the other way round
//	connections    how many connections to the database may be open; 20 if it is not set
//	drain          on SIGTERM, how long to answer 503 to GET /healthz before the listener closes, such as
//	               10s; 0s if it is not set
//	interval       how long to wait between two searches for orders that the provider has not answered; 10s if it
//	               is not set
//	asking         how many of these orders to ask the provider about at the same time; 8 if it is not set, and with
//	               0 they wait until the client sends the PUT again
//	metrics        the address to answer GET /metrics on, for Prometheus, such as localhost:9464; without it the
//	               program opens no such port. Clients should not be able to reach it
//	requests       true to write a line to standard error for each response. It has the path, which for a login
//	               has the name of the user, and no tokens and no passwords
//
// With a driver the data are in a table of a database/sql database, which must exist and be filled
// (kv/store says how, and what the database has to be). The driver has to be linked in: for PostgreSQL
// build with the tag pgx (pgx.go). Any number of these servers can use one database, if they have the
// same provider and lifetime:
//
//	go build -tags pgx ./cmd/shop
//	./shop -driver=pgx -dsn=postgres://localhost/shop -postgres=true -listen=localhost:8080
//	./shop -driver=pgx -dsn=postgres://localhost/shop -postgres=true -listen=localhost:8082
//
// scripts/demo-shop.sh does this, and kills and restarts a server while it waits for the provider.
//
// If the provider does not answer, or a server is killed in the middle, an order stays placed. Every server looks for
// such orders when it starts, and after each interval, and goes on with them: the client need not ask again.
//
// A load balancer asks GET /healthz whether to send requests to a server. On SIGTERM the server answers
// 503 there, goes on for the time drain, closes its listener, answers the requests that have begun
// to arrive, and ends. Set drain to more than the time in which the load balancer notices the 503. From the signal
// on, the server begins with no more of the orders that wait, and it does not stay for those that it has begun with:
// another server, or the next one, goes on with them.
// scripts/update-shop.sh restarts two servers one after the other in this way, under load.
//
// Wandler/Examples/ShopGuarantees.lean has theorems about every run of these servers.
package main

import (
	"crypto/rand"
	"database/sql"
	"encoding/binary"
	"log"
	"os"
	"os/signal"
	"slices"
	"strconv"
	"strings"
	"syscall"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/examples/shop"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/store"
	"github.com/iasakura/wandler/observe"
	"github.com/iasakura/wandler/secret"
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
	scheme := setting("provider-scheme", "http")
	if scheme != "http" && scheme != "https" {
		fail("provider-scheme is neither http nor https")
		return
	}
	provider := shop.Provider{
		Address: setting("provider", "localhost:8081"),
		TLS:     scheme == "https",
		Key:     setting("provider-key", "demo"),
	}
	lifetime, isNumber := wandler.ParseUint(setting("lifetime", "43200"), 1<<40)
	if !isNumber {
		fail("lifetime is not a number of seconds")
		return
	}
	asking, isNumber := wandler.ParseUint(setting("asking", "8"), 1000)
	if !isNumber {
		fail("asking is not a number of orders, 1000 at most")
		return
	}
	metrics := setting("metrics", "")
	if !observe.Serve(metrics) {
		fail("cannot listen on " + metrics)
		return
	}
	health := wandler.NewHealth()
	s := shop.New(provider, lifetime, newToken, halt, health)
	go func() {
		for health.Serving() {
			s.ResumeAll(asking)
			pause()
		}
	}()
	go func() {
		waitForSignal()
		health.Stop()
		waitForBalancers()
		tcp.CloseListener(l)
	}()
	wandler.Serve(l, s, wandler.Config{Log: recorder()})
}

// recorder returns the function that hears of each response.
func recorder() func(wandler.LogEntry) {
	if setting("requests", "false") == "true" {
		return record
	}
	return observe.Count
}

func record(e wandler.LogEntry) {
	observe.Count(e)
	observe.Print(e)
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

// waitForSignal returns when the program is asked to end. Asked again, the program ends at once.
func waitForSignal() {
	c := make(chan os.Signal, 1)
	signal.Notify(c, os.Interrupt, syscall.SIGTERM)
	<-c
	signal.Stop(c)
}

// drain and interval are the settings drain and interval. Only connect writes them, before main starts the goroutines
// that read them.
var drain, interval time.Duration

// waitForBalancers returns when the load balancers have noticed that the server is about to end.
func waitForBalancers() {
	time.Sleep(drain)
}

// pause returns when it is time to look for orders that wait for the provider again.
func pause() {
	time.Sleep(interval)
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
	names := []string{"listen", "provider", "provider-scheme", "provider-key", "lifetime", "driver", "dsn", "table", "numbered", "postgres",
		"connections", "drain", "interval", "asking", "metrics", "requests"}
	if argument, found := unknown(os.Args[1:], names); found {
		log.Fatalf("%q is not an argument of this program: write -name=value, with a name of %q", argument, names)
	}
	var err error
	drain, err = time.ParseDuration(setting("drain", "0s"))
	if err != nil {
		log.Fatal("drain: ", err)
	}
	interval, err = time.ParseDuration(setting("interval", "10s"))
	if err != nil {
		log.Fatal("interval: ", err)
	}
	if interval <= 0 {
		log.Fatal("interval: it must be more than 0")
	}
	if requests := setting("requests", "false"); requests != "true" && requests != "false" {
		log.Fatalf("requests: %q is neither true nor false", requests)
	}
	// The shop could not send such a key. It is often a line break at the end of a file.
	if strings.ContainsFunc(settings.Get("provider-key"), func(r rune) bool { return r <= ' ' || r > '~' }) {
		log.Fatal("provider-key: it has a space, a line break or another character that no such key has")
	}
	driver := settings.Get("driver")
	if driver == "" {
		m := store.NewMemory()
		for user, tenant := range map[string]string{"alice": "north", "bob": "north", "carol": "south"} {
			m.Set("passwords", user, secret.Hash(user+"-secret"))
			m.Set("tenants", user, tenant)
		}
		kv.Use(m)
		return
	}
	numbered, err := strconv.ParseBool(setting("numbered", "false"))
	if err != nil {
		log.Fatal("numbered: ", err)
	}
	postgres, err := strconv.ParseBool(setting("postgres", "false"))
	if err != nil {
		log.Fatal("postgres: ", err)
	}
	connections, err := strconv.Atoi(setting("connections", "20"))
	if err != nil {
		log.Fatal("connections: ", err)
	}
	table := setting("table", "kv")
	var db *sql.DB
	switch {
	case postgres:
		s, err := store.OpenPostgres(driver, settings.Get("dsn"), table)
		if err != nil {
			log.Fatal(err)
		}
		db = s.DB
		kv.Use(s)
	case numbered:
		s, err := store.OpenSerializable(driver, settings.Get("dsn"), table)
		if err != nil {
			log.Fatal(err)
		}
		db = s.DB
		kv.Use(s)
	default:
		var err error
		if db, err = sql.Open(driver, settings.Get("dsn")); err != nil {
			log.Fatal(err)
		}
		kv.Use(&store.SQL{DB: db, Table: table})
	}
	// Without these, database/sql opens a connection for every transaction that runs, keeps two, and
	// gets errors when the database has no more.
	db.SetMaxOpenConns(connections)
	db.SetMaxIdleConns(connections)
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
