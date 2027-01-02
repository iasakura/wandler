// Command relay serves the example application of examples/relay, with its data in a database. It delivers its
// items to another server.
//
// Without flags it listens on localhost:8080 and the database is in memory:
//
//	go run ./cmd/relay &
//	curl -X PUT -H 'Content-Type: application/json' -d '{"value": "red"}' localhost:8080/items/a
//	curl localhost:8080/items/a
//
// It has three settings (package settings). Set them in the environment, because package kv/serve reads the flags:
//
//	TARGET     the address of the server to deliver to; localhost:8081 if it is not set
//	INTERVAL   how many seconds to wait, 1 to 86400, before the items that are not delivered are tried again; 10 if
//	           it is not set. While the other server takes nothing, the wait gets longer, up to 8 times this
//	DELIVERIES how many of these items to try at the same time, 1 to 1000; 8 if it is not set. Requests begin as
//	           many others at most
//
// For example:
//
//	TARGET=hooks.example:80 INTERVAL=60 go run ./cmd/relay
//
// With -driver and -dsn the database is a table of a database/sql database, which must exist and may be empty
// (kv/store says how, and what the database has to be). The driver has to be linked in: for PostgreSQL build with
// the tag pgx. Any number of these servers can use one database:
//
//	go build -tags pgx ./cmd/relay
//	./relay -driver pgx -dsn postgres://localhost/relay -postgres -listen localhost:8080
//	./relay -driver pgx -dsn postgres://localhost/relay -postgres -listen localhost:8082
//
// Package kv/serve has all flags, and how the server ends.
//
// Wandler/Examples/RelayGuarantees.lean has theorems about every run of these servers.
package main

import (
	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/examples/relay"
	"github.com/iasakura/wandler/kv/serve"
	"github.com/iasakura/wandler/settings"
)

func main() {
	target := settings.Get("target")
	if target == "" {
		target = "localhost:8081"
	}
	interval, ok := number("interval", 10, 86400)
	if !ok {
		serve.Fail("INTERVAL is not a number of seconds, 1 to 86400")
		return
	}
	deliveries, ok := number("deliveries", 8, 1000)
	if !ok {
		serve.Fail("DELIVERIES is not a number of deliveries, 1 to 1000")
		return
	}
	serve.Run(func(stop func(), health *wandler.Health) *wandler.Mux {
		return relay.New(target, interval, deliveries, stop, health)
	}, nil)
}

// number returns the number that the setting name has, or otherwise if it is not set. It returns false if the setting
// is not a number from 1 to most.
func number(name string, otherwise uint64, most uint64) (uint64, bool) {
	text := settings.Get(name)
	if text == "" {
		return otherwise, true
	}
	n, ok := wandler.ParseUint(text, most)
	return n, ok && n > 0
}
