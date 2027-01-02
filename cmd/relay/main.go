// Command relay serves the example application of examples/relay, with its data in a database. It delivers its
// items to the server at the address of the setting target, which is localhost:8081 if it is not set.
//
// Without flags it listens on localhost:8080 and the database is in memory:
//
//	go run ./cmd/relay &
//	curl -X PUT -H 'Content-Type: application/json' -d '{"value": "red"}' localhost:8080/items/a
//	curl localhost:8080/items/a
//
// The target is a setting (package settings). Set it in the environment, because package kv/serve reads the flags:
//
//	TARGET=hooks.example:80 go run ./cmd/relay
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
	serve.Run(func(stop func(), health *wandler.Health) *wandler.Mux {
		return relay.New(target, stop, health)
	}, nil)
}
