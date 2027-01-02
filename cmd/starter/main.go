// Command starter serves the example application of examples/starter, with its data in a database.
//
// Without flags it listens on localhost:8080 and the database is in memory:
//
//	go run ./cmd/starter &
//	curl -X PUT -H 'Content-Type: application/json' -d '{"value": "red"}' localhost:8080/items/a
//	curl localhost:8080/items/a
//
// With -driver and -dsn it is a table of a database/sql database, which must exist and may be empty (kv/store says how,
// and what the database has to be). The driver has to be linked in: for PostgreSQL build with the tag pgx. Any
// number of these servers can use one database:
//
//	go build -tags pgx ./cmd/starter
//	./starter -driver pgx -dsn postgres://localhost/starter -postgres -listen localhost:8080
//	./starter -driver pgx -dsn postgres://localhost/starter -postgres -listen localhost:8082
//
// Package kv/serve has all flags, and how the server ends.
//
// Wandler/Examples/StarterGuarantees.lean has a theorem about every run of these servers.
package main

import (
	"github.com/iasakura/wandler/examples/starter"
	"github.com/iasakura/wandler/kv/serve"
)

func main() {
	serve.Run(starter.New, nil)
}
