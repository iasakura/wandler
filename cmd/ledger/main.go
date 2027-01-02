// Command ledger serves the example application of examples/ledger, with its data in a database.
//
// Without flags it listens on localhost:8080 and the database is in memory. Then alice has 100 and bob has 50:
//
//	go run ./cmd/ledger &
//	curl -X PUT -H 'Content-Type: application/json' -d '{"from": "alice", "to": "bob", "amount": 5}' \
//		localhost:8080/transfers/t1
//	curl localhost:8080/accounts/alice
//	curl 'localhost:8080/accounts/alice/entries?limit=10'
//	curl localhost:8080/total
//
// With -driver and -dsn it is a table of a database/sql database, which must exist and have the accounts
// (kv/store says how, and what the database has to be; examples/ledger says what is in the rows). The driver has to be
// linked in: for PostgreSQL build with the tag pgx. Any number of these servers can use one database:
//
//	go build -tags pgx ./cmd/ledger
//	./ledger -driver pgx -dsn postgres://localhost/ledger -postgres -listen localhost:8080
//	./ledger -driver pgx -dsn postgres://localhost/ledger -postgres -listen localhost:8082
//
// Package kv/serve has all flags, and how the server ends.
//
// Wandler/Examples/LedgerGuarantees.lean has theorems about every run of these servers.
package main

import (
	"github.com/iasakura/wandler/examples/ledger"
	"github.com/iasakura/wandler/kv/serve"
)

func main() {
	serve.Run(ledger.New, []serve.Row{
		{Table: "accounts", Key: "alice", Value: "100 0"},
		{Table: "accounts", Key: "bob", Value: "50 0"},
	})
}
