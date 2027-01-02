// Command docsdb serves the example application of examples/docsdb, with its data in a database.
//
// Without flags it listens on localhost:8080, the database is in memory, and alice may read the document "plan":
//
//	go run ./cmd/docsdb &
//	curl -i -d a-secret localhost:8080/login/alice
//	curl -b token=TOKEN localhost:8080/docs/plan
//
// With -driver and -dsn it is a table of a database/sql database, which must exist and be filled
// (kv/store says how, and what the database has to be). The command cmd/password makes the value of a row in the
// table passwords. The driver has to be linked in: for PostgreSQL build with the tag pgx (pgx.go), and for another
// database add a file like that one. Any number of these servers can use one database:
//
//	go build -tags pgx ./cmd/docsdb
//	./docsdb -driver pgx -dsn postgres://localhost/docs -postgres -listen localhost:8080
//	./docsdb -driver pgx -dsn postgres://localhost/docs -postgres -listen localhost:8082
//
// Package kv/serve has all flags, and how the server ends.
//
// Wandler/Examples/DocsDbServer.lean has theorems about every run of this program, whatever the
// database holds when it starts. Wandler/Examples/DocsDbNodes.lean has the same theorems about
// several processes of it that use one database, which a database in memory is not.
package main

import (
	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/account"
	"github.com/iasakura/wandler/examples/docsdb"
	"github.com/iasakura/wandler/kv/serve"
	"github.com/iasakura/wandler/secret"
)

// A session lasts 12 hours. The server speaks HTTP, and so the cookie must not be for HTTPS only. Behind a proxy that
// speaks HTTPS with the clients, isSecure should be true.
const (
	lifetime uint64 = 12 * 60 * 60
	isSecure        = false
)

func main() {
	serve.Run(newMux, []serve.Row{
		{Table: "passwords", Key: "alice", Value: secret.Hash("a-secret")},
		{Table: "passwords", Key: "bob", Value: secret.Hash("b-secret")},
		{Table: "contents", Key: "plan", Value: "The plan is secret.\n"},
		{Table: "readers/plan", Key: "alice", Value: ""},
	})
}

func newMux(stop func(), health *wandler.Health) *wandler.Mux {
	return docsdb.New(account.New(lifetime, isSecure, stop), stop)
}
