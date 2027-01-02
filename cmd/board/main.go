// Command board serves the board of examples/board, with its data in a database.
//
// Without flags it listens on localhost:8080, and the database is in memory:
//
//	go run ./cmd/board
//
// Then open http://localhost:8080 in a browser.
//
// With -driver and -dsn it is a table of a database/sql database, which must exist and may be empty (kv/store says how,
// and what the database has to be). The driver has to be linked in: for PostgreSQL build with the tag pgx (pgx.go). Any
// number of these servers can use one database:
//
//	go build -tags pgx ./cmd/board
//	./board -driver pgx -dsn postgres://localhost/board -postgres -listen localhost:8080
//	./board -driver pgx -dsn postgres://localhost/board -postgres -listen localhost:8082
//
// Package kv/serve has all flags, and how the server ends. A proxy between the browsers and the servers has to leave the
// field Host as the browser has sent it (package browser).
//
// Wandler/Examples/BoardGuarantees.lean has theorems about every run of these servers.
package main

import (
	_ "embed"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/account"
	"github.com/iasakura/wandler/examples/board"
	"github.com/iasakura/wandler/kv/serve"
	"github.com/iasakura/wandler/static"
)

// A session lasts 12 hours. The server speaks HTTP, and so the cookie must not be for HTTPS only. Behind a proxy that
// speaks HTTPS with the clients, isSecure should be true.
const (
	lifetime uint64 = 12 * 60 * 60
	isSecure        = false
)

func main() {
	serve.Run(newMux, nil)
}

func newMux(stop func(), health *wandler.Health) *wandler.Mux {
	sheet := static.New("text/css; charset=utf-8", styleSheet(), 3600)
	return board.New(account.New(lifetime, isSecure, stop), sheet, stop, health)
}

//go:embed style.css
var style string

// styleSheet returns the content of the file style.css, which is in the program. It is not translated, because the
// translation does not know go:embed (Wandler/TrustedCode/github_com/iasakura/wandler/cmd/board.lean).
func styleSheet() string {
	return style
}
