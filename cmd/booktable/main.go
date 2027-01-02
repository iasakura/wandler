// Command booktable serves the example application of examples/booktable: the bookings of examples/booking, with
// their data in tables with columns.
//
// Without flags it listens on localhost:8080 and the database is in memory:
//
//	go run ./cmd/booktable &
//	curl -X PUT -H 'Content-Type: application/json' \
//		-d '{"start": 900, "end": 1000, "name": "Anna", "secret": "0123456789abcdef"}' \
//		localhost:8080/rooms/blue/bookings/b1
//	curl 'localhost:8080/rooms/blue/bookings?limit=10'
//	curl -X DELETE -H 'Content-Type: application/json' -d '{"secret": "0123456789abcdef"}' \
//		localhost:8080/rooms/blue/bookings/b1
//
// With -driver and -dsn it is a database/sql database, which must exist and may be empty (kv/store says how, and what
// the database has to be). The driver has to be linked in: for PostgreSQL build with the tag pgx. Any number of these
// servers can use one database:
//
//	go build -tags pgx ./cmd/booktable
//	./booktable -driver pgx -dsn postgres://localhost/booking -postgres -listen localhost:8080
//	./booktable -driver pgx -dsn postgres://localhost/booking -postgres -listen localhost:8082
//
// With -postgres the bookings are in the SQL tables bookings, calendar and calendar_by_room, which the first server
// makes, and which psql shows with their columns:
//
//	SELECT room, id, start, stop, name, cancelled FROM bookings;
//
// Package kv/serve has all flags, and how the server ends.
//
// Wandler/Examples/BookTableGuarantees.lean has theorems about every run of these servers.
package main

import (
	"github.com/iasakura/wandler/examples/booktable"
	"github.com/iasakura/wandler/kv/serve"
)

func main() {
	serve.Run(booktable.New, nil)
}
