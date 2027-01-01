//go:build pgx

package main

// The driver of PostgreSQL. It is behind a tag so that the program without it, which is the one that
// is translated to Lean, needs nothing but this module. The driver is trusted as the database is.
import _ "github.com/jackc/pgx/v5/stdlib"
