//go:build pgx

package serve

// The driver of PostgreSQL. It is behind a tag so that the programs without it, which are those that
// are translated to Lean, need nothing but this module. The driver is trusted as the database is.
import _ "github.com/jackc/pgx/v5/stdlib"
