package store

import (
	"context"
	"crypto/sha256"
	"database/sql"
	"database/sql/driver"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"slices"
	"strconv"
	"strings"
)

// Postgres is a Store in one table of a PostgreSQL database, the table that SQL describes. It locks the
// keys of a transaction, where SQL leaves it to the isolation level SERIALIZABLE to find conflicts. So
// transactions on different keys do not make each other fail, and it takes fewer round trips: one for a
// Get, and for a Commit one if it writes nothing and two if it does.
//
// Every program that changes the table must do so with Postgres, and none with SQL: a transaction that
// takes no locks is not seen by those that do. To change from one to the other, stop all servers first.
//
// # Why it is what Store asks for
//
// The Commit of a transaction that writes is one transaction of the database, at the isolation level
// READ COMMITTED. Its statements are:
//
//	BEGIN ISOLATION LEVEL READ COMMITTED
//	SELECT pg_advisory_xact_lock(n)          for each key that it writes, and
//	SELECT pg_advisory_xact_lock_shared(n)   for each key that it only reads, in the order of n
//	one statement that looks whether every key has the value that the transaction read, and if so writes
//	COMMIT                                   or ROLLBACK, if a key has another value
//
// where n is the number of the key, a hash of its table and itself (lockNumber). The moment at which such
// a Commit takes effect is the one at which the database makes the transaction visible to others, which it
// does at once for all that the transaction wrote. For a Get, and for a Commit that writes nothing, it is
// the one at which the only statement takes its snapshot, which has all of the transactions that are
// visible then, and nothing of the others. All these moments are on one server, so they are in one
// order, and each is between the call and the return. What is left is that at its moment a Commit that
// writes finds every key as it was read:
//
//  1. When the statement that looks and writes starts, the transaction has all its locks: each statement
//     starts after the one before it has ended, and a lock is taken when its statement ends.
//  2. Until the transaction ends nobody else changes a key that it has locked. Whoever changes a key does
//     it in a transaction that holds the exclusive lock of its number until its end, and nobody gets that
//     while another holds the number, shared or exclusive.
//  3. That statement sees what all earlier owners of the locks have written. At READ COMMITTED each
//     statement takes a new snapshot when it starts, and a transaction that commits lets go of its locks
//     only after it has become visible. (At REPEATABLE READ and above, the snapshot would be that of the
//     first statement, from before it waited for the locks: the transaction would miss what it waited
//     for. Hence the level is part of BEGIN, whatever the default of the database is. Hence, too, the
//     locks are not taken in the same statement that reads.)
//  4. So it sees the present value of each key, and that stays the present value until the transaction
//     has become visible.
//
// Two keys may have the same number. Then a transaction may wait for one that it has nothing to do with,
// and that is all: 2 holds for numbers, so it holds for keys.
//
// There is no deadlock. Every transaction takes its locks in the order of the numbers, and each once, in
// the stronger of the two kinds if it both reads and writes the key. So one that waits for a number holds
// only smaller ones, and no circle of waiting transactions can close. After the locks it waits for
// nothing: another transaction that had the same row would have its lock. Other programs may use
// advisory locks in the same database. They make transactions wait if they use the same numbers, and
// if they do not keep to the order there can be a deadlock: PostgreSQL then ends one of the
// transactions, and Commit returns Failed.
//
// # What it asks of PostgreSQL
//
//   - The locks, READ COMMITTED and the order of step 3 are on one server: no failover to a replica that may
//     lack a commit, and no reading from a standby.
//   - synchronous_commit is not off: then a commit can be visible, and lost in a crash.
//   - A pooler between the program and PostgreSQL must keep a transaction on one connection. PgBouncer does
//     with pool_mode session or transaction, not with statement.
//   - The table has no triggers and rules that change other rows, and nothing else writes to it.
//   - Each lock needs room in a table of the server, for max_locks_per_transaction × (max_connections +
//     max_prepared_transactions) locks in all. A transaction that finds no room fails, and Commit returns
//     Failed.
//
// Settings of the planner do not matter: a plan changes how a statement finds its rows, not which snapshot
// it has.
//
// The driver must send a statement without parameters as it is, also if it is several statements with
// semicolons, and must return the number of rows of the last one. pgx does.
type Postgres struct {
	DB *sql.DB
	// Table is the name of the table. Two Postgres with different tables in one database share their locks:
	// the numbers do not depend on the table, which may have several names ("kv", "public.kv").
	Table string
}

// lockNumber returns the number that stands for key in table among the advisory locks. All programs that use
// the table, of every version, must agree on it.
func lockNumber(table string, key string) int64 {
	hash := sha256.New()
	var size [8]byte
	binary.BigEndian.PutUint64(size[:], uint64(len(table)))
	hash.Write(size[:])
	hash.Write([]byte(table))
	hash.Write([]byte(key))
	return int64(binary.BigEndian.Uint64(hash.Sum(nil)))
}

// lockAll returns the statements that take the locks of a transaction, in the order of the numbers.
func lockAll(reads []Read, writes []Write) string {
	isWritten := map[int64]bool{}
	for _, r := range reads {
		isWritten[lockNumber(r.Table, r.Key)] = false
	}
	for _, w := range writes {
		isWritten[lockNumber(w.Table, w.Key)] = true
	}
	numbers := make([]int64, 0, len(isWritten))
	for n := range isWritten {
		numbers = append(numbers, n)
	}
	slices.Sort(numbers)
	var text strings.Builder
	for _, n := range numbers {
		if isWritten[n] {
			text.WriteString("SELECT pg_advisory_xact_lock(")
		} else {
			text.WriteString("SELECT pg_advisory_xact_lock_shared(")
		}
		text.WriteString(strconv.FormatInt(n, 10))
		text.WriteString(");\n")
	}
	return text.String()
}

// literal returns an expression whose value is s. It has no other characters of s than hexadecimal digits, so
// nothing in s can end it.
func literal(s string) string {
	return "decode('" + hex.EncodeToString([]byte(s)) + "', 'hex')"
}

// current returns a condition: every key in reads has the value given there, or none if Found is false.
func (s *Postgres) current(reads []Read) string {
	conditions := []string{"true"}
	for _, r := range reads {
		row := "EXISTS (SELECT FROM " + s.Table + " WHERE tab = " + literal(r.Table) + " AND k = " + literal(r.Key)
		if r.Found {
			conditions = append(conditions, row+" AND v = "+literal(r.Value)+")")
		} else {
			conditions = append(conditions, "NOT "+row+")")
		}
	}
	return strings.Join(conditions, "\n AND ")
}

// write returns a statement that makes the writes if every key in reads is as given there, and returns one
// row then, and none otherwise. All its parts have the same snapshot, so the condition is about the table
// before the writes. Of several writes to one key only the last counts: two parts of a statement must not
// change the same row.
func (s *Postgres) write(reads []Read, writes []Write) string {
	type place struct{ table, key string }
	last := map[place]int{}
	for i, w := range writes {
		last[place{w.Table, w.Key}] = i
	}
	var removed, written []string
	for i, w := range writes {
		switch {
		case last[place{w.Table, w.Key}] != i:
		case w.Delete:
			removed = append(removed, "(tab = "+literal(w.Table)+" AND k = "+literal(w.Key)+")")
		default:
			written = append(written, "("+literal(w.Table)+", "+literal(w.Key)+", "+literal(w.Value)+")")
		}
	}
	text := "WITH holds AS MATERIALIZED (SELECT 1 WHERE " + s.current(reads) + ")"
	if len(removed) > 0 {
		text += ",\nremoved AS (DELETE FROM " + s.Table + " WHERE EXISTS (SELECT FROM holds) AND (" +
			strings.Join(removed, " OR ") + "))"
	}
	if len(written) > 0 {
		text += ",\nwritten AS (INSERT INTO " + s.Table + " (tab, k, v) SELECT * FROM (VALUES " +
			strings.Join(written, ", ") + ") AS w WHERE EXISTS (SELECT FROM holds)" +
			" ON CONFLICT (tab, k) DO UPDATE SET v = excluded.v)"
	}
	return text + "\nSELECT 1 FROM holds"
}

// Get implements Store.
func (s *Postgres) Get(table string, key string) (string, bool, error) {
	var value []byte
	err := s.DB.QueryRow("SELECT v FROM "+s.Table+" WHERE tab = $1 AND k = $2",
		[]byte(table), []byte(key)).Scan(&value)
	if errors.Is(err, sql.ErrNoRows) {
		return "", false, nil
	}
	if err != nil {
		return "", false, err
	}
	return string(value), true, nil
}

// Commit implements Store.
//
// It returns Failed only where the database cannot have committed: before COMMIT was sent, and when the
// database answers COMMIT by saying that it rolled back. Any other error of COMMIT is Unknown.
func (s *Postgres) Commit(reads []Read, writes []Write) uint64 {
	ctx := context.Background()
	if len(writes) == 0 {
		if !returnsRow(s.DB.ExecContext(ctx, "SELECT 1 WHERE "+s.current(reads))) {
			return Failed
		}
		return Committed
	}
	conn, err := s.DB.Conn(ctx)
	if err != nil {
		return Failed
	}
	defer conn.Close()
	// If this process is cut off from the database here, the database would keep the locks until it
	// finds out. The setting makes that ten seconds.
	if !returnsRow(conn.ExecContext(ctx, "BEGIN ISOLATION LEVEL READ COMMITTED;\n"+
		"SET LOCAL idle_in_transaction_session_timeout = '10s';\n"+
		lockAll(reads, writes)+s.write(reads, writes))) {
		if _, err := conn.ExecContext(ctx, "ROLLBACK"); err != nil {
			discard(conn)
		}
		return Failed
	}
	if _, err := conn.ExecContext(ctx, "COMMIT"); err != nil {
		discard(conn)
		if rolledBack(err) {
			return Failed
		}
		return Unknown
	}
	return Committed
}

// returnsRow says whether the statements, of which result and err are the outcome, succeeded and the last one
// returned one row.
func returnsRow(result sql.Result, err error) bool {
	if err != nil {
		return false
	}
	rows, err := result.RowsAffected()
	return err == nil && rows == 1
}

// discard closes the connection for good, with the transaction that may be open on it. The database rolls
// back a transaction whose connection is closed, unless it has got a COMMIT.
func discard(conn *sql.Conn) {
	conn.Raw(func(any) error { return driver.ErrBadConn })
}
