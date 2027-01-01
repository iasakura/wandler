package store

import (
	"context"
	"database/sql"
	"errors"
	"math"
	"slices"
	"strconv"
	"strings"
)

// SQL is a Store in one table of a database that is reached through database/sql, with any
// driver. The table has a row for each key that has a value:
//
//	CREATE TABLE kv (tab BYTEA NOT NULL, k BYTEA NOT NULL, v BYTEA NOT NULL, PRIMARY KEY (tab, k))
//
// where BYTEA is the database's type for strings of bytes (BLOB in SQLite), which it must compare byte by
// byte, as these databases do.
//
// Every Get, List and Commit is one transaction of the database, which SQL asks to run at the
// isolation level SERIALIZABLE. Whether the database then is what Store asks for, strict
// serializable and keeping what it has committed, depends on the database. What we found:
//
//   - PostgreSQL, 12.4 or later: yes, on these conditions. There is one server, and no
//     failover to a replica that may lack a commit (replication is asynchronous unless it is
//     set up otherwise). synchronous_commit is not off. Every other program that uses the
//     table also uses SERIALIZABLE only: PostgreSQL does not check transactions of other
//     levels against serializable ones. Nothing reads from a standby. PostgreSQL does not
//     promise more than serializable. That its transactions also keep the order of real time
//     follows from the rule by which it aborts them (Ports and Grittner, "Serializable
//     Snapshot Isolation in PostgreSQL", 2012: a transaction that must come before one that
//     had committed when it began is aborted), and agrees with the tests of Jepsen for 12.3,
//     which also found the error that 12.4 corrects.
//   - SQLite: yes, for one database file on one machine, in either journal mode, because it
//     runs one writing transaction at a time and a reader sees the file as it was when the
//     reader began. With synchronous=NORMAL in WAL mode a commit can be lost when the machine
//     loses power.
//   - MySQL and MariaDB with InnoDB: probably, on one server. SERIALIZABLE locks what a
//     transaction reads until it ends, and with such locks transactions take effect in the
//     order in which they commit. We found no statement of the makers. Not with replicas that
//     are read from or failed over to. View returns an error there (view_sql.go).
//   - Not CockroachDB, whose makers say that its SERIALIZABLE is not strict: a transaction can
//     come before one that had ended when it began. Not Oracle, whose SERIALIZABLE is snapshot
//     isolation, and not TiDB, which has no such level.
//
// A Store on a database that promises strict serializability itself (etcd, FoundationDB,
// Spanner) would need less care.
//
// PostgreSQL finds conflicts at SERIALIZABLE by the pages of an index that a transaction has read, so it
// also makes transactions fail that use different keys, most of all in a small table. Postgres does
// not have that. The two must not be used on one table at the same time: open the table with OpenSerializable, which
// sees to that.
type SQL struct {
	DB *sql.DB
	// Table is the name of the table.
	Table string
	// Numbered says that the database writes the parameters of a statement as $1, $2
	// (PostgreSQL), not as ? (SQLite, MySQL).
	Numbered bool
}

// statement writes the parameters of text, which are ?, as the database wants them.
func (s *SQL) statement(text string) string {
	text = strings.ReplaceAll(text, "TABLE", s.Table)
	if !s.Numbered {
		return text
	}
	parts := strings.Split(text, "?")
	numbered := parts[0]
	for i, part := range parts[1:] {
		numbered += "$" + strconv.Itoa(i+1) + part
	}
	return numbered
}

func (s *SQL) begin() (*sql.Tx, error) {
	return s.DB.BeginTx(context.Background(), &sql.TxOptions{Isolation: sql.LevelSerializable})
}

// read returns the value of key in table as tx sees it.
func (s *SQL) read(tx *sql.Tx, table string, key string) (string, bool, error) {
	var value []byte
	err := tx.QueryRow(s.statement("SELECT v FROM TABLE WHERE tab = ? AND k = ?"),
		[]byte(table), []byte(key)).Scan(&value)
	if errors.Is(err, sql.ErrNoRows) {
		return "", false, nil
	}
	if err != nil {
		return "", false, err
	}
	return string(value), true, nil
}

// Get implements Store. It returns what it read only after its transaction has committed:
// before that, what a serializable transaction of PostgreSQL has read may be something that no
// order of the transactions explains.
func (s *SQL) Get(table string, key string) (string, bool, error) {
	tx, err := s.begin()
	if err != nil {
		return "", false, err
	}
	value, found, err := s.read(tx, table, key)
	if err != nil {
		tx.Rollback()
		return "", false, err
	}
	if err := tx.Commit(); err != nil {
		return "", false, err
	}
	return value, found, nil
}

// page returns a page of table as tx sees it.
func (s *SQL) page(tx *sql.Tx, table string, after string, limit uint64) ([]Row, error) {
	return scan(tx.Query(s.statement("SELECT k, v FROM TABLE WHERE tab = ? AND k > ? ORDER BY k LIMIT ?"),
		[]byte(table), []byte(after), int64(min(limit, math.MaxInt64))))
}

// scan returns the rows of a query for keys and values, and closes it.
func scan(result *sql.Rows, err error) ([]Row, error) {
	if err != nil {
		return nil, err
	}
	defer result.Close()
	var rows []Row
	for result.Next() {
		var key, value []byte
		if err := result.Scan(&key, &value); err != nil {
			return nil, err
		}
		rows = append(rows, Row{Key: string(key), Value: string(value)})
	}
	return rows, result.Err()
}

// List implements Store. As Get, it returns what it read only after its transaction has committed.
func (s *SQL) List(table string, after string, limit uint64) ([]Row, error) {
	tx, err := s.begin()
	if err != nil {
		return nil, err
	}
	rows, err := s.page(tx, table, after, limit)
	if err != nil {
		tx.Rollback()
		return nil, err
	}
	if err := tx.Commit(); err != nil {
		return nil, err
	}
	return rows, nil
}

// Commit implements Store. That nobody adds a key to a page between the check and the end of the
// transaction is what SERIALIZABLE is for, too: it is about all rows that the condition of a query is true
// of, those that are not there yet as well.
//
// It returns Failed only where the database cannot have committed: before COMMIT was sent, in
// which case the transaction is rolled back or dies with its connection, and when the database
// answers COMMIT by saying that it rolled back. Any other error of COMMIT is Unknown.
func (s *SQL) Commit(reads []Read, pages []Page, writes []Write) uint64 {
	tx, err := s.begin()
	if err != nil {
		return Failed
	}
	for _, r := range reads {
		value, found, err := s.read(tx, r.Table, r.Key)
		if err != nil || found != r.Found || (found && value != r.Value) {
			tx.Rollback()
			return Failed
		}
	}
	for _, p := range pages {
		rows, err := s.page(tx, p.Table, p.After, p.Limit)
		if err != nil || !slices.Equal(rows, p.Rows) {
			tx.Rollback()
			return Failed
		}
	}
	for _, w := range writes {
		_, err := tx.Exec(s.statement("DELETE FROM TABLE WHERE tab = ? AND k = ?"),
			[]byte(w.Table), []byte(w.Key))
		if err == nil && !w.Delete {
			_, err = tx.Exec(s.statement("INSERT INTO TABLE (tab, k, v) VALUES (?, ?, ?)"),
				[]byte(w.Table), []byte(w.Key), []byte(w.Value))
		}
		if err != nil {
			tx.Rollback()
			return Failed
		}
	}
	if err := tx.Commit(); err != nil {
		if rolledBack(err) {
			return Failed
		}
		return Unknown
	}
	return Committed
}

// rolledBack says whether err, the answer to a COMMIT, is the database saying that it rolled
// the transaction back: SQLSTATE 40001 (serialization failure) or 40P01 (deadlock detected).
// PostgreSQL checks for both before it makes the commit durable. Its drivers pgx and pq (from
// 1.10.6) give the SQLSTATE by a method SQLState. Of an error that this function does not know,
// Commit says Unknown, which is always true.
func rolledBack(err error) bool {
	var withState interface{ SQLState() string }
	if !errors.As(err, &withState) {
		return false
	}
	state := withState.SQLState()
	return state == "40001" || state == "40P01"
}
