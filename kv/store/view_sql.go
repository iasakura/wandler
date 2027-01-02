package store

import (
	"context"
	"database/sql"
)

// View implements Store.
//
// It is one transaction of the database, on one connection:
//
//	BEGIN ISOLATION LEVEL REPEATABLE READ, READ ONLY
//	SELECT 1
//	the statements of Get and List
//	COMMIT
//
// # Why it is what Store asks for
//
// The moment of the view is the one at which its transaction takes its snapshot. At REPEATABLE READ that happens once,
// at the first statement that needs a snapshot, and all later ones use the same. SELECT 1 is there to be this
// statement: View returns after it, so the moment is between the call and the return. (Without it the moment would be
// that of the first Get or List, maybe long after the return.)
//
// A snapshot has all the transactions that are visible when it is taken, with all that they have written, and nothing
// of the others. So the view sees what a Get at this moment sees, and what the comment of Postgres says of a Get holds
// here too: each Commit that writes takes effect when it becomes visible, and these moments and those of the snapshots
// are in one order. What the view has is what the table holds between two of them.
//
// It is known that a transaction that only reads can see something at REPEATABLE READ that no order of the others
// explains, although all those that write are right (Fekete, O'Neil and O'Neil, "A Read-Only Transaction Anomaly Under
// Snapshot Isolation", 2004). For that, a transaction that writes has to come in the order before one that became
// visible earlier. The Commits of Postgres never do: what they have read is locked and is checked when they write, so
// their order is the one in which they become visible. Those of SQL do, hence View of SQL is another one.
//
// The view takes none of the locks of Postgres, and a SELECT waits for nobody who changes rows, nor they for it. And
// PostgreSQL never ends a transaction at REPEATABLE READ because of others if it only reads ("read-only transactions
// will never have serialization conflicts", 13.2.2 of its manual).
//
// While a view is open, PostgreSQL keeps all rows that it can see, also those that have been changed since. So one that
// is never ended would fill the table. Hence its connection is closed if it does nothing for idleLimit.
func (s *Postgres) View() (View, error) { return s.viewAfter(beginView) }

// viewAfter returns a view whose transaction begins with the statements begin.
func (s *Postgres) viewAfter(begin string) (View, error) {
	conn, err := s.connect()
	if err != nil {
		return nil, err
	}
	if _, err := conn.ExecContext(context.Background(), begin); err != nil {
		s.abandon(conn)
		return nil, err
	}
	return &postgresView{store: s, conn: conn}, nil
}

var beginView = "BEGIN ISOLATION LEVEL REPEATABLE READ, READ ONLY;\n" +
	"SET LOCAL idle_in_transaction_session_timeout = '" + idleLimit + "';\n" +
	"SELECT 1"

type postgresView struct {
	store *Postgres
	conn  *sql.Conn
}

func (v *postgresView) Get(table string, key string) (string, bool, error) {
	return v.store.read(v.conn, table, key)
}

func (v *postgresView) List(table string, after string, limit uint64) ([]Row, error) {
	return v.store.list(v.conn, table, after, limit)
}

// End does not wait for the COMMIT. What the view has read is what the snapshot has, whatever becomes of the COMMIT,
// which only lets go of the snapshot and the connection.
func (v *postgresView) End() error {
	go func() {
		if _, err := v.conn.ExecContext(context.Background(), "COMMIT"); err != nil {
			v.store.abandon(v.conn)
			return
		}
		v.store.release(v.conn)
	}()
	return nil
}

// View implements Store, for PostgreSQL and SQLite. For other databases it returns an error.
//
// # PostgreSQL
//
// It is a transaction that is SERIALIZABLE, READ ONLY and DEFERRABLE, and that first does SELECT 1. PostgreSQL then
// waits until it has a safe snapshot, and only then carries out the statement. All later statements use this snapshot.
// From then on it never ends the transaction because of others, nor others because of it, and nobody waits for it.
//
// READ ONLY alone would not do: the database could end the transaction in the middle. And REPEATABLE READ would be
// wrong. Of two transactions of SQL, the one that comes first in their order may become visible last: if it has read
// what the other changes. A snapshot from between the two has the second one and not the first, which is the state at
// no moment of the order.
//
// A snapshot is safe if no transaction that was writing when it was taken, and was committed later, has read what
// another one had changed that was committed before the snapshot (Ports and Grittner, "Serializable Snapshot Isolation
// in PostgreSQL", 2012, 4.2). To know that, PostgreSQL waits for the end of the transactions that were writing. If the
// snapshot is not safe, it takes a new one, and waits again.
//
// Let S be a safe snapshot, and take the order of the transactions that write, which SERIALIZABLE gives and which keeps
// the order of real time (see SQL). In it no transaction T that S does not have has to come before a transaction U that
// S has. For one of these would have to be so: U has seen or replaced what T has written, but then T was committed
// before U, and S would have it. Or T ended before U began, and S would have it as well. Or T has read what U has
// changed, as it was before. Then T did not see U, so T had begun when U was committed, which was before S, and T was
// still writing when S was taken, and S is not safe. A transaction that only reads cannot stand between T and U either:
// if it has seen T, its snapshot is later than S, and it has seen U as well. So there is an order in which all that S has
// comes first, and then all the others. The state between is what the view sees, and its moment is that of the snapshot,
// which is between the call and the return of View. And of two views, the later one has all that the earlier one has.
//
// So a view waits for transactions that write, if it begins while they run. They are short, but if there are always some
// that read what others change, a view may have to try for long. (With 8 clients that write all the time, half of the
// views began within 5 ms, and all within 20 ms.)
//
// # SQLite
//
// The moment is that of the first read from the file, which View does: until the end of the transaction a reader sees
// the file as it was at its first read. In WAL mode others can write meanwhile. In the other modes they have to wait
// for the end of the view, or fail if the program does not let them wait (busy_timeout).
//
// # Others
//
// MySQL at SERIALIZABLE locks what a transaction reads. Then all that it has read is there at one moment, but that
// is after its last read, and not in the call of View. So View has to tell that the database is not SQLite: it calls a
// function that only SQLite has.
func (s *SQL) View() (View, error) {
	tx, err := s.begin()
	if err != nil {
		return nil, err
	}
	if s.Numbered {
		var one int
		if _, err = tx.Exec("SET TRANSACTION READ ONLY, DEFERRABLE"); err == nil {
			err = tx.QueryRow("SELECT 1").Scan(&one)
		}
	} else {
		var version string
		var rows int
		first := "SELECT sqlite_version(), (SELECT count(*) FROM (SELECT 1 FROM TABLE LIMIT 1))"
		err = tx.QueryRow(s.statement(first)).Scan(&version, &rows)
	}
	if err != nil {
		tx.Rollback()
		return nil, err
	}
	return &sqlView{store: s, tx: tx}, nil
}

type sqlView struct {
	store *SQL
	tx    *sql.Tx
}

func (v *sqlView) Get(table string, key string) (string, bool, error) {
	return v.store.read(v.tx, table, key)
}

func (v *sqlView) List(table string, after string, limit uint64) ([]Row, error) {
	return v.store.page(v.tx, table, after, limit)
}

func (v *sqlView) End() error { return v.tx.Commit() }
