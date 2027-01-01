package store

import (
	"context"
	"database/sql"
	"database/sql/driver"
)

// idleLimit is how long a transaction with locks may do nothing. Then PostgreSQL ends its connection, and others get
// the locks.
var idleLimit = "10s"

// A holding is a transaction of Postgres that locks keys before its Commit.
//
// It is one transaction of the database from the first GetForUpdate to the Commit, on one connection, which nobody
// else uses in between. GetForUpdate takes the lock that Commit would take for a key that it writes, and then reads
// the key, as Get does, in a statement of its own. Commit sends the same statements as that of a Postgres,
// without the BEGIN. So the locks of tables are taken only then.
//
// So what the comment of Postgres says of its Commit holds for this one: it has all the locks when it looks at the
// keys, whether they were taken just then or before. That a key has the value that the transaction saw is
// checked here too, and nothing is concluded from the lock. The lock is there to make others wait
// instead of fail.
//
// Only one thing is different. The locks are not taken in the order of their numbers any more, so there can be a
// deadlock: one transaction has locked x and waits for y, and another has locked y and waits for x. PostgreSQL finds
// it after a while (deadlock_timeout, one second unless set otherwise) and ends one of the two transactions, which then
// fails. A lock that the transaction has already is given to it again at once, even if others wait for it.
type holding struct {
	store *Postgres
	conn  *sql.Conn
	begun bool
}

// Hold implements Locker.
func (s *Postgres) Hold() (Holder, error) {
	conn, err := s.DB.Conn(context.Background())
	if err != nil {
		return nil, err
	}
	return &holding{store: s, conn: conn}, nil
}

// GetForUpdate implements Holder.
func (h *holding) GetForUpdate(table string, key string) (string, bool, error) {
	statements := lockOne(lockNumber(table, key), true)
	if !h.begun {
		statements = begin + "SET LOCAL idle_in_transaction_session_timeout = '" + idleLimit + "';\n" + statements
		h.begun = true
	}
	if _, err := h.conn.ExecContext(context.Background(), statements); err != nil {
		return "", false, err
	}
	return h.Get(table, key)
}

// Get implements Holder.
func (h *holding) Get(table string, key string) (string, bool, error) {
	return h.store.read(h.conn, table, key)
}

// List implements Holder.
func (h *holding) List(table string, after string, limit uint64) ([]Row, error) {
	return scan(h.conn.QueryContext(context.Background(), h.store.page(table, after, limit)))
}

// Commit implements Holder.
func (h *holding) Commit(reads []Read, pages []Page, writes []Write) uint64 {
	return carryOut(h.conn, h.store.checkAndWrite(reads, pages, writes))
}

// Abort implements Holder.
func (h *holding) Abort() {
	abandon(h.conn)
}

// abandon gives conn back to the pool, without a transaction on it.
func abandon(conn *sql.Conn) {
	if _, err := conn.ExecContext(context.Background(), "ROLLBACK"); err != nil {
		conn.Raw(func(any) error { return driver.ErrBadConn }) // closes the connection
	}
	conn.Close()
}
