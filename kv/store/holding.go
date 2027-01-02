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
	conn, err := s.connect()
	if err != nil {
		return nil, err
	}
	return &holding{store: s, conn: conn}, nil
}

// GetForUpdate implements Holder.
func (h *holding) GetForUpdate(table string, key string) (string, bool, error) {
	lock := lockOne(lockNumber(table, key), true)
	var err error
	if h.begun {
		_, err = h.conn.ExecContext(context.Background(), lock)
	} else {
		h.begun = true
		// With expect, so that Commit does not find that the prepared statements are missing, when it is too late.
		_, err = h.store.start(h.conn, begin+h.store.expect()+
			"SET LOCAL idle_in_transaction_session_timeout = '"+idleLimit+"';\n"+lock, "ROLLBACK")
	}
	if err != nil {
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
	return h.store.list(h.conn, table, after, limit)
}

// Commit implements Holder.
func (h *holding) Commit(reads []Read, pages []Page, writes []Write) uint64 {
	// The statements for a declared table can be missing even now. Then start must not give the locks up.
	result, err := h.store.start(h.conn, h.store.checkAndWrite(reads, pages, writes), toSavepoint)
	return h.store.finish(h.conn, result, err)
}

// Abort implements Holder.
func (h *holding) Abort() {
	h.store.abandon(h.conn)
}

// abandon gives conn back to the pool, without a transaction on it.
func (s *Postgres) abandon(conn *sql.Conn) {
	if _, err := conn.ExecContext(context.Background(), "ROLLBACK"); err != nil {
		drop(conn)
	}
	s.release(conn)
}

// drop closes the connection to the database, so that it does not go back to the pool.
func drop(conn *sql.Conn) {
	conn.Raw(func(any) error { return driver.ErrBadConn })
}
