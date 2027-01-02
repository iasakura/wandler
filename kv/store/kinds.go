package store

import (
	"context"
	"database/sql"
	"database/sql/driver"
	"fmt"
	"strings"
)

// SQL and Postgres must not use one table at the same time: SQL takes no locks, so Postgres does not see its
// transactions, and PostgreSQL does not check those of Postgres against the serializable ones of SQL. That
// happens easily, if servers are replaced one by one by servers that use the other Store.
//
// OpenSerializable and OpenPostgres open a table of PostgreSQL for one of the two Stores, and return an error if a
// server uses the table with the other one. To change the Store of a table, stop all its servers, and
// then start them with the other Store.
//
// That is not enough for the tables that the program has declared (Declare). Only Postgres keeps them in SQL tables of
// their own, and SQL would find nothing of them, and put new rows where Postgres does not look. So OpenSerializable
// returns an error if there are rows in these SQL tables, and a Postgres does not use a declared table that has rows
// where SQL puts them (create). The rows have to be moved first. OpenSerializable knows only of what is declared
// when it is called.
//
// # How it works
//
// Every connection of a Store, when it is made and before it does anything else, asks the database
//
//	SELECT pg_advisory_lock_shared(a, t)    a stands for this Store, and t, the OID, for the table
//	SELECT 1 FROM pg_locks WHERE ...        is there a lock (b, t), where b stands for the other Store?
//
// and is closed if there is one. So while a connection with one Store is open, none with the other Store is in
// use: each has its lock until it ends, and of two that are open at the same time, the one whose lock came second
// sees the other's lock, because it looks after it has its own. pg_locks shows the locks as they are, and
// not as of a snapshot. Two that begin at the same moment may both be closed.
//
// This is about connections, not about servers. If a server loses its connections, because PostgreSQL starts again
// or the network fails, and servers with the other Store come first, then it is the old server that gets no
// connection any more: its Gets and Commits fail. Nothing is wrong then, since a transaction ends before
// its connection gives up the lock, and everything that the one Store does comes before everything that the
// other does.
//
// It asks these things:
//
//   - Every server of the table opens it in this way. A server of an older version, and any other program that
//     writes to the table, is not noticed.
//   - A connection of the program is one session of PostgreSQL. Behind PgBouncer that is so with pool_mode session
//     only. With pool_mode transaction the lock is on some connection of the pooler: it can be missing
//     where it is needed, and stay when the servers have stopped.
//   - The table keeps its OID while servers use it. It does with TRUNCATE and VACUUM FULL, and not if a copy takes its
//     name.
//
// If a computer stops without closing its connections, PostgreSQL keeps them, with their locks, until it
// notices. Then a change to the other Store has to wait for that (tcp_keepalives_idle), or needs pg_terminate_backend.

// A kind is a Store for PostgreSQL, as the guard knows it.
type kind struct {
	name   string
	number int32 // the first of the two numbers of its lock; all versions must agree on it
}

var (
	serializable = kind{"store.SQL", 0x77616e01}
	locking      = kind{"store.Postgres", 0x77616e02}
)

// OpenSerializable opens table on the PostgreSQL that the database/sql driver reaches at dsn, for SQL. It returns an
// error if the database cannot be reached, if a server uses the table with Postgres, or if a Postgres has left rows of a
// table that is declared (Declare), as SQL does not read them.
func OpenSerializable(driverName string, dsn string, table string) (*SQL, error) {
	db, err := openKind(driverName, dsn, table, serializable, locking, nil)
	if err != nil {
		return nil, err
	}
	if err := leftByPostgres(db); err != nil {
		db.Close()
		return nil, err
	}
	return &SQL{DB: db, Table: table, Numbered: true}, nil
}

// OpenPostgres opens table on the PostgreSQL that the database/sql driver reaches at dsn, for Postgres. It returns an
// error if the database cannot be reached, or if a server uses the table with SQL. It makes the SQL tables of all
// that is declared (Declare), if they are not there.
func OpenPostgres(driverName string, dsn string, table string) (*Postgres, error) {
	s := &Postgres{Table: table}
	db, err := openKind(driverName, dsn, table, locking, serializable, s.prepareAll)
	if err != nil {
		return nil, err
	}
	s.DB = db
	s.useDeclared()
	return s, nil
}

func openKind(driverName string, dsn string, table string, own kind, other kind, prepare func() string) (
	*sql.DB, error,
) {
	// This opens no connection. It is the way to get a driver by its name.
	named, err := sql.Open(driverName, dsn)
	if err != nil {
		return nil, err
	}
	defer named.Close()
	connector := driver.Connector(plainConnector{named.Driver(), dsn})
	if d, ok := named.Driver().(driver.DriverContext); ok {
		if connector, err = d.OpenConnector(dsn); err != nil {
			return nil, err
		}
	}
	db := sql.OpenDB(guarded{connector, table, own, other, prepare})
	if err := db.Ping(); err != nil {
		db.Close()
		return nil, err
	}
	return db, nil
}

// A plainConnector makes the connections of a driver that has no connectors of its own.
type plainConnector struct {
	driver driver.Driver
	dsn    string
}

func (c plainConnector) Connect(context.Context) (driver.Conn, error) { return c.driver.Open(c.dsn) }
func (c plainConnector) Driver() driver.Driver                        { return c.driver }

// A guarded makes connections that have the lock of a kind.
type guarded struct {
	driver.Connector
	table      string
	own, other kind
	prepare    func() string // returns the statements that prepare others on a connection, or is nil
}

// Connect implements driver.Connector.
func (g guarded) Connect(ctx context.Context) (driver.Conn, error) {
	conn, err := g.Connector.Connect(ctx)
	if err != nil {
		return nil, err
	}
	if err := g.enter(ctx, conn); err != nil {
		conn.Close()
		return nil, err
	}
	if g.prepare != nil {
		if _, err := conn.(driver.ExecerContext).ExecContext(ctx, g.prepare(), nil); err != nil {
			conn.Close()
			return nil, err
		}
	}
	return conn, nil
}

// enter takes the lock of the kind on conn, and then looks for that of the other.
func (g guarded) enter(ctx context.Context, conn driver.Conn) error {
	execer, ok := conn.(driver.ExecerContext)
	if !ok {
		return fmt.Errorf("store: the driver cannot execute a statement that is not prepared")
	}
	table := "'" + strings.ReplaceAll(g.table, "'", "''") + "'::regclass::oid"
	result, err := execer.ExecContext(ctx, fmt.Sprintf("SELECT pg_advisory_lock_shared(%d, %s::int4);\n"+
		"SELECT 1 FROM pg_locks WHERE locktype = 'advisory' AND classid = %d AND objid = %s AND objsubid = 2"+
		" AND database = (SELECT oid FROM pg_database WHERE datname = current_database())",
		g.own.number, table, g.other.number, table), nil)
	if err != nil {
		return err
	}
	others, err := result.RowsAffected()
	if err != nil {
		return err
	}
	if others > 0 {
		return fmt.Errorf("store: a server uses the table %s with %s, and this one is for %s: "+
			"stop all servers of the table before you change its Store", g.table, g.other.name, g.own.name)
	}
	return nil
}
