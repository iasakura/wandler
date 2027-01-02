package store

import (
	"context"
	"crypto/sha256"
	"database/sql"
	"database/sql/driver"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"fmt"
	"math"
	"slices"
	"strconv"
	"strings"
	"sync"
)

// Postgres is a Store in one table of a PostgreSQL database, the table that SQL describes. It locks the
// keys of a transaction, where SQL leaves it to the isolation level SERIALIZABLE to find conflicts. So
// transactions on different keys do not make each other fail. Get, List and Commit take one round trip each, and many
// Gets that wait at the same time share one (together.go).
//
// The tables of kv that the program has declared (Declare) are in SQL tables of their own, with typed columns.
// columns.go describes them, and says why all of the following holds for them too.
//
// Every program that changes the table must do so with Postgres, and none with SQL: a transaction that
// takes no locks is not seen by those that do. A Postgres from OpenPostgres sees to that (kinds.go).
//
// # Why it is what Store asks for
//
// The Commit of a transaction that writes is one transaction of the database, at the isolation level
// READ COMMITTED. Its statements are sent together, and the database carries them out one by one:
//
//	BEGIN ISOLATION LEVEL READ COMMITTED
//	SELECT pg_advisory_xact_lock(n)          for each key that it writes, and each table that it has listed
//	SELECT pg_advisory_xact_lock_shared(n)   for each other key that it has read, and each other table that
//	                                         it writes to, all in the order of n
//	a statement for each key that it has read, and each page: if it is not as the transaction read it, note that
//	a statement for each write, in their order: if nothing is noted, write
//	COMMIT
//	a statement that returns a row if nothing is noted
//
// where n is the number of the key, a hash of its table and itself (lockNumber), or the number of the table
// (tableNumber). The moment at which such
// a Commit takes effect is the one at which the database makes the transaction visible to others, which it
// does at once for all that the transaction wrote. For a Get or List, and for a Commit that writes nothing, it is
// the one at which the only statement takes its snapshot, which has all of the transactions that are
// visible then, and nothing of the others. All these moments are on one server, so they are in one
// order, and each is between the call and the return. What is left is that at its moment a Commit that
// writes finds every key and every page as it was read:
//
//  1. When the first statement that looks at a key or a page starts, the transaction has all its locks: each
//     statement starts after the one before it has ended, and a lock is taken when its statement ends.
//  2. Until the transaction ends nobody else changes a key that it has locked. Whoever changes a key does
//     it in a transaction that holds the exclusive lock of its number until its end, and nobody gets that
//     while another holds the number, shared or exclusive. Nobody changes, adds or removes any key of a
//     table that the transaction has listed: whoever does so holds the shared lock of the table until its
//     end, and nobody gets that while another holds the exclusive one.
//  3. Each statement that looks sees what all earlier owners of the locks have written. At READ COMMITTED each
//     statement takes a new snapshot when it starts, and a transaction that commits lets go of its locks
//     only after it has become visible. (At REPEATABLE READ and above, the snapshot would be that of the
//     first statement, from before it waited for the locks: the transaction would miss what it waited
//     for. Hence the level is part of BEGIN, whatever the default of the database is. Hence, too, the
//     locks are not taken in a statement that reads.)
//  4. So it sees the present value of its key or the present rows of its page, and they stay so until the
//     transaction has become visible, but for what the transaction writes itself. That comes after all that look.
//     So it does not matter that each of them has a snapshot of its own.
//
// If one of them notes a difference, no statement writes, and the transaction commits nothing: Commit returns Failed.
// If one of the statements has an error, PostgreSQL carries out none of the others, the COMMIT included.
//
// So transactions that write to a table without listing it do not wait for each other because of the table. One that
// has listed a table and writes, to whatever table, waits for all that write to it, and they wait for that one, from
// its Commit to its end. A transaction that writes nothing takes no lock: no List, and no Commit of a transaction that
// only read, waits for anybody or makes anybody wait.
//
// Two keys, or a key and a table, may have the same number. Then a transaction may wait for one that it has
// nothing to do with, and that is all: 2 holds for numbers, so it holds for keys.
//
// There is no deadlock. Every transaction takes its locks in the order of the numbers, and each once, in
// the stronger of the two kinds if it needs both. So one that waits for a number holds
// only smaller ones, and no circle of waiting transactions can close. After the locks it waits for
// nothing: another transaction that had the same row would have its lock. Other programs may use
// advisory locks in the same database. They make transactions wait if they use the same numbers, and
// if they do not keep to the order there can be a deadlock: PostgreSQL then ends one of the
// transactions, and Commit returns Failed.
//
// # Prepared statements
//
// PostgreSQL needs more time to understand the statements that look and write, and to make plans for them, than to
// carry them out. So they are prepared once on each connection (PREPARE), and a transaction has an EXECUTE for each.
//
// PostgreSQL keeps the plan of a prepared statement. If the table is small then, the plan can be to read all of it, and
// that stays so when the table grows, until it is analyzed again. So the settings of the connection rule out such plans
// (useIndex): every statement here finds its rows with the index of the primary key.
//
// On a connection that does not have them, a transaction fails with error 26000 in its first statement after the BEGIN,
// which is one of them. So it has waited for no lock and written nothing. Then start prepares them, and sends the
// transaction again. OpenPostgres prepares them when it makes a connection: then there is no error, which PostgreSQL
// would write to its log. Their names have a hash of all their texts, because a pooler can have connections on which
// another version of this program, or a Postgres for another table, has prepared its own. Each SQL table of a
// declaration has such a set of statements too, and a transaction that uses it looks for it in the same way.
//
// The statements of Get and List, and that of a Commit that only reads, have parameters. A driver can prepare those by
// itself, and keep them, as their texts are always the same.
//
// # Errors
//
// Commit returns Failed if the database says so, or reports an error that it can only have found before the
// COMMIT, or if the transaction is still open after the error (isOpen). If the connection is lost after the
// statements were sent, it returns Unknown: the database may carry them out to the end without anybody
// there. This is so for the whole Commit, where SQL returns Unknown only if the connection is lost in the
// last round trip.
//
// Commit does not ask the database afterwards what became of the transaction, for these reasons:
//
//   - pg_xact_status can be wrong. It takes the number of a transaction, and after a crash PostgreSQL gives
//     a number out again if the transaction that had it left nothing in the log. Then it says "committed" of a
//     transaction that never was, because another one with that number has committed. (We saw that with 17.12.)
//     Also, the number would have to be known before the connection is lost, which takes one more round trip.
//   - Error 57P01, "terminating connection due to administrator command", does not say that the transaction was
//     not committed. If log_min_duration_statement is set, it can come right after the COMMIT.
//
// What would do is a second table, in which each transaction writes a random number of its own, and where one that
// wants to know puts the number itself, which fails if the transaction was committed, and makes the transaction
// fail if it was not. That is one more row for each Commit, and rows to clean up, so it is not done here.
//
// # What it asks of PostgreSQL
//
//   - The locks, READ COMMITTED and the order of step 3 are on one server: no failover to a replica that may
//     lack a commit, and no reading from a standby.
//   - synchronous_commit is not off: then a commit can be visible, and lost in a crash.
//   - A pooler between the program and PostgreSQL must keep the statements that are sent together on one
//     connection. PgBouncer does with pool_mode session or transaction, not with statement. What OpenPostgres
//     promises needs session.
//   - The table has no triggers and rules that change other rows, and nothing else writes to it.
//   - Each lock needs room in a table of the server, for max_locks_per_transaction × (max_connections +
//     max_prepared_transactions) locks in all. A transaction that finds no room fails.
//
// Settings of the planner do not matter: a plan changes how a statement finds its rows, not which snapshot
// it has.
//
// The driver must send a statement without parameters as it is, also if it is several statements with
// semicolons, and must return the number of rows of the last one. It must send a string as a parameter of the type
// bytea[] as it is. It must return driver.ErrBadConn only if it has sent nothing, as package driver asks. Its errors
// from the database must have a method SQLState. pgx does all this.
type Postgres struct {
	// DB is the database. Set a limit for its connections (SetMaxOpenConns): PostgreSQL has room for some only.
	DB *sql.DB
	// Table is the name of the table. Two Postgres with different tables in one database share their locks:
	// the numbers do not depend on the table, which may have several names ("kv", "public.kv").
	Table string
	turns turns // whose turn it is to get a connection
	uses  uses  // the declared tables that it has used
	once  sync.Once
	rest  *relation // what undeclared returns, after once
}

// A relation is a table of SQL that has rows of kv: the one for all that is not declared, or one of those of a
// declaration (columns.go).
type relation struct {
	name       string   // as SQL writes it
	id         []column // its primary key. The last has the key of kv, and one before that says of which table the row is
	others     []column // its other columns
	isDeclared bool
	fields     []column // of a declared table: the columns that make the value, in their order
	indexed    int      // of an index: which of the fields is in id
	hash       string   // of the prepared statements
}

// newRelation returns r with its hash.
func newRelation(r relation) *relation {
	hash := sha256.New()
	for _, p := range r.prepared() {
		hash.Write([]byte(p.verb + p.types + p.text + ";"))
	}
	r.hash = hex.EncodeToString(hash.Sum(nil)[:8])
	return &r
}

// undeclared returns the relation with the rows of all tables that are not declared.
func (s *Postgres) undeclared() *relation {
	s.once.Do(func() {
		s.rest = newRelation(relation{name: s.Table, id: []column{{"tab", ofBytes}, {"k", ofBytes}},
			others: []column{{"v", ofBytes}}})
	})
	return s.rest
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

// tableNumber returns the number that stands for table as a whole. What it hashes begins with 255, and what lockNumber
// hashes does not: no table has a name that long.
func tableNumber(table string) int64 {
	hash := sha256.Sum256([]byte("\xfftable " + table))
	return int64(binary.BigEndian.Uint64(hash[:]))
}

// lockAll returns the statements that take the locks of a transaction, in the order of the numbers.
func lockAll(reads []Read, pages []Page, writes []Write) string {
	isExclusive := map[int64]bool{}
	for _, r := range reads {
		isExclusive[lockNumber(r.Table, r.Key)] = false
	}
	for _, w := range writes {
		isExclusive[tableNumber(w.Table)] = false
	}
	for _, w := range writes {
		isExclusive[lockNumber(w.Table, w.Key)] = true
	}
	for _, p := range pages {
		isExclusive[tableNumber(p.Table)] = true
	}
	numbers := make([]int64, 0, len(isExclusive))
	for n := range isExclusive {
		numbers = append(numbers, n)
	}
	slices.Sort(numbers)
	var text strings.Builder
	for _, n := range numbers {
		text.WriteString(lockOne(n, isExclusive[n]))
	}
	return text.String()
}

// lockOne returns the statement that takes the lock n.
func lockOne(n int64, isExclusive bool) string {
	name := "pg_advisory_xact_lock_shared"
	if isExclusive {
		name = "pg_advisory_xact_lock"
	}
	return "SELECT " + name + "(" + strconv.FormatInt(n, 10) + ");\n"
}

// literal returns an expression whose value is s. It has no other characters of s than hexadecimal digits, so
// nothing in s can end it.
func literal(s string) string {
	return "decode('" + hex.EncodeToString([]byte(s)) + "', 'hex')"
}

// literals returns the literals of values.
func literals(values []string) []string {
	var expressions []string
	for _, value := range values {
		expressions = append(expressions, literal(value))
	}
	return expressions
}

// literalArray returns an array of the values of column.
func literalArray(rows []Row, column func(Row) string) string {
	var values []string
	for _, row := range rows {
		values = append(values, column(row))
	}
	return "ARRAY[" + strings.Join(literals(values), ", ") + "]"
}

// names returns the names of columns, for a list of SQL.
func names(columns []column) string {
	var text []string
	for _, c := range columns {
		text = append(text, c.name)
	}
	return strings.Join(text, ", ")
}

// from returns what follows FROM in a query for rows, and what goes before the names of the columns there. A declared
// table may have a column with the name k. Without the t, ORDER BY would take that for the k that SELECT makes.
func (r *relation) from() (name string, of string) {
	if !r.isDeclared {
		return r.name, ""
	}
	return r.name + " AS t", "t."
}

// where returns a condition for rows. With the operator "=" it is that the columns of the id are those of at, which are
// expressions for their plain forms. With ">" the last one, the key, comes after that of at. The condition is about
// the columns themselves, so that PostgreSQL can use the index of the primary key. of goes before their names.
func (r *relation) where(of string, operator string, at []string) string {
	var conditions []string
	for i, c := range r.id {
		if i < len(r.id)-1 {
			conditions = append(conditions, of+c.name+" = "+c.typed(at[i]))
		} else {
			conditions = append(conditions, of+c.name+" "+operator+" "+c.typed(at[i]))
		}
	}
	return strings.Join(conditions, " AND ")
}

// value returns an expression for the value in kv of a row. of goes before the names of the columns.
func (r *relation) value(of string) string {
	if !r.isDeclared {
		return of + "v"
	}
	return valueFrom(r.fields, of)
}

// page returns a query for the rows of a page. Its parameters are the table and the key after which the page begins, as
// location.at has them, and the limit, all as expressions.
func (r *relation) page(at []string, limit string) string {
	name, of := r.from()
	key := of + r.id[len(r.id)-1].name
	row := "k, v"
	if r.isDeclared {
		row = "convert_to(" + key + ", 'UTF8') AS k, " + r.value(of) + " AS v"
	}
	return "SELECT " + row + " FROM " + name + " WHERE " + r.where(of, ">", at) + " ORDER BY " + key + " LIMIT " + limit
}

// sqlLimit returns limit as a number that PostgreSQL has. No table has more rows.
func sqlLimit(limit uint64) int64 {
	return int64(min(limit, math.MaxInt64))
}

// hasPages returns a condition: the query of each page returns the rows given there.
func (s *Postgres) hasPages(pages []Page) string {
	conditions := []string{}
	for _, p := range pages {
		in, err := s.locate(p.Table)
		if err != nil || !in.canHave(p.After) {
			if err == nil && in.isEmpty && len(p.Rows) == 0 {
				conditions = append(conditions, "true") // the table can have no rows
				continue
			}
			return "false" // List does not return such a page
		}
		page := "(" + in.page(literals(in.at(p.After)), strconv.FormatInt(sqlLimit(p.Limit), 10)) + ") AS page"
		if len(p.Rows) == 0 {
			conditions = append(conditions, "NOT EXISTS (SELECT FROM "+page+")")
		} else {
			// IS TRUE because array_agg of no rows is NULL.
			conditions = append(conditions, "(SELECT array_agg(k ORDER BY k) = "+
				literalArray(p.Rows, func(row Row) string { return row.Key })+" AND array_agg(v ORDER BY k) = "+
				literalArray(p.Rows, func(row Row) string { return row.Value })+" FROM "+page+") IS TRUE")
		}
	}
	return strings.Join(conditions, "\n AND ")
}

// hasReads returns a condition: each of the keys has the value that is given there, or none if Found is false.
func (s *Postgres) hasReads(reads []Read) string {
	conditions := []string{"true"}
	for _, r := range reads {
		in, err := s.locate(r.Table)
		if err == nil && in.canHave(r.Key) {
			conditions = append(conditions, in.valueOf(literals(in.at(r.Key)))+" IS NOT DISTINCT FROM "+contentOf(r))
		} else if err != nil || r.Found {
			return "false"
		}
	}
	return strings.Join(conditions, "\n AND ")
}

// contentOf is an expression for what a transaction has read: a value, or NULL for none.
func contentOf(r Read) string {
	if !r.Found {
		return "NULL"
	}
	return literal(r.Value)
}

// valueOf is an expression for the value of a key, or NULL if it has none. at is as for where.
func (r *relation) valueOf(at []string) string {
	return "(SELECT " + r.value("t.") + " FROM " + r.name + " AS t WHERE " + r.where("t.", "=", at) + ")"
}

// arrayElement returns s as an element for array.
func arrayElement(s string) string {
	return `"\\x` + hex.EncodeToString([]byte(s)) + `"`
}

// array returns an array of bytea in the form that it has as a parameter.
func array(elements []string) string {
	return "{" + strings.Join(elements, ",") + "}"
}

// The variable wandler.committed of the session is "yes" in a transaction until a key or a page is found that is not
// as the transaction has read it, and then "no".
const (
	refuse   = "SELECT set_config('wandler.committed', 'no', false)"
	isAsRead = "current_setting('wandler.committed') = 'yes'"
)

// A prepared is a statement that is prepared on a connection.
type prepared struct {
	verb  string
	types string // of the parameters
	text  string
}

// What the prepared statements do.
const (
	expect = "expect" // expect notes that everything is as read, until look finds something
	look   = "look"   // look notes it if the value of a key is not the third parameter, where NULL stands for none
	put    = "put"    // put sets the value of a key if everything is as read
	remove = "remove" // remove removes a key if everything is as read
)

// placeholders returns $1, $2 and so on, n of them.
func placeholders(n int) []string {
	var text []string
	for i := range n {
		text = append(text, "$"+strconv.Itoa(i+1))
	}
	return text
}

// prepared returns the statements that a transaction needs for r. The parameters are plain forms: first those of the
// columns of the id, and then that of the value for look, and those of the other columns for put.
func (r *relation) prepared() []prepared {
	types := func(n int) string { return " (" + strings.Join(slices.Repeat([]string{"bytea"}, n), ", ") + ")" }
	id, columns := len(r.id), slices.Concat(r.id, r.others)
	var values, updates []string
	for i, c := range columns {
		values = append(values, c.typed("$"+strconv.Itoa(i+1)))
	}
	for _, c := range r.others {
		updates = append(updates, c.name+" = excluded."+c.name)
	}
	update := "UPDATE SET " + strings.Join(updates, ", ")
	if len(updates) == 0 {
		update = "NOTHING"
	}
	// In ON CONFLICT, excluded is the row that is to be put. The t is there for a declared table with the name excluded:
	// without it PostgreSQL would not know which of the two is meant, and prepare nothing on any connection.
	return []prepared{
		{expect, "", "SELECT set_config('wandler.committed', 'yes', false)"},
		{look, types(id + 1), refuse + " WHERE " + r.valueOf(placeholders(id)) + " IS DISTINCT FROM $" + strconv.Itoa(id+1)},
		{put, types(len(columns)), "INSERT INTO " + r.name + " AS t (" + names(columns) + ") SELECT " +
			strings.Join(values, ", ") + " WHERE " + isAsRead + " ON CONFLICT (" + names(r.id) + ") DO " + update},
		{remove, types(id), "DELETE FROM " + r.name + " WHERE " + r.where("", "=", placeholders(id)) + " AND " + isAsRead},
	}
}

// statement returns the name under which the statement for verb is prepared. It is another one if any of the statements
// has another text.
func (r *relation) statement(verb string) string {
	return "wandler_" + verb + "_" + r.hash
}

// prepare returns the statements that prepare those of r on a connection that has none of them.
func (r *relation) prepare() string {
	text := ""
	for _, p := range r.prepared() {
		text += "PREPARE " + r.statement(p.verb) + p.types + " AS " + p.text + ";\n"
	}
	return text
}

// useIndex makes PostgreSQL find rows with an index where there is one.
const useIndex = "SET enable_seqscan = off;\nSET enable_bitmapscan = off;\n"

// prepareAll returns the statements that prepare a new connection for all that a transaction needs.
func (s *Postgres) prepareAll() string {
	text := useIndex
	for _, r := range s.relations() {
		text += r.prepare()
	}
	return text
}

// prepareMissing prepares the statements that a transaction needs and that conn does not have.
func (s *Postgres) prepareMissing(conn *sql.Conn) error {
	text := useIndex
	for _, r := range s.relations() {
		// Without parameters, and only for the number of rows: a driver may prepare other queries, and if somebody has
		// removed the prepared statements of the connection, those of the driver are missing too.
		result, err := conn.ExecContext(context.Background(), "SELECT 1 FROM pg_prepared_statements WHERE name = '"+
			r.statement(expect)+"'")
		if err != nil {
			return err
		}
		if outcomeOf(result) != Committed {
			text += r.prepare()
		}
	}
	_, err := conn.ExecContext(context.Background(), text)
	return err
}

// execute returns the statement that carries out a prepared one.
func execute(name string, parameters ...string) string {
	return "EXECUTE " + name + " (" + strings.Join(parameters, ", ") + ");\n"
}

// transaction returns the statements of a transaction that writes. The last one returns one row if the
// transaction was committed with its writes, and none if a key or page was not as read, so that it wrote nothing.
func (s *Postgres) transaction(reads []Read, pages []Page, writes []Write) string {
	return begin + s.checkAndWrite(reads, pages, writes)
}

const begin = "BEGIN ISOLATION LEVEL READ COMMITTED;\n"

// checkAndWrite returns the statements of transaction after the first.
//
// For a transaction that can never be committed they only say so: with a write that puts no row into a declared table,
// for example, or with a declared table that cannot be used.
func (s *Postgres) checkAndWrite(reads []Read, pages []Page, writes []Write) string {
	var looks, changes strings.Builder
	var used []*relation // those of declared tables
	run := func(text *strings.Builder, in location, verb string, parameters []string) {
		if in.isDeclared && !slices.Contains(used, in.relation) {
			used = append(used, in.relation)
		}
		text.WriteString(execute(in.statement(verb), parameters...))
	}
	const end = "COMMIT;\nSELECT 1 WHERE " + isAsRead
	never := s.expect() + refuse + ";\n" + end
	for _, r := range reads {
		in, err := s.locate(r.Table)
		if err == nil && in.canHave(r.Key) {
			run(&looks, in, look, append(literals(in.at(r.Key)), contentOf(r)))
		} else if err != nil || r.Found {
			return never
		}
	}
	if len(pages) > 0 {
		looks.WriteString(refuse + " WHERE NOT (" + s.hasPages(pages) + ");\n")
	}
	for _, w := range writes {
		in, err := s.locate(w.Table)
		if err != nil {
			return never
		}
		if w.Delete {
			if in.canHave(w.Key) { // otherwise it has no value
				run(&changes, in, remove, literals(in.at(w.Key)))
			}
			continue
		}
		row, isRow := in.row(w.Key, w.Value)
		if !isRow {
			return never
		}
		run(&changes, in, put, literals(row))
	}
	return s.expect() + expectDeclared(used) + lockAll(reads, pages, writes) + looks.String() + changes.String() + end
}

// expect returns the statement with which a transaction begins, after the BEGIN. It fails if the prepared statements
// for the undeclared tables are not on the connection: start relies on that.
func (s *Postgres) expect() string {
	return "EXECUTE " + s.undeclared().statement(expect) + ";\n"
}

// toSavepoint is the statement with which a transaction goes back to where it was before expectDeclared.
const toSavepoint = "ROLLBACK TO SAVEPOINT wandler"

// expectDeclared returns statements that fail, as expect does, if those for used are not on the connection.
func expectDeclared(used []*relation) string {
	if len(used) == 0 {
		return ""
	}
	text := "SAVEPOINT wandler;\n"
	for _, r := range used {
		text += "EXECUTE " + r.statement(expect) + ";\n"
	}
	return text + "RELEASE SAVEPOINT wandler;\n"
}

// Get implements Store.
func (s *Postgres) Get(table string, key string) (string, bool, error) {
	contents, err := s.contents([]place{{table, key}})
	if err != nil {
		return "", false, err
	}
	return contents[0].value, contents[0].found, nil
}

// List implements Store.
func (s *Postgres) List(table string, after string, limit uint64) ([]Row, error) {
	return s.list(s.DB, table, after, limit)
}

// A querier is the database, with any of its connections, or the one connection of a transaction.
type querier interface {
	QueryRowContext(ctx context.Context, query string, args ...any) *sql.Row
	QueryContext(ctx context.Context, query string, args ...any) (*sql.Rows, error)
}

// list returns the rows of a page.
func (s *Postgres) list(on querier, table string, after string, limit uint64) ([]Row, error) {
	in, err := s.locate(table)
	if err != nil || in.isEmpty {
		return nil, err
	}
	if !in.canHave(after) {
		return nil, fmt.Errorf("store: no key of the declared table %q is before or after %q", table, after)
	}
	at := in.at(after)
	query := in.page(placeholders(len(at)), "$"+strconv.Itoa(len(at)+1))
	return scan(on.QueryContext(context.Background(), query, append(parameters(at), sqlLimit(limit))...))
}

// parameters returns values as parameters of the type bytea.
func parameters(values []string) []any {
	var out []any
	for _, value := range values {
		out = append(out, []byte(value))
	}
	return out
}

// read returns the value of key in table, and whether it has one.
func (s *Postgres) read(on querier, table string, key string) (string, bool, error) {
	in, err := s.locate(table)
	if err != nil || !in.canHave(key) {
		return "", false, err
	}
	name, of := in.from()
	at := in.at(key)
	var value []byte
	err = on.QueryRowContext(context.Background(), "SELECT "+in.value(of)+" FROM "+name+" WHERE "+
		in.where(of, "=", placeholders(len(at))), parameters(at)...).Scan(&value)
	if errors.Is(err, sql.ErrNoRows) {
		return "", false, nil
	}
	if err != nil {
		return "", false, err
	}
	return string(value), true, nil
}

// Commit implements Store.
func (s *Postgres) Commit(reads []Read, pages []Page, writes []Write) uint64 {
	if len(writes) == 0 {
		return s.commitReads(reads, pages)
	}
	return s.commit(s.transaction(reads, pages, writes))
}

// commitReads is Commit for a transaction that writes nothing. One statement looks at everything, in one snapshot.
func (s *Postgres) commitReads(reads []Read, pages []Page) uint64 {
	if len(pages) > 0 {
		// Without parameters, so that the driver does not prepare it: the next one has another text.
		result, err := s.DB.Exec("SELECT 1 WHERE " + s.hasReads(reads) + "\n AND " + s.hasPages(pages))
		if err != nil {
			return Failed
		}
		return outcomeOf(result)
	}
	if len(reads) == 0 {
		return Committed
	}
	places := make([]place, len(reads))
	for i, r := range reads {
		places[i] = place{r.Table, r.Key}
	}
	contents, err := s.contents(places)
	if err != nil {
		return Failed
	}
	for i, r := range reads {
		if contents[i].found != r.Found || r.Found && contents[i].value != r.Value {
			return Failed
		}
	}
	return Committed
}

// commit sends the statements of a transaction that writes, and returns its outcome.
func (s *Postgres) commit(statements string) uint64 {
	conn, err := s.connect()
	if err != nil {
		return Failed
	}
	result, err := s.start(conn, statements, "ROLLBACK")
	return s.finish(conn, result, err)
}

// start sends statements that begin with expect, after a begin if undo is ROLLBACK. If prepared statements are
// missing on conn, they have done nothing but fail, before they waited for any lock. Then start goes back with the
// statement undo, prepares what is missing, and sends statements again.
func (s *Postgres) start(conn *sql.Conn, statements string, undo string) (sql.Result, error) {
	result, err := conn.ExecContext(context.Background(), statements)
	if stateOf(err) != notPrepared {
		return result, err
	}
	_, err = conn.ExecContext(context.Background(), undo)
	if err == nil {
		err = s.prepareMissing(conn)
	}
	if err != nil {
		drop(conn) // it may have some of them
		return nil, driver.ErrBadConn
	}
	return conn.ExecContext(context.Background(), statements)
}

// finish returns the outcome of a transaction whose last statements, those of checkAndWrite, returned result and err. It
// gives conn back.
func (s *Postgres) finish(conn *sql.Conn, result sql.Result, err error) uint64 {
	if err == nil {
		s.release(conn)
		return outcomeOf(result)
	}
	wroteNothing := beforeCommit(err) || stateOf(err) != "" && isOpen(conn)
	// After an error before the COMMIT the transaction is still open on the connection, without its locks.
	s.abandon(conn)
	if wroteNothing {
		return Failed
	}
	return Unknown
}

// isOpen says whether conn is in a transaction that has failed and waits for its ROLLBACK. Then PostgreSQL refuses each
// statement with the error 25P02, and it has not carried out the COMMIT: after that, and after an error in it, the
// connection is in no transaction.
func isOpen(conn *sql.Conn) bool {
	_, err := conn.ExecContext(context.Background(), "SELECT 1")
	return stateOf(err) == "25P02"
}

// outcomeOf returns the outcome of a transaction that ended without an error. Its last statement returned a row if
// all keys and pages were as the transaction had read them.
func outcomeOf(result sql.Result) uint64 {
	rows, err := result.RowsAffected()
	if err != nil {
		return Unknown
	}
	if rows == 0 {
		return Failed
	}
	return Committed
}

// beforeCommit says whether err, from the statements of transaction, shows by itself that the database has not
// carried out the COMMIT, and never will. That is so if nothing was sent, and for the errors of the
// statements before it: about data (class 22), constraints (23), the state of the transaction (25), a deadlock
// or another rollback (40), and names and permissions (26 and 42). Two of the classes have errors that can come after
// the COMMIT: see mayFollowCommit.
//
// Errors that the last statement can have too, and all others, say nothing. Examples are 57014 for a statement that took
// too long, and 55P03 for a lock that was not to be had in time: the last statement looks for current_setting in the
// catalog, and may wait there while somebody does a VACUUM FULL. For these, isOpen asks the database.
func beforeCommit(err error) bool {
	if errors.Is(err, driver.ErrBadConn) {
		return true
	}
	state := stateOf(err)
	return len(state) == 5 && slices.Contains([]string{"22", "23", "25", "26", "40", "42"}, state[:2]) &&
		!slices.Contains(mayFollowCommit, state)
}

// mayFollowCommit has the errors of the classes of beforeCommit that can come after the COMMIT: 25P04, as the last
// statement is a transaction too, which can take longer than the setting transaction_timeout of PostgreSQL 17 (we saw
// that with 17.12), and 40003, which says that it is not known whether a statement was completed.
var mayFollowCommit = []string{"25P04", "40003"}

// notPrepared is the SQLSTATE of an EXECUTE of a statement that is not prepared (invalid_sql_statement_name).
const notPrepared = "26000"

// stateOf returns the SQLSTATE of an error of the database, or "" if err is none.
func stateOf(err error) string {
	var state interface{ SQLState() string }
	if !errors.As(err, &state) {
		return ""
	}
	return state.SQLState()
}
