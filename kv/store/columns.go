package store

import (
	"context"
	"database/sql"
	"errors"
	"fmt"
	"log"
	"maps"
	"math"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"
	"unicode/utf8"
)

// A program can declare a table of kv whose values are rows with columns (Declare). Postgres then keeps it in SQL
// tables with these columns, so that psql and other programs can read it as any other table. Package kv/rows declares
// its tables and makes the values.
//
// A declaration changes only where the rows are. A table of kv is still a map from keys to values, as the model has it,
// also for a program that writes what is no row. Memory and SQL ignore declarations: SQL keeps the rows with all others,
// and never looks into the SQL tables described here (kinds.go).
//
// # Where the rows are
//
// Let orders be declared with the columns id, user and total, of which the first is always the key, and with an index
// of user. Then the rows of two kinds of tables of kv are in two SQL tables:
//
//	the table of kv        its rows are
//	orders                 those of "orders", with the primary key ("id")
//	orders/user/V          those of "orders_by_user" with V in the column "user", with the primary key ("user", "id")
//
// V is all that follows the second "/". If user were a number, V would be the decimal one.
//
// The value in kv has a field for each column but the key: the length of its plain form in bytes, ":", and the plain
// form. The plain form is the text itself, or a number in decimal: an int itself, a time as the seconds since 1970,
// and a bool as 0 or 1.
//
// An SQL table has what is written to its tables of kv, and nothing else. That "orders_by_user" has the same rows as
// "orders" is up to the program, and proved for package kv/rows.
//
// No other table of kv whose name begins with orders/ has rows: a read of it fails, and a transaction that writes to it
// does not commit. The tables of kv that are not declared are together in one SQL table, Postgres.Table, as before.
//
// # Why it is what Store asks for
//
// The comment of Postgres has an argument in four steps. They are about the locks, the order of the statements, and
// the level READ COMMITTED. Nothing of that depends on where a row is: the numbers of the locks are of the names and
// keys of kv, and a transaction takes the same locks and sends its statements in the same order. Only how a statement
// finds a row, and how it makes the value, is different. So the argument needs two things more.
//
//  1. Each key of each table of kv has a row of its own, and no other key has it. The names of the SQL tables are all
//     different: Declare sees to that. In one of them the primary key has the key, and V before it. A key or a V is
//     taken only in the one form that its SQL value has (takes): a text that is UTF-8 without a zero byte, which the
//     database keeps byte for byte, or a number without leading zeros. Texts have the collation C, which compares
//     bytes. So rows are equal in SQL only if they are in kv, and the order of the keys is that of their bytes.
//  2. What a transaction puts is what others read. SQL computes the value from the columns. So Postgres carries out a
//     Put only if the value is the very text that SQL will compute (parse): it has one field for each column and
//     nothing else, each length is right and has no leading zeros, and each plain form is one that its column takes.
//     If not, nothing of the transaction is written and Commit returns Failed. The model allows that for every
//     Commit.
//
// This is trusted, and not proved: for each value that parse lets through, the expression of valueFrom gives the same
// bytes back. TestPostgresColumnsRoundTrip compares them for many rows.
//
// A key or a V that its column does not take never has a value, whoever writes. So a Get of it finds nothing, and a
// List of such a table is empty, without asking the database. A List that is to begin after what is no key fails.
//
// # The SQL tables
//
// When a Postgres first uses a declared table, it makes the SQL tables if they are not there, on a connection of its
// own (create). Then it looks whether they have the columns, the types and the primary key that they should have, and
// whether the table of the undeclared ones has rows of this name, from before it was declared: nobody would see them
// any more. If something is wrong, all calls that use the table fail until the program starts again, and the log says
// why, once. If the database could not be asked, the next call tries again. Postgres never changes an SQL table that
// is there.
//
// OpenPostgres does so for all that is declared when it is called. That is the better time: a call that needs a table
// that is not ready waits for it, but not longer than patience, and then it fails.
//
// The prepared statements for an SQL table are a set of their own. A transaction that needs such sets begins with one
// statement of each, before it takes any lock. If one is missing, start prepares it, and sends the transaction again.
// A Commit of a transaction that has locked keys before must not give these locks up then. So these first statements
// are in a savepoint, and start goes back to that.
//
// # What it asks of PostgreSQL and of those who run it
//
//   - The encoding of the database is UTF8. Postgres looks at that too.
//   - Nobody else writes to these tables, changes them, or gives them triggers, while a server runs. Nobody drops
//     them: then no new connection of a server works, as it cannot prepare its statements. Any program may read them.
//     One that reads several sees them as of one moment if it does so in one statement, or in a transaction at
//     REPEATABLE READ.
//   - All servers that use a table declare it, with the same shape. One that does not declare it looks for the rows
//     among those of the undeclared tables, and finds nothing. So before a program declares a name that was in use,
//     stop all servers, and move the rows.
//   - All servers find the SQL tables by their bare names, so they need the same search_path. Two Postgres in one
//     database share the declared tables, also if the Table of each is another one. They share the locks too, so that
//     is right.

// A Shape is what a declared table looks like: its name, its columns, of which the first is the key, and the columns
// with an index, as positions in Columns. Names are a lower-case letter and then lower-case letters, digits and "_".
type Shape struct {
	Name    string
	Columns []ShapeColumn
	Indexes []uint64
}

// A ShapeColumn is a column of a declared table. Kind is 0 for a text, 1 for an int, from 0 to 1<<63 - 1, 2 for a
// time in seconds since 1970, until the end of the year 9999, and 3 for a bool. The first column of a table is a
// text.
type ShapeColumn struct {
	Name string
	Kind uint64
}

// The kinds of columns. A column of ofBytes is in no Shape: those of the table of the undeclared ones are so.
const (
	ofText uint64 = iota
	ofInt
	ofTime
	ofBool
	ofBytes
)

// lastSecond is the last second of the year 9999.
const lastSecond = 253402300799

// A column is a column of an SQL table, with its name as SQL writes it.
type column struct {
	name string
	kind uint64
}

// sqlType returns the type of c, as SQL writes it and as format_type does.
func (c column) sqlType() string {
	return []string{`text COLLATE "C"`, "bigint", "timestamp with time zone", "boolean", "bytea"}[c.kind]
}

// takes says whether plain is the plain form of a value that c can have. A value has one plain form only.
func (c column) takes(plain string) bool {
	switch c.kind {
	case ofText:
		return utf8.ValidString(plain) && !strings.Contains(plain, "\x00")
	case ofInt:
		return isNumber(plain, math.MaxInt64)
	case ofTime:
		return isNumber(plain, lastSecond)
	case ofBool:
		return isNumber(plain, 1)
	default:
		return true
	}
}

// isNumber says whether text is a number up to most in decimal, without leading zeros.
func isNumber(text string, most uint64) bool {
	n, err := strconv.ParseUint(text, 10, 64)
	return err == nil && n <= most && strconv.FormatUint(n, 10) == text
}

// typed returns an expression for the value of the type of c whose plain form is that of the expression plain, a bytea.
func (c column) typed(plain string) string {
	switch c.kind {
	case ofText:
		return "convert_from(" + plain + ", 'UTF8')"
	case ofInt:
		return "convert_from(" + plain + ", 'UTF8')::bigint"
	case ofTime:
		// The number is a double precision then, which has all numbers up to lastSecond, and all in microseconds.
		return "to_timestamp(convert_from(" + plain + ", 'UTF8')::bigint)"
	case ofBool:
		return "convert_from(" + plain + ", 'UTF8')::boolean"
	default:
		return plain
	}
}

// plain returns an expression, a text, for the plain form of what c has in a row. of goes before the name of c.
func (c column) plain(of string) string {
	switch c.kind {
	case ofInt:
		return of + c.name + "::text"
	case ofTime:
		return "extract(epoch from " + of + c.name + ")::bigint::text"
	case ofBool:
		return of + c.name + "::int::text"
	default:
		return of + c.name
	}
}

// valueFrom returns an expression for the value in kv of a row with fields in these columns. parse is its inverse.
func valueFrom(fields []column, of string) string {
	text := []string{"''"}
	for _, c := range fields {
		text = append(text, "octet_length("+c.plain(of)+")::text || ':' || "+c.plain(of))
	}
	return "convert_to(" + strings.Join(text, " || ") + ", 'UTF8')"
}

// parse returns the plain forms of the fields of value. isRow is false if valueFrom never has this value, whatever is
// in the columns.
func parse(fields []column, value string) (plains []string, isRow bool) {
	for _, c := range fields {
		size, rest, hasSize := strings.Cut(value, ":")
		if !hasSize || !isNumber(size, uint64(len(rest))) {
			return nil, false
		}
		n, _ := strconv.Atoi(size)
		if !c.takes(rest[:n]) {
			return nil, false
		}
		plains = append(plains, rest[:n])
		value = rest[n:]
	}
	return plains, value == ""
}

// A declaration is a table that the program has declared.
type declaration struct {
	shape     Shape
	relations []*relation // the table itself, and then one for each index, in the order of shape.Indexes
}

// The declarations of this program.
var declared struct {
	mu       sync.Mutex
	tables   map[string]*declaration // by the names in kv
	sqlNames map[string]string       // the names of the SQL tables, and the table of kv of each
	// isPlain has the names that a Postgres has used and that were not declared, of those that could be.
	isPlain map[string]bool
}

// Declare tells every Postgres of this program to keep the table shape.Name of kv, and its indexes, in SQL tables
// with these columns. Call it when the program starts, before OpenPostgres. To declare a table twice in the same way
// is fine.
//
// It panics if shape is none, if the name is declared with another shape or is too long for PostgreSQL, if another
// table has the name of one of the SQL tables, or if a Postgres has already used the name as one that is not declared.
func Declare(shape Shape) {
	shape.Columns, shape.Indexes = slices.Clone(shape.Columns), slices.Clone(shape.Indexes)
	refuse := func(format string, parameters ...any) {
		panic(fmt.Sprintf("store: cannot declare the table %q: ", shape.Name) + fmt.Sprintf(format, parameters...))
	}
	if problem := shape.problem(); problem != "" {
		refuse("%s", problem)
	}
	d := &declaration{shape: shape, relations: shape.relations()}
	declared.mu.Lock()
	defer declared.mu.Unlock()
	if old := declared.tables[shape.Name]; old != nil {
		if !slices.Equal(old.shape.Columns, shape.Columns) || !slices.Equal(old.shape.Indexes, shape.Indexes) {
			refuse("it is declared with other columns or indexes")
		}
		return
	}
	if declared.isPlain[shape.Name] {
		refuse("the program has used it before, or a table whose name begins with it and a slash")
	}
	for _, r := range d.relations {
		// PostgreSQL would cut the name off, and then two tables could have the same.
		if len(r.name) > 63+len(`""`) {
			refuse("the name %s has more than 63 bytes", r.name)
		}
		if other, isTaken := declared.sqlNames[r.name]; isTaken {
			refuse("%s is an SQL table of %q", r.name, other)
		}
	}
	if declared.tables == nil {
		declared.tables, declared.sqlNames = map[string]*declaration{}, map[string]string{}
	}
	declared.tables[shape.Name] = d
	for _, r := range d.relations {
		declared.sqlNames[r.name] = shape.Name
	}
}

// problem says why shape is none, or "".
func (shape Shape) problem() string {
	if !isName(shape.Name) {
		return "a name is a lower-case letter and then lower-case letters, digits and _"
	}
	if len(shape.Columns) == 0 || shape.Columns[0].Kind != ofText {
		return "the first column has to be a text, as it is the key"
	}
	names := map[string]bool{}
	for _, c := range shape.Columns {
		// PostgreSQL has columns of its own with these names in every table.
		isOfSystem := slices.Contains([]string{"tableoid", "ctid", "xmin", "xmax", "cmin", "cmax"}, c.Name)
		if !isName(c.Name) || len(c.Name) > 63 || isOfSystem {
			return fmt.Sprintf("%q is no name of a column", c.Name)
		}
		if names[c.Name] {
			return fmt.Sprintf("two columns have the name %q", c.Name)
		}
		names[c.Name] = true
		if c.Kind > ofBool {
			return fmt.Sprintf("the column %q has the kind %d, which is none", c.Name, c.Kind)
		}
	}
	for i, n := range shape.Indexes {
		if n == 0 || n >= uint64(len(shape.Columns)) {
			return fmt.Sprintf("an index is of the column %d, which is the key or none", n)
		}
		if slices.Contains(shape.Indexes[:i], n) {
			return fmt.Sprintf("the column %q has two indexes", shape.Columns[n].Name)
		}
	}
	return ""
}

// isName says whether s can be the name of a declared table or of a column.
func isName(s string) bool {
	for i := range len(s) {
		if isLetter := 'a' <= s[i] && s[i] <= 'z'; !isLetter && (i == 0 || s[i] != '_' && (s[i] < '0' || s[i] > '9')) {
			return false
		}
	}
	return s != ""
}

// relations returns the SQL tables of shape.
func (shape Shape) relations() []*relation {
	var columns []column
	for _, c := range shape.Columns {
		columns = append(columns, column{`"` + c.Name + `"`, c.Kind})
	}
	key, fields := columns[0], columns[1:]
	relations := []*relation{newRelation(relation{name: `"` + shape.Name + `"`, isDeclared: true,
		id: []column{key}, others: fields, fields: fields})}
	for _, n := range shape.Indexes {
		relations = append(relations, newRelation(relation{name: `"` + shape.Name + "_by_" + shape.Columns[n].Name + `"`,
			isDeclared: true, id: []column{columns[n], key},
			others: slices.Delete(slices.Clone(fields), int(n)-1, int(n)), fields: fields, indexed: int(n) - 1}))
	}
	return relations
}

// A location is where the rows of one table of kv are: those of a relation that have part in the columns of its id
// before the last, which has the key.
type location struct {
	*relation
	part    []string // plain forms
	isEmpty bool     // no row can have part
}

// locate returns where the rows of table are. It returns an error if there can be none because of a declaration, or
// if the tables of the declaration cannot be used.
func (s *Postgres) locate(table string) (location, error) {
	name, _, _ := strings.Cut(table, "/")
	d := declarationOf(name)
	if d == nil {
		return location{relation: s.undeclared(), part: []string{table}}, nil
	}
	in, err := d.locate(table)
	if err != nil {
		return location{}, err
	}
	return in, s.use(d)
}

// declarationOf returns the declaration of name. If there is none, there will never be one.
func declarationOf(name string) *declaration {
	declared.mu.Lock()
	defer declared.mu.Unlock()
	d := declared.tables[name]
	if d == nil && !declared.isPlain[name] && isName(name) {
		if declared.isPlain == nil {
			declared.isPlain = map[string]bool{}
		}
		declared.isPlain[name] = true
	}
	return d
}

func (d *declaration) locate(table string) (location, error) {
	if table == d.shape.Name {
		return location{relation: d.relations[0]}, nil
	}
	for i, n := range d.shape.Indexes {
		part, isOf := strings.CutPrefix(table, d.shape.Name+"/"+d.shape.Columns[n].Name+"/")
		if isOf {
			r := d.relations[i+1]
			return location{relation: r, part: []string{part}, isEmpty: !r.id[0].takes(part)}, nil
		}
	}
	return location{}, fmt.Errorf("store: %q is neither the declared table %q nor the rows with a value of one of its "+
		"indexes", table, d.shape.Name)
}

// canHave says whether there can be a row with key.
func (in location) canHave(key string) bool {
	return !in.isEmpty && in.id[len(in.id)-1].takes(key)
}

// at returns the plain forms of the columns of the id, in the row with key.
func (in location) at(key string) []string {
	return append(slices.Clone(in.part), key)
}

// row returns the plain forms of all columns of the relation, those of the id first, in the row that is key and value
// in kv. isRow is false if there is no such row: then nobody may put it.
func (in location) row(key string, value string) (row []string, isRow bool) {
	if !in.isDeclared {
		return append(in.at(key), value), true
	}
	plains, isRow := parse(in.fields, value)
	if !isRow || !in.canHave(key) {
		return nil, false
	}
	if len(in.part) > 0 {
		if plains[in.indexed] != in.part[0] {
			return nil, false
		}
		plains = slices.Delete(plains, in.indexed, in.indexed+1)
	}
	return append(in.at(key), plains...), true
}

// A use is an attempt of a Postgres to get the tables of a declaration ready.
type use struct {
	done chan struct{} // closed when the attempt has ended
	err  error         // why the tables cannot be used
}

// uses has what a Postgres knows of the declared tables that it has used.
type uses struct {
	mu        sync.Mutex
	of        map[*declaration]*use
	isLogged  map[*declaration]bool
	relations []*relation // those that are ready
}

// patience is how long a call waits for the tables of a declaration. It must not wait for ever: if it is of a
// transaction that has a connection, the attempt may be waiting for just this connection.
var patience = 3 * time.Second

// errWrong is in the errors that stay as long as the program runs.
var errWrong = errors.New("the database is not as the declaration asks")

// use returns when the tables of d are ready, or an error if they cannot be used, or not yet.
func (s *Postgres) use(d *declaration) error {
	s.uses.mu.Lock()
	u := s.uses.of[d]
	if u == nil {
		if s.uses.of == nil {
			s.uses.of, s.uses.isLogged = map[*declaration]*use{}, map[*declaration]bool{}
		}
		u = &use{done: make(chan struct{})}
		s.uses.of[d] = u
		go s.prepareTables(d, u)
	}
	s.uses.mu.Unlock()
	select {
	case <-u.done:
		return u.err
	default:
	}
	select {
	case <-u.done:
		return u.err
	case <-time.After(patience):
		return fmt.Errorf("store: the tables of %q are not ready yet", d.shape.Name)
	}
}

// useDeclared makes the tables ready of all that is declared. What cannot be used is in the log.
func (s *Postgres) useDeclared() {
	for _, d := range allDeclared() {
		s.use(d)
	}
}

// allDeclared returns the declarations that there are now.
func allDeclared() []*declaration {
	declared.mu.Lock()
	defer declared.mu.Unlock()
	return slices.Collect(maps.Values(declared.tables))
}

// prepareTables carries out the attempt u.
func (s *Postgres) prepareTables(d *declaration, u *use) {
	u.err = s.create(d)
	s.uses.mu.Lock()
	defer s.uses.mu.Unlock()
	defer close(u.done)
	if u.err == nil {
		s.uses.relations = append(s.uses.relations, d.relations...)
		return
	}
	how := "cannot be used"
	if !errors.Is(u.err, errWrong) {
		delete(s.uses.of, d) // the database may have been out of reach
		how = "cannot be used now, and the next call tries again"
	}
	if !s.uses.isLogged[d] {
		log.Printf("store: the declared table %q %s: %v", d.shape.Name, how, u.err)
		s.uses.isLogged[d] = true
	}
}

// relations returns the relations that s uses, for which a connection should have prepared statements.
func (s *Postgres) relations() []*relation {
	s.uses.mu.Lock()
	defer s.uses.mu.Unlock()
	return append([]*relation{s.undeclared()}, s.uses.relations...)
}

// create makes the SQL tables of d that are not there, and returns an error if they cannot be used as they are.
func (s *Postgres) create(d *declaration) error {
	conn, err := s.connect()
	if err != nil {
		return err
	}
	defer s.release(conn)
	statements := ""
	for _, r := range d.relations {
		statements += "CREATE TABLE IF NOT EXISTS " + r.name + " (" + r.definition() + ");\n"
	}
	// An error is none if the tables are there then. PostgreSQL also reports one if the user may not make any, and, in
	// spite of IF NOT EXISTS, if another server makes the same at this moment.
	_, notMade := conn.ExecContext(context.Background(), statements)
	for _, r := range d.relations {
		var has sql.NullString
		if err := conn.QueryRowContext(context.Background(), definitionOf, r.name).Scan(&has); err != nil {
			return err
		}
		if !has.Valid && notMade != nil {
			return notMade
		}
		if has.String != r.definition() {
			return fmt.Errorf("%w: %s has (%s), and not (%s)", errWrong, r.name, has.String, r.definition())
		}
	}
	var encoding string
	var isInUse bool
	if err := conn.QueryRowContext(context.Background(), "SELECT current_setting('server_encoding'), EXISTS (SELECT FROM "+
		s.Table+" WHERE tab = $1) OR EXISTS (SELECT FROM "+s.Table+" WHERE tab >= $2 AND tab < $3)", []byte(d.shape.Name),
		[]byte(d.shape.Name+"/"), []byte(d.shape.Name+"0")).Scan(&encoding, &isInUse); err != nil { // "0" comes after "/"
		return err
	}
	if encoding != "UTF8" {
		return fmt.Errorf("%w: its encoding is %s, and not UTF8", errWrong, encoding)
	}
	if isInUse {
		return fmt.Errorf("%w: %s has rows of %q, from before it was declared", errWrong, s.Table, d.shape.Name)
	}
	return nil
}

// leftByPostgres returns an error if there are rows in the SQL tables of what is declared. A table of another program
// that has such a name, but other columns, does not matter.
func leftByPostgres(db *sql.DB) error {
	for _, d := range allDeclared() {
		for _, r := range d.relations {
			var has sql.NullString
			if err := db.QueryRow(definitionOf, r.name).Scan(&has); err != nil {
				return err
			}
			if has.String != r.definition() {
				continue
			}
			var hasRows bool
			if err := db.QueryRow("SELECT EXISTS (SELECT FROM " + r.name + ")").Scan(&hasRows); err != nil {
				return err
			}
			if hasRows {
				return fmt.Errorf("store: the SQL table %s has rows of the declared table %q, which %s does not read: "+
					"move them, and empty the SQL tables, before you change the Store", r.name, d.shape.Name, serializable.name)
			}
		}
	}
	return nil
}

// definition returns the columns and the primary key of r, as CREATE TABLE has them.
func (r *relation) definition() string {
	text := ""
	for _, c := range slices.Concat(r.id, r.others) {
		text += c.name + " " + c.sqlType() + " NOT NULL, "
	}
	return text + "PRIMARY KEY (" + names(r.id) + ")"
}

// definitionOf asks for the definition of the table $1, as it is in the database. It is NULL if there is no such
// table, or if it has no primary key.
const definitionOf = `SELECT (
		SELECT string_agg('"' || a.attname || '" ' || format_type(a.atttypid, a.atttypmod) ||
			coalesce(' COLLATE "' || c.collname || '"', '') || CASE WHEN a.attnotnull THEN ' NOT NULL, ' ELSE ', ' END,
			'' ORDER BY a.attnum)
		FROM pg_attribute AS a LEFT JOIN pg_collation AS c ON c.oid = a.attcollation
		WHERE a.attrelid = to_regclass($1) AND a.attnum > 0 AND NOT a.attisdropped
	) || (
		SELECT 'PRIMARY KEY (' || string_agg('"' || a.attname || '"', ', ' ORDER BY k.number) || ')'
		FROM pg_index AS i CROSS JOIN unnest(i.indkey) WITH ORDINALITY AS k (attnum, number)
			JOIN pg_attribute AS a ON a.attrelid = i.indrelid AND a.attnum = k.attnum
		WHERE i.indrelid = to_regclass($1) AND i.indisprimary
	)`
