// Package rows keeps rows with typed columns in the tables of package kv, and indexes of them.
//
//	notes := rows.NewTable("notes", []rows.Column{
//		{Name: "id", Kind: rows.KindText},
//		{Name: "owner", Kind: rows.KindText},
//		{Name: "due", Kind: rows.KindTime},
//		{Name: "done", Kind: rows.KindBool},
//	}, []uint64{1})
//
//	t := kv.Begin()
//	rows.Put(t, notes, []rows.Value{rows.Text("n1"), rows.Text("anna"), rows.Number(1767312000), rows.Bool(false)})
//	note, found := rows.Get(t, notes, "n1")
//	page := rows.ListBy(t, notes, 1, rows.Text("anna"), "", 100)   // the notes of anna, by their keys
//	first := rows.Read(notes, page[0])
//
// A table has a name and columns. The first column is the key: it is of text, and a table has one row for each key. A
// row is a Value for each column, in their order. Put, Get and Delete are for one row, in a transaction of package
// kv. List reads a page of the table in the order of the keys.
//
// An index is for finding the rows that have a given value in a column. Put and Delete keep every index of the table
// as the table is, in the same transaction, so a program cannot forget to. ListBy reads a page of the rows with a value,
// in the order of their keys, in one round trip to the database. GetIn, ListIn and ListByIn are the same in a View.
//
// # In the database
//
// The rows are keys and values of package kv, so the transactions are those of package kv, and so are the theorems:
//
//	kv table                 key     value
//	NAME                     KEY     the other columns of the row, each as LENGTH ":" BYTES
//	NAME/COLUMN/VALUE        KEY     the same, for each column with an index
//
// A number is written in decimal. So the index of a column is a table for each value, and a page of it is a page of
// package kv: a transaction that has read one commits only if nobody has added a row with this value to the page.
//
// With store.Postgres the table is an SQL table NAME with these columns, and each index an SQL table NAME_by_COLUMN
// (kv/store/columns.go). Then a text must be UTF-8 without a zero byte, an int at most 1<<63-1, a time at most that
// of the year 9999, and a bool 0 or 1: a transaction that puts another value does not commit.
//
// # What to keep in mind
//
//   - Put and Delete read the row that is there, if the table has an index, to take it out of the indexes. That is one
//     round trip. Insert and Remove do not read: they are for a transaction that knows what is there, and can prove it.
//   - A transaction must not Put or Delete a key that it has already Put or Delete in the same table: what it reads is
//     the row as it was before the transaction.
//   - The names of the table and its columns are a lower-case letter and then lower-case letters, digits and "_". An
//     application must not use the name of a table, or a name that begins with it and "/", for a table of its own in
//     package kv.
//   - The value of a row in a column with an index is a part of the name of a table of kv. That name and the key may have
//     store.MaxKey bytes together (kv.Put), so a row with a long value there does not commit.
//
// It is verified: Wandler/Kv/Rows.lean says what the functions do, and Wandler/Proof/Rows.lean has the proofs. What is
// trusted is declare.
package rows

import (
	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/kv"
)

// The kinds of columns.
const (
	// KindText is any bytes.
	KindText uint64 = 0
	// KindInt is a number.
	KindInt uint64 = 1
	// KindTime is a time, in seconds since the start of 1970.
	KindTime uint64 = 2
	// KindBool is 0 for false, or 1 for true.
	KindBool uint64 = 3
)

// A Column is a column of a table: its name, and the kind of its values.
type Column struct {
	Name string
	Kind uint64
}

// A Value is what a row has in one column: Text in a column of KindText, and Number in a column of another kind.
type Value struct {
	Text   string
	Number uint64
}

// Text is the value s of a column of KindText.
func Text(s string) Value {
	return Value{Text: s}
}

// Number is the value n of a column of KindInt or KindTime.
func Number(n uint64) Value {
	return Value{Number: n}
}

// Bool is the value b of a column of KindBool.
func Bool(b bool) Value {
	if b {
		return Value{Number: 1}
	}
	return Value{Number: 0}
}

// A Table is a table of rows: its name, its columns, of which the first is the key and of KindText, and the columns that
// have an index, counted from 0. The key has none. Make it with NewTable, and do not change it.
type Table struct {
	Name    string
	Columns []Column
	Indexes []uint64
}

// NewTable makes a table. Call it when the program starts, before the first transaction, and once for a name.
//
// There must be a column, the first one of KindText, and each of indexes must be the number of another column.
func NewTable(name string, columns []Column, indexes []uint64) *Table {
	table := &Table{Name: name, Columns: columns, Indexes: indexes}
	declare(table)
	return table
}

// plain is the value of a column of kind as bytes: the text, or the number in decimal.
func plain(value Value, kind uint64) string {
	if kind == KindText {
		return value.Text
	}
	return wandler.FormatUint(value.Number)
}

// fields is the row as it is in the database, without its key: for each other column, the length of plain in
// decimal, ":", and plain. row must have a value for each column.
func fields(table *Table, row []Value) string {
	text := ""
	for i := uint64(1); i < uint64(len(table.Columns)); i++ {
		c := table.Columns[i]
		bytes := plain(row[i], c.Kind)
		text = text + wandler.FormatUint(uint64(len(bytes))) + ":" + bytes
	}
	return text
}

// rowOf reads the row with the key key that fields has written as text. For another text it returns some row. In
// every case the row has a value for each column.
func rowOf(table *Table, key string, text string) []Value {
	row := []Value{Value{Text: key}}
	rest := text
	for i := uint64(1); i < uint64(len(table.Columns)); i++ {
		bytes, after := cut(rest)
		rest = after
		c := table.Columns[i]
		if c.Kind == KindText {
			row = append(row, Value{Text: bytes})
		} else {
			row = append(row, Value{Number: numberOf(bytes)})
		}
	}
	return row
}

// cut cuts the first field off text: it returns its bytes, and what follows it. For a text that does not begin with a
// field it returns some strings.
func cut(text string) (string, string) {
	size, after, found := wandler.Cut(text, ':')
	if !found {
		return "", ""
	}
	n, ok := wandler.ParseUint(size, uint64(len(after)))
	if !ok {
		return after, ""
	}
	return after[:n], after[n:]
}

// numberOf returns the number that text is, or 0 if it is none.
func numberOf(text string) uint64 {
	n, isNumber := wandler.ParseUint(text, 1<<64-1)
	if !isNumber {
		return 0
	}
	return n
}

// indexOf is the name of the table of package kv that has the rows with value in the column column.
func indexOf(table *Table, column uint64, value Value) string {
	c := table.Columns[column]
	return table.Name + "/" + c.Name + "/" + plain(value, c.Kind)
}

// Read is the row that kept is, which is a row of a page that List, ListBy, ListIn or ListByIn has returned.
func Read(table *Table, kept kv.Row) []Value {
	return rowOf(table, kept.Key, kept.Value)
}

// Get reads the row with the key key in the transaction t, and whether there is one. The transaction will commit only
// if the row has not changed by then, or if there is still none.
//
// If the read fails, Get returns false, and t will not commit.
func Get(t uint64, table *Table, key string) ([]Value, bool) {
	text, found := kv.Get(t, table.Name, key)
	return rowOf(table, key, text), found
}

// GetForUpdate is Get for a row that the transaction will change: see kv.GetForUpdate.
func GetForUpdate(t uint64, table *Table, key string) ([]Value, bool) {
	text, found := kv.GetForUpdate(t, table.Name, key)
	return rowOf(table, key, text), found
}

// Put makes the transaction t set the row with the key of row to row when it commits, in the table and in its indexes.
// row must have a value for each column.
func Put(t uint64, table *Table, row []Value) {
	first := row[0]
	key := first.Text
	forget(t, table, key)
	text := fields(table, row)
	for i := uint64(0); i < uint64(len(table.Indexes)); i++ {
		column := table.Indexes[i]
		kv.Put(t, indexOf(table, column, row[column]), key, text)
	}
	kv.Put(t, table.Name, key, text)
}

// Delete makes the transaction t remove the row with the key key when it commits, from the table and from its indexes.
func Delete(t uint64, table *Table, key string) {
	forget(t, table, key)
	kv.Delete(t, table.Name, key)
}

// Insert is Put for a row whose key has no row in the table. It does not read, so it saves the round trip of Put
// for a table with an index.
//
// That the key has no row when the transaction commits is not looked at: the caller has to know it from what the
// transaction has read, and its proof has to show it (Table.Inserts in Wandler/Kv/RowsKnown.lean). If there is a row,
// the indexes keep it. Use Put where there is no such proof.
func Insert(t uint64, table *Table, row []Value) {
	first := row[0]
	key := first.Text
	text := fields(table, row)
	for i := uint64(0); i < uint64(len(table.Indexes)); i++ {
		column := table.Indexes[i]
		kv.Put(t, indexOf(table, column, row[column]), key, text)
	}
	kv.Put(t, table.Name, key, text)
}

// Remove is Delete for a row that the caller has: old must be the row that the table has under its key, as Get has
// returned it in this transaction, or as the caller knows it otherwise. It does not read.
//
// As for Insert, the proof of the caller has to show that old is that row (Table.Removes). Use Delete where there is
// no such proof. To change a row that the transaction has read, Remove the old one and Insert the new one.
func Remove(t uint64, table *Table, old []Value) {
	first := old[0]
	key := first.Text
	for i := uint64(0); i < uint64(len(table.Indexes)); i++ {
		column := table.Indexes[i]
		kv.Delete(t, indexOf(table, column, old[column]), key)
	}
	kv.Delete(t, table.Name, key)
}

// forget makes the transaction t remove the row with the key key from the indexes of the table, if there is such a
// row. It reads the row for that, so t will commit only if the row has not changed by then.
func forget(t uint64, table *Table, key string) {
	if uint64(len(table.Indexes)) == 0 {
		return
	}
	text, found := kv.Get(t, table.Name, key)
	if !found {
		return
	}
	old := rowOf(table, key, text)
	for i := uint64(0); i < uint64(len(table.Indexes)); i++ {
		column := table.Indexes[i]
		kv.Delete(t, indexOf(table, column, old[column]), key)
	}
}

// List reads a page of the table in the transaction t: the rows whose keys come after the key after, in the order of
// the bytes of the keys, the first limit of them. Read makes a row of each. The transaction will commit only if the
// page has not changed by then: see kv.List.
func List(t uint64, table *Table, after string, limit uint64) []kv.Row {
	return kv.List(t, table.Name, after, limit)
}

// ListBy reads a page of the rows that have value in the column column, which must have an index: those whose keys
// come after the key after, in the order of the bytes of the keys, the first limit of them. Read makes a row of each.
// The transaction will commit only if this page has not changed by then, so also only if nobody has put a row with
// this value that would be in it.
func ListBy(t uint64, table *Table, column uint64, value Value, after string, limit uint64) []kv.Row {
	return kv.List(t, indexOf(table, column, value), after, limit)
}

// GetIn is Get in a View.
func GetIn(v kv.View, table *Table, key string) ([]Value, bool) {
	text, found := v.Get(table.Name, key)
	return rowOf(table, key, text), found
}

// ListIn is List in a View.
func ListIn(v kv.View, table *Table, after string, limit uint64) []kv.Row {
	return v.List(table.Name, after, limit)
}

// ListByIn is ListBy in a View.
func ListByIn(v kv.View, table *Table, column uint64, value Value, after string, limit uint64) []kv.Row {
	return v.List(indexOf(table, column, value), after, limit)
}
