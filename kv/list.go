package kv

// A Row is a key of a table and its value.
type Row struct {
	Key   string
	Value string
}

// List reads a part of table: the keys after the key after, in the order of their bytes, the first limit of them, and
// their values. To read a table page by page, begin with after "" and go on with the last key of the page before; a
// page with fewer than limit rows is the last one. The key "" comes after no other, so it is in no page.
//
// The transaction t will commit only if this part of the table has not changed by then: the same keys, with the same
// values. So it also fails if somebody has added a key that would be in the page. As for Get, what the transaction
// itself has Put is not there.
//
// If the read fails, List returns no rows, and t will not commit: its Commit returns Failed. So whether a table is
// empty is known only when t has committed.
//
// A page is in memory as a whole, and is compared at the commit. So limit should be some hundreds at most. A
// transaction that lists a table and writes, to whatever table, conflicts with everybody who changes the page.
//
// List is verified, unlike the rest of this package: what is trusted is list and row.
func List(t uint64, table string, after string, limit uint64) []Row {
	n := list(t, table, after, limit)
	var rows []Row
	for i := uint64(0); i < n; i++ {
		key, value := row(t, i)
		rows = append(rows, Row{Key: key, Value: value})
	}
	return rows
}

// list does what List says, but keeps the rows with the transaction, until its next list. It returns how many they are.
func list(t uint64, table string, after string, limit uint64) uint64 {
	return client.List(t, table, after, limit)
}

// row returns the row i, counted from 0, of the last list of the transaction t.
func row(t uint64, i uint64) (string, string) {
	return client.Row(t, i)
}
