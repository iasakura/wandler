package kv

// A View is a transaction that only reads. It sees the database as it was at one moment, when it began, whatever
// others write meanwhile.
//
//	v := kv.BeginView()
//	balance, found := v.Get("accounts", "alice")
//	rows := v.List("transfers", "", 100)
//	if v.End() {
//		// balance and rows are what the database had at one moment after the call of BeginView
//	}
//
// A View never fails because others change what it reads, and nobody waits for it. So it is for reading what many
// change, such as a page of a table. A transaction that reads the same and writes nothing is as good, but fails if
// something has changed before its Commit.
//
// It cannot write. What it has read may be old when End returns, so who writes because of it has to read it again in
// the transaction that writes.
//
// A View has a connection to the database from BeginView to End. It must end, and soon: no requests to other servers,
// and no other transactions, in between. store.Postgres lets it fail if it does nothing for 10 seconds.
//
// One goroutine at a time uses a View. The methods are verified. What is trusted is beginView, getIn, listIn, rowIn
// and endView.
type View struct {
	number uint64
}

// BeginView begins a View. The database is read as it is at one moment between the call and the return: a transaction
// that had committed before the call is seen, and one that begins after the return is not.
func BeginView() View {
	return View{number: beginView()}
}

// Get reads key in table: its value, and whether it has one.
//
// What it returns counts only if End returns true. If the View fails, it may be anything.
func (v View) Get(table string, key string) (string, bool) {
	return getIn(v.number, table, key)
}

// List reads a part of table: the keys after the key after, in the order of their bytes, the first limit of them, and
// their values. The function List says more.
//
// What it returns counts only if End returns true. If the View fails, it may be anything, but not more than limit rows.
func (v View) List(table string, after string, limit uint64) []Row {
	n := listIn(v.number, table, after, limit)
	var rows []Row
	for i := uint64(0); i < n; i++ {
		key, value := rowIn(v.number, i)
		rows = append(rows, Row{Key: key, Value: value})
	}
	return rows
}

// End ends the View. It returns true if everything that was read in it is what the database had when the View began,
// and false if the View has failed: the connection was lost, say, or there is no database. Then nothing is known, and
// one may try again with a new View.
func (v View) End() bool {
	return endView(v.number)
}

// beginView does what BeginView says. The number it returns is not that of another View that has not ended.
func beginView() uint64 {
	return client.BeginView()
}

func getIn(v uint64, table string, key string) (string, bool) {
	return client.GetIn(v, table, key)
}

// listIn does what the method List says, but keeps the rows with the View, until its next listIn. It returns how many
// they are.
func listIn(v uint64, table string, after string, limit uint64) uint64 {
	return client.ListIn(v, table, after, limit)
}

// rowIn returns the row i, counted from 0, of the last listIn of v.
func rowIn(v uint64, i uint64) (string, string) {
	return client.RowIn(v, i)
}

func endView(v uint64) bool {
	return client.EndView(v)
}
