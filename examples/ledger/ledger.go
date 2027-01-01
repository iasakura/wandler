// Package ledger is an example application with all its data in a database: accounts, and transfers of
// money between them. Requests and responses are JSON.
//
//	PUT /transfers/ID             does a transfer: {"from": "alice", "to": "bob", "amount": 5}
//	GET /accounts/NAME            the balance: {"balance": 95}
//	GET /accounts/NAME/entries    the transfers from and to the account, a page at a time
//	GET /total                    the sum of all balances: {"total": 150}
//	GET /health                   200 if a load balancer should send requests here, and 503 if not
//
// There are no users: whoever reaches the server may move all money. Put a proxy that checks who asks in
// front of it, or add logins as in examples/shop.
//
// The client chooses the ID of a transfer. It can send a PUT again whenever it got no answer or a 503: a
// transfer is done once, however often it is sent, and to however many servers. The answers to PUT:
//
//	200   the transfer is done, now or before: {"id": ID, "from": …, "to": …, "amount": …}
//	400   the ID, a name or the amount is not as below, or the body is not as above
//	402   the account has less than the amount. Nothing has changed, and the same PUT may succeed later
//	404   there is no such account
//	409   a transfer with this ID and another from, to or amount is done
//	503   the database has failed, or others have changed the accounts again and again
//
// The entries of an account are numbered from 1 in the order in which they were done, and an entry never
// changes. GET /accounts/NAME/entries?after=N&limit=M answers with the first M entries after the entry N:
//
//	{"balance": 95, "entries": [{"number": 1, "transfer": {"id": …, "from": …, "to": …, "amount": …}}]}
//
// To read all, begin with after=0 and go on with the number of the last entry, until a page has fewer than M
// entries. Then the first balance of the account and the changes by all these entries add up to the balance
// of the last page. M is a number from 1 to 1000, and 100 if the query has no "limit". N is 0 if the query has
// no "after".
//
// IDs and names of accounts are 1 to 64 letters, digits, "-" and "_". An amount is an integer from 1 to
// 1<<63 - 1. Errors are {"error": MESSAGE}.
//
// The database is that of package kv. Its tables, where a TRANSFER is "ID FROM TO AMOUNT":
//
//	accounts        NAME      "BALANCE ENTRIES": the balance, and how many entries the account has
//	transfers       ID        the TRANSFER with this ID
//	entries/NAME    NUMBER    the TRANSFER that is the entry of this number of the account NAME. NUMBER is
//	                          firstKey more, so that all have 17 digits and are in the order of the numbers
//
// To open accounts, fill the table accounts before the first server starts, with rows such as "100 0". The sum of
// the balances must be less than 1<<63. Nothing here opens an account later.
//
// Its handlers are proved to follow the model in Wandler/Examples/Ledger.lean.
package ledger

import (
	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/json"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/retry"
)

// A Server is the application. It is a wandler.Handler. It keeps nothing in memory.
type Server struct {
	mux    *wandler.Mux
	stop   func()
	health *wandler.Health
}

// New makes a server.
//
// stop is called when the database cannot say whether a transfer was done. Then the server does not know
// what to answer, so stop must not return: it should end the process.
//
// health answers GET /health. The program calls its Stop before it ends.
func New(stop func(), health *wandler.Health) *Server {
	m := wandler.NewMux()
	s := &Server{mux: m, stop: stop, health: health}
	m.Handle("PUT", "/transfers/{id}", s.serveTransfer)
	m.Handle("GET", "/accounts/{name}", s.serveBalance)
	m.Handle("GET", "/accounts/{name}/entries", s.serveEntries)
	m.Handle("GET", "/total", s.serveTotal)
	m.Handle("GET", "/health", s.serveHealth)
	return s
}

// ServeHTTP answers r.
func (s *Server) ServeHTTP(w *wandler.ResponseWriter, r *wandler.Request) {
	s.mux.ServeHTTP(w, r)
}

func (s *Server) serveTransfer(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	id, _ := wandler.Lookup(values, "id")
	x, ok := readTransfer(id, r)
	if !ok {
		respondError(w, 400, "the body must be a JSON object with from, to and amount")
		return
	}
	s.transfer(w, x)
}

func (s *Server) serveBalance(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	name, _ := wandler.Lookup(values, "name")
	balance(w, name)
}

func (s *Server) serveEntries(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	name, _ := wandler.Lookup(values, "name")
	after, limit, ok := pageOf(r)
	if !ok {
		respondError(w, 400, "after and limit must be numbers, and limit from 1 to 1000")
		return
	}
	entries(w, name, after, limit)
}

func (s *Server) serveTotal(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	total(w)
}

func (s *Server) serveHealth(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	if !s.health.Serving() {
		unavailable(w)
		return
	}
	json.Respond(w, 200, json.Object([]json.Member{{Name: "healthy", Value: json.Bool(true)}}))
}

// respondError answers with the status and {"error": message}.
func respondError(w *wandler.ResponseWriter, status uint64, message string) {
	json.Respond(w, status, json.Object([]json.Member{{Name: "error", Value: json.String(message)}}))
}

func unavailable(w *wandler.ResponseWriter) {
	respondError(w, 503, "try again")
}

// A transfer moves amount from the account source to the account target. The two differ, and amount is from 1 to
// 1<<63 - 1.
type transfer struct {
	id     string
	source string
	target string
	amount uint64
}

// readTransfer returns the transfer that the body of r describes. Other members of the body are ignored.
func readTransfer(id string, r *wandler.Request) (transfer, bool) {
	body, isJSON := json.Body(r)
	if !isJSON {
		return transfer{}, false
	}
	source, hasSource := body.Get("from").AsString()
	target, hasTarget := body.Get("to").AsString()
	amount, hasAmount := body.Get("amount").AsInt()
	if !hasSource || !hasTarget || !hasAmount {
		return transfer{}, false
	}
	if !isName(id) || !isName(source) || !isName(target) || source == target || amount < 1 {
		return transfer{}, false
	}
	return transfer{id: id, source: source, target: target, amount: uint64(amount)}, true
}

// isName says whether name may be the ID of a transfer or the name of an account.
func isName(name string) bool {
	for i := uint64(0); i < uint64(len(name)); i++ {
		if !isNameByte(name[i]) {
			return false
		}
	}
	return name != "" && uint64(len(name)) <= 64
}

func isNameByte(b byte) bool {
	return 'A' <= b && b <= 'Z' || 'a' <= b && b <= 'z' || '0' <= b && b <= '9' || b == '-' || b == '_'
}

// row is the transfer as it is in the database.
func (x transfer) row() string {
	return x.id + " " + x.source + " " + x.target + " " + wandler.FormatUint(x.amount)
}

// transferIn reads a row that row has written.
func transferIn(row string) transfer {
	id, afterID, _ := wandler.Cut(row, ' ')
	source, afterSource, _ := wandler.Cut(afterID, ' ')
	target, digits, _ := wandler.Cut(afterSource, ' ')
	amount, _ := wandler.ParseUint(digits, 1<<64-1)
	return transfer{id: id, source: source, target: target, amount: amount}
}

// value is the transfer as it is in responses.
func (x transfer) value() json.Value {
	return json.Object([]json.Member{
		{Name: "id", Value: json.String(x.id)},
		{Name: "from", Value: json.String(x.source)},
		{Name: "to", Value: json.String(x.target)},
		{Name: "amount", Value: json.Int(int64(x.amount))},
	})
}

// What move returns: what has become of a transfer.
const (
	resultFailed       uint64 = 0 // nothing: the transaction must not commit
	resultDone         uint64 = 1
	resultConflict     uint64 = 2
	resultMissing      uint64 = 3
	resultInsufficient uint64 = 4
)

// tries is how many times a transfer is tried, if it fails because others have changed the accounts. It locks the
// accounts, so with store.Postgres that is rare.
const tries uint64 = 4

// transfer does x unless it is done, in one transaction.
func (s *Server) transfer(w *wandler.ResponseWriter, x transfer) {
	result := resultFailed
	outcome := retry.Do(tries, func(t uint64) bool {
		result = move(t, x)
		return result != resultFailed
	})
	if outcome == kv.Unknown {
		s.stop()
	}
	if outcome != kv.Committed {
		unavailable(w)
		return
	}
	if result == resultDone {
		json.Respond(w, 200, x.value())
		return
	}
	if result == resultConflict {
		respondError(w, 409, "another transfer has this ID")
		return
	}
	if result == resultMissing {
		respondError(w, 404, "there is no such account")
		return
	}
	respondError(w, 402, "the balance is less than the amount")
}

// move does x in the transaction t. What it returns is so if t commits.
func move(t uint64, x transfer) uint64 {
	row, isUsed := kv.Get(t, "transfers", x.id)
	if isUsed {
		if row == x.row() {
			return resultDone
		}
		return resultConflict
	}
	source, target := lockBoth(t, x.source, x.target)
	if !source.found || !target.found {
		return resultMissing
	}
	if source.balance < x.amount {
		return resultInsufficient
	}
	if source.entries >= maxEntries || target.entries >= maxEntries {
		return resultFailed
	}
	kv.Put(t, "transfers", x.id, x.row())
	// The sum is at most that of all accounts, so it fits.
	kv.Put(t, "accounts", x.source, accountRow(source.balance-x.amount, source.entries+1))
	kv.Put(t, "accounts", x.target, accountRow(target.balance+x.amount, target.entries+1))
	kv.Put(t, "entries/"+x.source, entryKey(source.entries+1), x.row())
	kv.Put(t, "entries/"+x.target, entryKey(target.entries+1), x.row())
	return resultDone
}

// An account is what the database has for it.
type account struct {
	balance uint64
	entries uint64 // how many there are
	found   bool   // false if there is no such account
}

// lockBoth reads two accounts, and locks them in the order of their names, so that no two transfers wait for each
// other.
func lockBoth(t uint64, source string, target string) (account, account) {
	if source < target {
		first := lock(t, source)
		second := lock(t, target)
		return first, second
	}
	first := lock(t, target)
	second := lock(t, source)
	return second, first
}

func lock(t uint64, name string) account {
	row, found := kv.GetForUpdate(t, "accounts", name)
	balance, entries := accountIn(row)
	return account{balance: balance, entries: entries, found: found}
}

func accountRow(balance uint64, entries uint64) string {
	return wandler.FormatUint(balance) + " " + wandler.FormatUint(entries)
}

// accountIn reads a row that accountRow has written.
func accountIn(row string) (uint64, uint64) {
	first, second, _ := wandler.Cut(row, ' ')
	balance, _ := wandler.ParseUint(first, 1<<64-1)
	entries, _ := wandler.ParseUint(second, 1<<64-1)
	return balance, entries
}

// firstKey makes the keys of entries equally long: see entryKey.
const firstKey uint64 = 10000000000000000

// maxEntries is how many entries an account may have. With a thousand a second, it has them after 300000 years.
const maxEntries uint64 = 10000000000000000

// entryKey is the key of the entry number. All keys have 17 digits, so the order of their bytes is that of the
// numbers.
func entryKey(number uint64) string {
	return wandler.FormatUint(firstKey + number)
}

func balance(w *wandler.ResponseWriter, name string) {
	v := kv.BeginView()
	row, found := v.Get("accounts", name)
	if !v.End() {
		unavailable(w)
		return
	}
	if !found {
		respondError(w, 404, "there is no such account")
		return
	}
	balance, _ := accountIn(row)
	json.Respond(w, 200, json.Object([]json.Member{{Name: "balance", Value: json.Int(int64(balance))}}))
}

// pageOf returns the "after" and the "limit" in the query of r. It returns false if one of the two is not a number as
// the package says, if it was sent twice, or if the query cannot be decoded. Other names are ignored.
func pageOf(r *wandler.Request) (uint64, uint64, bool) {
	params, isQuery := r.Query()
	if !isQuery {
		return 0, 0, false
	}
	after, hasAfter := numberOf(params, "after", 0, maxEntries)
	limit, hasLimit := numberOf(params, "limit", 100, 1000)
	return after, limit, hasAfter && hasLimit && limit != 0
}

// numberOf returns the value of the parameter name, or otherwise if the client has not sent it. It returns false if
// the value is not a number, if it is more than max, or if the parameter was sent twice.
func numberOf(params []wandler.Param, name string, otherwise uint64, max uint64) (uint64, bool) {
	digits, times := wandler.Lookup(params, name)
	if times == 0 {
		return otherwise, true
	}
	if times > 1 {
		return 0, false
	}
	return wandler.ParseUint(digits, max)
}

// entries answers with a page of the entries of an account, and its balance, as they were at one moment.
func entries(w *wandler.ResponseWriter, name string, after uint64, limit uint64) {
	v := kv.BeginView()
	row, found := v.Get("accounts", name)
	rows := v.List("entries/"+name, entryKey(after), limit)
	if !v.End() {
		unavailable(w)
		return
	}
	if !found {
		respondError(w, 404, "there is no such account")
		return
	}
	balance, _ := accountIn(row)
	json.Respond(w, 200, json.Object([]json.Member{
		{Name: "balance", Value: json.Int(int64(balance))},
		{Name: "entries", Value: json.Array(entryValues(rows, after))},
	}))
}

// entryValues makes the JSON of a page that comes after the entry after.
func entryValues(rows []kv.Row, after uint64) []json.Value {
	var values []json.Value
	for i := uint64(0); i < uint64(len(rows)); i++ {
		row := rows[i]
		values = append(values, json.Object([]json.Member{
			{Name: "number", Value: json.Int(int64(after + i + 1))},
			{Name: "transfer", Value: transferIn(row.Value).value()},
		}))
	}
	return values
}

// atOnce is how many accounts total reads at once.
const atOnce uint64 = 500

// total answers with the sum of all balances at one moment.
func total(w *wandler.ResponseWriter) {
	sum := uint64(0)
	after := ""
	v := kv.BeginView()
	for {
		rows := v.List("accounts", after, atOnce)
		sum += sumOf(rows)
		if uint64(len(rows)) < atOnce {
			break
		}
		last := rows[atOnce-1]
		after = last.Key
	}
	if !v.End() {
		unavailable(w)
		return
	}
	json.Respond(w, 200, json.Object([]json.Member{{Name: "total", Value: json.Int(int64(sum))}}))
}

// sumOf adds the balances in rows of the table accounts.
func sumOf(rows []kv.Row) uint64 {
	sum := uint64(0)
	for i := uint64(0); i < uint64(len(rows)); i++ {
		row := rows[i]
		balance, _ := accountIn(row.Value)
		sum += balance
	}
	return sum
}
