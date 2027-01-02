package store

import (
	"fmt"
	"math"
	"math/rand"
	"os"
	"os/exec"
	"runtime"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"
)

// The tests in this file and in processes_test.go check what the proofs take on trust: that a Store does
// what the model in Wandler/Kv/Impl.lean says. Clients call the Store at random, and note when each call
// started, when it returned and what it answered: a history. Then explain looks for an order of the calls
// that the model has, and the Lean program (lake build model) decides whether it is right, by carrying out
// the steps (Wandler/Kv/Replay.lean). So a history that passes is one of the model, whatever errors
// explain may have.

// A binding is a key and its value, or that it has none. Then value is "", so that bindings can be compared.
type binding struct {
	table, key string
	value      string
	found      bool
}

// bind returns a binding. value counts only if found.
func bind(table, key, value string, found bool) binding {
	if !found {
		value = ""
	}
	return binding{table, key, value, found}
}

func (b binding) String() string {
	value := "-"
	if b.found {
		value = fmt.Sprintf("%x", b.value)
	}
	return fmt.Sprintf("%x/%x/%s", b.table, b.key, value)
}

// pageText returns a page in the form in which the Lean program reads it.
func pageText(p Page) string {
	text := fmt.Sprintf("%x/%x/%d", p.Table, p.After, p.Limit)
	for _, row := range p.Rows {
		text += fmt.Sprintf("/%x/%x", row.Key, row.Value)
	}
	return text
}

// The kinds of calls, as the model names them.
const (
	didGet       = "get"
	didGetFail   = "get-failed"
	didList      = "list"
	didListFail  = "list-failed"
	didCommit    = "committed"
	didFail      = "failed"
	didNotTellIt = "unknown"
	didView      = "view" // a view that ended well, with the times of its beginning
)

// A call is a call of a Store and what it answered. For Get, reads has one element, and for List, pages.
type call struct {
	start, finish int64 // finish is noFinish if the call did not return
	kind          string
	reads, writes []binding
	pages         []Page
}

const noFinish = math.MaxInt64

func join(bindings []binding) string {
	var words []string
	for _, b := range bindings {
		words = append(words, b.String())
	}
	return strings.Join(words, ",")
}

func (c call) String() string {
	finish := "-"
	if c.finish != noFinish {
		finish = fmt.Sprint(c.finish)
	}
	var pages []string
	for _, p := range c.pages {
		pages = append(pages, pageText(p))
	}
	text := fmt.Sprintf("%s:%d:%s:", c.kind, c.start, finish)
	switch c.kind {
	case didGet, didGetFail:
		return text + join(c.reads)
	case didList, didListFail:
		return text + pages[0]
	default:
		return text + join(c.reads) + ":" + strings.Join(pages, ",") + ":" + join(c.writes)
	}
}

// A recorder is a Store that notes the calls. now is the clock.
type recorder struct {
	Store
	now  func() int64
	note func(c call)
}

func (r *recorder) Get(table string, key string) (string, bool, error) {
	c := call{kind: didGet, start: r.now()}
	value, found, err := r.Store.Get(table, key)
	c.finish = r.now()
	if err != nil {
		c.kind = didGetFail
	}
	c.reads = []binding{bind(table, key, value, found)}
	r.note(c)
	return value, found, err
}

func (r *recorder) List(table string, after string, limit uint64) ([]Row, error) {
	c := call{kind: didList, start: r.now()}
	rows, err := r.Store.List(table, after, limit)
	c.finish = r.now()
	if err != nil {
		c.kind = didListFail
	}
	c.pages = []Page{{Table: table, After: after, Limit: limit, Rows: rows}}
	r.note(c)
	return rows, err
}

// bindingsOf returns what a transaction read and what it writes.
func bindingsOf(reads []Read, writes []Write) (read []binding, written []binding) {
	for _, r := range reads {
		read = append(read, bind(r.Table, r.Key, r.Value, r.Found))
	}
	for _, w := range writes {
		written = append(written, bind(w.Table, w.Key, w.Value, !w.Delete))
	}
	return read, written
}

// kindOf returns the kind of a call of Commit that returned outcome. A transaction that writes nothing has
// failed if its outcome is unknown, as Client says too.
func kindOf(outcome uint64, writes []Write) string {
	switch {
	case outcome == Committed:
		return didCommit
	case outcome == Unknown && len(writes) > 0:
		return didNotTellIt
	default:
		return didFail
	}
}

func (r *recorder) Commit(reads []Read, pages []Page, writes []Write) uint64 {
	c := call{start: r.now(), pages: pages}
	c.reads, c.writes = bindingsOf(reads, writes)
	outcome := r.Store.Commit(reads, pages, writes)
	c.finish = r.now()
	c.kind = kindOf(outcome, writes)
	r.note(c)
	return outcome
}

// View notes a view when it ends, with all that was read in it.
func (r *recorder) View() (View, error) {
	start := r.now()
	view, err := r.Store.View()
	if err != nil {
		return nil, err // no effect and no answer
	}
	return &notedView{View: view, note: r.note, call: call{kind: didView, start: start, finish: r.now()}}, nil
}

// A notedView is a View that notes what was read in it, if it ends well.
type notedView struct {
	View
	call
	note     func(c call)
	isBroken bool
}

func (v *notedView) Get(table string, key string) (string, bool, error) {
	value, found, err := v.View.Get(table, key)
	v.isBroken = v.isBroken || err != nil
	v.reads = append(v.reads, bind(table, key, value, found))
	return value, found, err
}

func (v *notedView) List(table string, after string, limit uint64) ([]Row, error) {
	rows, err := v.View.List(table, after, limit)
	v.isBroken = v.isBroken || err != nil
	v.pages = append(v.pages, Page{Table: table, After: after, Limit: limit, Rows: rows})
	return rows, err
}

func (v *notedView) End() error {
	err := v.View.End()
	if err == nil && !v.isBroken {
		v.note(v.call)
	}
	return err
}

// A targets has what randomTransaction reads and writes: some of five keys in two tables that begin with prefix. If
// declared is not "", it is a table that is declared as everyKind, and prefix is a number and "-". Then there are
// also three keys of it that begin with prefix, and three of the rows with this number in its index of total.
type targets struct{ prefix, declared string }

// pick returns one of the tables and one of its keys, and the key after which a list of its keys begins.
func (x targets) pick(rng *rand.Rand) (table string, key string, first string) {
	if x.declared != "" && rng.Intn(4) > 0 {
		key := fmt.Sprint(rng.Intn(3))
		if rng.Intn(2) == 0 {
			return x.declared, x.prefix + key, x.prefix
		}
		return x.declared + "/total/" + strings.TrimSuffix(x.prefix, "-"), key, ""
	}
	n := rng.Intn(5)
	return x.prefix + "ab"[n%2:n%2+1], fmt.Sprint(n), ""
}

// value returns a value for table that has text in it. For a declared table it is no row sometimes.
func (x targets) value(rng *rand.Rand, table string, text string) string {
	if x.declared == "" || !strings.HasPrefix(table, x.declared) {
		return text
	}
	number := strings.TrimSuffix(x.prefix, "-")
	value := valueOfRow(text, number, number, "1")
	switch rng.Intn(20) {
	case 0:
		return value[1:]
	case 1:
		return valueOfRow(text+"\x00", number, number, "1")
	case 2:
		return valueOfRow(text, "0"+number, number, "1")
	default:
		return value
	}
}

// randomView reads some of the keys of randomTransaction in one view.
func randomView(c *Client, rng *rand.Rand, in targets) {
	v := c.BeginView()
	for range 1 + rng.Intn(4) {
		table, key, first := in.pick(rng)
		if rng.Intn(3) > 0 {
			c.GetIn(v, table, key)
		} else {
			c.ListIn(v, table, first, uint64(1+rng.Intn(5)))
		}
		runtime.Gosched() // so that others write meanwhile, also if the Store does not let go of the processor
	}
	c.EndView(v)
}

// randomTransaction does one transaction on c, or one view. Of what it writes, every value is new: name and counter are
// in it.
func randomTransaction(c *Client, rng *rand.Rand, in targets, name string, counter *int) {
	if rng.Intn(4) == 0 {
		randomView(c, rng, in)
		return
	}
	t := c.Begin()
	for range rng.Intn(4) {
		table, k, first := in.pick(rng)
		switch rng.Intn(6) {
		case 0, 1:
			c.GetForUpdate(t, table, k)
		case 2, 3:
			c.Get(t, table, k)
		case 4:
			c.List(t, table, k, uint64(rng.Intn(3)))
		case 5:
			c.List(t, table, first, uint64(1+rng.Intn(5)))
		}
	}
	if rng.Intn(4) > 0 {
		for range 1 + rng.Intn(3) {
			table, k, _ := in.pick(rng)
			*counter++
			value := in.value(rng, table, fmt.Sprint(name, ".", *counter))
			c.Write(t, Write{Table: table, Key: k, Value: value, Delete: rng.Intn(4) == 0})
		}
	}
	c.Commit(t)
}

// A search looks for an explanation of a history.
type search struct {
	calls   []call
	isDone  []bool
	store   map[[2]string]string
	inDoubt []int // the transactions in doubt, as positions in calls
	steps   []string
	order   []int // the calls that have taken effect
	failed  map[string]bool
	budget  int

	// The longest attempt, to report what goes wrong.
	most    int
	blocked []call
}

// current says whether the database is as the call c saw it.
func (s *search) current(c call) bool {
	for _, r := range c.reads {
		value, found := s.store[[2]string{r.table, r.key}]
		if found != r.found || value != r.value {
			return false
		}
	}
	for _, p := range c.pages {
		if !slices.Equal((&Memory{rows: s.store}).page(p.Table, p.After, p.Limit), p.Rows) {
			return false
		}
	}
	return true
}

// saw says whether p is as it is if w has just been written.
func saw(p Page, w binding) bool {
	isFull := uint64(len(p.Rows)) == p.Limit
	if w.table != p.Table || w.key <= p.After || isFull && (p.Limit == 0 || w.key > p.Rows[p.Limit-1].Key) {
		return false
	}
	return slices.ContainsFunc(p.Rows, func(row Row) bool {
		return row.Key == w.key && (row.Value == w.value || !w.found)
	}) == w.found
}

func (s *search) apply(writes []binding) {
	for _, w := range writes {
		if w.found {
			s.store[[2]string{w.table, w.key}] = w.value
		} else {
			delete(s.store, [2]string{w.table, w.key})
		}
	}
}

// horizon is the time before which the next call must have started: when the first of the calls that have not
// taken effect returned.
func (s *search) horizon() int64 {
	first := int64(noFinish)
	for i, c := range s.calls {
		if !s.isDone[i] {
			first = min(first, c.finish)
		}
	}
	return first
}

func (s *search) take(i int) {
	s.isDone[i] = true
	s.order = append(s.order, i)
	s.steps = append(s.steps, s.calls[i].String())
}

// advance lets all calls take effect that can now and leave the database as it is. To do that as early as
// possible never makes it harder to explain the rest.
func (s *search) advance() {
	for again := true; again; {
		again = false
		horizon := s.horizon()
		for i, c := range s.calls {
			if c.start > horizon {
				break // they are in the order of their starts
			}
			if s.isDone[i] {
				continue
			}
			switch {
			case c.kind == didNotTellIt:
				s.inDoubt = append(s.inDoubt, i)
			case c.kind == didFail || c.kind == didGetFail || c.kind == didListFail:
			case len(c.writes) == 0 && s.current(c):
			default:
				continue
			}
			s.take(i)
			again = true
		}
	}
}

// matters says whether some call or transaction in doubt that is left read something that the transaction in
// doubt at position writes. If none did, it makes no difference whether it is committed.
func (s *search) matters(position int) bool {
	reads := func(i int) bool {
		return slices.ContainsFunc(s.calls[i].reads, func(r binding) bool {
			return slices.Contains(s.calls[s.inDoubt[position]].writes, r)
		}) || slices.ContainsFunc(s.calls[i].pages, func(p Page) bool {
			return slices.ContainsFunc(s.calls[s.inDoubt[position]].writes, func(w binding) bool { return saw(p, w) })
		})
	}
	for i := range s.calls {
		if !s.isDone[i] && s.calls[i].kind != didFail && reads(i) {
			return true
		}
	}
	for other, i := range s.inDoubt {
		if other != position && reads(i) {
			return true
		}
	}
	return false
}

// state is a text for what the rest of the search depends on.
func (s *search) state() string {
	var text strings.Builder
	for _, done := range s.isDone {
		if done {
			text.WriteByte('1')
		} else {
			text.WriteByte('0')
		}
	}
	inDoubt := slices.Sorted(slices.Values(s.inDoubt))
	fmt.Fprint(&text, inDoubt, s.store) // fmt prints a map in the order of its keys
	return text.String()
}

// run completes the explanation, if it can.
func (s *search) run() bool {
	s.advance()
	if len(s.order) == len(s.calls) {
		return true
	}
	state := s.state()
	if s.failed[state] || s.budget == 0 {
		return false
	}
	s.budget--
	horizon := s.horizon()
	if len(s.order) > s.most {
		s.most, s.blocked = len(s.order), nil
		for i, c := range s.calls {
			if !s.isDone[i] && c.start <= horizon {
				s.blocked = append(s.blocked, c)
			}
		}
	}

	saved := *s
	isDone := slices.Clone(s.isDone)
	store := map[[2]string]string{}
	for k, v := range s.store {
		store[k] = v
	}
	inDoubt := slices.Clone(s.inDoubt)
	restore := func() {
		copy(s.isDone, isDone)
		s.store = map[[2]string]string{}
		for k, v := range store {
			s.store[k] = v
		}
		s.inDoubt = slices.Clone(inDoubt)
		s.steps, s.order = s.steps[:len(saved.steps)], s.order[:len(saved.order)]
	}
	for i, c := range s.calls {
		if c.start > horizon {
			break
		}
		if !s.isDone[i] && len(c.writes) > 0 && s.current(c) {
			s.apply(c.writes)
			s.take(i)
			if s.run() {
				return true
			}
			restore()
		}
	}
	for position, i := range inDoubt {
		if s.current(s.calls[i]) && s.matters(position) {
			s.apply(s.calls[i].writes)
			s.inDoubt = slices.Delete(s.inDoubt, position, position+1)
			s.steps = append(s.steps, fmt.Sprint("settle:", position))
			if s.run() {
				return true
			}
			restore()
		}
	}
	s.failed[state] = true
	return false
}

// explain returns the steps of an explanation of the history, for the command kv of the Lean program. If there
// is none, the error says how far it got.
func explain(history []call) ([]string, error) {
	calls := slices.Clone(history)
	slices.SortStableFunc(calls, func(a, b call) int {
		switch {
		case a.start < b.start:
			return -1
		case a.start > b.start:
			return 1
		default:
			return 0
		}
	})
	const budget = 200000
	s := &search{calls: calls, isDone: make([]bool, len(calls)), store: map[[2]string]string{},
		failed: map[string]bool{}, budget: budget}
	if s.run() {
		seen := slices.Sorted(slices.Values(s.order))
		for i := range calls {
			if seen[i] != i {
				return nil, fmt.Errorf("explain is wrong: call %d is not there once", i)
			}
		}
		return s.steps, nil
	}
	if s.budget == 0 {
		return nil, fmt.Errorf("undecided after %d attempts, at most %d of %d calls explained", budget, s.most, len(calls))
	}
	return nil, fmt.Errorf("no explanation: at most %d of %d calls explained, then one of these must be next: %v",
		s.most, len(calls), s.blocked)
}

// unexplained returns the errors for the histories that have no explanation. The model checks the explanations of
// the others; a failure of that is an error of the test.
func unexplained(t *testing.T, histories [][]call) []error {
	t.Helper()
	path := os.Getenv("WANDLER_MODEL")
	if path == "" {
		t.Skip("set WANDLER_MODEL to .lake/build/bin/model to check histories with the Lean definitions")
	}
	type result struct {
		steps []string
		err   error
	}
	results := make([]result, len(histories))
	var wg sync.WaitGroup
	slots := make(chan struct{}, 4)
	for i := range histories {
		wg.Go(func() {
			slots <- struct{}{}
			defer func() { <-slots }()
			results[i].steps, results[i].err = explain(histories[i])
		})
	}
	wg.Wait()
	var errs []error
	var queries strings.Builder
	var want []string
	for i, r := range results {
		if r.err != nil {
			errs = append(errs, fmt.Errorf("%w (the history is in %s)", r.err, save(t, histories[i])))
			continue
		}
		queries.WriteString("kv " + strings.Join(r.steps, " ") + "\n")
		want = append(want, fmt.Sprint("explained ", len(histories[i])))
	}
	cmd := exec.Command(path)
	cmd.Stdin = strings.NewReader(queries.String())
	out, err := cmd.Output()
	if err != nil {
		t.Fatal(err)
	}
	if got := strings.Fields(string(out)); !slices.Equal(got, strings.Fields(strings.Join(want, " "))) {
		t.Errorf("the model answered %v, want %v", got, want)
	}
	return errs
}

// save writes a history to a file that stays when the test ends, and returns its name.
func save(t *testing.T, history []call) string {
	file, err := os.CreateTemp("", "history-*.txt")
	if err != nil {
		t.Fatal(err)
	}
	defer file.Close()
	for _, c := range history {
		fmt.Fprintln(file, c)
	}
	return file.Name()
}

func TestExplain(t *testing.T) {
	x := func(value string) []binding { return []binding{{"t", "x", value, value != ""}} }
	y := func(value string) []binding { return []binding{{"t", "y", value, value != ""}} }
	page := func(rows ...Row) []Page { return []Page{{"t", "", 5, rows}} }
	both := func(a, b string) []binding { return append(x(a), y(b)...) }
	tests := []struct {
		name    string
		history []call
		isGood  bool
	}{
		{"reads around a write", []call{
			{1, 9, didCommit, nil, x("1"), nil}, {2, 3, didGet, x(""), nil, nil}, {4, 5, didGet, x("1"), nil, nil}}, true},
		{"a read goes back", []call{
			{1, 9, didCommit, nil, x("1"), nil}, {2, 3, didGet, x("1"), nil, nil}, {4, 5, didGet, x(""), nil, nil}}, false},
		{"an old value", []call{{1, 2, didCommit, nil, x("1"), nil}, {3, 4, didGet, x(""), nil, nil}}, false},
		{"a lost update", []call{
			{1, 5, didCommit, x(""), x("1"), nil}, {2, 6, didCommit, x(""), x("2"), nil}}, false},
		{"write skew", []call{
			{1, 5, didCommit, both("", ""), x("1"), nil}, {2, 6, didCommit, both("", ""), y("1"), nil}}, false},
		{"a failed transaction that wrote", []call{
			{1, 2, didFail, nil, x("1"), nil}, {3, 4, didGet, x("1"), nil, nil}}, false},
		{"in doubt and never", []call{{1, 2, didNotTellIt, nil, x("1"), nil}, {3, 4, didGet, x(""), nil, nil}}, true},
		{"in doubt and late", []call{{1, 2, didNotTellIt, nil, x("1"), nil},
			{3, 4, didGet, x(""), nil, nil}, {5, 6, didGet, x("1"), nil, nil}}, true},
		{"in doubt and twice", []call{{1, 2, didNotTellIt, nil, x("1"), nil}, {3, 4, didGet, x("1"), nil, nil},
			{5, 6, didCommit, nil, x("2"), nil}, {7, 8, didGet, x("2"), nil, nil}, {9, 10, didGet, x("1"), nil, nil}}, false},
		{"in doubt, but what it read has changed", []call{{1, 2, didNotTellIt, x(""), y("1"), nil},
			{3, 4, didCommit, nil, x("1"), nil}, {5, 6, didGet, y(""), nil, nil}, {7, 8, didGet, y("1"), nil, nil}}, false},
		{"half of a transaction", []call{{1, 9, didCommit, nil, both("1", "1"), nil},
			{2, 3, didCommit, both("1", ""), nil, nil}}, false},
		{"a removal in doubt", []call{{1, 2, didCommit, nil, x("1"), nil},
			{3, 4, didNotTellIt, nil, x(""), nil},
			{5, 6, didGet, x("1"), nil, nil}, {7, 8, didGet, x(""), nil, nil}}, true},
		{"a key added to a page that two transactions have read", []call{
			{1, 5, didCommit, nil, x("1"), page()}, {2, 6, didCommit, nil, y("1"), page()}}, false},
		{"a key added to a page that one transaction has read", []call{
			{1, 5, didCommit, nil, x("1"), page()}, {2, 6, didCommit, nil, y("1"), nil}}, true},
		{"a page before and after a write", []call{{1, 9, didCommit, nil, y("1"), nil},
			{2, 3, didList, nil, nil, page()}, {4, 5, didList, nil, nil, page(Row{"y", "1"})}}, true},
		{"a page without a key", []call{{1, 2, didCommit, nil, both("1", "2"), nil},
			{3, 4, didList, nil, nil, page(Row{"y", "2"})}}, false},
		{"a page in doubt and late", []call{{1, 2, didNotTellIt, nil, x("1"), nil},
			{3, 4, didList, nil, nil, page()}, {5, 6, didList, nil, nil, page(Row{"x", "1"})}}, true},
		{"a view from before a write", []call{{1, 3, didView, both("", ""), nil, nil},
			{2, 5, didCommit, nil, both("1", "1"), nil}}, true},
		{"a view of half a transaction", []call{{1, 9, didView, both("", "1"), nil, nil},
			{2, 5, didCommit, nil, both("1", "1"), nil}}, false},
		{"a view of two moments", []call{{1, 9, didView, both("", "2"), nil, nil},
			{2, 3, didCommit, nil, x("1"), nil}, {4, 5, didCommit, nil, y("2"), nil}}, false},
		{"a view that began too early", []call{{1, 2, didView, x("1"), nil, nil},
			{3, 4, didCommit, nil, x("1"), nil}}, false},
		{"a view that began too late", []call{{1, 2, didCommit, nil, x("1"), nil},
			{3, 4, didView, x(""), nil, page()}}, false},
		{"a client that died", []call{{1, noFinish, didNotTellIt, nil, x("1"), nil}, {5, 6, didGet, x("1"), nil, nil}}, true},
	}
	for _, test := range tests {
		errs := unexplained(t, [][]call{test.history})
		if isGood := len(errs) == 0; isGood != test.isGood {
			t.Errorf("%s: explained = %t (%v)", test.name, isGood, errs)
		}
	}
}

// The model refuses an explanation that is not one: the calls in the order of their starts, where that is not
// the order in which they took effect.
func TestModelRefuses(t *testing.T) {
	path := os.Getenv("WANDLER_MODEL")
	if path == "" {
		t.Skip("set WANDLER_MODEL to .lake/build/bin/model")
	}
	cmd := exec.Command(path)
	cmd.Stdin = strings.NewReader("kv committed:1:9:::74/78/31 get:2:3:74/78/-\n" +
		"kv get:2:3:74/78/- committed:1:9:::74/78/31\nkv get:5:6:74/78/- get-failed:1:4:74/78/-\n" +
		// Pages that leave a key out, that have one too many, or not in the order.
		"kv committed:1:2:::74/78/31,74/79/32 list:3:4:74//5/78/31\n" +
		"kv committed:1:2:::74/78/31,74/79/32 list:3:4:74//1/78/31/79/32\n" +
		"kv committed:1:2:::74/78/31,74/79/32 list:3:4:74//5/79/32/78/31\n" +
		"kv committed:1:2:::74/78/31,74/79/32 list:3:4:74//5/78/31/79/32 list:5:6:74//1/78/31 list:7:8:74/78/1/79/32\n" +
		// Views: one that writes, and one that sees two keys and a page.
		"kv view:1:2:::74/78/31\n" +
		"kv committed:1:2:::74/78/31,74/79/32 view:3:4:74/78/31,74/79/32:74//5/78/31/79/32:\n")
	out, err := cmd.Output()
	want := "refused 1\nexplained 2\nrefused 1\nrefused 1\nrefused 1\nrefused 1\nexplained 4\n" +
		"refused 0\nexplained 2\n"
	if err != nil || string(out) != want {
		t.Errorf("the model answered %q, %v, want %q", out, err, want)
	}
}

// A forgetful is a Store that often does not tell how a transaction ended.
type forgetful struct{ Store }

func (f forgetful) Commit(reads []Read, pages []Page, writes []Write) uint64 {
	outcome := f.Store.Commit(reads, pages, writes)
	if len(writes) > 0 && rand.Intn(3) == 0 {
		return Unknown
	}
	return outcome
}

// The histories of Memory are those of the model, and so are those of a Store that often returns Unknown.
func TestMemoryHistories(t *testing.T) {
	var histories [][]call
	base := time.Now()
	for h := range 20 {
		var mu sync.Mutex
		var history []call
		c := NewClient()
		var s Store = NewMemory()
		if h%2 == 1 {
			s = forgetful{s}
		}
		c.Use(&recorder{Store: s, now: func() int64 { return int64(time.Since(base)) }, note: func(c call) {
			mu.Lock()
			defer mu.Unlock()
			history = append(history, c)
		}})
		var wg sync.WaitGroup
		for g := range 6 {
			wg.Go(func() {
				rng := rand.New(rand.NewSource(int64(h*100 + g)))
				counter := 0
				for range 50 {
					randomTransaction(c, rng, targets{}, fmt.Sprint(g), &counter)
				}
			})
		}
		wg.Wait()
		histories = append(histories, history)
	}
	for _, err := range unexplained(t, histories) {
		t.Error(err)
	}
}
