//go:build pgx && linux

package store

import (
	"bytes"
	"database/sql"
	"encoding/json"
	"flag"
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"testing"
	"time"
	"unsafe"

	"github.com/jackc/pgx/v5"
	"github.com/jackc/pgx/v5/stdlib"
)

// TestPostgresHistories runs several processes on one table of a real PostgreSQL. They do random transactions,
// while connections are cut and processes are killed, and the histories have to be those of the model (see
// explain_test.go). To run it for longer:
//
//	lake build model
//	WANDLER_MODEL=$PWD/.lake/build/bin/model WANDLER_PG_DSN=postgres://localhost/postgres \
//		go test -tags pgx -run Histories ./kv/store -histories 5m

var historiesFor = flag.Duration("histories", 5*time.Second, "how long TestPostgresHistories runs each Store")

// A history is of the keys of one slice of time. So there are many short ones, and no process has to wait for
// another to begin the next. The transactions in a slice have a limit too: the faster the database, the more
// would fit into one, and the search for an explanation of a long history can take minutes.
const slice = 50 * time.Millisecond

// clock returns the time of a clock that all processes of this computer share, and that nobody sets.
func clock() int64 {
	const monotonic = 1
	var now syscall.Timespec
	if _, _, errno := syscall.RawSyscall(syscall.SYS_CLOCK_GETTIME, monotonic, uintptr(unsafe.Pointer(&now)), 0); errno != 0 {
		panic(errno)
	}
	return now.Nano()
}

// A noted is a line in the file of a process: one at the start of a Commit, and one at the end of each call. If
// the process is killed there is no end, and the Commit is in doubt.
type noted struct {
	ID            int
	Kind          string // "" at the start of a Commit
	Start, Finish int64
	Reads, Writes []Write // a Read is a Write with Delete for a key without a value
	Pages         []Page
}

// A diary is a Store that writes the calls of one goroutine to a file.
type diary struct {
	Store
	file  *os.File
	calls *int
}

func (d diary) note(n noted) {
	line, err := json.Marshal(n)
	if err != nil {
		panic(err)
	}
	// One call of write, so that at most the last line is there in part, if the process is killed: Linux can stop
	// a write at the end of each page of the file.
	if _, err := d.file.Write(append(line, '\n')); err != nil {
		panic(err)
	}
}

func asWrites(reads []Read) []Write {
	var out []Write
	for _, r := range reads {
		out = append(out, Write{Table: r.Table, Key: r.Key, Value: r.Value, Delete: !r.Found})
	}
	return out
}

func (d diary) Get(table string, key string) (string, bool, error) {
	return d.get(d.Store.Get, table, key)
}

// View writes the view to the file when it ends. If the process is killed before, there was no answer.
func (d diary) View() (View, error) {
	*d.calls++
	n := noted{ID: *d.calls, Kind: didView, Start: clock()}
	view, err := d.Store.View()
	n.Finish = clock()
	if err != nil {
		return nil, err
	}
	return &notedView{View: view, note: func(c call) {
		for _, r := range c.reads {
			n.Reads = append(n.Reads, Write{Table: r.table, Key: r.key, Value: r.value, Delete: !r.found})
		}
		n.Pages = c.pages
		d.note(n)
	}}, nil
}

func (d diary) Commit(reads []Read, pages []Page, writes []Write) uint64 {
	return d.commit(d.Store.Commit, reads, pages, writes)
}

func (d diary) List(table string, after string, limit uint64) ([]Row, error) {
	return d.list(d.Store.List, table, after, limit)
}

// Hold implements Locker. It is only called if the Store of the diary is a Locker.
func (d lockingDiary) Hold() (Holder, error) {
	holder, err := d.Store.(Locker).Hold()
	return heldDiary{holder, d.diary}, err
}

type lockingDiary struct{ diary }

type heldDiary struct {
	Holder
	diary diary
}

func (d heldDiary) GetForUpdate(table string, key string) (string, bool, error) {
	return d.diary.get(d.Holder.GetForUpdate, table, key)
}

func (d heldDiary) Get(table string, key string) (string, bool, error) {
	return d.diary.get(d.Holder.Get, table, key)
}

func (d heldDiary) Commit(reads []Read, pages []Page, writes []Write) uint64 {
	return d.diary.commit(d.Holder.Commit, reads, pages, writes)
}

func (d heldDiary) List(table string, after string, limit uint64) ([]Row, error) {
	return d.diary.list(d.Holder.List, table, after, limit)
}

func (d diary) get(call func(string, string) (string, bool, error), table string, key string) (string, bool, error) {
	*d.calls++
	n := noted{ID: *d.calls, Kind: didGet, Start: clock()}
	value, found, err := call(table, key)
	n.Finish = clock()
	if err != nil {
		n.Kind = didGetFail
	}
	n.Reads = []Write{{Table: table, Key: key, Value: value, Delete: !found}}
	d.note(n)
	return value, found, err
}

func (d diary) list(
	call func(string, string, uint64) ([]Row, error), table, after string, limit uint64,
) ([]Row, error) {
	*d.calls++
	n := noted{ID: *d.calls, Kind: didList, Start: clock()}
	rows, err := call(table, after, limit)
	n.Finish = clock()
	if err != nil {
		n.Kind = didListFail
	}
	n.Pages = []Page{{Table: table, After: after, Limit: limit, Rows: rows}}
	d.note(n)
	return rows, err
}

func (d diary) commit(call func([]Read, []Page, []Write) uint64, reads []Read, pages []Page, writes []Write) uint64 {
	*d.calls++
	n := noted{ID: *d.calls, Start: clock(), Reads: asWrites(reads), Pages: pages, Writes: writes}
	d.note(n)
	outcome := call(reads, pages, writes)
	n.Finish = clock()
	n.Kind = kindOf(outcome, writes)
	d.note(n)
	return outcome
}

// A wrong is Postgres with an error: it changes the statements of its transactions. It is no Locker.
type wrong struct {
	Store
	postgres *Postgres
	change   func(statements string, pages []Page) string
}

func (s wrong) Commit(reads []Read, pages []Page, writes []Write) uint64 {
	if len(writes) == 0 {
		return s.Store.Commit(reads, pages, writes)
	}
	return s.postgres.commit(s.change(s.postgres.transaction(reads, pages, writes), pages))
}

// A sharing is a Store with an error that is easy to make where calls share an answer: a Get that comes while another
// one asks for the same key gets the answer of that one, which may be from before its call.
type sharing struct {
	Store
	mu      sync.Mutex
	flights map[place]*flight
}

type flight struct {
	content
	err  error
	done chan struct{}
}

func (s *sharing) Get(table string, key string) (string, bool, error) {
	at := place{table, key}
	s.mu.Lock()
	f, isAsked := s.flights[at]
	if !isAsked {
		f = &flight{done: make(chan struct{})}
		s.flights[at] = f
	}
	s.mu.Unlock()
	if isAsked {
		<-f.done
		return f.value, f.found, f.err
	}
	f.value, f.found, f.err = s.Store.Get(table, key)
	time.Sleep(time.Millisecond) // as if the answer came over a slow network
	s.mu.Lock()
	delete(s.flights, at)
	s.mu.Unlock()
	close(f.done)
	return f.value, f.found, f.err
}

// A wrongView is a Store with an error in View.
type wrongView struct {
	Store
	view func() (View, error)
}

func (s wrongView) View() (View, error) { return s.view() }

// A slowView is a View of a program that does something else before it reads. So others can commit between the call of
// View and the first read, and a View that takes its snapshot only then is seen to do so.
type slowView struct {
	View
	hasRead bool
}

func (v *slowView) wait() {
	if !v.hasRead {
		time.Sleep(time.Millisecond)
	}
	v.hasRead = true
}

func (v *slowView) Get(table string, key string) (string, bool, error) {
	v.wait()
	return v.View.Get(table, key)
}

func (v *slowView) List(table string, after string, limit uint64) ([]Row, error) {
	v.wait()
	return v.View.List(table, after, limit)
}

var (
	aLock = regexp.MustCompile(`SELECT pg_advisory_xact_lock.*\n`)
	level = "ISOLATION LEVEL READ COMMITTED"
)

// declaredToo at the end of the name of a Store says that its processes also use a declared table, and one of its
// indexes.
const declaredToo = ", declared"

// storeNamed returns the Store that the tests call name, on table.
func storeNamed(name string, db *sql.DB, table string) Store {
	locking := &Postgres{DB: db, Table: table}
	switch name {
	case "SQL":
		return &SQL{DB: db, Table: table, Numbered: true}
	case "Postgres":
		return locking
	case "Postgres, together":
		askers = 1 // for the whole process, which has no other Store
		return locking
	case "answers from before the call":
		return &sharing{Store: struct{ Store }{locking}, flights: map[place]*flight{}}
	case "no locks":
		return wrong{struct{ Store }{locking}, locking, func(text string, _ []Page) string {
			return aLock.ReplaceAllString(text, "")
		}}
	case "no lock of a table":
		return wrong{struct{ Store }{locking}, locking, func(text string, pages []Page) string {
			for _, p := range pages {
				text = strings.Replace(text, lockOne(tableNumber(p.Table), true), "", 1)
			}
			return text
		}}
	case "old snapshot":
		// What was committed while the transaction waited for its locks is not in its snapshot.
		return wrong{struct{ Store }{locking}, locking, func(text string, _ []Page) string {
			return strings.Replace(text, level, "ISOLATION LEVEL REPEATABLE READ", 1)
		}}
	case "view of many moments":
		return wrongView{struct{ Store }{locking}, func() (View, error) {
			return locking.viewAfter(strings.Replace(beginView, "REPEATABLE READ", "READ COMMITTED", 1))
		}}
	case "view that begins late":
		return wrongView{struct{ Store }{locking}, func() (View, error) {
			view, err := locking.viewAfter(strings.TrimSuffix(beginView, ";\nSELECT 1"))
			return &slowView{View: view}, err
		}}
	case "SQL with the view of Postgres":
		return wrongView{&SQL{DB: db, Table: table, Numbered: true}, locking.View}
	default:
		panic("no Store " + name)
	}
}

const (
	goroutines = 4 // that do transactions, in each process
	inSlice    = 4 // transactions that each does in a slice of time, at most
)

// TestHistoryProcess is no test. It is what the processes of TestPostgresHistories do, until they are killed or
// their standard input ends.
func TestHistoryProcess(t *testing.T) {
	name := os.Getenv("WANDLER_HISTORY_STORE")
	if name == "" {
		t.Skip("only for TestPostgresHistories")
	}
	table, process := os.Getenv("WANDLER_HISTORY_TABLE"), os.Getenv("WANDLER_HISTORY_PROCESS")
	rows := ""
	if before, isDeclared := strings.CutSuffix(name, declaredToo); isDeclared {
		name, rows = before, table+"_rows"
		Declare(everyKind(rows))
	}
	config, err := pgx.ParseConfig(os.Getenv("WANDLER_PG_DSN"))
	if err != nil {
		t.Fatal(err)
	}
	config.RuntimeParams["application_name"] = table
	// The transactions lock keys in any order, so there are many deadlocks.
	config.RuntimeParams["deadlock_timeout"] = "10ms"
	connector := stdlib.GetConnector(*config)
	switch name {
	case "SQL":
		connector = guarded{connector, table, serializable, locking, nil}
	case "Postgres":
		connector = guarded{connector, table, locking, serializable, nil}
	}
	db := sql.OpenDB(connector)
	defer db.Close()
	db.SetMaxIdleConns(goroutines)
	ended := make(chan struct{})
	go func() {
		os.Stdin.Read(make([]byte, 1))
		close(ended)
	}()
	stores := map[string]Store{} // one for all goroutines, as in a program
	for g := range goroutines {
		file, err := os.Create(filepath.Join(os.Getenv("WANDLER_HISTORY_DIR"), fmt.Sprint(process, "-", g)))
		if err != nil {
			t.Fatal(err)
		}
		c := NewClient()
		used := name
		if name == "both" {
			used = []string{"SQL", "Postgres"}[g%2]
		}
		if stores[used] == nil {
			stores[used] = storeNamed(used, db, table)
		}
		written := diary{stores[used], file, new(int)}
		if _, ok := written.Store.(Locker); ok {
			c.Use(lockingDiary{written})
		} else {
			c.Use(written)
		}
		seed, _ := strconv.Atoi(process)
		rng := rand.New(rand.NewSource(int64(seed*goroutines + g)))
		go func() {
			counter := 0
			for {
				now := clock() / int64(slice)
				for range inSlice {
					randomTransaction(c, rng, targets{fmt.Sprint(now, "-"), rows}, fmt.Sprint(process, ".", g), &counter)
				}
				time.Sleep(time.Duration((now+1)*int64(slice) - clock())) // not at all if that is over
			}
		}()
	}
	<-ended
	os.Exit(0) // in the middle of their calls
}

// TestPostgresHistoriesOfKilled gives historiesIn the file of a process that was killed at each of its octets.
func TestPostgresHistoriesOfKilled(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "0-0")
	file, err := os.Create(path)
	if err != nil {
		t.Fatal(err)
	}
	c := NewClient()
	c.Use(diary{NewMemory(), file, new(int)})
	for range 2 {
		txn := c.Begin()
		c.Put(txn, "1-a", "k", "v")
		if c.Commit(txn) != Committed {
			t.Fatal("the transaction was not committed")
		}
	}
	file.Close()
	text, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	lines := bytes.SplitAfter(text, []byte("\n"))
	if len(lines) != 5 {
		t.Fatalf("%d lines for two transactions", len(lines)-1)
	}
	for size := range len(text) + 1 {
		if err := os.WriteFile(path, text[:size], 0o600); err != nil {
			t.Fatal(err)
		}
		whole := bytes.Count(text[:size], []byte("\n"))
		var kinds []string
		for _, c := range historiesIn(t, dir)["1"] {
			kinds = append(kinds, c.kind)
		}
		slices.Sort(kinds)
		want := [][]string{nil, {didNotTellIt}, {didCommit}, {didCommit, didNotTellIt}, {didCommit, didCommit}}[whole]
		if !slices.Equal(kinds, want) {
			t.Errorf("after %d of %d octets: %q, want %q", size, len(text), kinds, want)
		}
	}
}

// namesInSlice returns the table and the key as the history of a slice of time has them, where the table begins with
// the number of the slice. The rows of all slices are in one declared table: the number is at the start of their
// keys, and it is the value of which an index has the rows.
func namesInSlice(table string, key string) (string, string) {
	if at := strings.LastIndex(table, "/"); at >= 0 {
		return table[at+1:] + "-index", key
	}
	if isName(table) {
		slice, rest, _ := strings.Cut(key, "-")
		return slice + "-rows", rest
	}
	return table, key
}

// pageInSlice does the same with a page. In the declared table, rows of later slices can come after those of its own.
// Then the page has all rows of its slice from After on, and so it still has them without the others, with the same
// limit.
func pageInSlice(p Page) Page {
	out := Page{Limit: p.Limit}
	out.Table, out.After = namesInSlice(p.Table, p.After)
	for _, row := range p.Rows {
		table, key := namesInSlice(p.Table, row.Key)
		if table != out.Table {
			break
		}
		out.Rows = append(out.Rows, Row{key, row.Value})
	}
	return out
}

// historiesIn reads the files of the processes. It returns the calls of each slice of time.
func historiesIn(t *testing.T, dir string) map[string][]call {
	files, err := filepath.Glob(filepath.Join(dir, "*-*"))
	if err != nil {
		t.Fatal(err)
	}
	histories := map[string][]call{}
	for _, name := range files {
		text, err := os.ReadFile(name)
		if err != nil {
			t.Fatal(err)
		}
		// If the last line is there in part, the process was killed while it wrote that line. So it has not begun that
		// Commit, or nobody knows how that call ended.
		text = text[:bytes.LastIndexByte(text, '\n')+1]
		last := map[int]noted{}
		for line := range bytes.Lines(text) {
			var n noted
			if err := json.Unmarshal(line, &n); err != nil {
				t.Fatalf("%s: %v", name, err)
			}
			last[n.ID] = n
		}
		for _, n := range last {
			c := call{start: n.Start, finish: n.Finish, kind: n.Kind}
			if n.Kind == "" {
				if len(n.Writes) == 0 {
					continue // no answer and no effect
				}
				c.kind, c.finish = didNotTellIt, noFinish
			}
			for _, r := range n.Reads {
				table, key := namesInSlice(r.Table, r.Key)
				c.reads = append(c.reads, bind(table, key, r.Value, !r.Delete))
			}
			for _, w := range n.Writes {
				table, key := namesInSlice(w.Table, w.Key)
				c.writes = append(c.writes, bind(table, key, w.Value, !w.Delete))
			}
			for _, p := range n.Pages {
				c.pages = append(c.pages, pageInSlice(p))
			}
			tables := append(c.reads, c.writes...)
			for _, p := range c.pages {
				tables = append(tables, binding{table: p.Table})
			}
			if len(tables) == 0 {
				continue
			}
			key := tables[0].table
			histories[key[:strings.Index(key, "-")]] = append(histories[key[:strings.Index(key, "-")]], c)
		}
	}
	return histories
}

// runProcesses runs three processes on a new table with the Store name, for duration, and returns the histories.
// With cuts it ends a connection every few milliseconds, and kills a process about twice a second, which another
// replaces.
func runProcesses(t *testing.T, name string, duration time.Duration, cuts bool) [][]call {
	db, table := openPostgres(t)
	t.Cleanup(func() { dropTables(t, db, everyKind(table+"_rows")) })
	dir := t.TempDir()
	started := 0
	type process struct {
		cmd *exec.Cmd
		end func()
	}
	start := func() process {
		started++
		cmd := exec.Command(os.Args[0], "-test.run=^TestHistoryProcess$")
		cmd.Env = append(os.Environ(), "WANDLER_HISTORY_STORE="+name, "WANDLER_HISTORY_TABLE="+table,
			"WANDLER_HISTORY_DIR="+dir, fmt.Sprint("WANDLER_HISTORY_PROCESS=", started))
		cmd.Stderr = os.Stderr
		in, err := cmd.StdinPipe()
		if err != nil {
			t.Fatal(err)
		}
		if err := cmd.Start(); err != nil {
			t.Fatal(err)
		}
		return process{cmd, func() { in.Close(); cmd.Wait() }}
	}
	processes := []process{start(), start(), start()}
	rng := rand.New(rand.NewSource(1))
	lastKill := time.Now()
	for begin := time.Now(); time.Since(begin) < duration; {
		time.Sleep(time.Duration(rng.Intn(10)) * time.Millisecond)
		if !cuts {
			continue
		}
		// An error is no matter: the server may be starting again.
		db.Exec(`SELECT pg_terminate_backend(pid) FROM pg_stat_activity
			WHERE application_name = $1 AND pid <> pg_backend_pid() ORDER BY random() LIMIT 1`, table)
		if time.Since(lastKill) > 500*time.Millisecond {
			i := rng.Intn(len(processes))
			processes[i].cmd.Process.Kill()
			processes[i].cmd.Wait()
			processes[i] = start()
			lastKill = time.Now()
		}
	}
	for _, p := range processes {
		p.end()
	}
	var histories [][]call
	kinds := map[string]int{}
	for _, h := range historiesIn(t, dir) {
		histories = append(histories, h)
		for _, c := range h {
			if c.finish == noFinish {
				kinds["killed"]++
			} else {
				kinds[c.kind]++
			}
		}
	}
	t.Logf("%d histories, calls: %v", len(histories), kinds)
	return histories
}

func TestPostgresHistories(t *testing.T) {
	for _, name := range []string{"SQL", "Postgres", "Postgres, together", "Postgres" + declaredToo,
		"Postgres, together" + declaredToo} {
		for _, cuts := range []bool{false, true} {
			t.Run(fmt.Sprintf("%s/cuts=%t", name, cuts), func(t *testing.T) {
				for _, err := range unexplained(t, runProcesses(t, name, *historiesFor/2, cuts)) {
					t.Error(err)
				}
			})
		}
	}
}

// The check finds the errors that the comments of Postgres and of the two View say their rules are for, and those of
// SQL and Postgres on one table, for which the guard is.
func TestPostgresHistoriesFindErrors(t *testing.T) {
	for _, name := range []string{"no locks", "no lock of a table", "old snapshot", "both",
		"answers from before the call", "no locks" + declaredToo, "no lock of a table" + declaredToo,
		"view of many moments", "view that begins late", "SQL with the view of Postgres"} {
		t.Run(name, func(t *testing.T) {
			// Some errors are rare on a computer with few processors: then one history in a hundred has one, or none.
			for range 10 {
				errs := unexplained(t, runProcesses(t, name, 2*time.Second, false))
				if len(errs) > 0 {
					t.Logf("%d histories have no explanation; for one: %v", len(errs), errs[0])
					return
				}
			}
			t.Error("every history was explained")
		})
	}
}
