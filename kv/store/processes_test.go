//go:build pgx && linux

package store

import (
	"bufio"
	"database/sql"
	"encoding/json"
	"flag"
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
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
	// One call of write, so that a line is there as a whole or not at all.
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

func (d diary) Commit(reads []Read, writes []Write) uint64 {
	return d.commit(d.Store.Commit, reads, writes)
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

func (d heldDiary) Commit(reads []Read, writes []Write) uint64 {
	return d.diary.commit(d.Holder.Commit, reads, writes)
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

func (d diary) commit(call func([]Read, []Write) uint64, reads []Read, writes []Write) uint64 {
	*d.calls++
	n := noted{ID: *d.calls, Start: clock(), Reads: asWrites(reads), Writes: writes}
	d.note(n)
	outcome := call(reads, writes)
	n.Finish = clock()
	n.Kind = kindOf(outcome, writes)
	d.note(n)
	return outcome
}

// A wrong is Postgres with an error: it changes the statements of its transactions. It is no Locker.
type wrong struct {
	Store
	postgres *Postgres
	change   func(statements string) string
}

func (s wrong) Commit(reads []Read, writes []Write) uint64 {
	if len(writes) == 0 {
		return s.Store.Commit(reads, writes)
	}
	return s.postgres.commit(s.change(s.postgres.transaction(reads, writes)))
}

var (
	aLock = regexp.MustCompile(`SELECT pg_advisory_xact_lock.*\n`)
	level = "ISOLATION LEVEL READ COMMITTED"
)

// storeNamed returns the Store that the tests call name, on table.
func storeNamed(name string, db *sql.DB, table string) Store {
	locking := &Postgres{DB: db, Table: table}
	switch name {
	case "SQL":
		return &SQL{DB: db, Table: table, Numbered: true}
	case "Postgres":
		return locking
	case "no locks":
		return wrong{struct{ Store }{locking}, locking, func(text string) string { return aLock.ReplaceAllString(text, "") }}
	case "old snapshot":
		// What was committed while the transaction waited for its locks is not in its snapshot.
		return wrong{struct{ Store }{locking}, locking, func(text string) string {
			return strings.Replace(text, level, "ISOLATION LEVEL REPEATABLE READ", 1)
		}}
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
		connector = guarded{connector, table, serializable, locking}
	case "Postgres":
		connector = guarded{connector, table, locking, serializable}
	}
	db := sql.OpenDB(connector)
	defer db.Close()
	db.SetMaxIdleConns(goroutines)
	ended := make(chan struct{})
	go func() {
		os.Stdin.Read(make([]byte, 1))
		close(ended)
	}()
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
		written := diary{storeNamed(used, db, table), file, new(int)}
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
					randomTransaction(c, rng, fmt.Sprint(now, "-"), fmt.Sprint(process, ".", g), &counter)
				}
				time.Sleep(time.Duration((now+1)*int64(slice) - clock())) // not at all if that is over
			}
		}()
	}
	<-ended
	os.Exit(0) // in the middle of their calls
}

// historiesIn reads the files of the processes. It returns the calls of each slice of time.
func historiesIn(t *testing.T, dir string) map[string][]call {
	files, err := filepath.Glob(filepath.Join(dir, "*-*"))
	if err != nil {
		t.Fatal(err)
	}
	histories := map[string][]call{}
	for _, name := range files {
		file, err := os.Open(name)
		if err != nil {
			t.Fatal(err)
		}
		last := map[int]noted{}
		lines := bufio.NewScanner(file)
		lines.Buffer(nil, 1<<20)
		for lines.Scan() {
			var n noted
			if err := json.Unmarshal(lines.Bytes(), &n); err != nil {
				t.Fatalf("%s: %v", name, err)
			}
			last[n.ID] = n
		}
		file.Close()
		for _, n := range last {
			c := call{start: n.Start, finish: n.Finish, kind: n.Kind}
			if n.Kind == "" {
				if len(n.Writes) == 0 {
					continue // no answer and no effect
				}
				c.kind, c.finish = didNotTellIt, noFinish
			}
			for _, r := range n.Reads {
				c.reads = append(c.reads, bind(r.Table, r.Key, r.Value, !r.Delete))
			}
			for _, w := range n.Writes {
				c.writes = append(c.writes, bind(w.Table, w.Key, w.Value, !w.Delete))
			}
			if len(c.reads)+len(c.writes) == 0 {
				continue
			}
			key := append(c.reads, c.writes...)[0].table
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
	for _, name := range []string{"SQL", "Postgres"} {
		for _, cuts := range []bool{false, true} {
			t.Run(fmt.Sprintf("%s/cuts=%t", name, cuts), func(t *testing.T) {
				for _, err := range unexplained(t, runProcesses(t, name, *historiesFor/2, cuts)) {
					t.Error(err)
				}
			})
		}
	}
}

// The check finds the errors that the comment of Postgres says its two rules are for, and those of SQL and Postgres on
// one table, for which the guard is.
func TestPostgresHistoriesFindErrors(t *testing.T) {
	for _, name := range []string{"no locks", "old snapshot", "both"} {
		t.Run(name, func(t *testing.T) {
			errs := unexplained(t, runProcesses(t, name, 2*time.Second, false))
			if len(errs) == 0 {
				t.Error("every history was explained")
				return
			}
			t.Logf("%d histories have no explanation; for one: %v", len(errs), errs[0])
		})
	}
}
