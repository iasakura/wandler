//go:build pgx && linux

package store

import (
	"bufio"
	"context"
	"database/sql"
	"encoding/json"
	"flag"
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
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
// another to begin the next.
const slice = 100 * time.Millisecond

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
	*d.calls++
	n := noted{ID: *d.calls, Kind: didGet, Start: clock()}
	value, found, err := d.Store.Get(table, key)
	n.Finish = clock()
	if err != nil {
		n.Kind = didGetFail
	}
	n.Reads = []Write{{Table: table, Key: key, Value: value, Delete: !found}}
	d.note(n)
	return value, found, err
}

func (d diary) Commit(reads []Read, writes []Write) uint64 {
	*d.calls++
	n := noted{ID: *d.calls, Start: clock(), Reads: asWrites(reads), Writes: writes}
	d.note(n)
	outcome := d.Store.Commit(reads, writes)
	n.Finish = clock()
	n.Kind = kindOf(outcome, writes)
	d.note(n)
	return outcome
}

// An unlocked is Postgres with an error: it takes no locks.
type unlocked struct{ *Postgres }

func (s unlocked) Commit(reads []Read, writes []Write) uint64 {
	return s.commitWith("BEGIN ISOLATION LEVEL READ COMMITTED;\n"+s.write(reads, writes), reads, writes)
}

// An oldSnapshot is Postgres with an error: the statement that looks whether the keys have changed does not see
// what was committed while the transaction waited for its locks.
type oldSnapshot struct{ *Postgres }

func (s oldSnapshot) Commit(reads []Read, writes []Write) uint64 {
	return s.commitWith("BEGIN ISOLATION LEVEL REPEATABLE READ;\n"+lockAll(reads, writes)+s.write(reads, writes), reads, writes)
}

func (s *Postgres) commitWith(text string, reads []Read, writes []Write) uint64 {
	if len(writes) == 0 {
		return s.Commit(reads, writes)
	}
	ctx := context.Background()
	conn, err := s.DB.Conn(ctx)
	if err != nil {
		return Failed
	}
	defer conn.Close()
	if !returnsRow(conn.ExecContext(ctx, text)) {
		if _, err := conn.ExecContext(ctx, "ROLLBACK"); err != nil {
			discard(conn)
		}
		return Failed
	}
	if _, err := conn.ExecContext(ctx, "COMMIT"); err != nil {
		discard(conn)
		return Unknown
	}
	return Committed
}

// storeNamed returns the Store that the tests call name, on table.
func storeNamed(name string, db *sql.DB, table string) Store {
	locking := &Postgres{DB: db, Table: table}
	switch name {
	case "SQL":
		return &SQL{DB: db, Table: table, Numbered: true}
	case "Postgres":
		return locking
	case "unlocked":
		return unlocked{locking}
	case "oldSnapshot":
		return oldSnapshot{locking}
	default:
		panic("no Store " + name)
	}
}

const goroutines = 4 // that do transactions, in each process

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
	db := stdlib.OpenDB(*config)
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
		c.Use(diary{storeNamed(name, db, table), file, new(int)})
		seed, _ := strconv.Atoi(process)
		rng := rand.New(rand.NewSource(int64(seed*goroutines + g)))
		go func() {
			counter := 0
			for {
				prefix := fmt.Sprint(clock()/int64(slice), "-")
				randomTransaction(c, rng, prefix, fmt.Sprint(process, ".", g), &counter)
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

// The check finds the errors that the comment of Postgres says its two rules are for.
func TestHistoriesFindErrors(t *testing.T) {
	for _, name := range []string{"unlocked", "oldSnapshot"} {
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
