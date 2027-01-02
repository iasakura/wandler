//go:build pgx

package store

import (
	"fmt"
	"testing"
	"time"
)

// Calls that wait at the same time share a statement. Each gets the answer to its own question, as of a moment after it
// was asked, also if the statement that they share fails.
func TestPostgresTogether(t *testing.T) {
	defer func(before int) { askers = before }(askers)
	askers = 1
	for _, isCut := range []bool{false, true} {
		t.Run(fmt.Sprintf("cut=%t", isCut), func(t *testing.T) {
			db, table := openPostgres(t)
			s := &Postgres{DB: db, Table: table}
			const keys = 20
			key := func(i int) string { return fmt.Sprintf("k%d", i) }
			var writes []Write
			for i := range keys {
				writes = append(writes, Write{Table: "a", Key: key(i), Value: fmt.Sprintf("v%d", i)})
			}
			if got := s.Commit(nil, nil, writes); got != Committed {
				t.Fatalf("Commit = %d", got)
			}
			// Nobody can read the table until the transaction blocker ends.
			blocker, err := db.Begin()
			if err != nil {
				t.Fatal(err)
			}
			defer blocker.Rollback()
			if _, err := blocker.Exec("LOCK TABLE " + table + " IN ACCESS EXCLUSIVE MODE"); err != nil {
				t.Fatal(err)
			}
			// waiting waits until a statement is at work and n calls wait for their turn.
			waiting := func(n int) {
				t.Helper()
				for end := time.Now().Add(10 * time.Second); ; time.Sleep(time.Millisecond) {
					var blocked int
					if err := db.QueryRow(`SELECT count(*) FROM pg_stat_activity
						WHERE application_name = $1 AND wait_event_type = 'Lock'`, table).Scan(&blocked); err != nil {
						t.Fatal(err)
					}
					s.turns.mu.Lock()
					now := len(s.turns.questions)
					s.turns.mu.Unlock()
					if blocked > 0 && now == n {
						return
					}
					if time.Now().After(end) {
						t.Fatalf("%d statements are blocked, and %d calls wait, not %d", blocked, now, n)
					}
				}
			}
			cut := func() {
				if _, err := db.Exec(`SELECT pg_terminate_backend(pid, 5000) FROM pg_stat_activity
					WHERE application_name = $1 AND wait_event_type = 'Lock'`, table); err != nil {
					t.Fatal(err)
				}
			}
			first := make(chan error)
			go func() {
				_, _, err := s.Get("a", key(0))
				first <- err
			}()
			waiting(0)
			calls := 0
			problems := make(chan string)
			ask := func(name string, isRight func() bool) {
				calls++
				go func() {
					if isRight() {
						problems <- ""
					} else {
						problems <- name
					}
				}()
			}
			read := func(i int, value string) Read { return Read{"a", key(i), value, true} }
			for i := range keys {
				want := fmt.Sprintf("v%d", i)
				if i == 1 {
					want = "new"
				}
				ask("Get "+key(i), func() bool {
					value, found, err := s.Get("a", key(i))
					return value == want && found && err == nil
				})
				ask("Get of a key that is not there", func() bool {
					value, found, err := s.Get("b", key(i))
					return value == "" && !found && err == nil
				})
			}
			for name, test := range map[string]struct {
				reads []Read
				want  uint64
			}{
				"right":            {[]Read{read(2, "v2"), read(3, "v3"), {Table: "b", Key: "k2"}}, Committed},
				"changed since":    {[]Read{read(2, "v2"), read(1, "v1")}, Failed},
				"changed, and new": {[]Read{read(1, "new"), read(4, "v4")}, Committed},
				"was not there":    {[]Read{{Table: "a", Key: "k2"}}, Failed},
				"is not there":     {[]Read{{Table: "b", Key: "k2", Found: true}}, Failed},
			} {
				ask("Commit, "+name, func() bool { return s.Commit(test.reads, nil, nil) == test.want })
			}
			waiting(calls)
			if isCut {
				cut() // the first
				waiting(0)
				cut() // the statement for all the others
			}
			if _, err := blocker.Exec("UPDATE " + table + " SET v = 'new' WHERE k = 'k1'"); err != nil {
				t.Fatal(err)
			}
			if err := blocker.Commit(); err != nil {
				t.Fatal(err)
			}
			if err := <-first; (err != nil) != isCut {
				t.Errorf("the first Get: %v", err)
			}
			for range calls {
				if problem := <-problems; problem != "" {
					t.Error(problem)
				}
			}
			if s.turns.inUse != 0 || len(s.turns.questions) != 0 {
				t.Errorf("at the end %d statements are at work, and %d calls wait", s.turns.inUse, len(s.turns.questions))
			}
		})
	}
}
