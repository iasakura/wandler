//go:build pgx

package retry_test

import (
	"database/sql"
	"fmt"
	"os"
	"strconv"
	"sync"
	"testing"
	"time"

	_ "github.com/jackc/pgx/v5/stdlib"

	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/retry"
	"github.com/iasakura/wandler/kv/store"
)

// Eight goroutines count in eight keys of a real PostgreSQL, which WANDLER_PG_DSN names, with one try and with
// three. Three tries leave fewer transactions refused, and every one that is said to be committed has counted
// once.
func TestPostgresRefusals(t *testing.T) {
	dsn := os.Getenv("WANDLER_PG_DSN")
	if dsn == "" {
		t.Skip("WANDLER_PG_DSN is not set")
	}
	db, err := sql.Open("pgx", dsn)
	if err != nil {
		t.Fatal(err)
	}
	defer db.Close()
	db.SetMaxIdleConns(8)
	count := func(s store.Store, tries uint64) (committed, refused int) {
		kv.Use(s)
		var mu sync.Mutex
		var wg sync.WaitGroup
		for g := range 8 {
			wg.Go(func() {
				for i := range 50 {
					key := strconv.Itoa((g + i*(g+1)) % 8)
					outcome := retry.Do(tries, func(x uint64) bool {
						value, _ := kv.Get(x, "counts", key)
						n, _ := strconv.Atoi(value)
						kv.Put(x, "counts", key, strconv.Itoa(n+1))
						return true
					})
					mu.Lock()
					if outcome == kv.Committed {
						committed++
					} else {
						refused++
					}
					mu.Unlock()
				}
			})
		}
		wg.Wait()
		return committed, refused
	}
	for _, name := range []string{"SQL", "Postgres"} {
		t.Run(name, func(t *testing.T) {
			table := fmt.Sprintf("kv_retry_%d", time.Now().UnixNano())
			if _, err := db.Exec("CREATE TABLE " + table +
				" (tab BYTEA NOT NULL, k BYTEA NOT NULL, v BYTEA NOT NULL, PRIMARY KEY (tab, k))"); err != nil {
				t.Fatal(err)
			}
			defer db.Exec("DROP TABLE " + table)
			var s store.Store = &store.SQL{DB: db, Table: table, Numbered: true}
			if name == "Postgres" {
				s = &store.Postgres{DB: db, Table: table}
			}
			once, onceRefused := count(s, 1)
			thrice, thriceRefused := count(s, 3)
			t.Logf("refused: %d of 400 with one try, %d of 400 with three", onceRefused, thriceRefused)
			if onceRefused == 0 || thriceRefused >= onceRefused {
				t.Errorf("three tries do not leave fewer refused")
			}
			total := 0
			for key := range 8 {
				value, _, err := s.Get("counts", strconv.Itoa(key))
				if err != nil {
					t.Fatal(err)
				}
				n, _ := strconv.Atoi(value)
				total += n
			}
			if total != once+thrice {
				t.Errorf("the counts add up to %d after %d commits", total, once+thrice)
			}
		})
	}
}
