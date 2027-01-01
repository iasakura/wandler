//go:build pgx

package main

import (
	"database/sql"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/iasakura/wandler/secret"
)

// A tenant with 100,000 orders in PostgreSQL. The test reads them all in pages, and then places orders while others
// list them: nobody who lists makes a writer wait. It says how long the requests take. It is run as TestPostgres is.
func TestPostgresList(t *testing.T) {
	dsn := os.Getenv("WANDLER_PG_DSN")
	if dsn == "" {
		t.Skip("WANDLER_PG_DSN is not set")
	}
	const orders = 100_000
	program := filepath.Join(t.TempDir(), "shop")
	if out, err := exec.Command("go", "build", "-tags", "pgx", "-o", program, ".").CombinedOutput(); err != nil {
		t.Fatalf("%v: %s", err, out)
	}
	db, err := sql.Open("pgx", dsn)
	if err != nil {
		t.Fatal(err)
	}
	defer db.Close()
	table := fmt.Sprintf("shop_list_%d", time.Now().UnixNano())
	do := func(statement string, args ...any) {
		t.Helper()
		if _, err := db.Exec(statement, args...); err != nil {
			t.Fatal(err)
		}
	}
	do("CREATE TABLE " + table + " (tab BYTEA NOT NULL, k BYTEA NOT NULL, v BYTEA NOT NULL, PRIMARY KEY (tab, k))")
	defer db.Exec("DROP TABLE " + table)
	do("INSERT INTO "+table+" VALUES ('passwords', 'alice', $1), ('tenants', 'alice', 'north')",
		[]byte(secret.Hash("alice-secret")))
	for in, value := range map[string]string{"amounts": "n::text::bytea", "states": "'paid'::bytea"} {
		do(fmt.Sprintf("INSERT INTO %s SELECT ('%s/' || tenant)::bytea, ('k' || lpad(n::text, 6, '0'))::bytea, %s "+
			"FROM generate_series(1, %d) n, unnest(ARRAY['north', 'south']) tenant", table, in, value, orders))
	}
	do("ANALYZE " + table)

	address := freeAddress(t)
	n := startNode(t, table, address, []string{program, "-listen=" + address, "-provider=" + freeAddress(t),
		"-driver=pgx", "-dsn=" + dsn, "-table=" + table, "-postgres=true", "-asking=0"})
	_, _, alice := until(t, []*node{n}, "POST", "/login/alice", "", "alice-secret")

	page := func(after string, limit int) []string {
		status, answer, _ := send(n, "GET", fmt.Sprintf("/orders?after=%s&limit=%d", after, limit), alice, "")
		lines := strings.SplitAfter(answer, "\n")
		if status != 200 {
			t.Errorf("a page after %s: %d %q", after, status, answer)
			return nil
		}
		return lines[:len(lines)-1]
	}
	for _, limit := range []int{1000, 100} {
		var all []string
		var times []time.Duration
		for after := ""; ; {
			start := time.Now()
			lines := page(after, limit)
			times = append(times, time.Since(start))
			all = append(all, lines...)
			if len(lines) < limit || len(times) == 101 {
				break
			}
			after = fmt.Sprintf("k%06d", len(all))
		}
		for i, line := range all {
			if want := fmt.Sprintf("/orders/k%06d paid %d\n", i+1, i+1); line != want {
				t.Fatalf("line %d is %q, not %q", i, line, want)
			}
		}
		if limit == 1000 && len(all) != orders {
			t.Errorf("%d orders in all pages, not %d", len(all), orders)
		}
		first, last := times[0], times[len(times)-1]
		t.Logf("%d pages of %d orders: %v, the first %v, the last %v", len(times), limit, total(times), first, last)
	}

	// place places 100 orders, each after one of the 900 orders that follow the order first. There is no provider, so
	// they are pending.
	place := func(first int, suffix string) []time.Duration {
		var times []time.Duration
		for order := range 100 {
			start := time.Now()
			key := fmt.Sprintf("k%06d-%s", first+order*9, suffix)
			if status, answer, _ := send(n, "PUT", "/orders/"+key, alice, "5"); status != 202 {
				t.Errorf("PUT %s: %d %q", key, status, answer)
			}
			times = append(times, time.Since(start))
		}
		return times
	}
	alone := place(1, "alone")
	t.Logf("a PUT alone: %v, at most %v", total(alone)/100, slices.Max(alone))
	for where, first := range map[string]int{"the same page": 1, "another page": 50_001} {
		stop := make(chan bool)
		var readers sync.WaitGroup
		var mu sync.Mutex
		lists, busy := 0, 0
		for range 4 {
			readers.Go(func() {
				for {
					select {
					case <-stop:
						return
					default:
					}
					status, answer, _ := send(n, "GET", "/orders?limit=1000", alice, "")
					mu.Lock()
					if status == 503 {
						busy++ // the page has changed four times
					} else if lists++; status != 200 || strings.Count(answer, "\n") != 1000 {
						t.Errorf("a list while others write: %d %q", status, answer)
					}
					mu.Unlock()
				}
			})
		}
		beside := place(first, "beside")
		close(stop)
		readers.Wait()
		t.Logf("a PUT to %s while 4 clients list one: %v, at most %v; %d lists, and %d were answered with 503",
			where, total(beside)/100, slices.Max(beside), lists, busy)
		if lists == 0 {
			t.Error("nobody could read a list while orders were placed")
		}
	}

	// A transaction that has the page locked, as one that writes, does not keep a list waiting.
	writer, err := db.Begin()
	if err == nil {
		_, err = writer.Exec("SELECT v FROM " + table + " WHERE tab = 'states/north' AND k <= 'k000100' FOR UPDATE")
	}
	if err != nil {
		t.Fatal(err)
	}
	start := time.Now()
	if lines := page("", 100); len(lines) != 100 {
		t.Errorf("%d lines while the page is locked", len(lines))
	}
	if took := time.Since(start); took > 5*time.Second {
		t.Errorf("a list has waited %v for a writer", took)
	}
	writer.Rollback()
}

func total(times []time.Duration) time.Duration {
	sum := time.Duration(0)
	for _, took := range times {
		sum += took
	}
	return sum
}
