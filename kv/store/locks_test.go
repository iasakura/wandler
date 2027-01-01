package store

import (
	"database/sql/driver"
	"errors"
	"fmt"
	"regexp"
	"strings"
	"testing"
)

// A transaction locks each key once, in the order of the numbers, and for writing if it writes the key.
func TestLockAll(t *testing.T) {
	var reads []Read
	var writes []Write
	for i := range 20 {
		reads = append(reads, Read{Table: "t", Key: fmt.Sprint(i)})
		if i%3 == 0 {
			writes = append(writes, Write{Table: "t", Key: fmt.Sprint(i)}, Write{Table: "u", Key: fmt.Sprint(i)})
		}
	}
	text := lockAll(reads, writes)
	last := int64(-1 << 63)
	for _, line := range strings.Split(strings.TrimSpace(text), "\n") {
		var n int64
		name, rest, _ := strings.Cut(strings.TrimPrefix(line, "SELECT "), "(")
		if _, err := fmt.Sscanf(rest, "%d);", &n); err != nil {
			t.Fatalf("%q: %v", line, err)
		}
		if n <= last {
			t.Errorf("%d comes after %d", n, last)
		}
		last = n
		isWritten := false
		for _, w := range writes {
			isWritten = isWritten || lockNumber(w.Table, w.Key) == n
		}
		if want := "pg_advisory_xact_lock_shared"; (name == want) == isWritten {
			t.Errorf("%q, and the key is written: %t", line, isWritten)
		}
	}
	if got := strings.Count(text, "\n"); got != 27 {
		t.Errorf("%d locks for 27 keys", got)
	}
	// The number of a key must not change: servers of different versions may use one database.
	if got := lockNumber("table", "key"); got != 5925234491498276332 {
		t.Errorf("the number of a key is %d", got)
	}
	if lockNumber("ab", "c") == lockNumber("a", "bc") {
		t.Error("two keys have one number")
	}
}

// Nothing of a table, key or value is in the text of a transaction as it is.
func TestTransactionQuotes(t *testing.T) {
	const evil = `'); DROP TABLE kv; --`
	s := &Postgres{Table: "kv"}
	text := s.transaction([]Read{{Table: evil, Key: evil, Value: evil, Found: true}},
		[]Write{{Table: evil, Key: evil, Value: evil}, {Table: evil, Key: "k", Delete: true}})
	if strings.Contains(text, "DROP") {
		t.Errorf("%s", text)
	}
	if bad := regexp.MustCompile(`decode\('[0-9a-f]*[^0-9a-f']`).FindString(text); bad != "" {
		t.Errorf("%q is in %s", bad, text)
	}
}

type withState string

func (e withState) Error() string    { return "SQLSTATE " + string(e) }
func (e withState) SQLState() string { return string(e) }

func TestBeforeCommit(t *testing.T) {
	for _, err := range []error{driver.ErrBadConn, withState("40P01"), withState("42P01"), withState("55P03"),
		withState("25006"), fmt.Errorf("wrapped: %w", withState("23505"))} {
		if !beforeCommit(err) {
			t.Errorf("%v may be after the COMMIT", err)
		}
	}
	for _, err := range []error{errors.New("connection reset"), withState("57014"), withState("57P01"),
		withState("53200"), withState("08006"), withState("XX000"), withState("")} {
		if beforeCommit(err) {
			t.Errorf("%v is before the COMMIT", err)
		}
	}
}
