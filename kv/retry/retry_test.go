package retry_test

import (
	"fmt"
	"strconv"
	"sync"
	"testing"

	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/retry"
	"github.com/iasakura/wandler/kv/store"
)

// A scripted Store answers the first calls of Commit with outcomes, without writing. Then it is a store.Memory.
type scripted struct {
	*store.Memory
	outcomes []uint64
	commits  int
}

func (s *scripted) Commit(reads []store.Read, pages []store.Page, writes []store.Write) uint64 {
	s.commits++
	if len(s.outcomes) > 0 {
		outcome := s.outcomes[0]
		s.outcomes = s.outcomes[1:]
		return outcome
	}
	return s.Memory.Commit(reads, pages, writes)
}

func TestDo(t *testing.T) {
	tests := []struct {
		outcomes []uint64 // of the first calls of Commit
		refuses  int      // the run of f that returns false, or 0
		tries    uint64
		want     uint64
		runs     int
		commits  int
	}{
		{nil, 0, 3, kv.Committed, 1, 1},
		{[]uint64{kv.Failed}, 0, 3, kv.Committed, 2, 2},
		{[]uint64{kv.Failed, kv.Failed}, 0, 3, kv.Committed, 3, 3},
		{[]uint64{kv.Failed, kv.Failed, kv.Failed}, 0, 3, kv.Failed, 3, 3},
		{[]uint64{kv.Failed}, 0, 1, kv.Failed, 1, 1},
		{[]uint64{kv.Failed}, 0, 0, kv.Failed, 1, 1},
		{[]uint64{kv.Unknown}, 0, 3, kv.Unknown, 1, 1},
		{[]uint64{kv.Failed, kv.Unknown}, 0, 3, kv.Unknown, 2, 2},
		{nil, 1, 3, retry.Refused, 1, 0},
		{[]uint64{kv.Failed}, 2, 3, retry.Refused, 2, 1},
	}
	for _, test := range tests {
		s := &scripted{Memory: store.NewMemory(), outcomes: test.outcomes}
		kv.Use(s)
		runs := 0
		got := retry.Do(test.tries, func(x uint64) bool {
			runs++
			kv.Put(x, "t", "k", fmt.Sprint(runs))
			return runs != test.refuses
		})
		value, _, _ := s.Memory.Get("t", "k")
		want := ""
		if test.want == kv.Committed {
			want = fmt.Sprint(test.runs)
		}
		if got != test.want || runs != test.runs || s.commits != test.commits || value != want {
			t.Errorf("%+v: %d after %d runs and %d commits, and the value is %q, not %q",
				test, got, runs, s.commits, value, want)
		}
	}
}

// Many goroutines count in one key. Every transaction that Do says is committed has counted.
func TestDoConcurrent(t *testing.T) {
	m := store.NewMemory()
	m.Set("t", "n", "0")
	kv.Use(m)
	var mu sync.Mutex
	committed := 0
	var wg sync.WaitGroup
	for range 8 {
		wg.Go(func() {
			for range 200 {
				outcome := retry.Do(3, func(x uint64) bool {
					value, _ := kv.Get(x, "t", "n")
					n, _ := strconv.Atoi(value)
					kv.Put(x, "t", "n", strconv.Itoa(n+1))
					return true
				})
				if outcome == kv.Committed {
					mu.Lock()
					committed++
					mu.Unlock()
				}
			}
		})
	}
	wg.Wait()
	if value, _, _ := m.Get("t", "n"); value != strconv.Itoa(committed) {
		t.Errorf("the count is %s after %d commits", value, committed)
	}
}
