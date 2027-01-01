package table

import (
	"sync"
	"sync/atomic"
	"testing"
)

// Every number is given out once, also to different tables and after the number was removed. A number
// has its value until it is removed, and then nothing for ever. Only one of those that remove it gets the
// value.
func TestTable(t *testing.T) {
	const goroutines, each = 16, 500
	var tables [2]Table[int]
	var given sync.Map
	var all sync.WaitGroup
	for i := range goroutines {
		all.Go(func() {
			table := &tables[i%2]
			for range each {
				value := new(int)
				n := table.Add(value)
				if _, before := given.LoadOrStore(n, nil); before || n == 0 {
					t.Errorf("%d was given out before, or is 0", n)
				}
				if table.Get(n) != value || tables[1-i%2].Get(n) != nil {
					t.Errorf("%d has another value", n)
				}
				var got atomic.Int64
				var removing sync.WaitGroup
				for range 2 {
					removing.Go(func() {
						if removed := table.Remove(n); removed != nil {
							if removed != value {
								t.Errorf("%d had another value", n)
							}
							got.Add(1)
						}
						if table.Get(n) != nil {
							t.Errorf("%d is there after it was removed", n)
						}
					})
				}
				removing.Wait()
				if got.Load() != 1 {
					t.Errorf("%d goroutines removed %d", got.Load(), n)
				}
			}
		})
	}
	all.Wait()
}

// To find a connection takes no memory, as each Read and each Write does it.
func TestTableAllocates(t *testing.T) {
	var conns Table[int]
	n := conns.Add(new(int))
	if allocated := testing.AllocsPerRun(1000, func() { conns.Get(n) }); allocated != 0 {
		t.Errorf("Get allocates %v times", allocated)
	}
}
