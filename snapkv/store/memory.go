package store

import "sync"

// A version is what a commit wrote to a key.
type version struct {
	commit  uint64 // the number of the commit, from 1
	value   string
	deleted bool
}

// Memory is a Store in the memory of this process, for tests and demonstrations. It keeps every
// version of every key, and never returns Unknown.
type Memory struct {
	mu       sync.Mutex
	versions map[[2]string][]version // the versions of each table and key, oldest first
	commits  uint64                  // how many transactions have committed
}

// NewMemory returns a Store that holds nothing.
func NewMemory() *Memory {
	return &Memory{versions: map[[2]string][]version{}}
}

// Set sets key in table to value, as a transaction that writes only that: for filling a Store
// before use.
func (m *Memory) Set(table string, key string, value string) {
	m.mu.Lock()
	defer m.mu.Unlock()
	m.commits++
	at := [2]string{table, key}
	m.versions[at] = append(m.versions[at], version{commit: m.commits, value: value})
}

// Begin implements Store.
func (m *Memory) Begin() (Txn, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	return &memoryTxn{m: m, start: m.commits}, nil
}

// A memoryTxn sees what the first start commits wrote.
type memoryTxn struct {
	m     *Memory
	start uint64
}

// Get implements Txn.
func (x *memoryTxn) Get(table string, key string) (string, bool, error) {
	x.m.mu.Lock()
	defer x.m.mu.Unlock()
	versions := x.m.versions[[2]string{table, key}]
	for i := len(versions); i > 0; i-- {
		v := versions[i-1]
		if v.commit <= x.start {
			return v.value, !v.deleted, nil
		}
	}
	return "", false, nil
}

// Commit implements Txn.
func (x *memoryTxn) Commit(writes []Write) uint64 {
	x.m.mu.Lock()
	defer x.m.mu.Unlock()
	for _, w := range writes {
		versions := x.m.versions[[2]string{w.Table, w.Key}]
		if len(versions) > 0 && versions[len(versions)-1].commit > x.start {
			return Failed
		}
	}
	x.m.commits++
	for _, w := range writes {
		at := [2]string{w.Table, w.Key}
		x.m.versions[at] = append(x.m.versions[at],
			version{commit: x.m.commits, value: w.Value, deleted: w.Delete})
	}
	return Committed
}

// Abort implements Txn.
func (x *memoryTxn) Abort() {}
