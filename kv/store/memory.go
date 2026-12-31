package store

import "sync"

// Memory is a Store in the memory of this process, for tests and demonstrations. It never
// returns Unknown.
type Memory struct {
	mu   sync.Mutex
	rows map[[2]string]string // the value of each table and key that has one
}

// NewMemory returns a Store that holds nothing.
func NewMemory() *Memory {
	return &Memory{rows: map[[2]string]string{}}
}

// Set sets key in table to value, outside any transaction: for filling a Store before use.
func (m *Memory) Set(table string, key string, value string) {
	m.mu.Lock()
	defer m.mu.Unlock()
	m.rows[[2]string{table, key}] = value
}

// Get implements Store.
func (m *Memory) Get(table string, key string) (string, bool, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	value, found := m.rows[[2]string{table, key}]
	return value, found, nil
}

// Commit implements Store.
func (m *Memory) Commit(reads []Read, writes []Write) uint64 {
	m.mu.Lock()
	defer m.mu.Unlock()
	for _, r := range reads {
		value, found := m.rows[[2]string{r.Table, r.Key}]
		if found != r.Found || (found && value != r.Value) {
			return Failed
		}
	}
	for _, w := range writes {
		if w.Delete {
			delete(m.rows, [2]string{w.Table, w.Key})
		} else {
			m.rows[[2]string{w.Table, w.Key}] = w.Value
		}
	}
	return Committed
}
