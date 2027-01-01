package store

import (
	"maps"
	"slices"
	"strings"
	"sync"
)

// Memory is a Store in the memory of this process, for tests and demonstrations. It never
// returns Unknown.
type Memory struct {
	mu   sync.Mutex
	rows map[[2]string]string // the value of each table and key that has one
	// isShared says that a view may have rows, so that nobody may change it any more.
	isShared bool
}

// NewMemory returns a Store that holds nothing.
func NewMemory() *Memory {
	return &Memory{rows: map[[2]string]string{}}
}

// Set sets key in table to value, outside any transaction: for filling a Store before use.
func (m *Memory) Set(table string, key string, value string) {
	m.mu.Lock()
	defer m.mu.Unlock()
	m.own()
	m.rows[[2]string{table, key}] = value
}

// own makes rows a map that no view has.
func (m *Memory) own() {
	if m.isShared {
		m.rows, m.isShared = maps.Clone(m.rows), false
	}
}

// Get implements Store.
func (m *Memory) Get(table string, key string) (string, bool, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	value, found := m.rows[[2]string{table, key}]
	return value, found, nil
}

// List implements Store.
func (m *Memory) List(table string, after string, limit uint64) ([]Row, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	return m.page(table, after, limit), nil
}

func (m *Memory) page(table string, after string, limit uint64) []Row {
	return pageOf(m.rows, table, after, limit)
}

// pageOf returns a page of a table, if values has the value of each table and key.
func pageOf(values map[[2]string]string, table string, after string, limit uint64) []Row {
	var rows []Row
	for key, value := range values {
		if key[0] == table && key[1] > after {
			rows = append(rows, Row{Key: key[1], Value: value})
		}
	}
	slices.SortFunc(rows, func(a, b Row) int { return strings.Compare(a.Key, b.Key) })
	return rows[:min(uint64(len(rows)), limit)]
}

// Commit implements Store.
func (m *Memory) Commit(reads []Read, pages []Page, writes []Write) uint64 {
	m.mu.Lock()
	defer m.mu.Unlock()
	for _, r := range reads {
		value, found := m.rows[[2]string{r.Table, r.Key}]
		if found != r.Found || (found && value != r.Value) {
			return Failed
		}
	}
	for _, p := range pages {
		if !slices.Equal(m.page(p.Table, p.After, p.Limit), p.Rows) {
			return Failed
		}
	}
	if len(writes) > 0 {
		m.own()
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
