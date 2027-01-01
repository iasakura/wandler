// Package table gives out the numbers by which package tcp names connections and listeners, and finds them
// by their numbers. It is part of what is trusted in package tcp.
package table

import (
	"sync"
	"sync/atomic"
)

// last is the last number given out, of connections and listeners of every kind. No number is given out
// twice: the numbers only grow, and 2^64 of them are never used up.
var last atomic.Uint64

// A Table has the open connections of one kind, or the open listeners, by their numbers. The zero Table
// is empty.
//
// The goroutines of all connections look up their connections at the same time, for each Read and each
// Write. They take no lock for that, and do not wait for each other.
type Table[T any] struct {
	entries sync.Map // from uint64 to *T
}

// Add gives value a new number.
func (t *Table[T]) Add(value *T) uint64 {
	n := last.Add(1)
	t.entries.Store(n, value)
	return n
}

// Get returns nil if nothing has the number n, or if it was removed.
func (t *Table[T]) Get(n uint64) *T {
	value, ok := t.entries.Load(n)
	if !ok {
		return nil
	}
	return value.(*T)
}

// Remove returns what had the number n, or nil. If several goroutines remove the same number, one of them
// gets it. Nothing gets the number again.
func (t *Table[T]) Remove(n uint64) *T {
	value, ok := t.entries.LoadAndDelete(n)
	if !ok {
		return nil
	}
	return value.(*T)
}

// Len returns how many entries t has. It looks at each of them.
func (t *Table[T]) Len() uint64 {
	n := uint64(0)
	t.entries.Range(func(any, any) bool {
		n++
		return true
	})
	return n
}
