package rows

import (
	"log"

	"github.com/iasakura/wandler/kv/store"
)

// declare tells package store the columns of the table, so that a database that can do so keeps it as a table with
// these columns (store.Declare). It is trusted. In the model it does nothing: where the database keeps a value is not
// in the model.
//
// If package store refuses the table, as for a name that it cannot use or that is declared with other columns, declare
// ends the program. It must not panic: the model has no panic here, and a server goes on after a panic of a handler.
// A program that ends has done the start of what the model does.
func declare(table *Table) {
	var columns []store.ShapeColumn
	for _, column := range table.Columns {
		columns = append(columns, store.ShapeColumn{Name: column.Name, Kind: column.Kind})
	}
	defer func() {
		if problem := recover(); problem != nil {
			log.Fatal(problem)
		}
	}()
	store.Declare(store.Shape{Name: table.Name, Columns: columns, Indexes: table.Indexes})
}
