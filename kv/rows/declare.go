package rows

// declare tells package store the columns of the table, so that a database that can do so keeps it as a table with
// these columns. It is trusted. In the model it does nothing: where the database keeps a value is not in the model.
func declare(table *Table) {
}
