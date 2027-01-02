/-
Rows with typed columns in the tables of the database, and indexes of them: what package `kv/rows` does.

A table (`Rows.Table`) has a name and columns, each with a kind. A row (`Rows.Row`) is a value for each column, a text
or a number. The first column is the key, and a table has one row for each key.

The database of `Wandler/Kv/Impl.lean` has tables of keys and values, which are bytes. `table.Holds store rows` says how
it holds the rows of a table: each row is there under its key, as the bytes `Rows.fields row`, in the table of the
database with the name of the table. And for each column that has an index and each value, there is a table of the
database with the rows that have this value in the column, under the same keys and as the same bytes. Nothing else is
in these tables.

An application says which rows its tables have in a state of its model. It does not say what the bytes are, and it does
not keep the indexes: `Put` and `Delete` of package `kv/rows` write to all these tables in one transaction.
`table.Puts row txn after` and `table.Deletes key txn after` say what a transaction is after them, and
`Wandler/Kv/RowsFacts.lean` proves what a transaction reads: `Table.Holds.found`, `Table.Holds.missing`,
`Table.Holds.page` and `Table.Holds.pageBy`.

The definitions up to `Table.Deletes` are to be read. `Table.put` and `Table.delete` are the transactions that the Go
code builds, for the proofs.
-/
module

public import Wandler.Http.Input
public import Wandler.Kv.Impl

@[expose] public section

namespace Wandler.Rows

open Perennial

/-! ## Tables and rows -/

/-- The byte `/`, which is between the parts of the name of an index. -/
abbrev slash : Byte := 47

/-- The byte `:`, which is after the length of a field. -/
abbrev colon : Byte := 58

/-- The kind of a column. Only whether it is `text` matters here. The others are numbers, and differ in how a database
with columns keeps them: as an integer, as a time of so many seconds since the start of 1970, and as a Boolean, 0 or
1. -/
inductive Kind where
  | text
  | int
  | time
  | bool
  deriving DecidableEq

/-- The number that the Go code has for a kind. -/
def Kind.code : Kind → Nat
  | .text => 0
  | .int => 1
  | .time => 2
  | .bool => 3

structure Column where
  name : Bytes
  kind : Kind

/-- A table. The first column is the key. `indexes` has the positions of the columns with an index, counted from 0. -/
structure Table where
  name : Bytes
  columns : List Column
  indexes : List Nat

/-- What a row has in one column. -/
inductive Value where
  | text (bytes : Bytes)
  | number (n : Nat)
  deriving DecidableEq

/-- A row: a value for each column. -/
abbrev Row : Type := List Value

/-- The value is one of a column of this kind: a text, or a number below `2 ^ 64`. -/
def Value.Fits : Value → Kind → Prop
  | .text _, kind => kind = .text
  | .number n, kind => kind ≠ .text ∧ n < 2 ^ 64

/-- The row has a value of the right kind for each column of the table. -/
def Table.Fits (table : Table) (row : Row) : Prop :=
  List.Forall₂ Value.Fits row (table.columns.map Column.kind)

/-- The key of a row: the text in its first column. -/
def Row.key (row : Row) : Bytes :=
  match row with
  | .text key :: _ => key
  | _ => []

/-- What a table must be for package `kv/rows`: it has a column, the first column is of text, every index is of a
column after the first, and the names of the table and of its columns have no `/`. Two columns with an index have two
names. -/
structure Table.Valid (table : Table) : Prop where
  keyed : (table.columns.map Column.kind).head? = some .text
  indexed : ∀ column ∈ table.indexes, 0 < column ∧ column < table.columns.length
  named : slash ∉ table.name
  columnsNamed : ∀ column ∈ table.columns, slash ∉ column.name
  distinct : ∀ column ∈ table.indexes, ∀ other ∈ table.indexes,
    (table.columns[column]?).map Column.name = (table.columns[other]?).map Column.name → column = other

/-! ## The bytes of a row -/

/-- A value as bytes: the text, or the number in decimal. -/
def Value.plain : Value → Bytes
  | .text bytes => bytes
  | .number n => Bytes.ofNat n

/-- A value as it is in a row of the database: how many bytes it has, in decimal, a colon, and the bytes. So the next
value begins where this one ends, whatever bytes it has. -/
def Value.field (value : Value) : Bytes :=
  Bytes.ofNat value.plain.length ++ ascii ":" ++ value.plain

/-- The row as the value of its key in the database: the fields of all columns but the first, which is the key. -/
def fields (row : Row) : Bytes := (row.tail.map Value.field).flatten

/-- The name of the table of the database that has the rows with the bytes `plain` in the column `column`:
`NAME/COLUMN/PLAIN`. -/
def Table.indexName (table : Table) (column : Nat) (plain : Bytes) : Bytes :=
  table.name ++ ascii "/" ++ ((table.columns[column]?).map Column.name).getD [] ++ ascii "/" ++ plain

/-- The value of a row in a column, as bytes. -/
def Row.plainAt (row : Row) (column : Nat) : Bytes := ((row[column]?).map Value.plain).getD []

/-! ## How the database holds a table -/

/-- The database `store` holds the rows `rows` of the table, and their indexes. The order of `rows` does not matter. -/
structure Table.Holds (table : Table) (store : KvStore) (rows : List Row) : Prop where
  /-- Each row has a value of the right kind for each column. -/
  fits : ∀ row ∈ rows, table.Fits row
  /-- The table of the database with the name of the table has the rows, each under its key, and nothing else. -/
  main : ∀ key text : Bytes, store !! (table.name, key) = some text ↔
    ∃ row ∈ rows, row.key = key ∧ fields row = text
  /-- For each column with an index and each value, the table of the database with the name of the three has the rows
  with this value in the column, each under its key, and nothing else. -/
  index : ∀ column ∈ table.indexes, ∀ plain key text : Bytes,
    store !! (table.indexName column plain, key) = some text ↔
      ∃ row ∈ rows, row.plainAt column = plain ∧ row.key = key ∧ fields row = text

/-- `kvTable` is one of the tables of the database in which the table has its rows: its name up to its first slash
is the name of the table. -/
def Table.Has (table : Table) (kvTable : Bytes) : Prop := kvTable.takeWhile (· ≠ slash) = table.name

instance (table : Table) (kvTable : Bytes) : Decidable (table.Has kvTable) := by unfold Table.Has; infer_instance

/-- The rows after a `Put` of `row`: `row`, and the others with another key. -/
def put (row : Row) (rows : List Row) : List Row := row :: rows.filter fun other => other.key ≠ row.key

/-- The rows after a `Delete` of `key`. -/
def delete (key : Bytes) (rows : List Row) : List Row := rows.filter fun other => other.key ≠ key

/-- What a transaction is after a `Put` of `row`, when it was `txn` before. If the database commits `after`, it could
have committed `txn`. If the table had `rows` before the writes of the `Put`, it has `put row rows` after them, and the
other tables of the database are as they were. The transaction must not have written to the row before. -/
structure Table.Puts (table : Table) (row : Row) (txn after : KvTxn) : Prop where
  current : ∀ store : KvStore, after.Current store → txn.Current store
  holds : ∀ (store : KvStore) (rows : List Row), after.Current store → table.Holds (txn.apply store) rows →
    (txn.apply store) !! (table.name, row.key) = store !! (table.name, row.key) →
    table.Holds (after.apply store) (put row rows)
  others : ∀ (store : KvStore) (kvTable key : Bytes), ¬ table.Has kvTable →
    (after.apply store) !! (kvTable, key) = (txn.apply store) !! (kvTable, key)

/-- The same for a `Delete` of the row with the key `key`. -/
structure Table.Deletes (table : Table) (key : Bytes) (txn after : KvTxn) : Prop where
  current : ∀ store : KvStore, after.Current store → txn.Current store
  holds : ∀ (store : KvStore) (rows : List Row), after.Current store → table.Holds (txn.apply store) rows →
    (txn.apply store) !! (table.name, key) = store !! (table.name, key) →
    table.Holds (after.apply store) (delete key rows)
  others : ∀ (store : KvStore) (kvTable key' : Bytes), ¬ table.Has kvTable →
    (after.apply store) !! (kvTable, key') = (txn.apply store) !! (kvTable, key')

/-! ## Reading a row

What the Go code makes of the bytes of a row. It does so for any bytes: what a transaction has read is known to be a
row only when it commits. -/

/-- The number that decimal digits are, if it is below `2 ^ 64`, and 0 for other bytes. -/
def numberOf (digits : Bytes) : Nat := ((Bytes.toNat? digits).filter (· < 2 ^ 64)).getD 0

/-- The first field of `text`, and what follows it. Where the length is no number, or more than what follows, the
field is all that follows. -/
def cutField (text : Bytes) : Bytes × Bytes :=
  match cutByte colon text with
  | none => ([], [])
  | some (size, rest) =>
    (rest.take ((Bytes.toNat? size).getD rest.length), rest.drop ((Bytes.toNat? size).getD rest.length))

/-- The value of a column of this kind that the bytes are. -/
def Value.read : Kind → Bytes → Value
  | .text, bytes => .text bytes
  | _, bytes => .number (numberOf bytes)

/-- The values of columns of these kinds, from their fields. -/
def valuesOf : List Kind → Bytes → List Value
  | [], _ => []
  | kind :: kinds, text => Value.read kind (cutField text).1 :: valuesOf kinds (cutField text).2

/-- The row with the key `key` whose other columns are the fields `text`. -/
def Table.rowOf (table : Table) (key text : Bytes) : Row :=
  .text key :: valuesOf (table.columns.tail.map Column.kind) text

/-! ## The transactions of `Put` and `Delete` -/

/-- After the Go function `forget`: if the table has an index, the transaction has read the row of the key, and if
there was one, it removes it from the indexes. `seen` is what it has read. -/
def Table.forget (table : Table) (key : Bytes) (seen : Option (Option GoString)) (txn : KvTxn) : KvTxn :=
  if table.indexes = [] then txn
  else
    match seen.join with
    | none => txn.read (table.name, key) seen
    | some text => table.indexes.foldl
        (fun txn column => txn.write (table.indexName column ((table.rowOf key text).plainAt column), key) none)
        (txn.read (table.name, key) seen)

/-- After `Put`. -/
def Table.put (table : Table) (row : Row) (seen : Option (Option GoString)) (txn : KvTxn) : KvTxn :=
  (table.indexes.foldl
      (fun txn column => txn.write (table.indexName column (row.plainAt column), row.key) (some (fields row)))
      (table.forget row.key seen txn)).write
    (table.name, row.key) (some (fields row))

/-- After `Delete`. -/
def Table.delete (table : Table) (key : Bytes) (seen : Option (Option GoString)) (txn : KvTxn) : KvTxn :=
  (table.forget key seen txn).write (table.name, key) none

end Wandler.Rows
