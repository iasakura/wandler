# Tables with columns: the design of package kv/rows

This document says why the tables of an application can have typed columns and indexes in the way they do, what is
proved and what is trusted, what it costs, and what has to hold when the columns or the indexes of a table change
while servers run. How to use the package is in [writing-an-app.md](writing-an-app.md#rows-with-columns).

* [The result](#the-result)
* [The problem](#the-problem)
* [Three ways, and the one that was taken](#three-ways-and-the-one-that-was-taken)
* [Where the rows are](#where-the-rows-are)
* [What is proved, and what is trusted](#what-is-proved-and-what-is-trusted)
* [What it costs](#what-it-costs)
* [Changing a table while servers run](#changing-a-table-while-servers-run)
* [What is left](#what-is-left)
* [Words](#words)

## The result

An application declares a table with a name and columns, each of text, int, time or bool:

```go
notes := rows.NewTable("notes", []rows.Column{
	{Name: "id", Kind: rows.KindText},
	{Name: "owner", Kind: rows.KindText},
	{Name: "due", Kind: rows.KindTime},
	{Name: "done", Kind: rows.KindBool},
}, []uint64{1}) // the column owner has an index
```

It puts, gets and deletes rows in the transactions of package `kv`, and reads the rows that have a value in an indexed
column a page at a time (`rows.ListBy`). In its proofs it says which rows each table has in a state of its model
(`Rows.Table.Holds`), and no more: it writes no function that makes a row into a string, proves nothing about such a
function, and does not keep the index. The model of the database (`Wandler/Kv/Impl.lean`) is the same as before.

With `store.Postgres`, `psql` shows

```text
postgres=# SELECT * FROM notes;
 id | owner |          due           | done
----+-------+------------------------+------
 n1 | anna  | 2026-01-02 00:00:00+00 | f
 n2 | ben   | 2026-01-03 00:00:00+00 | t

postgres=# \d notes_by_owner
 Column |           Type           | Collation | Nullable | Default
--------+--------------------------+-----------+----------+---------
 owner  | text                     | C         | not null |
 id     | text                     | C         | not null |
 due    | timestamp with time zone |           | not null |
 done   | boolean                  |           | not null |
Indexes:
    "notes_by_owner_pkey" PRIMARY KEY, btree (owner, id)
```

`notes_by_owner` is the index. It has the same rows as `notes`.

## The problem

Before, an application had only package `kv`: tables of keys and values, which are strings. In PostgreSQL all tables of
all applications are in one SQL table `(tab, k, v)` of byte strings:

```text
postgres=# SELECT * FROM kv;
     tab      |    k     |      v
--------------+----------+--------------
 \x6f74686572 | \x6b6579 | \x76616c7565
```

Four things follow:

1. `psql` and programs for analysis do not see columns. They see the bytes that the application has made of a row.
2. To find rows by anything but the key, the application keeps a second table and writes to both in every
   transaction. That the two agree is a part of its own proof (`Stores.booked` in
   `Wandler/Examples/BookingStores.lean` has a goal for each table).
3. A table that is in the database already, with columns, cannot be used.
4. For each kind of row the application writes a function that makes a string of it and one that reads it back, and
   proves that the second reads what the first wrote (`Wandler/Examples/BookingRowsProof.lean`, 333 lines).

## Three ways, and the one that was taken

**A. A verified library on `kv`.** Rows and indexes are made of keys and values in Go code that is translated and
proved. Nothing more is trusted. PostgreSQL still has bytes, so for reading there would be an SQL view that takes the
bytes apart. A view is slow for analysis, has no types that a tool can use, and does not help with 3.

**B. Tables with columns in the model.** The model of the database gets rows, columns and queries by a column, and
`store.Postgres` is written again for them. Everything an application does with columns is then trusted: a new model,
new specifications of the operations, a new program that checks histories of a real database against the model
(`Wandler/Kv/Replay.lean`), and new arguments for the locks of an index. The model that people have to read and believe
gets much larger.

**Between the two, which was taken.** The model, the library and the proofs are those of A. Only where PostgreSQL keeps
the values of a declared table is as in B: `store.Postgres` takes the value apart and puts each part into a column, and
makes the value again when it is read.

The reasons, by what was asked of the design:

1. *The application writer shows as little as possible.* This is the same for A and for the way taken, and better than
   B would be without a library: the writer gives the rows of each table as a function of the state, and uses the
   theorems of `Wandler/Kv/RowsFacts.lean`. The formats, the indexes and their proofs are in the library, once. The
   first application that was written so does not have fewer lines of proof than before, though: see
   [What it costs](#what-it-costs).
2. *What is trusted is small, and can be read.* The model does not change at all. What is added to the trusted code is
   one claim about `kv/store/columns.go`: a value that it stores is read back as the same bytes. It is local (no locks,
   no order of statements), and a test compares the two for many rows. In B the whole meaning of rows and indexes would
   be trusted.
3. *`psql` reads an ordinary table.* Yes, with types, and other programs may read it with plain SQL. In A this is a
   view.
4. *It is not slower.* A page by an index is one round trip, as a page of `kv` is. See [What it costs](#what-it-costs)
   for the one read that `Put` adds for a table with an index.

The way taken does less than B in one thing: an index is a second SQL table that the library keeps, not an index of
PostgreSQL on the first table. So a row is stored once more for each index. In return the argument about locks in
`kv/store/postgres.go` holds as it is, and the lock of a page is that of one value of the column, not of the table.

## Where the rows are

A table `NAME` with the columns `c0 … cn` has its rows in these tables of `kv` (`Rows.Table.Holds`):

| Table of `kv` | Key | Value | Rows |
|---|---|---|---|
| `NAME` | the text in `c0` | a field for each of `c1 … cn` | all |
| `NAME/cj/V` | the text in `c0` | the same | those with `V` in the column `cj`, for each `cj` with an index |

A field is the length of the value in bytes, in decimal, then `:`, then the bytes. The bytes of a text are the text,
and those of a number are its decimal digits. `V` is also these bytes. So a field ends where its length says, whatever
bytes it has, and a row is read back as it was written for every text (`Rows.Table.rowOf_fields`).

The index of a column is one table of `kv` for each value. A page of it is a page of `kv`, so all that is proved and
trusted about pages holds for it: a transaction that has read a page of the rows with a value commits only if nobody
has put a row with this value into the page.

With `store.Postgres` the first line is the SQL table `NAME`, and the second line is the SQL table `NAME_by_cj` with
the primary key `(cj, c0)`. Text is `text COLLATE "C"`, int is `bigint`, time is `timestamptz`, and bool is `boolean`.
With `store.Memory` and `store.SQL` the tables of `kv` are kept as before.

## What is proved, and what is trusted

Proved, with no assumption beyond those of package `kv`:

* the Go functions of `kv/rows` build the transactions that `Wandler/Kv/Rows.lean` describes, and return the rows
  that the bytes are (`Wandler/Proof/Rows.lean`);
* after `Put` and `Delete`, a database that held the rows of a table and its indexes holds the new rows and their
  indexes (`Rows.Table.put_puts`, `Rows.Table.delete_deletes`);
* what was read is a row of the table, and a page of an index is the page of the rows with the value
  (`Rows.Table.Holds.found`, `missing`, `page`, `pageBy`).

Trusted, in addition to what was trusted before:

* `declare` in `kv/rows/declare.go`, which tells package `store` the columns of a table. In the model it does nothing.
  So the claim is about `store`: a table that was declared behaves as one that was not.
* `kv/store/columns.go`. `store.Postgres` carries out a `Put` to a declared table only if the value is exactly what
  SQL will compute from the columns: the right number of fields, lengths without leading zeros, numbers within what the
  SQL type takes, texts that are UTF-8 without a zero byte. Otherwise the transaction does not commit, which the model
  allows at any time. The claim that is not proved: for each value that is let through, SQL gives the same bytes back.
  `TestPostgresColumnsRoundTrip` compares them for many rows, and the tests with histories (`TestPostgresHistories`)
  use declared tables too.

That the index tables agree with the table is *not* trusted. PostgreSQL has what was written to each table of `kv`, and
that the library writes to them together is proved.

An application cannot break this by mistake in its declaration. If the columns in the program are not those of the SQL
table, the server does not use the table: its transactions on it fail. Clients get 503. They do not get wrong data.

## What it costs

Round trips to PostgreSQL. `Get`, `GetForUpdate`, `List` and `ListBy` are one each, as in `kv`. `Put` and `Delete`
only note what to write, as in `kv`, with one exception:

* `Put` and `Delete` to a table **with an index** first read the row that is there, to take it out of the indexes. That
  is one round trip more for each such call. A table without an index has none.
* `Insert` and `Remove` never read. `Insert` is for a key that has no row, and `Remove` for a row that the caller has.
  That this is so is a hypothesis in the proof of the caller (`Rows.Table.Inserts`, `Rows.Table.Removes` in
  `Wandler/Kv/RowsKnown.lean`), so a transaction that has read what it needs pays nothing for an index.

The example `examples/booktable` is `examples/booking` with its data in package `kv/rows`. Counted in the Go code, a
new booking reads the database 3 times in both, and a repeated booking and a cancellation 2 times where the first
version reads 4 times: a row has all columns of a booking, where the first version has three tables for them.

Lines of proof. The example has more lines of Lean than the first version, 1998 against 1652, and not fewer.
[writing-an-app.md](writing-an-app.md#with-package-kvrows) has the counts and the reasons. The formats of rows and
their proofs are gone. In their place the application says how the rows of a state change with each write, and its
Go functions make and read rows of several values. What it proved at first and that was not about bookings, 140
lines, is in the library now (`Wandler/Kv/RowsKit.lean`, `Wandler/Proof/RowsKit.lean`).

Storage. A row is in the table and once more in each index. An application that kept a second table by hand had the
same.

The first use. `store.Postgres` makes the SQL tables of a table that are not there, and looks whether those that are
there have the right columns: when the program opens the database, for the tables that are declared then, and else
when a table is first used. A program made with `kv/serve` opens the database first, so the first requests that use
a table wait for that, for 3 seconds at most, and get 503 if it takes longer.

The length of an indexed value. The value is a part of the name of a table of `kv`, and that name and the key have at
most `store.MaxKey` (2000) bytes together. A row with a longer value in a column that has an index cannot be put. So
give an index to columns with short values, such as names and numbers.

What can be stored with `store.Postgres`. A text in a declared table is UTF-8 without a zero byte, an int is at most
2^63 − 1, a time is at most the last second of the year 9999, and a bool is 0 or 1. A transaction that puts another
value does not commit, however often it is tried. So an application should refuse such input before, as it does for a
key that is too long (`input.IsName`).

## Changing a table while servers run

A service is updated one process at a time, so two versions of the program run together for a while. The theorems
cover that if every version that runs is proved for the same model and the same `Stores`, which says how the database
holds a state (`App.adequacy_service_of`; *Limits* in the README). For a table of package `kv/rows`, `Stores` has
`table.Holds`, and `table.Holds` depends on the columns and on the indexes. So two versions that declare a table
differently are proved for different `Stores`, and the theorem says nothing about them together. What can be done:

**Adding a table.** The new version has a `Stores` with one more table. Prove the old version for the new `Stores`
too: none of its transactions writes to the new table, so each leaves it as it is (`Rows.Table.Puts.others`,
`Rows.Table.Holds.congr`). Then both versions have the same `Stores`. The new table is empty when the first process of
the new version starts (`Rows.Table.Holds.empty`), and the model of the new version has to allow that.

**Adding an index to a column.** Three versions, and two updates:

1. *V1 writes the index and does not read it.* Its table is declared with the index, so `Put` and `Delete` keep it. Its
   proofs are for the old `Stores`, which has `Holds` of the table without the index, so they cannot use `ListBy` on
   it. The old version and V1 then have one `Stores`. That the writes of V1 keep the old `Stores` is
   `Rows.Table.put_puts_fewer` and `Rows.Table.delete_deletes_fewer` (`Wandler/Kv/RowsIndexes.lean`): `Put` and
   `Delete` of a table keep `Holds` of the table with fewer indexes. The proofs of V1 use them with `wp_Put_exact`
   and `wp_Delete_exact` (`Wandler/Proof/Rows.lean`).
2. *Empty the index, and then fill it.* First wait until no process of the old version is left. The index can have
   rows that are not in the table then: while both versions ran, the old one has changed and removed rows that V1 had
   put, and has left the index as it was. To put the row again does not help, as `Put` removes from the index only
   what the table has now. So remove all rows of the index. With `store.Postgres` that is
   `DELETE FROM orders_by_status`, and with `store.SQL`, at the level `SERIALIZABLE`,
   `DELETE FROM kv WHERE tab >= 'orders/status/' AND tab < 'orders/status0'`. V1 may run meanwhile: it does not read
   the index, and its `Stores` says nothing about it. What V1 puts after that is right. If the statement fails because
   of a transaction of V1, send it again. Then put every row again, as it is. A transaction that does so is an action of the model that changes nothing.
3. *V2 reads the index.* Its `Stores` has `Holds` with the index. V1 keeps that too, so prove V1 for it as well: the
   proofs of its handlers are the same, as they use `Put`, `Delete` and `Get` only. Then V1 and V2 have one `Stores`.
   The theorem then starts from a database that holds a state with the index filled, which step 2 has made true. No
   theorem connects the executions before and after step 2.

With `store.Postgres`, V1 makes the SQL table of the index when it first uses the table. A process of the old version
does not know that table, never reads it and never writes to it.

**Adding a column.** Not while servers run, with `store.Postgres`: a server uses an SQL table only if it has exactly
the columns that the program declares, and no server changes a table that is there. Stop all servers, add the column
to the SQL table and to the SQL tables of its indexes, with a value for the rows that are there, and start the new
version. The theorems about the new version are then about a database that holds a state of its model.

With `store.Memory` and `store.SQL` the bytes would allow more. A new column at the end is read as the empty text, or
0, in a row that an old version wrote, and an old version reads a row with one more field as a row without it. But an
old version that puts a row drops the new column, and `Holds` asks for the exact bytes, so nothing is proved about
such a mix. What would be needed is a `Holds` that allows both forms of a row, and a new version that is proved for
it and does not yet rely on the new column.

**Removing a column or an index, and changing a kind.** As adding a column: stop all servers. The SQL table of an index
that is no longer declared stays, with the rows that it had. Drop it, so that a version that declares the index again
does not find old rows there.

**Changing the Store.** `store.SQL` does not read the SQL tables with columns, and `store.Postgres` does not read the
rows of a declared table in the table `kv`. So stop all servers, and move the rows, before you change the one for the
other. `store.OpenSerializable` refuses to open a database with rows in the SQL tables of what is declared by then.

`store.Postgres` keeps a mistake with the columns or the name from doing harm: a server whose declaration does not fit
the SQL tables fails its transactions on that table, and a name that was used without a declaration cannot be
declared while rows are left under it. Nothing notices an index that does not agree with its table.

## What is left

* An application on `kv/rows` still has more lines of proof than one on `kv`. What could make it shorter: a rule for
  a function that makes a row of given values, so that each is not proved by hand, a lemma for the rows of a state
  after a write where the rows are a `map` over the state, and `Rows.Table.Holds.page` in the form of
  `Rows.Table.Holds.pageBy_items`.
* The key is one column of text. A table for each parent, such as the entries of an account, is written as a key
  `PARENT/CHILD` with an index on the parent, as `calendar` in `examples/booktable`. A key of several columns, and a
  key that is a number, would make that direct.
* `ListBy` is for one value of one column, in the order of the keys. There is no range of values, and no index of two
  columns.
* A table that other programs write to cannot be used, with or without columns: every program that writes must take
  the locks of `store.Postgres`.
* A rule for `Insert` and `Remove` that keeps a table with fewer indexes, as `Put` and `Delete` have, and steps 2
  and 3 of *Adding an index* as theorems. Nothing is proved for a mix of versions with different columns.

## Words

* **Table of `kv`**: what package `kv` has: a name, and a value for each key. All are strings.
* **Table**, **declared table**: a `rows.Table`: a name, columns, and the columns with an index.
* **Row**: a value for each column of a table. In Lean, `Rows.Row`, a list of `Rows.Value`.
* **Field**: a value of a row as bytes in the database: its length, `:`, and its bytes.
* **`Stores`**: the proposition of an application that says how a database holds a state of its model.
* **`Holds`**: `Rows.Table.Holds table store rows`: the database `store` has the rows `rows` of `table`, and their
  indexes.
* **Round trip**: one message to PostgreSQL and its answer.
