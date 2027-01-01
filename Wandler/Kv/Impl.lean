/-
The database as the server sees it: a GooseLang extension [Trusted definitions!].

The database holds tables of keys and values (`KvStore`). A program changes it by transactions.
A transaction (`KvTxn`) is built in the program: `Get` reads a key and notes what it saw, `list`
does so with the keys of a table in a range, and `Put` and `Delete` note what to write. `Commit`
sends it. The database commits a transaction in one step: it checks that every key that the
transaction read still has the value that it saw, and that every range still has the same keys and
values (`KvTxn.Current`), and writes (`KvTxn.apply`). So a transaction that is committed is one
step: the database is as the transaction saw it, and changes as the transaction asked.

This is a specification of what `kv/` and the database behind it may do, for servers on several
nodes that all use the one database, each of which may crash and start again. The database is the
state that the nodes share. The transactions that a node is building are its own:

* `Begin` returns a number that no open transaction has.
* `Get` returns the value that the key has at that step, or fails, or waits. A failed `Get`
  returns what it does for a key without a value, and its transaction is never committed. The
  Go function `GetForUpdate` is the same operation: the lock that it takes makes others wait, which
  they may do at any time here.
* `list` does for a range of a table what `Get` does for a key: at that step it sees the first keys
  after a given one, with their values, `limit` at most (`KvStore.IsPage`). It returns how many
  they are. `row` returns one of them, from what the transaction has noted. So a key that somebody
  adds to the range before the commit makes the transaction fail, as a value that changes does.
* `Commit` has the database commit the transaction at that step, if the check holds, or fails
  and the transaction is never committed, or waits. Failure needs no reason.
* `Commit` may also answer that it does not know (`kvUnknown`). Then the transaction is in doubt
  (`KvDb.inDoubt`): the database may commit it at any later step, once, or never. A transaction
  that writes nothing never ends so.
* `beginView` begins a transaction that only reads, a view (`KvView`). At that step it takes what the
  database holds, and all that is read in the view is from there, whatever the database commits
  meanwhile. `getIn`, `listIn` and `rowIn` are `Get`, `list` and `row` in a view. `endView` says
  whether all went well. A view has no writes, and never fails because of other transactions. It
  may fail for other reasons, as when a connection is lost. Then `endView` returns false, and what was
  read in it may be anything.
* A crash of a node ends the transactions and the views that it was building. The database keeps what it
  holds and the transactions in doubt. A `Commit` that had not answered when the node crashed
  is one that answered that it does not know.

The step of `beginView` decides whether the view will fail. In reality that comes out later, but it
makes no difference to what a program can do. If a view ends well, the execution is one in which the
step has decided so, and every answer in it is from what the database held at that step. If it does
not, because it fails, or the node crashes before its end, or it never ends, the execution is one in
which the step has decided that the view fails, and the model allows any answers. What this is good
for: a proof about a program that uses a view knows at the step what the view will have shown at its
end, when the database may hold something else.

A transaction in doubt is committed, if at all, just before a later `Get`, `list`, `beginView` or
`Commit` of a node takes effect (`KvDb.Settles`). Nothing else looks at the database, so this is every
moment that matters.

What the model assumes of the real database: each `Get`, `list`, `beginView` and `Commit` takes effect
at one moment after its call, and before its return if it returns with another answer than "unknown"
(the database is strict serializable for these operations); a view that ends well has seen what the
database held at the moment of its `beginView`; a `Commit` that failed has written
nothing and never will; the database keeps what it has committed; and nothing but the nodes
changes it. The moments are in one order for all nodes: the database must be strict serializable
across its connections, not only on each. `kv/store/sql.go` says which settings of which databases
give that, and `kv/store/postgres.go` how locks give it on PostgreSQL. `Wandler/Kv/Replay.lean` checks
histories of a real database against this model. The model has no crash of the database, no other
program that writes, and no weaker isolation.

When the nodes first start, the database may hold anything, and no transaction is in doubt.
-/
module

public import Perennial.Std.GMap
public import Perennial.GooseLang.Lang

@[expose] public section

namespace Wandler
open Perennial

/-- A place in the database: a table, and a key in it. -/
abbrev KvKey : Type := GoString × GoString

/-- What the database holds: the value of each key that has one. -/
abbrev KvStore : Type := GMap KvKey GoString

/-- What a `list` asks for: the keys of `table` after the key `after`, the first `limit` of them. -/
structure KvRange where
  table : GoString
  after : GoString
  limit : Nat

/-- A key and its value. -/
abbrev KvRow : Type := GoString × GoString

/-- `rows` is what `range` asks for, in a database that holds `store`. The order of the keys is that
of their bytes, as in a dictionary: `<` on lists of bytes. -/
structure KvStore.IsPage (store : KvStore) (range : KvRange) (rows : List KvRow) : Prop where
  /-- Each row is a key of the table after `range.after`, with its value. -/
  isHere : ∀ key value, (key, value) ∈ rows →
    store !! (range.table, key) = some value ∧ range.after < key
  /-- The rows are in the order of their keys, each key once. -/
  inOrder : rows.Pairwise fun row later => row.1 < later.1
  atMost : rows.length ≤ range.limit
  /-- A key of the table after `range.after` is only left out if there are `range.limit` rows
  without it, all with keys before it. -/
  complete : ∀ key value, store !! (range.table, key) = some value → range.after < key →
    (key, value) ∈ rows ∨ rows.length = range.limit ∧ ∀ row ∈ rows, row.1 < key

/-- A transaction that the program is building. -/
structure KvTxn where
  /-- What each `Get` saw, the first one first: the key, and `some` of what the key had, which is
  its value or `none` if it had no value. For a `Get` that failed it is `none`. -/
  reads : List (KvKey × Option (Option GoString)) := []
  /-- What each `list` saw, the first one first: what it asked for, and the rows, or `none` for a
  `list` that failed. -/
  lists : List (KvRange × Option (List KvRow)) := []
  /-- What each `Put` and `Delete` asked for, the first one first: the key, and the value to give
  it, `none` to remove it. -/
  writes : List (KvKey × Option GoString) := []

namespace KvTxn

/-- After a `Get` of `key` that saw `seen`. -/
def read (txn : KvTxn) (key : KvKey) (seen : Option (Option GoString)) : KvTxn :=
  { txn with reads := txn.reads ++ [(key, seen)] }

/-- After a `list` of `range` that saw `seen`. -/
def list (txn : KvTxn) (range : KvRange) (seen : Option (List KvRow)) : KvTxn :=
  { txn with lists := txn.lists ++ [(range, seen)] }

/-- The rows that the last `list` of the transaction saw, or none if it failed or there was none. -/
def lastRows (txn : KvTxn) : List KvRow := (txn.lists.getLast?.bind (·.2)).getD []

/-- After a `Put` (`some value`) or a `Delete` (`none`) of `key`. -/
def write (txn : KvTxn) (key : KvKey) (value : Option GoString) : KvTxn :=
  { txn with writes := txn.writes ++ [(key, value)] }

/-- No `Get` and no `list` of the transaction failed, and every key and every range that it read
has, in `store`, what the transaction saw. -/
def Current (txn : KvTxn) (store : KvStore) : Prop :=
  (∀ key seen, (key, seen) ∈ txn.reads → seen = some (store !! key)) ∧
  ∀ range seen, (range, seen) ∈ txn.lists → ∃ rows, seen = some rows ∧ store.IsPage range rows

/-- `store` after one write. -/
def applyWrite (store : KvStore) (write : KvKey × Option GoString) : KvStore :=
  match write.2 with
  | some value => <[write.1 := value]> store
  | none => store.delete write.1

/-- `store` after the writes of the transaction, in their order. -/
def apply (txn : KvTxn) (store : KvStore) : KvStore := txn.writes.foldl applyWrite store

end KvTxn

/-- The database. -/
structure KvDb where
  /-- What it holds. -/
  store : KvStore
  /-- The transactions in doubt: a node sent them, and did not learn whether the database
  commits them. -/
  inDoubt : List KvTxn := []

/-- `db.Settles db'`: the database commits some of the transactions in doubt, one after another,
and is then `db'`. Each of them finds what it read, writes, and is in doubt no more. -/
inductive KvDb.Settles : KvDb → KvDb → Prop
  | none (db : KvDb) : db.Settles db
  | commit {store : KvStore} {before after : List KvTxn} {txn : KvTxn} {db' : KvDb} :
      txn.Current store →
      KvDb.Settles { store := txn.apply store, inDoubt := before ++ after } db' →
      KvDb.Settles { store := store, inDoubt := before ++ txn :: after } db'

/-- The transactions that the program has begun and not ended, by their numbers. -/
abbrev KvOpen : Type := GMap w64 KvTxn

/-- `opened`, with the transaction `t` changed by `change`, if `t` is open. -/
def KvOpen.change (opened : KvOpen) (t : w64) (change : KvTxn → KvTxn) : KvOpen :=
  match opened !! t with
  | some txn => <[t := change txn]> opened
  | none => opened

/-- A transaction that only reads. -/
structure KvView where
  /-- What the database held when the view began. All that is read in the view is from here. Or
  `none` if the view will fail. -/
  sees : Option KvStore
  /-- The rows that the last `listIn` of the view returned. -/
  lastRows : List KvRow := []

/-- The views that the program has begun and not ended, by their numbers. -/
abbrev KvViews : Type := GMap w64 KvView

/-- What the view `n` sees, or `none` if it will fail. -/
def KvViews.sees (views : KvViews) (n : w64) : Option KvStore := (views !! n).bind (·.sees)

/-- What a node has of its own: the transactions and the views that it has begun and not ended. -/
structure KvLocal where
  opened : KvOpen
  views : KvViews

/-- What `Commit` returns. -/
def kvFailed : w64 := W64 0
def kvCommitted : w64 := W64 1
def kvUnknown : w64 := W64 2

@[reducible] def kvExt : GooseExt where
  name := "github.com/iasakura/wandler/kv"
  Val := Empty
  LocalState := KvLocal
  GlobalState := KvDb
  localState_inhabited := ⟨⟨∅, ∅⟩⟩
  globalState_inhabited := ⟨{ store := ∅ }⟩

section kv
variable [GooseExts] [GoGlobalContext]

/-- The step of the operation `op` with argument `v`, when the transactions `opened` are open and
the database is `db`. -/
def KvStep (op : String) (v : val) (opened : KvOpen) (db : KvDb) (e' : Expr)
    (opened' : KvOpen) (db' : KvDb) : Prop :=
  match op with
  | "Begin" => v = #() ∧ db' = db ∧
      ((∃ t : w64, opened !! t = none ∧ opened' = <[t := ({} : KvTxn)]> opened ∧ e' = Val #t) ∨
       ((∀ t : w64, opened !! t ≠ none) ∧ opened' = opened ∧
         e' = ExternalOp kvExt.name "Begin" (Val v)))
  | "Get" => ∃ (t : w64) (table key : GoString), v = PairV (PairV #t #table) #key ∧
      ((opened' = opened ∧ db' = db ∧ e' = ExternalOp kvExt.name "Get" (Val v)) ∨
       ∃ seen : Option (Option GoString),
         ((seen = none ∧ db' = db) ∨
          (db.Settles db' ∧ seen = some (db'.store !! (table, key)))) ∧
         opened' = opened.change t (·.read (table, key) seen) ∧
         e' = Val (PairV #(seen.join.getD (go!"")) #seen.join.isSome))
  | "list" => ∃ (t : w64) (table after : GoString) (limit : w64),
      v = PairV (PairV (PairV #t #table) #after) #limit ∧
      ((opened' = opened ∧ db' = db ∧ e' = ExternalOp kvExt.name "list" (Val v)) ∨
       ∃ seen : Option (List KvRow),
         ((seen = none ∧ db' = db) ∨
          (db.Settles db' ∧
            ∃ rows, seen = some rows ∧ db'.store.IsPage ⟨table, after, limit.toNat⟩ rows)) ∧
         opened' = opened.change t (·.list ⟨table, after, limit.toNat⟩ seen) ∧
         e' = Val #(W64 (seen.getD []).length))
  | "row" => ∃ t i : w64, v = PairV #t #i ∧ opened' = opened ∧ db' = db ∧
      ∃ row : KvRow, row = (((opened !! t).getD {}).lastRows[i.toNat]?).getD (go!"", go!"") ∧
        e' = Val (PairV #row.1 #row.2)
  | "Put" => ∃ (t : w64) (table key value : GoString),
      v = PairV (PairV (PairV #t #table) #key) #value ∧ db' = db ∧
      opened' = opened.change t (·.write (table, key) (some value)) ∧ e' = Val #()
  | "Delete" => ∃ (t : w64) (table key : GoString), v = PairV (PairV #t #table) #key ∧
      db' = db ∧ opened' = opened.change t (·.write (table, key) none) ∧ e' = Val #()
  | "Commit" => ∃ t : w64, v = #t ∧
      ((opened' = opened ∧ db' = db ∧ e' = ExternalOp kvExt.name "Commit" (Val v)) ∨
       (opened' = opened.delete t ∧
         ((db' = db ∧ e' = Val #kvFailed) ∨
          ∃ (txn : KvTxn) (settled : KvDb), opened !! t = some txn ∧ db.Settles settled ∧
            ((txn.Current settled.store ∧
                db' = { settled with store := txn.apply settled.store } ∧
                e' = Val #kvCommitted) ∨
             (txn.writes ≠ [] ∧ db' = { settled with inDoubt := settled.inDoubt ++ [txn] } ∧
                e' = Val #kvUnknown)))))
  | "Abort" => ∃ t : w64, v = #t ∧ opened' = opened.delete t ∧ db' = db ∧ e' = Val #()
  | _ => False

/-- The step of the operation `op` on a view, with argument `v`, when the views `views` are open and
the database is `db`. Each of them may also wait. -/
def KvViewStep (op : String) (v : val) (views : KvViews) (db : KvDb) (e' : Expr)
    (views' : KvViews) (db' : KvDb) : Prop :=
  (op ∈ ["beginView", "getIn", "listIn", "endView"] ∧
    views' = views ∧ db' = db ∧ e' = ExternalOp kvExt.name op (Val v)) ∨
  match op with
  | "beginView" => v = #() ∧ ∃ (n : w64) (sees : Option KvStore),
      ((sees = none ∧ db' = db) ∨ (db.Settles db' ∧ sees = some db'.store)) ∧
      views !! n = none ∧ views' = <[n := { sees }]> views ∧ e' = Val #n
  | "getIn" => ∃ (n : w64) (table key : GoString) (seen : Option GoString),
      v = PairV (PairV #n #table) #key ∧ views' = views ∧ db' = db ∧
      (∀ store, views.sees n = some store → seen = store !! (table, key)) ∧
      e' = Val (PairV #(seen.getD (go!"")) #seen.isSome)
  | "listIn" => ∃ (n : w64) (table after : GoString) (limit : w64) (rows : List KvRow),
      v = PairV (PairV (PairV #n #table) #after) #limit ∧
      views' = <[n := { sees := views.sees n, lastRows := rows }]> views ∧ db' = db ∧
      rows.length ≤ limit.toNat ∧
      (∀ store, views.sees n = some store → store.IsPage ⟨table, after, limit.toNat⟩ rows) ∧
      e' = Val #(W64 rows.length)
  | "rowIn" => ∃ n i : w64, v = PairV #n #i ∧ views' = views ∧ db' = db ∧
      ∃ row : KvRow, row = ((views !! n).bind (·.lastRows[i.toNat]?)).getD (go!"", go!"") ∧
        e' = Val (PairV #row.1 #row.2)
  | "endView" => ∃ n : w64, v = #n ∧ views' = views.delete n ∧ db' = db ∧
      e' = Val #(views.sees n).isSome
  | _ => False

end kv

/-- The extension's semantics. It does not touch the heap. A crash of a node ends the
transactions that it was building and leaves the database as it is. When the nodes first start,
the database may hold anything, and no transaction is in doubt. -/
instance kv_semantics : ExtSemantics kvExt where
  step := fun _ op v σ here db e' σ' here' db' => σ' = σ ∧
    ((KvStep op v here.opened db e' here'.opened db' ∧ here'.views = here.views) ∨
     (KvViewStep op v here.views db e' here'.views db' ∧ here'.opened = here.opened))
  crash _ here' := here' = ⟨∅, ∅⟩
  initGlobal db := db.inDoubt = []

/-- The initial states are satisfiable. -/
example : ∃ (db : kvExt.GlobalState) (here : kvExt.LocalState),
    kv_semantics.initGlobal db ∧ kv_semantics.initLocal here db :=
  ⟨({ store := ∅ } : KvDb), (⟨∅, ∅⟩ : KvLocal), rfl, trivial⟩

end Wandler
