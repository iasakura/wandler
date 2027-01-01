/-
What `Replay.isExplanation` is worth: a history that it accepts is one of the model of the database.
-/
module

public import Wandler.Kv.App
public import Wandler.Kv.Replay

@[expose] public section

noncomputable section

namespace Wandler.Replay

open Perennial

def Range.toKv (range : Range) : KvRange := ⟨range.table, range.after, range.limit⟩

/-- The transaction in the model. None of its reads and lists failed. -/
def Txn.toKv (txn : Txn) : KvTxn :=
  { reads := txn.reads.map fun (key, seen) => (key, some seen)
    lists := txn.lists.map fun (range, seen) => (range.toKv, some seen)
    writes := txn.writes }

section steps
variable [GooseExts] [GoGlobalContext]

/-- In the view `t`, which sees `store`, the model gives the answers that are in `seen`, whatever the
database is by then, and the view ends well. -/
def Txn.SeenIn (seen : Txn) (t : w64) (store : KvStore) : Prop :=
  ∀ (db : KvDb) (lastRows : List KvRow),
    let views (rows : List KvRow) : KvViews := <[t := { sees := some store, lastRows := rows }]> ∅
    (∀ key value, (key, value) ∈ seen.reads →
      KvViewStep "getIn" (PairV (PairV #t #key.1) #key.2) (views lastRows) db
        (Val (PairV #(value.getD []) #value.isSome)) (views lastRows) db) ∧
    (∀ range rows, (range, rows) ∈ seen.lists → ∃ limit : w64, limit.toNat = range.limit ∧
      KvViewStep "listIn" (PairV (PairV (PairV #t #range.table) #range.after) #limit)
        (views lastRows) db (Val #(W64 rows.length)) (views rows) db) ∧
    KvViewStep "endView" #t (views lastRows) db (Val #true) ∅ db

/-- The model has a step in which `call` takes effect and gives its answer, and which changes the
database from `db` to `db'`. The client has one transaction open, with a number `t`, and for a `Get`
or `list` the transaction is new. -/
def Call.Takes (call : Call) (db db' : KvDb) : Prop :=
  ∃ t : w64,
    let opened (txn : KvTxn) : KvOpen := <[t := txn]> ∅
    match call with
    | .get key seen =>
      KvStep "Get" (PairV (PairV #t #key.1) #key.2) (opened {}) db
        (Val (PairV #(seen.getD []) #seen.isSome)) (opened (({} : KvTxn).read key (some seen))) db'
    | .getFailed key =>
      KvStep "Get" (PairV (PairV #t #key.1) #key.2) (opened {}) db
        (Val (PairV #(go!"") #false)) (opened (({} : KvTxn).read key none)) db'
    | .list range seen => ∃ limit : w64, limit.toNat = range.limit ∧
      KvStep "list" (PairV (PairV (PairV #t #range.table) #range.after) #limit) (opened {}) db
        (Val #(W64 seen.length)) (opened (({} : KvTxn).list range.toKv (some seen))) db'
    | .listFailed range => ∃ limit : w64, limit.toNat = range.limit ∧
      KvStep "list" (PairV (PairV (PairV #t #range.table) #range.after) #limit) (opened {}) db
        (Val #(W64 0)) (opened (({} : KvTxn).list range.toKv none)) db'
    | .committed txn => KvStep "Commit" #t (opened txn.toKv) db (Val #kvCommitted) ∅ db'
    | .failed txn => KvStep "Commit" #t (opened txn.toKv) db (Val #kvFailed) ∅ db'
    | .unknown txn => KvStep "Commit" #t (opened txn.toKv) db (Val #kvUnknown) ∅ db'
    | .view seen => ∃ store : KvStore, seen.SeenIn t store ∧
      KvViewStep "beginView" #() ∅ db (Val #t) (<[t := { sees := some store }]> ∅) db'

/-- The calls take effect one after another, and change the database from `db` to `db'`. -/
inductive Runs : (db : KvDb) → (calls : List Call) → (db' : KvDb) → Prop
  | nil {db : KvDb} : Runs db [] db
  | cons {db db' db'' : KvDb} {call : Call} {calls : List Call} :
      call.Takes db db' → Runs db' calls db'' → Runs db (call :: calls) db''

/-- The model explains the history `calls`, whose order does not matter, of a database that held `store`:
each call has a moment between its start and its return, and in the order of these moments the calls take
effect as the model says. -/
def Explained (store : KvStore) (calls : List TimedCall) : Prop :=
  ∃ (order : List (Nat × TimedCall)) (db : KvDb),
    (order.map (·.2)).Perm calls ∧
    order.Pairwise (fun earlier later => earlier.1 ≤ later.1) ∧
    (∀ (moment : Nat) (call : TimedCall), (moment, call) ∈ order →
      call.start ≤ moment ∧ ∀ finish : Nat, call.finish = some finish → moment ≤ finish) ∧
    Runs { store := store } (order.map (·.2.call)) db

end steps

/-! ## The proof -/

theorem settles_snoc {db db' : KvDb} (settles : db.Settles db') :
    ∀ {store : KvStore} {before after : List KvTxn} {txn : KvTxn},
      db' = { store := store, inDoubt := before ++ txn :: after } → txn.Current store →
      db.Settles { store := txn.apply store, inDoubt := before ++ after } := by
  induction settles with
  | none db => intro store before after txn h current; subst h; exact .commit current (.none _)
  | commit found _ ih => intro store before after txn h current; exact .commit found (ih h current)

/-- The list `list` holds what `store` holds. -/
def Holds (list : List (Key × Bytes)) (store : KvStore) : Prop :=
  ∀ key : Key, store !! key = list.lookup key

theorem lookup_filter_ne (list : List (Key × Bytes)) (removed key : Key) :
    (list.filter fun binding => binding.1 != removed).lookup key =
      if removed = key then none else list.lookup key := by
  induction list with
  | nil => simp
  | cons binding list ih =>
    obtain ⟨k, v⟩ := binding
    by_cases hk : k = removed
    · subst hk
      rw [List.filter_cons_of_neg (by simp), ih]
      by_cases h : k = key
      · simp [h]
      · rw [ite_eq_right h, ite_eq_right h, List.lookup_cons, show (key == k) = false by
          simpa using fun e => h e.symm]
    · rw [List.filter_cons_of_pos (by simpa using hk), List.lookup_cons, List.lookup_cons, ih]
      by_cases h : key = k
      · subst h; simp [Ne.symm hk]
      · simp [show (key == k) = false by simpa using h]

theorem Holds.writeOne {list : List (Key × Bytes)} {store : KvStore} (holds : Holds list store)
    (write : Key × Option Bytes) :
    Holds (Replay.writeOne list write) (KvTxn.applyWrite store write) := by
  intro key
  obtain ⟨written, value⟩ := write
  cases value with
  | none =>
    simp only [KvTxn.applyWrite, Replay.writeOne]
    rw [lookup_filter_ne, GMap.lookup_delete_iff, holds key]
  | some value =>
    simp only [KvTxn.applyWrite, Replay.writeOne]
    rw [List.lookup_cons, lookup_filter_ne, GMap.lookup_insert_eq_iff, holds key]
    by_cases h : written = key
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right h, show (key == written) = false by simpa using fun e => h e.symm]

theorem Holds.apply {list : List (Key × Bytes)} {store : KvStore} (holds : Holds list store)
    (txn : Txn) : Holds (txn.apply list) (txn.toKv.apply store) := by
  unfold Txn.apply KvTxn.apply Txn.toKv
  generalize txn.writes = writes
  induction writes generalizing list store with
  | nil => exact holds
  | cons write writes ih => exact ih (holds.writeOne write)

theorem mem_of_lookup {list : List (Key × Bytes)} {key : Key} {value : Bytes}
    (h : list.lookup key = some value) : (key, value) ∈ list := by
  induction list with
  | nil => cases h
  | cons binding list ih =>
    rw [List.lookup_cons] at h
    split at h
    · next same =>
      cases h; rw [beq_iff_eq.1 same]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem Holds.isPage {list : List (Key × Bytes)} {store : KvStore} (holds : Holds list store)
    {range : Range} {rows : List (Bytes × Bytes)} (h : Replay.isPage list range rows = true) :
    store.IsPage range.toKv rows := by
  simp only [Replay.isPage, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨isHere, inOrder⟩, atMost⟩, complete⟩ := h
  refine ⟨fun key value mem => ?_, inOrder, atMost, fun key value found isAfter => ?_⟩
  · have row := List.all_eq_true.1 isHere _ mem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at row
    exact ⟨(holds _).trans row.1, row.2⟩
  · have binding := List.all_eq_true.1 complete _ (mem_of_lookup ((holds _).symm.trans found))
    have isAfter : range.after < key := isAfter
    simp only [Range.toKv, Bool.or_eq_true, Bool.and_eq_true, bne_self_eq_false, isAfter,
      decide_true, Bool.not_true, Bool.false_eq_true, false_or, List.contains_iff_mem,
      beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at binding
    exact binding

theorem Holds.current {list : List (Key × Bytes)} {store : KvStore} (holds : Holds list store)
    {txn : Txn} (h : txn.current list = true) : txn.toKv.Current store := by
  obtain ⟨reads, lists⟩ := Bool.and_eq_true _ _ ▸ h
  refine ⟨fun read seen hk => ?_, fun range seen hk => ?_⟩
  · simp only [Txn.toKv, List.mem_map] at hk
    obtain ⟨⟨key', seen'⟩, mem, e⟩ := hk
    cases e
    have found : list.lookup key' = seen' := beq_iff_eq.1 (List.all_eq_true.1 reads _ mem)
    exact congrArg some (found.symm.trans (holds key').symm)
  · simp only [Txn.toKv, List.mem_map] at hk
    obtain ⟨⟨range', seen'⟩, mem, e⟩ := hk
    cases e
    exact ⟨seen', rfl, holds.isPage (List.all_eq_true.1 lists _ mem)⟩

/-- The database is `db`, and the explanation has got to `state`: the database commits some transactions
in doubt, and then it is as `state` says. -/
def Reached (state : State) (db : KvDb) : Prop :=
  ∃ store : KvStore, Holds state.store store ∧
    db.Settles { store := store, inDoubt := state.inDoubt.map Txn.toKv }

section
variable [GooseExts] [GoGlobalContext]

omit [GooseExts] [GoGlobalContext] in
theorem change_self (t : w64) (txn : KvTxn) (change : KvTxn → KvTxn) :
    KvOpen.change (<[t := txn]> ∅) t change = <[t := change txn]> ∅ := by
  unfold KvOpen.change
  rw [GMap.lookup_insert_eq]
  apply GMap.ext
  intro key
  simp only [GMap.lookup_insert_eq_iff]
  split <;> rfl

omit [GooseExts] [GoGlobalContext] in
theorem delete_self (t : w64) (txn : KvTxn) : (<[t := txn]> ∅ : KvOpen).delete t = ∅ := by
  apply GMap.ext
  intro key
  rw [GMap.lookup_delete_iff, GMap.lookup_insert_eq_iff]
  split <;> rfl

omit [GooseExts] [GoGlobalContext] in
theorem sees_self (t : w64) (view : KvView) :
    KvViews.sees (<[t := view]> ∅) t = view.sees := by
  unfold KvViews.sees; rw [GMap.lookup_insert_eq]; rfl

omit [GooseExts] [GoGlobalContext] in
theorem insert_self (t : w64) (view view' : KvView) :
    (<[t := view']> (<[t := view]> ∅) : KvViews) = <[t := view']> ∅ := by
  apply GMap.ext
  intro key
  simp only [GMap.lookup_insert_eq_iff]
  split <;> rfl

omit [GooseExts] [GoGlobalContext] in
theorem delete_view (t : w64) (view : KvView) : (<[t := view]> ∅ : KvViews).delete t = ∅ := by
  apply GMap.ext
  intro key
  rw [GMap.lookup_delete_iff, GMap.lookup_insert_eq_iff]
  split <;> rfl

theorem seenIn {list : List (Key × Bytes)} {store : KvStore} (holds : Holds list store) {seen : Txn}
    (current : seen.current list = true) (fits : ∀ list ∈ seen.lists, list.1.limit < 2 ^ 64)
    (t : w64) : seen.SeenIn t store := by
  have current := holds.current current
  intro db lastRows
  refine ⟨fun key value mem => ?_, fun range rows mem => ?_, ?_⟩
  · refine .inr ⟨t, key.1, key.2, value, rfl, rfl, rfl, fun store' same => ?_, rfl⟩
    rw [sees_self] at same
    cases same
    exact Option.some.inj (current.1 key (some value)
      (List.mem_map.2 ⟨(key, value), mem, rfl⟩))
  · have limit : (BitVec.ofNat 64 range.limit).toNat = range.limit := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fits _ mem)]
    obtain ⟨_, same, isPage⟩ := current.2 range.toKv (some rows) (List.mem_map.2 ⟨_, mem, rfl⟩)
    cases same
    refine ⟨_, limit, .inr ⟨t, range.table, range.after, _, rows, rfl, ?_, rfl, ?_,
      fun store' same => ?_, rfl⟩⟩
    · rw [sees_self, insert_self]
    · rw [limit]; exact isPage.atMost
    · rw [sees_self] at same
      cases same
      rw [limit]; exact isPage
  · refine .inr ⟨t, rfl, (delete_view _ _).symm, rfl, ?_⟩
    rw [sees_self]; rfl

theorem take_takes {state state' : State} {call : Call} (h : state.take call = some state')
    {db : KvDb} (reached : Reached state db) :
    state'.time = state.time ∧ ∃ db' : KvDb, call.Takes db db' ∧ Reached state' db' := by
  obtain ⟨store, holds, settles⟩ := reached
  cases call with
  | get key seen =>
    simp only [State.take] at h
    split at h
    · next found =>
      cases h
      refine ⟨rfl, _, ⟨W64 0, W64 0, key.1, key.2, rfl, .inr ⟨some seen, .inr ⟨settles, ?_⟩, ?_, ?_⟩⟩,
        store, holds, .none _⟩
      · exact congrArg some ((beq_iff_eq.1 found).symm.trans (holds key).symm)
      · exact (change_self _ _ fun txn => txn.read key (some seen)).symm
      · rfl
    · cases h
  | getFailed key =>
    cases h
    exact ⟨rfl, db, ⟨W64 0, W64 0, key.1, key.2, rfl, .inr ⟨none, .inl ⟨rfl, rfl⟩,
      (change_self _ _ fun txn => txn.read key none).symm, rfl⟩⟩, store, holds, settles⟩
  | list range seen =>
    simp only [State.take] at h
    split at h
    · next found =>
      cases h
      have limit : (BitVec.ofNat 64 range.limit).toNat = range.limit := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt found.1]
      refine ⟨rfl, _, ⟨W64 0, _, limit, W64 0, range.table, range.after, _, rfl,
        .inr ⟨some seen, .inr ⟨settles, seen, rfl, ?_⟩, ?_, rfl⟩⟩, store, holds, .none _⟩
      · rw [limit]; exact holds.isPage found.2
      · rw [limit]
        exact (change_self _ _ fun txn => txn.list range.toKv (some seen)).symm
    · cases h
  | listFailed range =>
    simp only [State.take] at h
    split at h
    · next fits =>
      cases h
      have limit : (BitVec.ofNat 64 range.limit).toNat = range.limit := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
      refine ⟨rfl, db, ⟨W64 0, _, limit, W64 0, range.table, range.after, _, rfl,
        .inr ⟨none, .inl ⟨rfl, rfl⟩, ?_, rfl⟩⟩, store, holds, settles⟩
      rw [limit]
      exact (change_self _ _ fun txn => txn.list range.toKv none).symm
    · cases h
  | committed txn =>
    simp only [State.take] at h
    split at h
    · next current =>
      cases h
      exact ⟨rfl, _, ⟨W64 0, W64 0, rfl, .inr ⟨(delete_self _ _).symm, .inr ⟨txn.toKv, _,
        GMap.lookup_insert_eq _ _ _, settles, .inl ⟨holds.current current, rfl, rfl⟩⟩⟩⟩,
        _, holds.apply txn, .none _⟩
    · cases h
  | failed txn =>
    cases h
    exact ⟨rfl, db, ⟨W64 0, W64 0, rfl, .inr ⟨(delete_self _ _).symm, .inl ⟨rfl, rfl⟩⟩⟩,
      store, holds, settles⟩
  | unknown txn =>
    simp only [State.take] at h
    split at h
    · cases h
    · next writes =>
      cases h
      refine ⟨rfl, _, ⟨W64 0, W64 0, rfl, .inr ⟨(delete_self _ _).symm, .inr ⟨txn.toKv, _,
        GMap.lookup_insert_eq _ _ _, settles, .inr ⟨?_, rfl, rfl⟩⟩⟩⟩, store, holds, ?_⟩
      · intro empty; exact writes (by rw [show txn.writes = [] from empty]; rfl)
      · rw [List.map_append]; exact .none _
  | view seen =>
    simp only [State.take] at h
    split at h
    · next good =>
      cases h
      exact ⟨rfl, _, ⟨W64 0, store, seenIn holds good.2.2 good.2.1 _,
        .inr ⟨rfl, W64 0, some store, .inr ⟨settles, rfl⟩, rfl, rfl, rfl⟩⟩, store, holds, .none _⟩
    · cases h

theorem run_explained (steps : List Step) :
    ∀ {state final : State} {db : KvDb}, run state steps = .ok final → Reached state db →
      ∃ (order : List (Nat × TimedCall)) (db' : KvDb),
        order.map (·.2) = callsOf steps ∧
        order.Pairwise (fun earlier later => earlier.1 ≤ later.1) ∧
        (∀ (moment : Nat) (call : TimedCall), (moment, call) ∈ order → state.time ≤ moment ∧
          call.start ≤ moment ∧ ∀ finish : Nat, call.finish = some finish → moment ≤ finish) ∧
        Runs db (order.map (·.2.call)) db' := by
  induction steps with
  | nil => intro state final db _ _; exact ⟨[], db, rfl, .nil, nofun, .nil⟩
  | cons step steps ih =>
    intro state final db h reached
    simp only [run] at h
    split at h
    · cases h
    next middle next =>
    cases step with
    | settle position =>
      simp only [State.next] at next
      split at next
      · cases next
      next txn found =>
      split at next
      · next current =>
        cases next
        obtain ⟨store, holds, settles⟩ := reached
        obtain ⟨bound, atPosition⟩ := List.getElem?_eq_some_iff.1 found
        have split : state.inDoubt =
            state.inDoubt.take position ++ txn :: state.inDoubt.drop (position + 1) := by
          rw [← atPosition, List.getElem_cons_drop, List.take_append_drop]
        have settled : db.Settles
            { store := txn.toKv.apply store
              inDoubt := (state.inDoubt.eraseIdx position).map Txn.toKv } := by
          rw [List.eraseIdx_eq_take_drop_succ, List.map_append]
          refine settles_snoc settles ?_ (holds.current current)
          conv => lhs; rw [split]
          rw [List.map_append, List.map_cons]
        have explained := ih h ⟨_, holds.apply txn, settled⟩
        exact explained
      · cases next
    | call call =>
      simp only [State.next] at next
      split at next
      · next inTime =>
        obtain ⟨time, db', takes, reached'⟩ := take_takes next (db := db) reached
        obtain ⟨order, db'', calls, sorted, moments, runs⟩ := ih h reached'
        refine ⟨(max state.time call.start, call) :: order, db'', ?_, ?_, ?_, .cons takes runs⟩
        · rw [List.map_cons, calls]; rfl
        · refine .cons (fun later mem => ?_) sorted
          have := (moments later.1 later.2 mem).1
          rw [time] at this; exact this
        · intro moment other mem
          rcases List.mem_cons.1 mem with e | mem
          · cases e
            refine ⟨Nat.le_max_left _ _, Nat.le_max_right _ _, fun finish e => ?_⟩
            rw [e] at inTime
            simpa using inTime
          · obtain ⟨after, rest⟩ := moments moment other mem
            rw [time] at after
            exact ⟨Nat.le_trans (Nat.le_max_left _ _) after, rest⟩
      · cases next

/-- **The check is sound**: if it accepts the steps, the model explains their history, from a database that
holds nothing. -/
theorem isExplanation_explained {steps : List Step} (accepted : isExplanation steps = true) :
    Explained ∅ (callsOf steps) := by
  unfold isExplanation at accepted
  split at accepted
  · next final h =>
    obtain ⟨order, db, calls, sorted, moments, runs⟩ :=
      run_explained steps h (db := { store := ∅ }) ⟨∅, fun _ => rfl, .none _⟩
    exact ⟨order, db, .of_eq calls, sorted, fun moment call mem => (moments moment call mem).2, runs⟩
  · cases accepted

end

end Wandler.Replay
