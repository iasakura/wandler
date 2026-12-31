/-
Reasoning principles for the database extension.

`kvDb db` says that the database is `db`: what it holds, and the transactions in doubt. There is
one for the whole program, and it stays when the server crashes. Whoever owns it decides what
may be written, so an application puts it in an invariant, with what it wants to hold of the
database. The specs of the operations that look at the database are logically atomic: they borrow
`kvDb` for the step at which the operation takes effect. At that step the database may first
commit transactions in doubt (`KvDb.Settles`), so whoever owns `kvDb` has to be ready for these
too. The specs also hand over the later credit of the step, to strip the later of what comes out
of the invariant with it.

`kvTxn t txn` says that the transaction `t` is open and is `txn`: what it has read, and what it
will write. It belongs to the thread that builds the transaction, and is gone after a crash.
-/
module

public import Perennial.GooseLang.Lifting
public import Perennial.GooseLang.CrashAdequacy
public import Perennial.Ghost.GhostVar
public import Perennial.Ghost.GhostMap
public import Perennial.Golang.Defn.PostLang
public import Wandler.Kv.Impl

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

instance kvTxn_countable : Pos.Countable KvTxn :=
  .ofInjective (fun txn => Pos.Countable.encode (txn.reads, txn.writes))
    fun a b h => by
      have h := Pos.encode_inj h
      cases a; cases b; cases h; rfl

instance kvDb_countable : Pos.Countable KvDb :=
  .ofInjective (fun db => Pos.Countable.encode (db.store, db.inDoubt))
    fun a b h => by
      have h := Pos.encode_inj h
      cases a; cases b; cases h; rfl

/-! ## Ghost state -/

/-- The ghost state of the database: the name of what it is. -/
structure KvGlobalGS (GF : BundledGFunctors) where
  allG : AllG GF
  name : GName

/-- The ghost state of the open transactions: the name of their table. -/
structure KvLocalGS (GF : BundledGFunctors) where
  allG : AllG GF
  name : GName

section ghost
variable {GF : BundledGFunctors}

def kvHalf (hG : KvGlobalGS GF) (db : KvDb) : IProp GF :=
  letI := hG.allG
  ghostVar hG.name (1 : Qp).half db

instance kvHalf_timeless (hG : KvGlobalGS GF) (db : KvDb) : Timeless (kvHalf hG db) := by
  letI := hG.allG
  unfold kvHalf; infer_instance

theorem kvHalf_agree (hG : KvGlobalGS GF) (db db' : KvDb) :
    ⊢ kvHalf hG db -∗ kvHalf hG db' -∗ ⌜db = db'⌝ := by
  letI := hG.allG
  exact ghostVar_agree _ _ _ _ _

theorem kvHalf_update (hG : KvGlobalGS GF) (db db' new : KvDb) :
    ⊢ kvHalf hG db -∗ kvHalf hG db' ==∗ kvHalf hG new ∗ kvHalf hG new := by
  letI := hG.allG
  exact ghostVar_update_halves _ _ _ _

theorem kv_global_init (hPre : AllG GF) (db : KvDb) :
    ⊢@{IProp GF} |==> ∃ hG : KvGlobalGS GF, kvHalf hG db ∗ kvHalf hG db := by
  letI := hPre
  imod ghostVar_alloc (GF := GF) db with ⟨%γ, H⟩
  imodintro
  iexists (⟨hPre, γ⟩ : KvGlobalGS GF)
  unfold kvHalf
  iapply (ghostVar_split_half γ 1 db).mp $$ H

/-- The open transactions are `opened`. -/
def kvOpened (hL : KvLocalGS GF) (opened : KvOpen) : IProp GF :=
  letI := hL.allG
  ghostMapAuth hL.name 1 opened

def kvOwn (hL : KvLocalGS GF) (t : w64) (txn : KvTxn) : IProp GF :=
  letI := hL.allG
  t ↪[hL.name] txn

instance kvOwn_timeless (hL : KvLocalGS GF) (t : w64) (txn : KvTxn) :
    Timeless (kvOwn hL t txn) := by
  letI := hL.allG
  unfold kvOwn; infer_instance

theorem kvOwn_lookup (hL : KvLocalGS GF) (opened : KvOpen) (t : w64) (txn : KvTxn) :
    ⊢ kvOpened hL opened -∗ kvOwn hL t txn -∗ ⌜opened !! t = some txn⌝ := by
  letI := hL.allG
  exact ghost_map_lookup

theorem kvOwn_begin (hL : KvLocalGS GF) (opened : KvOpen) (t : w64) (txn : KvTxn)
    (fresh : opened !! t = none) :
    ⊢ kvOpened hL opened ==∗ kvOpened hL (<[t := txn]> opened) ∗ kvOwn hL t txn := by
  letI := hL.allG
  exact ghost_map_insert t txn fresh

theorem kvOwn_update (hL : KvLocalGS GF) (opened : KvOpen) (t : w64) (txn new : KvTxn) :
    ⊢ kvOpened hL opened -∗ kvOwn hL t txn ==∗
      kvOpened hL (<[t := new]> opened) ∗ kvOwn hL t new := by
  letI := hL.allG
  exact ghost_map_update new

theorem kvOwn_end (hL : KvLocalGS GF) (opened : KvOpen) (t : w64) (txn : KvTxn) :
    ⊢ kvOpened hL opened -∗ kvOwn hL t txn ==∗ kvOpened hL (opened.delete t) := by
  letI := hL.allG
  exact ghost_map_delete

theorem kv_local_init (hPre : AllG GF) (opened : KvOpen) :
    ⊢@{IProp GF} |==> ∃ hL : KvLocalGS GF, kvOpened hL opened ∗ True := by
  letI := hPre
  imod ghost_map_alloc (GF := GF) opened with ⟨%γ, H, -⟩
  imodintro
  iexists (⟨hPre, γ⟩ : KvLocalGS GF)
  unfold kvOpened
  iframe H

end ghost

/-- The program starts with the database. -/
instance kv_interp : ExtInterp kvExt where
  LocalGS := KvLocalGS
  GlobalGS := KvGlobalGS
  localCtx := kvOpened
  globalCtx := kvHalf
  PreG := AllG
  initgP _ := True
  initP _ _ := True
  globalStart := kvHalf
  localStart _ _ := iprop(True)
  global_init _ hPre db _ := kv_global_init hPre db
  local_init _ hPre opened _ _ := kv_local_init hPre opened

instance kv_init_compat : ExtInitCompat kvExt where
  initgP_of_init _ _ := trivial
  initP_of_init _ _ _ := trivial

/-- After a crash no transaction is open. The database is as it was. -/
instance kv_crash_interp : ExtCrashInterp kvExt where
  crashStart _ _ := iprop(True)
  local_crash _ hPre _ _ opened' crashed := by
    obtain rfl : opened' = ∅ := crashed
    iintro -
    imod kv_local_init hPre (∅ : KvOpen) with ⟨%hL, Hopened, -⟩
    imodintro
    iexists hL
    iframe Hopened

/-! ## Specs -/

section lifting
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt kvExt] [GoGlobalContext]
  [go.IntoValInj GoString] [go.IntoValInj w64]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

/-- The database is `db`. -/
abbrev kvDb (db : KvDb) : IProp GF := kvHalf (extGlobalGS kvExt) db

/-- The transaction `t` is open, and is `txn`. -/
abbrev kvTxn (t : w64) (txn : KvTxn) : IProp GF := kvOwn (extLocalGS kvExt) t txn

theorem KvOpen.change_of_open {opened : KvOpen} {t : w64} {txn : KvTxn}
    (isOpen : opened !! t = some txn) (change : KvTxn → KvTxn) :
    opened.change t change = <[t := change txn]> opened := by
  unfold KvOpen.change; rw [isOpen]

/-- `Begin()` starts a transaction that has read and written nothing. -/
theorem wp_kvBegin (Φ : val → IProp GF) :
    (∀ t : w64, kvTxn t {} -∗ Φ #t)
    ⊢ WP (ExternalOp kvExt.name "Begin" (Val #())) @ s; E {{ Φ }} := by
  iloeb as IH
  iintro HΦ
  iapply wp_extStep "Begin" #() Φ (by simp)
  iintro %σ %opened %store Hheap Hl Hg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    by_cases free : ∃ t : w64, opened !! t = none
    · obtain ⟨t, free⟩ := free
      exact ⟨_, σ, _, store, rfl, rfl, rfl, .inl ⟨t, free, rfl, rfl⟩⟩
    · exact ⟨_, σ, opened, store, rfl, rfl, rfl, .inr ⟨fun t h => free ⟨t, h⟩, rfl, rfl⟩⟩
  inext
  iintro %e' %σ' %opened' %store' %Hst _
  obtain ⟨rfl, -, rfl, Hst⟩ := Hst
  imod Hclose
  rcases Hst with ⟨t, free, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · imod kvOwn_begin _ opened t {} free $$ Hl with ⟨Hl, Ht⟩
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iapply HΦ $$ Ht
  · imodintro
    iframe Hheap Hl Hg
    iapply IH
    iexact HΦ

/-- `Get(t, table, key)` returns what the key has at one step, after the database has committed
some of the transactions in doubt, and the transaction notes it. Or it fails, and the transaction
notes that. -/
theorem wp_kvGet (t : w64) (table key : GoString) (txn : KvTxn) (Φ : val → IProp GF) :
    ⊢ kvTxn t txn -∗
      ((kvTxn t (txn.read (table, key) none) -∗ Φ (PairV #(go!"") #false)) ∧
       (£ 1 -∗ |={E,∅}=> ∃ db, kvDb db ∗
          ∀ db' : KvDb, ⌜db.Settles db'⌝ -∗ kvDb db' ={∅,E}=∗
            kvTxn t (txn.read (table, key) (some (db'.store !! (table, key)))) -∗
            Φ (PairV #((db'.store !! (table, key)).getD (go!""))
              #((db'.store !! (table, key)).isSome)))) -∗
      WP (ExternalOp kvExt.name "Get" (Val (PairV (PairV #t #table) #key))) @ s; E {{ Φ }} := by
  iloeb as IH
  iintro Ht HAU
  iapply wp_extStep "Get" (PairV (PairV #t #table) #key) Φ (by simp [val.isPanic])
  iintro %σ %opened %db Hheap Hl Hg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, opened, db, rfl, t, table, key, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  inext
  iintro %e' %σ' %opened' %db' %Hst Hlc
  obtain ⟨rfl, t', table', key', Hv, Hst⟩ := Hst
  obtain ⟨Hv, Hkey⟩ := val.PairV.inj Hv
  obtain ⟨Ht, Htable⟩ := val.PairV.inj Hv
  obtain rfl := go.intoVal_inj Ht
  obtain rfl := go.intoVal_inj (V := GoString) Htable
  obtain rfl := go.intoVal_inj (V := GoString) Hkey
  icases kvOwn_lookup _ _ _ _ $$ Hl Ht with %isOpen
  imod Hclose
  rcases Hst with ⟨rfl, rfl, rfl⟩ | ⟨seen, ⟨rfl, rfl⟩ | ⟨settles, rfl⟩, rfl, rfl⟩
  · imodintro
    iframe Hheap Hl Hg
    iapply IH $$ Ht HAU
  · rw [KvOpen.change_of_open isOpen]
    simp only [Option.join_none, Option.getD_none, Option.isSome_none]
    imod kvOwn_update _ _ _ _ (txn.read (table, key) none) $$ Hl Ht with ⟨Hl, Ht⟩
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    icases HAU with ⟨HΦ, -⟩
    iapply HΦ $$ Ht
  · rw [KvOpen.change_of_open isOpen]
    simp only [Option.join_some]
    icases HAU with ⟨-, HAU⟩
    imod HAU $$ Hlc with ⟨%db₁, Hs, Hdone⟩
    icases kvHalf_agree _ _ _ $$ Hg Hs with %Heq
    subst Heq
    imod kvHalf_update _ _ _ db' $$ Hg Hs with ⟨Hg, Hs⟩
    imod Hdone $$ %db' %settles Hs with HΦ
    imod kvOwn_update _ _ _ _ (txn.read (table, key) (some (db'.store !! (table, key)))) $$ Hl Ht
      with ⟨Hl, Ht⟩
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iapply HΦ $$ Ht

/-- `Put(t, table, key, value)` (`write = some value`) and `Delete(t, table, key)`
(`write = none`): the transaction notes what to write. -/
theorem wp_kvWrite (op : String) (v : val) (t : w64) (table key : GoString)
    (write : Option GoString) (txn : KvTxn) (Φ : val → IProp GF)
    (isWrite : match write with
      | some value => op = "Put" ∧ v = PairV (PairV (PairV #t #table) #key) #value
      | none => op = "Delete" ∧ v = PairV (PairV #t #table) #key) :
    ⊢ kvTxn t txn -∗ (kvTxn t (txn.write (table, key) write) -∗ Φ #()) -∗
      WP (ExternalOp kvExt.name op (Val v)) @ s; E {{ Φ }} := by
  iintro Ht HΦ
  iapply wp_extStep op v Φ (by cases write <;> obtain ⟨-, rfl⟩ := isWrite <;> simp [val.isPanic])
  iintro %σ %opened %store Hheap Hl Hg
  icases kvOwn_lookup _ _ _ _ $$ Hl Ht with %isOpen
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    cases write with
    | some value =>
      obtain ⟨rfl, rfl⟩ := isWrite
      exact ⟨_, σ, _, store, rfl, t, table, key, value, rfl, rfl, rfl, rfl⟩
    | none =>
      obtain ⟨rfl, rfl⟩ := isWrite
      exact ⟨_, σ, _, store, rfl, t, table, key, rfl, rfl, rfl, rfl⟩
  inext
  iintro %e' %σ' %opened' %store' %Hst _
  have Hst : σ' = σ ∧ store' = store ∧ e' = Val #() ∧
      opened' = <[t := txn.write (table, key) write]> opened := by
    cases write with
    | some value =>
      obtain ⟨rfl, rfl⟩ := isWrite
      obtain ⟨rfl, t', table', key', value', Hv, rfl, rfl, rfl⟩ := Hst
      obtain ⟨Hv, Hvalue⟩ := val.PairV.inj Hv
      obtain ⟨Hv, Hkey⟩ := val.PairV.inj Hv
      obtain ⟨Ht, Htable⟩ := val.PairV.inj Hv
      obtain rfl := go.intoVal_inj Ht
      obtain rfl := go.intoVal_inj (V := GoString) Htable
      obtain rfl := go.intoVal_inj (V := GoString) Hkey
      obtain rfl := go.intoVal_inj (V := GoString) Hvalue
      exact ⟨rfl, rfl, rfl, KvOpen.change_of_open isOpen _⟩
    | none =>
      obtain ⟨rfl, rfl⟩ := isWrite
      obtain ⟨rfl, t', table', key', Hv, rfl, rfl, rfl⟩ := Hst
      obtain ⟨Hv, Hkey⟩ := val.PairV.inj Hv
      obtain ⟨Ht, Htable⟩ := val.PairV.inj Hv
      obtain rfl := go.intoVal_inj Ht
      obtain rfl := go.intoVal_inj (V := GoString) Htable
      obtain rfl := go.intoVal_inj (V := GoString) Hkey
      exact ⟨rfl, rfl, rfl, KvOpen.change_of_open isOpen _⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := Hst
  imod Hclose
  imod kvOwn_update _ _ _ _ (txn.write (table, key) write) $$ Hl Ht with ⟨Hl, Ht⟩
  imodintro
  iframe Hheap Hl Hg
  iapply wp_value'
  iapply HΦ $$ Ht

/-- `Commit(t)` ends the transaction. At one step, after the database has committed some of the
transactions in doubt, it commits this one: every key that the transaction read has what the
transaction saw, and the database writes. Or it fails, and the transaction is never committed. Or
it does not know: then the transaction is in doubt, and has writes. -/
theorem wp_kvCommit (t : w64) (txn : KvTxn) (Φ : val → IProp GF) :
    ⊢ kvTxn t txn -∗
      (£ 1 -∗ |={E,∅}=> ∃ db, kvDb db ∗
        ((∀ settled : KvDb, ⌜db.Settles settled ∧ txn.Current settled.store⌝ -∗
            kvDb { settled with store := txn.apply settled.store } ={∅,E}=∗ Φ #kvCommitted) ∧
         (kvDb db ={∅,E}=∗ Φ #kvFailed) ∧
         (∀ settled : KvDb, ⌜db.Settles settled ∧ txn.writes ≠ []⌝ -∗
            kvDb { settled with inDoubt := settled.inDoubt ++ [txn] } ={∅,E}=∗ Φ #kvUnknown))) -∗
      WP (ExternalOp kvExt.name "Commit" (Val #t)) @ s; E {{ Φ }} := by
  iloeb as IH
  iintro Ht HAU
  iapply wp_extStep "Commit" #t Φ (by simp)
  iintro %σ %opened %db Hheap Hl Hg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, opened, db, rfl, t, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  inext
  iintro %e' %σ' %opened' %db' %Hst Hlc
  obtain ⟨rfl, t', Ht, Hst⟩ := Hst
  obtain rfl := go.intoVal_inj Ht
  icases kvOwn_lookup _ _ _ _ $$ Hl Ht with %isOpen
  imod Hclose
  rcases Hst with ⟨rfl, rfl, rfl⟩ | ⟨rfl, Hst⟩
  · imodintro
    iframe Hheap Hl Hg
    iapply IH $$ Ht HAU
  imod kvOwn_end _ _ _ _ $$ Hl Ht with Hl
  imod HAU $$ Hlc with ⟨%db₁, Hs, Hdone⟩
  icases kvHalf_agree _ _ _ $$ Hg Hs with %Heq
  subst Heq
  rcases Hst with ⟨rfl, rfl⟩ | ⟨txn', settled, isOpen', settles, Hst⟩
  · icases Hdone with ⟨-, Hdone, -⟩
    imod Hdone $$ Hs with HΦ
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iexact HΦ
  obtain rfl : txn' = txn := Option.some.inj (isOpen'.symm.trans isOpen)
  rcases Hst with ⟨current, rfl, rfl⟩ | ⟨writes, rfl, rfl⟩
  · icases Hdone with ⟨Hdone, -⟩
    imod kvHalf_update _ _ _ { settled with store := txn'.apply settled.store } $$ Hg Hs
      with ⟨Hg, Hs⟩
    imod Hdone $$ %settled %(⟨settles, current⟩ : _ ∧ _) Hs with HΦ
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iexact HΦ
  · icases Hdone with ⟨-, -, Hdone⟩
    imod kvHalf_update _ _ _ { settled with inDoubt := settled.inDoubt ++ [txn'] } $$ Hg Hs
      with ⟨Hg, Hs⟩
    imod Hdone $$ %settled %(⟨settles, writes⟩ : _ ∧ _) Hs with HΦ
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iexact HΦ

/-- `Abort(t)` ends the transaction. -/
theorem wp_kvAbort (t : w64) (txn : KvTxn) (Φ : val → IProp GF) :
    ⊢ kvTxn t txn -∗ Φ #() -∗
      WP (ExternalOp kvExt.name "Abort" (Val #t)) @ s; E {{ Φ }} := by
  iintro Ht HΦ
  iapply wp_extStep "Abort" #t Φ (by simp)
  iintro %σ %opened %store Hheap Hl Hg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, _, store, rfl, t, rfl, rfl, rfl, rfl⟩
  inext
  iintro %e' %σ' %opened' %store' %Hst _
  obtain ⟨rfl, t', Ht, rfl, rfl, rfl⟩ := Hst
  obtain rfl := go.intoVal_inj Ht
  imod Hclose
  imod kvOwn_end _ _ _ _ $$ Hl Ht with Hl
  imodintro
  iframe Hheap Hl Hg
  iapply wp_value'
  iexact HΦ

end lifting

end Wandler
