/-
Reasoning principles for the extension of the database with snapshot isolation.

`snapStored state` says that the database is in `state`: what it holds, and what has been
committed. There is one for the whole program. Whoever owns it decides what may be committed, so
an application puts it in an invariant. The specs of `Begin` and `Commit`, which look at the
database, are logically atomic: they borrow `snapStored` for the step at which the operation
takes effect. They also hand over the later credit of that step.

`snapTxn t txn` says that the transaction `t` is open and is `txn`: its snapshot, and what it
will write. It belongs to the thread that builds the transaction. `Get`, `Put`, `Delete` and
`Abort` need nothing else: `Get` reads the snapshot that the transaction has.
-/
module

public import Perennial.GooseLang.Lifting
public import Perennial.Ghost.GhostVar
public import Perennial.Ghost.GhostMap
public import Perennial.Golang.Defn.PostLang
public import Wandler.SnapKv.Impl

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

instance snapshotState_countable {Key Value : Type} [DecidableEq Key] [Pos.Countable Key]
    [Pos.Countable Value] : Pos.Countable (Snapshot.State Key Value) :=
  .ofInjective (fun state => Pos.Countable.encode (state.store, state.commits))
    fun a b h => by
      have h := Pos.encode_inj h
      cases a; cases b; cases h; rfl

instance snapTxn_countable : Pos.Countable SnapTxn :=
  .ofInjective (fun txn => Pos.Countable.encode (txn.snapshot, txn.writes))
    fun a b h => by
      have h := Pos.encode_inj h
      cases a; cases b; cases h; rfl

/-! ## Ghost state -/

/-- The ghost state of the database: the name of its state. -/
structure SnapGlobalGS (GF : BundledGFunctors) where
  allG : AllG GF
  name : GName

/-- The ghost state of the open transactions: the name of their table. -/
structure SnapLocalGS (GF : BundledGFunctors) where
  allG : AllG GF
  name : GName

section ghost
variable {GF : BundledGFunctors}

def snapHalf (hG : SnapGlobalGS GF) (state : SnapState) : IProp GF :=
  letI := hG.allG
  ghostVar hG.name (1 : Qp).half state

instance snapHalf_timeless (hG : SnapGlobalGS GF) (state : SnapState) :
    Timeless (snapHalf hG state) := by
  letI := hG.allG
  unfold snapHalf; infer_instance

theorem snapHalf_agree (hG : SnapGlobalGS GF) (state state' : SnapState) :
    ⊢ snapHalf hG state -∗ snapHalf hG state' -∗ ⌜state = state'⌝ := by
  letI := hG.allG
  exact ghostVar_agree _ _ _ _ _

theorem snapHalf_update (hG : SnapGlobalGS GF) (state state' new : SnapState) :
    ⊢ snapHalf hG state -∗ snapHalf hG state' ==∗ snapHalf hG new ∗ snapHalf hG new := by
  letI := hG.allG
  exact ghostVar_update_halves _ _ _ _

theorem snap_global_init (hPre : AllG GF) (state : SnapState) :
    ⊢@{IProp GF} |==> ∃ hG : SnapGlobalGS GF, snapHalf hG state ∗ snapHalf hG state := by
  letI := hPre
  imod ghostVar_alloc (GF := GF) state with ⟨%γ, H⟩
  imodintro
  iexists (⟨hPre, γ⟩ : SnapGlobalGS GF)
  unfold snapHalf
  iapply (ghostVar_split_half γ 1 state).mp $$ H

/-- The open transactions are `opened`. -/
def snapOpened (hL : SnapLocalGS GF) (opened : SnapOpen) : IProp GF :=
  letI := hL.allG
  ghostMapAuth hL.name 1 opened

def snapOwn (hL : SnapLocalGS GF) (t : w64) (txn : SnapTxn) : IProp GF :=
  letI := hL.allG
  t ↪[hL.name] txn

instance snapOwn_timeless (hL : SnapLocalGS GF) (t : w64) (txn : SnapTxn) :
    Timeless (snapOwn hL t txn) := by
  letI := hL.allG
  unfold snapOwn; infer_instance

theorem snapOwn_lookup (hL : SnapLocalGS GF) (opened : SnapOpen) (t : w64) (txn : SnapTxn) :
    ⊢ snapOpened hL opened -∗ snapOwn hL t txn -∗ ⌜opened !! t = some txn⌝ := by
  letI := hL.allG
  exact ghost_map_lookup

theorem snapOwn_begin (hL : SnapLocalGS GF) (opened : SnapOpen) (t : w64) (txn : SnapTxn)
    (fresh : opened !! t = none) :
    ⊢ snapOpened hL opened ==∗ snapOpened hL (<[t := txn]> opened) ∗ snapOwn hL t txn := by
  letI := hL.allG
  exact ghost_map_insert t txn fresh

theorem snapOwn_update (hL : SnapLocalGS GF) (opened : SnapOpen) (t : w64) (txn new : SnapTxn) :
    ⊢ snapOpened hL opened -∗ snapOwn hL t txn ==∗
      snapOpened hL (<[t := new]> opened) ∗ snapOwn hL t new := by
  letI := hL.allG
  exact ghost_map_update new

theorem snapOwn_end (hL : SnapLocalGS GF) (opened : SnapOpen) (t : w64) (txn : SnapTxn) :
    ⊢ snapOpened hL opened -∗ snapOwn hL t txn ==∗ snapOpened hL (opened.delete t) := by
  letI := hL.allG
  exact ghost_map_delete

theorem snap_local_init (hPre : AllG GF) (opened : SnapOpen) :
    ⊢@{IProp GF} |==> ∃ hL : SnapLocalGS GF, snapOpened hL opened ∗ True := by
  letI := hPre
  imod ghost_map_alloc (GF := GF) opened with ⟨%γ, H, -⟩
  imodintro
  iexists (⟨hPre, γ⟩ : SnapLocalGS GF)
  unfold snapOpened
  iframe H

end ghost

/-- The program starts with the state of the database. -/
instance snap_interp : ExtInterp snapExt where
  LocalGS := SnapLocalGS
  GlobalGS := SnapGlobalGS
  localCtx := snapOpened
  globalCtx := snapHalf
  PreG := AllG
  initgP _ := True
  initP _ _ := True
  globalStart := snapHalf
  localStart _ _ := iprop(True)
  global_init _ hPre state _ := snap_global_init hPre state
  local_init _ hPre opened _ _ := snap_local_init hPre opened

instance snap_init_compat : ExtInitCompat snapExt where
  initgP_of_init _ _ := trivial
  initP_of_init _ _ _ := trivial

/-! ## Specs -/

section lifting
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt snapExt] [GoGlobalContext]
  [go.IntoValInj GoString] [go.IntoValInj w64]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

/-- The database is in `state`. -/
abbrev snapStored (state : SnapState) : IProp GF := snapHalf (extGlobalGS snapExt) state

/-- The transaction `t` is open, and is `txn`. -/
abbrev snapTxn (t : w64) (txn : SnapTxn) : IProp GF := snapOwn (extLocalGS snapExt) t txn

theorem SnapOpen.change_of_open {opened : SnapOpen} {t : w64} {txn : SnapTxn}
    (isOpen : opened !! t = some txn) (change : SnapTxn → SnapTxn) :
    opened.change t change = <[t := change txn]> opened := by
  unfold SnapOpen.change; rw [isOpen]

/-- `Begin()` starts a transaction that will write nothing yet. At one step it takes its snapshot:
what the database holds, and how many transactions have committed. Or it fails, and the
transaction has no snapshot. -/
theorem wp_snapBegin (Φ : val → IProp GF) :
    ((∀ t : w64, snapTxn t {} -∗ Φ #t) ∧
     (£ 1 -∗ |={E,∅}=> ∃ state : SnapState, snapStored state ∗
        (snapStored state ={∅,E}=∗ ∀ t : w64,
          snapTxn t { snapshot := some (state.commits.length, state.store) } -∗ Φ #t)))
    ⊢ WP (ExternalOp snapExt.name "Begin" (Val #())) @ s; E {{ Φ }} := by
  iloeb as IH
  iintro HΦ
  iapply wp_extStep "Begin" #() Φ (by simp)
  iintro %σ %opened %state Hheap Hl Hg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, opened, state, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  inext
  iintro %e' %σ' %opened' %state' %Hst Hlc
  obtain ⟨rfl, -, rfl, Hst⟩ := Hst
  imod Hclose
  rcases Hst with ⟨rfl, rfl⟩ | ⟨t, snapshot, free, rfl | rfl, rfl, rfl⟩
  · imodintro
    iframe Hheap Hl Hg
    iapply IH
    iexact HΦ
  · imod snapOwn_begin _ opened t {} free $$ Hl with ⟨Hl, Ht⟩
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ Ht
  · icases HΦ with ⟨-, HAU⟩
    imod HAU $$ Hlc with ⟨%state₁, Hs, Hdone⟩
    icases snapHalf_agree _ _ _ $$ Hg Hs with %Heq
    subst Heq
    imod Hdone $$ Hs with HΦ
    imod snapOwn_begin _ opened t { snapshot := some (state'.commits.length, state'.store) } free
      $$ Hl with ⟨Hl, Ht⟩
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iapply HΦ $$ Ht

/-- `Get(t, table, key)` returns what the key has in the snapshot of the transaction. Or it fails,
and the transaction loses its snapshot. -/
theorem wp_snapGet (t : w64) (table key : GoString) (txn : SnapTxn) (Φ : val → IProp GF) :
    ⊢ snapTxn t txn -∗
      ((snapTxn t txn.fail -∗ Φ (PairV #(go!"") #false)) ∧
       (∀ (start : Nat) (view : SnapStore), ⌜txn.snapshot = some (start, view)⌝ -∗
          snapTxn t txn -∗
          Φ (PairV #((view.valueOf (table, key)).getD (go!""))
            #(view.valueOf (table, key)).isSome))) -∗
      WP (ExternalOp snapExt.name "Get" (Val (PairV (PairV #t #table) #key))) @ s; E {{ Φ }} := by
  iloeb as IH
  iintro Ht HΦ
  iapply wp_extStep "Get" (PairV (PairV #t #table) #key) Φ (by simp [val.isPanic])
  iintro %σ %opened %state Hheap Hl Hg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, opened, state, rfl, t, table, key, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  inext
  iintro %e' %σ' %opened' %state' %Hst _
  obtain ⟨rfl, t', table', key', Hv, rfl, Hst⟩ := Hst
  obtain ⟨Hv, Hkey⟩ := val.PairV.inj Hv
  obtain ⟨Ht, Htable⟩ := val.PairV.inj Hv
  obtain rfl := go.intoVal_inj Ht
  obtain rfl := go.intoVal_inj (V := GoString) Htable
  obtain rfl := go.intoVal_inj (V := GoString) Hkey
  icases snapOwn_lookup _ _ _ _ $$ Hl Ht with %isOpen
  imod Hclose
  rcases Hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨txn', start, view, isOpen', taken, rfl, rfl⟩
  · imodintro
    iframe Hheap Hl Hg
    iapply IH $$ Ht HΦ
  · rw [SnapOpen.change_of_open isOpen]
    imod snapOwn_update _ _ _ _ txn.fail $$ Hl Ht with ⟨Hl, Ht⟩
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ Ht
  · obtain rfl : txn' = txn := Option.some.inj (isOpen'.symm.trans isOpen)
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    icases HΦ with ⟨-, HΦ⟩
    iapply HΦ $$ %start %view %taken Ht

/-- `Put(t, table, key, value)` (`write = some value`) and `Delete(t, table, key)`
(`write = none`): the transaction notes what to write. -/
theorem wp_snapWrite (op : String) (v : val) (t : w64) (table key : GoString)
    (write : Option GoString) (txn : SnapTxn) (Φ : val → IProp GF)
    (isWrite : match write with
      | some value => op = "Put" ∧ v = PairV (PairV (PairV #t #table) #key) #value
      | none => op = "Delete" ∧ v = PairV (PairV #t #table) #key) :
    ⊢ snapTxn t txn -∗ (snapTxn t (txn.write (table, key) write) -∗ Φ #()) -∗
      WP (ExternalOp snapExt.name op (Val v)) @ s; E {{ Φ }} := by
  iintro Ht HΦ
  iapply wp_extStep op v Φ (by cases write <;> obtain ⟨-, rfl⟩ := isWrite <;> simp [val.isPanic])
  iintro %σ %opened %state Hheap Hl Hg
  icases snapOwn_lookup _ _ _ _ $$ Hl Ht with %isOpen
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    cases write with
    | some value =>
      obtain ⟨rfl, rfl⟩ := isWrite
      exact ⟨_, σ, _, state, rfl, t, table, key, value, rfl, rfl, rfl, rfl⟩
    | none =>
      obtain ⟨rfl, rfl⟩ := isWrite
      exact ⟨_, σ, _, state, rfl, t, table, key, rfl, rfl, rfl, rfl⟩
  inext
  iintro %e' %σ' %opened' %state' %Hst _
  have Hst : σ' = σ ∧ state' = state ∧ e' = Val #() ∧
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
      exact ⟨rfl, rfl, rfl, SnapOpen.change_of_open isOpen _⟩
    | none =>
      obtain ⟨rfl, rfl⟩ := isWrite
      obtain ⟨rfl, t', table', key', Hv, rfl, rfl, rfl⟩ := Hst
      obtain ⟨Hv, Hkey⟩ := val.PairV.inj Hv
      obtain ⟨Ht, Htable⟩ := val.PairV.inj Hv
      obtain rfl := go.intoVal_inj Ht
      obtain rfl := go.intoVal_inj (V := GoString) Htable
      obtain rfl := go.intoVal_inj (V := GoString) Hkey
      exact ⟨rfl, rfl, rfl, SnapOpen.change_of_open isOpen _⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := Hst
  imod Hclose
  imod snapOwn_update _ _ _ _ (txn.write (table, key) write) $$ Hl Ht with ⟨Hl, Ht⟩
  imodintro
  iframe Hheap Hl Hg
  iapply wp_value'
  iapply HΦ $$ Ht

/-- `Commit(t)` ends the transaction. In one step it writes, if the transaction has its snapshot
and no transaction that committed since has written one of its keys. Or it fails, and writes
nothing. Or it does not know which of the two it did; then the transaction has its snapshot and
something to write. -/
theorem wp_snapCommit (t : w64) (txn : SnapTxn) (Φ : val → IProp GF) :
    ⊢ snapTxn t txn -∗
      (£ 1 -∗ |={E,∅}=> ∃ state : SnapState, snapStored state ∗
        ((∀ (start : Nat) (view : SnapStore),
            ⌜txn.snapshot = some (start, view) ∧ Snapshot.NoConflict state start txn.writes⌝ -∗
            snapStored (state.commit txn.writes) ={∅,E}=∗ Φ #snapCommitted) ∧
         (snapStored state ={∅,E}=∗ Φ #snapFailed) ∧
         (∀ (start : Nat) (view : SnapStore) (state' : SnapState),
            ⌜txn.snapshot = some (start, view) ∧ txn.writes ≠ ∅ ∧
              (state' = state ∨
                (Snapshot.NoConflict state start txn.writes ∧
                  state' = state.commit txn.writes))⌝ -∗
            snapStored state' ={∅,E}=∗ Φ #snapUnknown))) -∗
      WP (ExternalOp snapExt.name "Commit" (Val #t)) @ s; E {{ Φ }} := by
  iloeb as IH
  iintro Ht HAU
  iapply wp_extStep "Commit" #t Φ (by simp)
  iintro %σ %opened %state Hheap Hl Hg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, opened, state, rfl, t, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  inext
  iintro %e' %σ' %opened' %state' %Hst Hlc
  obtain ⟨rfl, t', Ht, Hst⟩ := Hst
  obtain rfl := go.intoVal_inj Ht
  icases snapOwn_lookup _ _ _ _ $$ Hl Ht with %isOpen
  imod Hclose
  rcases Hst with ⟨rfl, rfl, rfl⟩ | ⟨rfl, Hst⟩
  · imodintro
    iframe Hheap Hl Hg
    iapply IH $$ Ht HAU
  imod snapOwn_end _ _ _ _ $$ Hl Ht with Hl
  imod HAU $$ Hlc with ⟨%state₁, Hs, Hdone⟩
  icases snapHalf_agree _ _ _ $$ Hg Hs with %Heq
  subst Heq
  rcases Hst with ⟨rfl, rfl⟩ | ⟨txn', start, view, isOpen', taken, Hst⟩
  · icases Hdone with ⟨-, Hdone, -⟩
    imod Hdone $$ Hs with HΦ
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iexact HΦ
  obtain rfl : txn' = txn := Option.some.inj (isOpen'.symm.trans isOpen)
  rcases Hst with ⟨noConflict, rfl, rfl⟩ | ⟨writes, effect, rfl⟩
  · icases Hdone with ⟨Hdone, -⟩
    imod snapHalf_update _ _ _ (state.commit txn'.writes) $$ Hg Hs with ⟨Hg, Hs⟩
    imod Hdone $$ %start %view %(⟨taken, noConflict⟩ : _ ∧ _) Hs with HΦ
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iexact HΦ
  · icases Hdone with ⟨-, -, Hdone⟩
    imod snapHalf_update _ _ _ state' $$ Hg Hs with ⟨Hg, Hs⟩
    imod Hdone $$ %start %view %state' %(⟨taken, writes, effect⟩ : _ ∧ _ ∧ _) Hs with HΦ
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iexact HΦ

/-- `Abort(t)` ends the transaction. -/
theorem wp_snapAbort (t : w64) (txn : SnapTxn) (Φ : val → IProp GF) :
    ⊢ snapTxn t txn -∗ Φ #() -∗
      WP (ExternalOp snapExt.name "Abort" (Val #t)) @ s; E {{ Φ }} := by
  iintro Ht HΦ
  iapply wp_extStep "Abort" #t Φ (by simp)
  iintro %σ %opened %state Hheap Hl Hg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, _, state, rfl, t, rfl, rfl, rfl, rfl⟩
  inext
  iintro %e' %σ' %opened' %state' %Hst _
  obtain ⟨rfl, t', Ht, rfl, rfl, rfl⟩ := Hst
  obtain rfl := go.intoVal_inj Ht
  imod Hclose
  imod snapOwn_end _ _ _ _ $$ Hl Ht with Hl
  imodintro
  iframe Hheap Hl Hg
  iapply wp_value'
  iexact HΦ

end lifting

end Wandler
