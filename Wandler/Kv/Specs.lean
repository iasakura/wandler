/-
Reasoning principles for the database extension.

`kvDb db` says that the database is `db`: what it holds, and the transactions in doubt. There is
one for the whole program, and it stays when the server crashes. Whoever owns it decides what
may be written, so an application puts it in an invariant, with what it wants to hold of the
database. The specs of the operations that look at the database are logically atomic: they borrow
`kvDb` for the step at which the operation takes effect. At that step the database may first
commit transactions in doubt (`KvDb.Settles`), so whoever owns `kvDb` has to be ready for these
too. In

  `{{ P }} <<{ ∀∀ db, kvDb db }>> e @@ ∅ <<{ ∃∃ y, β }>> {{ RET v; Q }}`

the caller gives `P` at the call and `kvDb db`, whatever `db` is, at the step; it gets `β` back at
the same step, and `Q` when `e` returns `v`. The caller may open any invariant for the step (`∅`
names those that it may not open). `β` also has the later credit of the step (`£ 1`), to strip the
later of what came out of the invariant with `kvDb`.

`kvTxn t txn` says that the transaction `t` is open and is `txn`: what it has read, and what it
will write. It belongs to the thread that builds the transaction, and is gone after a crash.
-/
module

public import Perennial.GooseLang.Lifting
public import Perennial.GooseLang.CrashAdequacy
public import Perennial.Ghost.GhostVar
public import Perennial.Ghost.GhostMap
public import Perennial.Golang.Defn.PostLang
public import Perennial.ProgramLogic.AtomicFupd
public import Wandler.Kv.Impl

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

instance kvRange_countable : Pos.Countable KvRange :=
  .ofInjective (fun range => Pos.Countable.encode (range.table, range.after, range.limit))
    fun a b h => by
      have h := Pos.encode_inj h
      cases a; cases b; cases h; rfl

instance kvTxn_countable : Pos.Countable KvTxn :=
  .ofInjective (fun txn => Pos.Countable.encode (txn.reads, txn.lists, txn.writes))
    fun a b h => by
      have h := Pos.encode_inj h
      cases a; cases b; cases h; rfl

instance kvView_countable : Pos.Countable KvView :=
  .ofInjective (fun view => Pos.Countable.encode (view.sees, view.lastRows))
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

/-- The ghost state of the open transactions and views: the names of their tables. -/
structure KvLocalGS (GF : BundledGFunctors) where
  allG : AllG GF
  name : GName
  viewsName : GName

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

/-- The open views are `views`. -/
def kvViewed (hL : KvLocalGS GF) (views : KvViews) : IProp GF :=
  letI := hL.allG
  ghostMapAuth hL.viewsName 1 views

def kvOwnView (hL : KvLocalGS GF) (n : w64) (view : KvView) : IProp GF :=
  letI := hL.allG
  n ↪[hL.viewsName] view

instance kvOwnView_timeless (hL : KvLocalGS GF) (n : w64) (view : KvView) :
    Timeless (kvOwnView hL n view) := by
  letI := hL.allG
  unfold kvOwnView; infer_instance

theorem kvOwnView_lookup (hL : KvLocalGS GF) (views : KvViews) (n : w64) (view : KvView) :
    ⊢ kvViewed hL views -∗ kvOwnView hL n view -∗ ⌜views !! n = some view⌝ := by
  letI := hL.allG
  exact ghost_map_lookup

theorem kvOwnView_begin (hL : KvLocalGS GF) (views : KvViews) (n : w64) (view : KvView)
    (fresh : views !! n = none) :
    ⊢ kvViewed hL views ==∗ kvViewed hL (<[n := view]> views) ∗ kvOwnView hL n view := by
  letI := hL.allG
  exact ghost_map_insert n view fresh

theorem kvOwnView_update (hL : KvLocalGS GF) (views : KvViews) (n : w64) (view new : KvView) :
    ⊢ kvViewed hL views -∗ kvOwnView hL n view ==∗
      kvViewed hL (<[n := new]> views) ∗ kvOwnView hL n new := by
  letI := hL.allG
  exact ghost_map_update new

theorem kvOwnView_end (hL : KvLocalGS GF) (views : KvViews) (n : w64) (view : KvView) :
    ⊢ kvViewed hL views -∗ kvOwnView hL n view ==∗ kvViewed hL (views.delete n) := by
  letI := hL.allG
  exact ghost_map_delete

/-- What the node has of its own is `here`. -/
def kvLocal (hL : KvLocalGS GF) (here : KvLocal) : IProp GF :=
  iprop(kvOpened hL here.opened ∗ kvViewed hL here.views)

theorem kv_local_init (hPre : AllG GF) (here : KvLocal) :
    ⊢@{IProp GF} |==> ∃ hL : KvLocalGS GF, kvLocal hL here ∗ True := by
  letI := hPre
  imod ghost_map_alloc (GF := GF) here.opened with ⟨%γ, H, -⟩
  imod ghost_map_alloc (GF := GF) here.views with ⟨%γ', H', -⟩
  imodintro
  iexists (⟨hPre, γ, γ'⟩ : KvLocalGS GF)
  unfold kvLocal kvOpened kvViewed
  iframe H H'

end ghost

/-- The program starts with the database. -/
instance kv_interp : ExtInterp kvExt where
  LocalGS := KvLocalGS
  GlobalGS := KvGlobalGS
  localCtx := kvLocal
  globalCtx := kvHalf
  PreG := AllG
  initgP _ := True
  initP _ _ := True
  globalStart := kvHalf
  localStart _ _ := iprop(True)
  global_init _ hPre db _ := kv_global_init hPre db
  local_init _ hPre here _ _ := kv_local_init hPre here

instance kv_init_compat : ExtInitCompat kvExt where
  initgP_of_init _ _ := trivial
  initP_of_init _ _ _ := trivial

/-- After a crash no transaction and no view is open. The database is as it was. -/
instance kv_crash_interp : ExtCrashInterp kvExt where
  crashStart _ _ := iprop(True)
  local_crash _ hPre _ _ here' crashed := by
    obtain rfl : here' = ⟨∅, ∅⟩ := crashed
    iintro -
    imod kv_local_init hPre (⟨∅, ∅⟩ : KvLocal) with ⟨%hL, Hhere, -⟩
    imodintro
    iexists hL
    iframe Hhere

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

/-- The view `n` is open, and is `view`. -/
abbrev kvView (n : w64) (view : KvView) : IProp GF := kvOwnView (extLocalGS kvExt) n view

omit [GoGlobalContext] [go.IntoValInj GoString] [go.IntoValInj w64] in
theorem kvLocal_eq (here : KvLocal) :
    ExtInterp.localCtx (E := kvExt) (GF := GF) (extLocalGS kvExt) here =
      iprop(kvOpened (extLocalGS kvExt) here.opened ∗ kvViewed (extLocalGS kvExt) here.views) :=
  rfl

/-- A step of an operation on transactions: it does nothing to the views. -/
theorem wp_kvTxnStep (op : String) (v : val) (Φ : val → IProp GF) (notPanic : v.isPanic = false)
    (isTxn : ∀ views db e' views' db', ¬ KvViewStep op v views db e' views' db' := by
      simp [KvViewStep]) :
    (∀ (σ : GMap Loc (NaMode × val)) opened db, naHeapCtx tls σ -∗ kvOpened (extLocalGS kvExt) opened -∗
      kvHalf (extGlobalGS kvExt) db ={E,∅}=∗
      ⌜∃ e' σ' opened' db', σ' = σ ∧ KvStep op v opened db e' opened' db'⌝ ∗
      ▷ ∀ e' σ' opened' db', ⌜σ' = σ ∧ KvStep op v opened db e' opened' db'⌝ -∗
        £ 1 ={∅,E}=∗
        naHeapCtx tls σ' ∗ kvOpened (extLocalGS kvExt) opened' ∗ kvHalf (extGlobalGS kvExt) db' ∗
        WP e' @ s; E {{ Φ }})
    ⊢ WP (ExternalOp kvExt.name op (Val v)) @ s; E {{ Φ }} := by
  iintro H
  iapply wp_extStep op v Φ notPanic
  iintro %σ %here %db Hheap Hhere Hg
  rw [kvLocal_eq]
  icases Hhere with ⟨Hopened, Hviews⟩
  imod H $$ Hheap Hopened Hg with ⟨%canStep, H⟩
  imodintro
  isplitr
  · ipureintro
    obtain ⟨e', σ', opened', db', same, step⟩ := canStep
    exact ⟨e', σ', ⟨opened', here.views⟩, db', same, .inl ⟨step, rfl⟩⟩
  inext
  iintro %e' %σ' %here' %db' %step Hlc
  obtain ⟨same, ⟨step, sameViews⟩ | ⟨step, -⟩⟩ := step
  · imod H $$ %e' %σ' %here'.opened %db' [] Hlc with ⟨Hheap, Hopened, Hg, H⟩
    · ipureintro; exact ⟨same, step⟩
    imodintro
    rw [kvLocal_eq]
    rw [sameViews]
    iframe
  · exact absurd step (isTxn _ _ _ _ _)

/-- A step of an operation on views: it does nothing to the transactions. -/
theorem wp_kvViewStep (op : String) (v : val) (Φ : val → IProp GF) (notPanic : v.isPanic = false)
    (isView : ∀ opened db e' opened' db', ¬ KvStep op v opened db e' opened' db' := by
      simp [KvStep]) :
    (∀ (σ : GMap Loc (NaMode × val)) views db, naHeapCtx tls σ -∗ kvViewed (extLocalGS kvExt) views -∗
      kvHalf (extGlobalGS kvExt) db ={E,∅}=∗
      ⌜∃ e' σ' views' db', σ' = σ ∧ KvViewStep op v views db e' views' db'⌝ ∗
      ▷ ∀ e' σ' views' db', ⌜σ' = σ ∧ KvViewStep op v views db e' views' db'⌝ -∗
        £ 1 ={∅,E}=∗
        naHeapCtx tls σ' ∗ kvViewed (extLocalGS kvExt) views' ∗ kvHalf (extGlobalGS kvExt) db' ∗
        WP e' @ s; E {{ Φ }})
    ⊢ WP (ExternalOp kvExt.name op (Val v)) @ s; E {{ Φ }} := by
  iintro H
  iapply wp_extStep op v Φ notPanic
  iintro %σ %here %db Hheap Hhere Hg
  rw [kvLocal_eq]
  icases Hhere with ⟨Hopened, Hviews⟩
  imod H $$ Hheap Hviews Hg with ⟨%canStep, H⟩
  imodintro
  isplitr
  · ipureintro
    obtain ⟨e', σ', views', db', same, step⟩ := canStep
    exact ⟨e', σ', ⟨here.opened, views'⟩, db', same, .inr ⟨step, rfl⟩⟩
  inext
  iintro %e' %σ' %here' %db' %step Hlc
  obtain ⟨same, ⟨step, -⟩ | ⟨step, sameOpened⟩⟩ := step
  · exact absurd step (isView _ _ _ _ _)
  · imod H $$ %e' %σ' %here'.views %db' [] Hlc with ⟨Hheap, Hviews, Hg, H⟩
    · ipureintro; exact ⟨same, step⟩
    imodintro
    rw [kvLocal_eq]
    rw [sameOpened]
    iframe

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
  iapply wp_kvTxnStep "Begin" #() Φ (by simp)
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
theorem wp_kvGet (t : w64) (table key : GoString) (txn : KvTxn) :
    {{ kvTxn (GF := GF) t txn }}
    <<{ ∀∀ db, kvDb db }>>
      (ExternalOp kvExt.name "Get" (Val (PairV (PairV #t #table) #key))) @@ ∅
    <<{ ∃∃ (db' : KvDb) (seen : Option (Option GoString)), £ 1 ∗ kvDb db' ∗
        ⌜(seen = none ∧ db' = db) ∨
          (db.Settles db' ∧ seen = some (db'.store !! (table, key)))⌝ }>>
    {{ RET (PairV #(seen.join.getD (go!"")) #seen.join.isSome);
       kvTxn t (txn.read (table, key) seen) }} := by
  iintro %Φ Ht HAU
  rw [Std.LawfulSet.diff_empty]
  iloeb as IH
  iapply wp_kvTxnStep "Get" (PairV (PairV #t #table) #key) Φ (by simp [val.isPanic])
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
  rcases Hst with ⟨rfl, rfl, rfl⟩ | ⟨seen, effect, rfl, rfl⟩
  · imodintro
    iframe Hheap Hl Hg
    iapply IH $$ Ht HAU
  · rw [KvOpen.change_of_open isOpen]
    imod HAU with ⟨%db₁, Hs, Hdone⟩
    icases kvHalf_agree _ _ _ $$ Hg Hs with %Heq
    subst Heq
    imod kvHalf_update _ _ _ db' $$ Hg Hs with ⟨Hg, Hs⟩
    imod Hdone $$ %db' %seen [$Hlc $Hs] with HΦ
    · ipureintro; exact effect
    imod kvOwn_update _ _ _ _ (txn.read (table, key) seen) $$ Hl Ht with ⟨Hl, Ht⟩
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iapply HΦ $$ Ht

/-- `list(t, table, after, limit)` sees what the range has at one step, after the database has
committed some of the transactions in doubt, and the transaction notes it. Or it fails, and the
transaction notes that. It returns the number of rows, which `row` returns one by one. -/
theorem wp_kvList (t : w64) (table after : GoString) (limit : w64) (txn : KvTxn) :
    {{ kvTxn (GF := GF) t txn }}
    <<{ ∀∀ db, kvDb db }>>
      (ExternalOp kvExt.name "list" (Val (PairV (PairV (PairV #t #table) #after) #limit))) @@ ∅
    <<{ ∃∃ (db' : KvDb) (seen : Option (List KvRow)), £ 1 ∗ kvDb db' ∗
        ⌜(seen = none ∧ db' = db) ∨
          (db.Settles db' ∧
            ∃ rows, seen = some rows ∧ db'.store.IsPage ⟨table, after, limit.toNat⟩ rows)⌝ }>>
    {{ RET #(W64 (seen.getD []).length);
       kvTxn t (txn.list ⟨table, after, limit.toNat⟩ seen) }} := by
  iintro %Φ Ht HAU
  rw [Std.LawfulSet.diff_empty]
  iloeb as IH
  iapply wp_kvTxnStep "list" (PairV (PairV (PairV #t #table) #after) #limit) Φ (by simp [val.isPanic])
  iintro %σ %opened %db Hheap Hl Hg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, opened, db, rfl, t, table, after, limit, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  inext
  iintro %e' %σ' %opened' %db' %Hst Hlc
  obtain ⟨rfl, t', table', after', limit', Hv, Hst⟩ := Hst
  obtain ⟨Hv, Hlimit⟩ := val.PairV.inj Hv
  obtain ⟨Hv, Hafter⟩ := val.PairV.inj Hv
  obtain ⟨Ht, Htable⟩ := val.PairV.inj Hv
  obtain rfl := go.intoVal_inj Ht
  obtain rfl := go.intoVal_inj (V := GoString) Htable
  obtain rfl := go.intoVal_inj (V := GoString) Hafter
  obtain rfl := go.intoVal_inj Hlimit
  icases kvOwn_lookup _ _ _ _ $$ Hl Ht with %isOpen
  imod Hclose
  rcases Hst with ⟨rfl, rfl, rfl⟩ | ⟨seen, effect, rfl, rfl⟩
  · imodintro
    iframe Hheap Hl Hg
    iapply IH $$ Ht HAU
  · rw [KvOpen.change_of_open isOpen]
    imod HAU with ⟨%db₁, Hs, Hdone⟩
    icases kvHalf_agree _ _ _ $$ Hg Hs with %Heq
    subst Heq
    imod kvHalf_update _ _ _ db' $$ Hg Hs with ⟨Hg, Hs⟩
    imod Hdone $$ %db' %seen [$Hlc $Hs] with HΦ
    · ipureintro; exact effect
    imod kvOwn_update _ _ _ _ (txn.list ⟨table, after, limit.toNat⟩ seen) $$ Hl Ht with ⟨Hl, Ht⟩
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iapply HΦ $$ Ht

/-- `row(t, i)` returns the row `i` of the last `list`. -/
theorem wp_kvRow (t i : w64) (txn : KvTxn) (row : KvRow) (isRow : txn.lastRows[i.toNat]? = some row)
    (Φ : val → IProp GF) :
    ⊢ kvTxn t txn -∗ (kvTxn t txn -∗ Φ (PairV #row.1 #row.2)) -∗
      WP (ExternalOp kvExt.name "row" (Val (PairV #t #i))) @ s; E {{ Φ }} := by
  iintro Ht HΦ
  iapply wp_kvTxnStep "row" (PairV #t #i) Φ (by simp [val.isPanic])
  iintro %σ %opened %db Hheap Hl Hg
  icases kvOwn_lookup _ _ _ _ $$ Hl Ht with %isOpen
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, opened, db, rfl, t, i, rfl, rfl, rfl, _, rfl, rfl⟩
  inext
  iintro %e' %σ' %opened' %db' %Hst _
  obtain ⟨rfl, t', i', Hv, rfl, rfl, row', isRow', rfl⟩ := Hst
  obtain ⟨Ht, Hi⟩ := val.PairV.inj Hv
  obtain rfl := go.intoVal_inj Ht
  obtain rfl := go.intoVal_inj Hi
  rw [isOpen, Option.getD_some, isRow, Option.getD_some] at isRow'
  subst isRow'
  imod Hclose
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
  iapply wp_kvTxnStep op v Φ (by cases write <;> obtain ⟨-, rfl⟩ := isWrite <;> simp [val.isPanic])
    (by cases write <;> obtain ⟨rfl, -⟩ := isWrite <;> simp [KvViewStep])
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
theorem wp_kvCommit (t : w64) (txn : KvTxn) :
    {{ kvTxn (GF := GF) t txn }}
    <<{ ∀∀ db, kvDb db }>>
      (ExternalOp kvExt.name "Commit" (Val #t)) @@ ∅
    <<{ ∃∃ (db' : KvDb) (result : w64), £ 1 ∗ kvDb db' ∗
        ⌜(result = kvFailed ∧ db' = db) ∨
          ∃ settled : KvDb, db.Settles settled ∧
            ((result = kvCommitted ∧ txn.Current settled.store ∧
                db' = { settled with store := txn.apply settled.store }) ∨
             (result = kvUnknown ∧ txn.writes ≠ [] ∧
                db' = { settled with inDoubt := settled.inDoubt ++ [txn] }))⌝ }>>
    {{ RET #result; True }} := by
  iintro %Φ Ht HAU
  rw [Std.LawfulSet.diff_empty]
  iloeb as IH
  iapply wp_kvTxnStep "Commit" #t Φ (by simp)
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
  imod HAU with ⟨%db₁, Hs, Hdone⟩
  icases kvHalf_agree _ _ _ $$ Hg Hs with %Heq
  subst Heq
  imod kvHalf_update _ _ _ db' $$ Hg Hs with ⟨Hg, Hs⟩
  rcases Hst with ⟨rfl, rfl⟩ | ⟨txn', settled, isOpen', settles, Hst⟩
  · imod Hdone $$ %db' %kvFailed [$Hlc $Hs] with HΦ
    · ipureintro; exact .inl ⟨rfl, rfl⟩
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iapply HΦ
    itrivial
  obtain rfl : txn' = txn := Option.some.inj (isOpen'.symm.trans isOpen)
  rcases Hst with ⟨current, rfl, rfl⟩ | ⟨writes, rfl, rfl⟩
  · imod Hdone $$ %_ %kvCommitted [$Hlc $Hs] with HΦ
    · ipureintro; exact .inr ⟨settled, settles, .inl ⟨rfl, current, rfl⟩⟩
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iapply HΦ
    itrivial
  · imod Hdone $$ %_ %kvUnknown [$Hlc $Hs] with HΦ
    · ipureintro; exact .inr ⟨settled, settles, .inr ⟨rfl, writes, rfl⟩⟩
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iapply HΦ
    itrivial

/-! ### Views

`kvView n view` says that the view `n` is open. `view.sees` is what the database held at the step of
`beginView`, or `none` if the view will fail. Whoever reads in the view needs the database no more. -/

/-- `beginView()` begins a view. At one step, after the database has committed some of the
transactions in doubt, the view takes what the database holds (`some db'.store`). Or it will
fail (`none`): the program does not notice that before the end. -/
theorem wp_kvBeginView :
    {{ True }}
    <<{ ∀∀ db, kvDb (GF := GF) db }>>
      (ExternalOp kvExt.name "beginView" (Val #())) @@ ∅
    <<{ ∃∃ (db' : KvDb) (sees : Option KvStore), £ 1 ∗ kvDb db' ∗
        ⌜(sees = none ∧ db' = db) ∨ (db.Settles db' ∧ sees = some db'.store)⌝ }>>
    {{ (n : w64), RET #n; kvView n { sees } }} := by
  iintro %Φ - HAU
  rw [Std.LawfulSet.diff_empty]
  iloeb as IH
  iapply wp_kvViewStep "beginView" #() Φ (by simp)
  iintro %σ %views %db Hheap Hl Hg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, views, db, rfl, .inl ⟨by simp, rfl, rfl, rfl⟩⟩
  inext
  iintro %e' %σ' %views' %db' %Hst Hlc
  obtain ⟨rfl, ⟨-, rfl, rfl, rfl⟩ | ⟨-, n, sees, effect, fresh, rfl, rfl⟩⟩ := Hst
  · imod Hclose
    imodintro
    iframe Hheap Hl Hg
    iapply IH $$ HAU
  imod Hclose
  imod HAU with ⟨%db₁, Hs, Hdone⟩
  icases kvHalf_agree _ _ _ $$ Hg Hs with %Heq
  subst Heq
  imod kvHalf_update _ _ _ db' $$ Hg Hs with ⟨Hg, Hs⟩
  imod Hdone $$ %db' %sees [$Hlc $Hs] with HΦ
  · ipureintro; exact effect
  imod kvOwnView_begin _ views n { sees } fresh $$ Hl with ⟨Hl, Hn⟩
  imodintro
  iframe Hheap Hl Hg
  iapply wp_value'
  iapply HΦ $$ Hn

/-- `getIn(n, table, key)` returns what the key has in the database that the view sees. -/
theorem wp_kvGetIn (n : w64) (table key : GoString) (view : KvView) (Φ : val → IProp GF) :
    ⊢ kvView n view -∗
      (∀ seen : Option GoString, ⌜∀ store, view.sees = some store → seen = store !! (table, key)⌝ -∗
        kvView n view -∗ Φ (PairV #(seen.getD (go!"")) #seen.isSome)) -∗
      WP (ExternalOp kvExt.name "getIn" (Val (PairV (PairV #n #table) #key))) @ s; E {{ Φ }} := by
  iloeb as IH
  iintro Hn HΦ
  iapply wp_kvViewStep "getIn" (PairV (PairV #n #table) #key) Φ (by simp [val.isPanic])
  iintro %σ %views %db Hheap Hl Hg
  icases kvOwnView_lookup _ _ _ _ $$ Hl Hn with %isOpen
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, views, db, rfl, .inl ⟨by simp, rfl, rfl, rfl⟩⟩
  inext
  iintro %e' %σ' %views' %db' %Hst _
  obtain ⟨rfl, ⟨-, rfl, rfl, rfl⟩ | ⟨n', table', key', seen, Hv, rfl, rfl, isSeen, rfl⟩⟩ := Hst
  · imod Hclose
    imodintro
    iframe Hheap Hl Hg
    iapply IH $$ Hn HΦ
  obtain ⟨Hv, Hkey⟩ := val.PairV.inj Hv
  obtain ⟨Hn, Htable⟩ := val.PairV.inj Hv
  obtain rfl := go.intoVal_inj Hn
  obtain rfl := go.intoVal_inj (V := GoString) Htable
  obtain rfl := go.intoVal_inj (V := GoString) Hkey
  imod Hclose
  imodintro
  iframe Hheap Hl Hg
  iapply wp_value'
  iapply HΦ $$ %seen [] Hn
  ipureintro
  unfold KvViews.sees at isSeen
  rwa [isOpen] at isSeen

/-- `listIn(n, table, after, limit)` takes what the range has in the database that the view sees. It
returns the number of rows, which `rowIn` returns one by one. -/
theorem wp_kvListIn (n : w64) (table after : GoString) (limit : w64) (view : KvView)
    (Φ : val → IProp GF) :
    ⊢ kvView n view -∗
      (∀ rows : List KvRow, ⌜rows.length ≤ limit.toNat⌝ -∗
        ⌜∀ store, view.sees = some store → store.IsPage ⟨table, after, limit.toNat⟩ rows⌝ -∗
        kvView n { view with lastRows := rows } -∗ Φ #(W64 rows.length)) -∗
      WP (ExternalOp kvExt.name "listIn"
        (Val (PairV (PairV (PairV #n #table) #after) #limit))) @ s; E {{ Φ }} := by
  iloeb as IH
  iintro Hn HΦ
  iapply wp_kvViewStep "listIn" (PairV (PairV (PairV #n #table) #after) #limit) Φ
    (by simp [val.isPanic])
  iintro %σ %views %db Hheap Hl Hg
  icases kvOwnView_lookup _ _ _ _ $$ Hl Hn with %isOpen
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, views, db, rfl, .inl ⟨by simp, rfl, rfl, rfl⟩⟩
  inext
  iintro %e' %σ' %views' %db' %Hst _
  obtain ⟨rfl, ⟨-, rfl, rfl, rfl⟩ |
    ⟨n', table', after', limit', rows, Hv, rfl, rfl, atMost, isPage, rfl⟩⟩ := Hst
  · imod Hclose
    imodintro
    iframe Hheap Hl Hg
    iapply IH $$ Hn HΦ
  obtain ⟨Hv, Hlimit⟩ := val.PairV.inj Hv
  obtain ⟨Hv, Hafter⟩ := val.PairV.inj Hv
  obtain ⟨Hn, Htable⟩ := val.PairV.inj Hv
  obtain rfl := go.intoVal_inj Hn
  obtain rfl := go.intoVal_inj (V := GoString) Htable
  obtain rfl := go.intoVal_inj (V := GoString) Hafter
  obtain rfl := go.intoVal_inj Hlimit
  have sees : views.sees n = view.sees := by unfold KvViews.sees; rw [isOpen]; rfl
  rw [sees] at isPage ⊢
  imod Hclose
  imod kvOwnView_update _ _ _ _ { view with lastRows := rows } $$ Hl Hn with ⟨Hl, Hn⟩
  imodintro
  iframe Hheap Hl Hg
  iapply wp_value'
  iapply HΦ $$ %rows %atMost %isPage Hn

/-- `rowIn(n, i)` returns the row `i` of the last `listIn`. -/
theorem wp_kvRowIn (n i : w64) (view : KvView) (row : KvRow)
    (isRow : view.lastRows[i.toNat]? = some row) (Φ : val → IProp GF) :
    ⊢ kvView n view -∗ (kvView n view -∗ Φ (PairV #row.1 #row.2)) -∗
      WP (ExternalOp kvExt.name "rowIn" (Val (PairV #n #i))) @ s; E {{ Φ }} := by
  iintro Hn HΦ
  iapply wp_kvViewStep "rowIn" (PairV #n #i) Φ (by simp [val.isPanic])
  iintro %σ %views %db Hheap Hl Hg
  icases kvOwnView_lookup _ _ _ _ $$ Hl Hn with %isOpen
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, views, db, rfl, .inr ⟨n, i, rfl, rfl, rfl, _, rfl, rfl⟩⟩
  inext
  iintro %e' %σ' %views' %db' %Hst _
  obtain ⟨rfl, ⟨isOp, -⟩ | ⟨n', i', Hv, rfl, rfl, row', isRow', rfl⟩⟩ := Hst
  · simp at isOp
  obtain ⟨Hn, Hi⟩ := val.PairV.inj Hv
  obtain rfl := go.intoVal_inj Hn
  obtain rfl := go.intoVal_inj Hi
  rw [isOpen, Option.bind_some, isRow, Option.getD_some] at isRow'
  subst isRow'
  imod Hclose
  imodintro
  iframe Hheap Hl Hg
  iapply wp_value'
  iapply HΦ $$ Hn

/-- `endView(n)` ends the view, and says whether it went well. -/
theorem wp_kvEndView (n : w64) (view : KvView) (Φ : val → IProp GF) :
    ⊢ kvView n view -∗ Φ #view.sees.isSome -∗
      WP (ExternalOp kvExt.name "endView" (Val #n)) @ s; E {{ Φ }} := by
  iloeb as IH
  iintro Hn HΦ
  iapply wp_kvViewStep "endView" #n Φ (by simp)
  iintro %σ %views %db Hheap Hl Hg
  icases kvOwnView_lookup _ _ _ _ $$ Hl Hn with %isOpen
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, views, db, rfl, .inl ⟨by simp, rfl, rfl, rfl⟩⟩
  inext
  iintro %e' %σ' %views' %db' %Hst _
  obtain ⟨rfl, ⟨-, rfl, rfl, rfl⟩ | ⟨n', Hn, rfl, rfl, rfl⟩⟩ := Hst
  · imod Hclose
    imodintro
    iframe Hheap Hl Hg
    iapply IH $$ Hn HΦ
  obtain rfl := go.intoVal_inj Hn
  rw [show views.sees n = view.sees by unfold KvViews.sees; rw [isOpen]; rfl]
  imod Hclose
  imod kvOwnView_end _ _ _ _ $$ Hl Hn with Hl
  imodintro
  iframe Hheap Hl Hg
  iapply wp_value'
  iexact HΦ

/-- `Abort(t)` ends the transaction. -/
theorem wp_kvAbort (t : w64) (txn : KvTxn) (Φ : val → IProp GF) :
    ⊢ kvTxn t txn -∗ Φ #() -∗
      WP (ExternalOp kvExt.name "Abort" (Val #t)) @ s; E {{ Φ }} := by
  iintro Ht HΦ
  iapply wp_kvTxnStep "Abort" #t Φ (by simp)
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
