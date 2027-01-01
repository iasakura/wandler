/-
Views, the transactions of package kv that only read (`kv/view.go`).

`ownView v sees` is an open view `v`. `sees` is what the database held when the view began, or
`none` if the view will fail. `Get` and `List` return what `sees` has, and `End` returns whether it
is there. So what a program has read is true at the moment of `BeginView` if `End` returns true, and
otherwise it may be anything. The program cannot tell before.

The rule for `BeginView`, `wp_BeginView`, takes the action of the model. For a model with jobs it is
`wp_BeginViewAs` of `Wandler/Service/JobsView.lean`.
-/
module

public import Wandler.Proof.Kv

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.kv.Assumptions]

namespace github_com.iasakura.wandler.kv

/-- The view `v` is open, and sees the database `sees`, or it will fail. -/
def ownView (v : View) (sees : Option KvStore) : IProp GF :=
  iprop(∃ lastRows : List KvRow, kvView v.number' ⟨sees, lastRows⟩)

omit [HasExt tcpExt] in
/-- `BeginView`, for every rule of `beginView` (`Hbegin`). -/
theorem wp_BeginView_of (After : Option KvStore → IProp GF) (Φ : val → IProp GF) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv -∗
      (∀ Ψ : val → IProp GF,
        (∀ (n : w64) (sees : Option KvStore), kvView n { sees } -∗ After sees -∗ Ψ #n) -∗
        WP (ExternalOp kvExt.name "beginView" (Val #())) {{ Ψ }}) -∗
      ▷ (∀ (v : View) (sees : Option KvStore), ownView v sees -∗ After sees -∗ Φ #v) -∗
      WP (App (Val (@! BeginView)) (Val #())) {{ Φ }} := by
  iintro #Hpkg Hbegin HΦ
  wp_func_call
  wp_call
  wp_auto
  wp_bind (App (Val (@! beginView)) (Val #()))
  wp_func_call
  wp_call
  iapply Hbegin
  iintro %n %sees Hn Hafter
  wp_auto
  iapply HΦ $$ %(View.mk n) %sees [Hn] Hafter
  unfold ownView
  iexists []
  iexact Hn

/-- `BeginView` takes the action `action` of the model `A`, whose state is in the database, with the
result that `resultOf` gives for what the view sees. The action does not change the state. If the
view will fail, or `resultOf` has no result, the action is still left. What the view sees is a state
of the model (`Stores`). -/
theorem wp_BeginView (A : Wandler.App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (names : AppNames) (Stores : KvStore → A.State → Prop) (requestId : ReqId)
    (action : A.Action) (next : A.Result → Procedure A.Action A.Result)
    (resultOf : KvStore → Option A.Result)
    (isResult : ∀ (store : KvStore) (state : A.State) (result : A.Result), Stores store state →
      resultOf store = some result → A.step state action result state) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv ∗
        A.inDatabase (GF := GF) names Stores ∗ A.isApp names ∗
        A.remaining names requestId (.perform action next) }}
      (App (Val (@! BeginView)) (Val #()))
    {{ (v : View) (sees : Option KvStore), RET #v; ownView v sees ∗
        ⌜∀ store, sees = some store → ∃ state, Stores store state⌝ ∗
        A.remaining names requestId
          (match sees.bind resultOf with
            | some result => next result
            | none => .perform action next) }} := by
  iintro %Φ ⟨#Hpkg, #Hdb, #Happ, Hleft⟩ HΦ
  iapply wp_BeginView_of (fun sees => iprop(
    ⌜∀ store, sees = some store → ∃ state, Stores store state⌝ ∗ A.remaining names requestId
      (match sees.bind resultOf with
        | some result => next result
        | none => .perform action next))) Φ
    $$ Hpkg [Hleft]
  · iintro %Ψ HΨ
    iapply A.wp_beginView names Stores requestId action next resultOf isResult Ψ
      $$ Hdb Happ Hleft
    iintro %n %sees Hn %seen Hleft
    iapply HΨ $$ %n %sees Hn
    iframe
    ipureintro; exact seen
  · inext
    iintro %v %sees Hv ⟨%seen, Hleft⟩
    iapply HΦ
    iframe
    ipureintro; exact seen

omit [HasExt tcpExt] in
/-- `Get` returns the value `seen` of the key in what the view sees, if the key has one. -/
theorem wp_View_Get (v : View) (sees : Option KvStore) (table key : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv ∗ ownView v sees }}
      (App (App (Val (v @!! View.ty @!! go!"Get")) (Val #table)) (Val #key))
    {{ (seen : Option GoString), RET (PairV #(seen.getD (go!"")) #seen.isSome);
        ownView v sees ∗ ⌜∀ store, sees = some store → seen = store !! (table, key)⌝ }} := by
  wp_start as Hv
  unfold ownView
  icases Hv with ⟨%lastRows, Hv⟩
  wp_auto
  wp_bind (App (App (App (Val (@! getIn)) (Val #v.number')) (Val #table)) (Val #key))
  wp_func_call
  wp_call
  iapply wp_kvGetIn v.number' table key ⟨sees, lastRows⟩ $$ Hv
  iintro %seen %isSeen Hv
  wp_auto
  iapply HΦ $$ %seen
  isplitl
  · iexists lastRows
    iexact Hv
  ipureintro; exact isSeen

omit [HasExt tcpExt] in
theorem wp_rowIn_of (n i : w64) (view : KvView) (row : KvRow)
    (isRow : view.lastRows[i.toNat]? = some row) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv ∗ kvView n view }}
      (App (App (Val (@! rowIn)) (Val #n)) (Val #i))
    {{ RET (PairV #row.1 #row.2); kvView n view }} := by
  wp_start as Hn
  iapply wp_kvRowIn n i view row isRow Φ $$ Hn HΦ

omit [HasExt tcpExt] in
/-- `List` returns the rows of the range in what the view sees, `limit` at most. -/
theorem wp_View_List (v : View) (sees : Option KvStore) (table after : GoString) (limit : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv ∗ ownView v sees }}
      (App (App (App (Val (v @!! View.ty @!! go!"List")) (Val #table)) (Val #after)) (Val #limit))
    {{ (seen : List KvRow) (rows : GoSlice), RET #rows; rows ↦* seen.map KvRow.toGo ∗
        ownView v sees ∗ ⌜seen.length ≤ limit.toNat⌝ ∗
        ⌜∀ store, sees = some store → store.IsPage ⟨table, after, limit.toNat⟩ seen⌝ }} := by
  wp_start as Hv
  unfold ownView
  icases Hv with ⟨%lastRows, Hv⟩
  wp_auto
  wp_bind (App (App (App (App (Val (@! listIn)) (Val #v.number')) (Val #table)) (Val #after))
    (Val #limit))
  wp_func_call
  wp_call
  iapply wp_kvListIn v.number' table after limit ⟨sees, lastRows⟩ $$ Hv
  iintro %seen %fits %isPage Hn
  have small := limit.isLt
  have at_done (done : Nat) (h : done < seen.length) :
      seen[uint.nat (W64 (done : Int))]? = some seen[done] := by
    rw [show uint.nat (W64 (done : Int)) = done by word]; exact List.getElem?_eq_getElem h
  wp_auto
  ihave HI : (∃ (done : Nat) (sl : GoSlice), "i" ∷ i_ptr ↦ W64 (done : Int) ∗
      "rows" ∷ rows_ptr ↦ sl ∗ "Hs" ∷ sl ↦* (seen.take done).map KvRow.toGo ∗
      "Hcap" ∷ ownSliceCap Row sl (DFrac.own 1) ∗ "Hn" ∷ kvView v.number' ⟨sees, seen⟩ ∗
      "%Hdone" ∷ ⌜done ≤ seen.length⌝ : IProp GF) $$ [i rows Hn]
  · iexists 0, slice.nil
    rw [List.take_zero, List.map_nil, show (zero_val GoSlice) = slice.nil from rfl]
    iframe
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_empty _ rfl (by decide)
    ipureintro; exact Nat.zero_le _
  wp_for HI
  by_cases h : done < seen.length
  · rw [_root_.decide_eq_true (show uint.Z (W64 (done : Int)) < _ by word), ite_eq_left rfl]
    wp_auto
    wp_apply wp_rowIn_of v.number' (W64 (done : Int)) ⟨sees, seen⟩ seen[done] (at_done done h)
      $$ [$Hpkg $Hn] as Hn
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl₁ ⟨Hs₁, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hs₁] as %sl' ⟨Hs, Hcap, -⟩
    wp_for_post
    iframe
    iexists done + 1, sl'
    rw [← List.take_append_getElem h, List.map_append,
      show W64 ((done + 1 : Nat) : Int) = W64 (done : Int) + W64 1 by word]
    iframe
    ipureintro; exact h
  · obtain rfl : done = seen.length := by omega
    rw [_root_.decide_eq_false (show ¬ uint.Z (W64 (seen.length : Int)) < _ by word),
      ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, List.take_length]
    wp_auto
    iapply HΦ $$ %seen %sl
    iframe Hs
    isplitl
    · iexists seen
      iexact Hn
    ipureintro; exact ⟨fits, isPage⟩

omit [HasExt tcpExt] in
/-- `End` says whether the view has seen the database. -/
theorem wp_View_End (v : View) (sees : Option KvStore) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv ∗ ownView v sees }}
      (App (Val (v @!! View.ty @!! go!"End")) (Val #()))
    {{ RET #sees.isSome; (True : IProp GF) }} := by
  wp_start as Hv
  unfold ownView
  icases Hv with ⟨%lastRows, Hv⟩
  wp_auto
  wp_bind (App (Val (@! endView)) (Val #v.number'))
  wp_func_call
  wp_call
  iapply wp_kvEndView v.number' ⟨sees, lastRows⟩ $$ Hv
  wp_auto
  iapply HΦ
  itrivial

end github_com.iasakura.wandler.kv

end proof

end Perennial
