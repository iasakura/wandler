/-
The jobs of examples/shop/shop.go follow the model of `Wandler/Examples/Shop.lean`: a server goes on
by itself with the orders that are placed and not settled.

`wp_resume` is about one order. The goroutine starts the job of the order (`App.startJob`) and does
what `Shop.jobProcedure` says: it finds the order in a transaction (`wp_find`), and if the order waits,
it asks the provider and settles the order with the function that a `PUT` uses (`wp_charge`).

`wp_ResumeAll` is about the loop over the table `unsettled`. The model lets a server start any job at
any time, so the proof needs nothing of the rows that `List` returns. That each order that waits has
a row there is in the invariant of the database (`Shop.Stores.listed`).
-/
module

public import Wandler.Examples.ShopOrderProof

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.examples.shop

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt]
variable [HasExt secretExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.shop.Assumptions]

variable (settings : Shop.Settings) (provider : Shop.Provider) (initial : Shop.State) (names : JobNames)

/-- `find` takes the first action of a job. If it returns true, the order waits, and it has the
amount that `find` returns. If not, the job is over. -/
theorem wp_find (s : Loc) (actor : Actor) (tenant key : GoString) (noSpace : Byte.space ∉ key)
    (next : Shop.Result → Shop.ShopProcedure) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop ∗
        isServer settings provider initial names s ∗
        left settings provider initial names actor (Shop.act (.find tenant key) next) }}
      (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"find")) (Val #tenant))
        (Val #key))
    {{ (amount : GoString) (waits : Bool), RET (PairV #amount #waits);
        if waits then
          left settings provider initial names actor (next (.order ⟨amount, .placed⟩))
        else True }} := by
  wp_start as ⟨#Hserver, Hleft⟩
  icases isServer_db settings provider initial names s $$ Hserver with ⟨#Happ, #Hcalls, #Hdb⟩
  wp_auto
  ipersist tenant
  ipersist key
  ihave Hfound : (∃ amount state : GoString, amount_ptr ↦ amount ∗ state_ptr ↦ state : IProp GF)
    $$ [amount state]
  · iexists _, _
    iframe
  wp_apply wp_transact settings provider initial names s actor (.find tenant key) _ _
    iprop(∃ amount state : GoString, amount_ptr ↦ amount ∗ state_ptr ↦ state)
    (fun result => iprop(∃ amount state : GoString, amount_ptr ↦ amount ∗ state_ptr ↦ state ∗
      ⌜state = ascii "placed" → result = .order ⟨amount, .placed⟩⌝))
    (fun result => by
      iintro ⟨%amount, %state, amount, state, -⟩
      iexists amount, state
      iframe)
    $$ [$Hpkg $Hserver $Hleft $Hfound] as %committed Hout
  · iintro !> %t %Ψ !> ⟨⟨%amountBefore, %stateBefore, amount, state⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    rw [show (go!"amounts/" : GoString) = ascii "amounts/" from rfl,
      show (go!"states/" : GoString) = ascii "states/" from rfl]
    wp_apply kv.wp_GetAs names (Shop.Stores settings) $$ [$Hdb $Hcalls $Happ $Ht] as %amount Ht
    wp_apply kv.wp_GetAs names (Shop.Stores settings) $$ [$Hdb $Hcalls $Happ $Ht] as %text Ht
    by_cases waits : text.join.getD [] = ascii "placed"
    · rw [decide_true_of (show text.join.getD (go!"") = go!"placed" from waits)]
      wp_auto
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro; exact Shop.commits_find waits
      iexists _, _
      iframe
      ipureintro; exact fun _ => rfl
    · rw [decide_false_of (show ¬ text.join.getD (go!"") = go!"placed" from waits)]
      wp_auto
      wp_apply kv.wp_Delete $$ [$Ht] as Ht
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro; exact Shop.commits_findOther noSpace waits
      iexists _, _
      iframe
      ipureintro; exact fun h => absurd h waits
  cases committed with
  | false =>
    wp_auto
    iapply HΦ $$ %(go!"") %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %amount, %state, amount, state, %Hresult⟩
    wp_auto
    by_cases waits : state = ascii "placed"
    · rw [decide_true_of (show state = go!"placed" from waits), Hresult waits]
      wp_auto
      iapply HΦ $$ %amount %true
      simp only [↓reduceIte]
      iexact Hleft
    · rw [decide_false_of (show ¬ state = go!"placed" from waits)]
      wp_auto
      iapply HΦ $$ %(go!"") %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial

/-- A server may start any job at any time. -/
theorem startJob (job : Shop.OrderJob) :
    ⊢ inDatabase (GF := GF) settings provider initial names -∗ callsMade names -∗
      (app settings provider initial).isApp names.calls.app ={⊤}=∗
      ∃ number : Nat, left settings provider initial names (.job number)
        (Shop.jobProcedure provider job) := by
  iintro #Hdb #Hcalls #Happ
  unfold inDatabase jobsInDatabase
  imod App.startJob names _ job $$ Hcalls Happ Hdb with ⟨%number, Hleft⟩
  imodintro
  iexists number
  unfold left actorLeft
  iexact Hleft

/-- `resume` starts the job of the order that the row names, and does it. -/
theorem wp_resume (s : Loc) (row : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop ∗
        isServer settings provider initial names s }}
      (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"resume")) (Val #row))
    {{ RET #(); True }} := by
  wp_start as #Hserver
  icases isServer_db settings provider initial names s $$ Hserver with ⟨#Happ, #Hcalls, #Hdb⟩
  wp_auto
  wp_apply wp_Cut as %key %tenant %isOrder %cut
  cases isOrder with
  | false =>
    wp_auto
    iapply HΦ; itrivial
  | true =>
  have noSpace : Byte.space ∉ key := (cutByte_eq_some.1 cut).2
  wp_auto
  imod startJob settings provider initial names (tenant, key) $$ Hdb Hcalls Happ
    with ⟨%number, Hleft⟩
  unfold Shop.jobProcedure
  wp_apply wp_find settings provider initial names s (.job number) tenant key noSpace _
    $$ [$Hpkg $Hserver $Hleft] as %amount %waits Hleft
  cases waits with
  | false =>
    wp_auto
    iapply HΦ; itrivial
  | true =>
    simp only [↓reduceIte]
    wp_auto
    wp_apply observe.wp_Event
    wp_apply wp_charge settings provider initial names s (.job number) tenant key amount noSpace _
      $$ [$Hpkg $Hserver $Hleft] as %state -
    iapply HΦ; itrivial

/-- `ResumeAll` starts a job for each row of the table `unsettled`, those of a page at the same
time. -/
theorem wp_ResumeAll (s : Loc) (atOnce : w64) (small : uint.nat atOnce < 2 ^ 31 - 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop ∗
        isServer settings provider initial names s }}
      (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"ResumeAll")) (Val #atOnce))
    {{ RET #(); True }} := by
  wp_start as #Hserver
  icases isServer_db settings provider initial names s $$ Hserver with ⟨#Happ, #Hcalls, #Hdb⟩
  icases isServer_health settings provider initial names s $$ Hserver with ⟨%server, #Hs, #Hhealth⟩
  iStructNamed Hs
  wp_auto
  wp_if_destruct
  · iapply HΦ; itrivial
  ipersist s
  ipersist atOnce
  ihave HI : (∃ after : GoString, "after" ∷ after_ptr ↦ after : IProp GF) $$ [after]
  · iexists _
    iframe
  wp_for HI
  wp_apply wandler.wp_Health_Serving $$ [$Hhealth] as %serving -
  cases serving with
  | false =>
    rw [loop_false]
    wp_auto
    iapply HΦ; itrivial
  | true =>
  rw [loop_true]
  wp_auto
  wp_apply kv.wp_Begin as %t Ht
  wp_apply kv.wp_ListAs names (Shop.Stores settings) $$ [$Hdb $Hcalls $Happ $Ht]
    as %seen %rows ⟨%fits, Hrows, Ht⟩
  wp_apply kv.wp_Abort $$ [$Ht]
  generalize seen.getD [] = found at fits ⊢
  ihave %Hlen := ownSlice_len $$ Hrows
  simp only [List.length_map] at Hlen
  have few : found.length < 2 ^ 31 - 1 := Nat.lt_of_le_of_lt fits small
  clear fits
  wp_if_destruct
  · wp_apply observe.wp_Event
    wp_for_post
    iapply HΦ; itrivial
  have isSome : found ≠ [] := fun h => by
    subst h
    exact Hif (by simp only [List.length_nil] at Hlen; word)
  imod sync.init_WaitGroup (sync.join.wgjN.@"wg") jobs_ptr $$ jobs with ⟨%groupNames, Hgroup⟩
  imod sync.join.init jobs_ptr groupNames $$ Hgroup with Hgroup
  ihave HJ : (∃ (started : Nat) (P : IProp GF), "i" ∷ i_ptr ↦ W64 (started : Int) ∗
      "Hrows" ∷ rows ↦* found.map KvRow.toGo ∗
      "Hgroup" ∷ sync.join.ownAdder jobs_ptr (W32 (started : Int)) P ∗
      "%Hstarted" ∷ ⌜started ≤ found.length⌝ : IProp GF) $$ [i Hrows Hgroup]
  · iexists 0, iprop(True)
    iframe
    ipureintro; exact Nat.zero_le _
  wp_for HJ
  by_cases more : started < found.length
  · rw [loop_on (by word)]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index rows _ _ _ found[started].toGo (by word) $$ [Hrows] as Hrows
    · iframe Hrows
      ipureintro
      rw [show (sint.Z (W64 (started : Int))).toNat = started by word, List.getElem?_map,
        List.getElem?_eq_getElem more]
      rfl
    iStructNamed row
    ipersist Key
    wp_apply sync.join.WaitGroup.wp_Add iprop(True) jobs_ptr P (W32 (started : Int))
      $$ [$Hgroup] as ⟨Hgroup, Hdone⟩
    · ipureintro; word
    wp_apply wp_fork $$ [Hdone]
    · wp_auto
      wp_apply wp_resume settings provider initial names s found[started].1 $$ [$Hpkg $Hserver]
      wp_apply sync.join.WaitGroup.wp_Done iprop(True) jobs_ptr $$ [$Hdone]
      itrivial
    wp_for_post
    iframe
    iexists started + 1, _
    rw [show W64 ((started + 1 : Nat) : Int) = W64 (started : Int) + W64 1 by word,
      show W32 ((started + 1 : Nat) : Int) = W32 (started : Int) + W32 1 by word]
    iframe
    ipureintro; exact more
  · obtain rfl : started = found.length := by omega
    rw [loop_off (by word)]
    wp_auto
    wp_apply sync.join.WaitGroup.wp_Wait P _ jobs_ptr $$ [$Hgroup] as -
    rw [ite_eq_left (by word)]
    have isLast : (found.map KvRow.toGo)[(sint.Z (rows.len - W64 1)).toNat]? =
        some (found.getLast isSome).toGo := by
      rw [show (sint.Z (rows.len - W64 1)).toNat = found.length - 1 by word, List.getElem?_map,
        List.getLast_eq_getElem, List.getElem?_eq_getElem]
      rfl
    icases ownSlice_elem_acc _ _ rows _ _ (by word) isLast $$ Hrows with ⟨Hlast, -⟩
    iStructNamed Hlast
    wp_auto
    wp_for_post
    iframe
    iexists _
    iframe

end proof

end github_com.iasakura.wandler.examples.shop

end Perennial
