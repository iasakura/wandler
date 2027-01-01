/-
The handlers of examples/shop/shop.go follow the model of `Wandler/Examples/Shop.lean`: the route
`PUT /orders/{key}`, and the server as a whole.

A `PUT` is up to three steps, as in the model. `wp_place` places the order in a transaction.
`wp_ask` is a whole call of the payment provider, from `Dial` to `CloseDialed`. `wp_settle` settles
the order in a second transaction, which may find that another request has settled it before.

`isServer_isHandler` says that the server is a handler for the contract of the model, and `wp_New`
that `New` makes such a server.
-/
module

public import Wandler.Examples.ShopProof
public import Wandler.Proof.Dial
public import Wandler.Proof.Url

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

namespace github_com.iasakura.wandler.examples.shop

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.shop.Assumptions]

/-! ## The checks of a key and an amount -/

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt]
  go_gctx hG sem package_sem in
/-- The bytes of a key, as the comparisons in `isKeyByte`. -/
theorem isKeyByte_iff (b : w8) : (Byte.isAlpha b ∨ Byte.isDigit b ∨ b ∈ ascii "-_") ↔
    (uint.Z (W8 65) ≤ uint.Z b ∧ uint.Z b ≤ uint.Z (W8 90)) ∨
      (uint.Z (W8 97) ≤ uint.Z b ∧ uint.Z b ≤ uint.Z (W8 122)) ∨
      (uint.Z (W8 48) ≤ uint.Z b ∧ uint.Z b ≤ uint.Z (W8 57)) ∨ b = W8 45 ∨ b = W8 95 := by
  rw [show b ∈ ascii "-_" ↔ b = W8 45 ∨ b = W8 95 by simp [ascii]]
  simp only [Byte.isAlpha, Byte.isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> intro h <;> rcases h with h | h | h <;> word

theorem wp_isKeyByte (b : w8) :
    {{ (True : IProp GF) }} (App (Val (@! isKeyByte)) (Val #b))
    {{ RET #(decide (Byte.isAlpha b ∨ Byte.isDigit b ∨ b ∈ ascii "-_")); True }} := by
  wp_start
  generalize h : decide (Byte.isAlpha b ∨ Byte.isDigit b ∨ b ∈ ascii "-_") = r
  wp_auto
  repeat' wp_if_destruct
  all_goals cases r
  all_goals
    first
    | iapply HΦ; itrivial
    | have isByte := (isKeyByte_iff _).1 (of_decide_eq_true h)
      grind
    | have notByte := mt (isKeyByte_iff _).2 (of_decide_eq_false h)
      grind

theorem wp_isKey (key : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isKey)) (Val #key))
    {{ RET #(decide (Shop.IsKey key)); True }} := by
  wp_start
  generalize Hr : decide (Shop.IsKey key) = r
  wp_auto
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hs" ∷ ⌜key = pre ++ post⌝ ∗
      "%Hpre" ∷ ⌜∀ byte ∈ pre, Byte.isAlpha byte ∨ Byte.isDigit byte ∨ byte ∈ ascii "-_"⌝ :
      IProp GF) $$ [i]
  · iexists [], key
    iframe i
    ipureintro; simp
  wp_for HI
  subst Hs
  wp_apply wp_string_len as %Hl
  cases post with
  | nil =>
    rw [loop_end]
    simp only [List.append_nil] at Hr Hl ⊢
    wp_auto
    by_cases isEmpty : pre = []
    · obtain rfl : false = r := by
        rw [← Hr, isEmpty]; rfl
      rw [decide_true_of isEmpty]
      wp_auto
      iapply HΦ; itrivial
    · have isSome : 1 ≤ pre.length := List.length_pos_iff.2 isEmpty
      rw [decide_false_of isEmpty]
      wp_auto
      wp_apply wp_string_len as %_
      obtain rfl : decide (uint.Z (W64 (pre.length : Int)) ≤ uint.Z (W64 64)) = r := by
        rw [← Hr]
        exact decide_eq_decide.2 ⟨fun h => ⟨isSome, by word, Hpre⟩, fun h => by have := h.2.1; word⟩
      iapply HΦ; itrivial
  | cons b post =>
    rw [loop_body Hl]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_apply wp_isKeyByte
    by_cases Hb : Byte.isAlpha b ∨ Byte.isDigit b ∨ b ∈ ascii "-_"
    · rw [decide_true_of Hb]
      wp_auto
      wp_for_post
      iframe
      iexists pre ++ [b], post
      rw [next_index]
      iframe
      ipureintro
      refine ⟨by simp, fun byte mem => ?_⟩
      rcases List.mem_append.1 mem with mem | mem
      · exact Hpre byte mem
      · rw [List.mem_singleton.1 mem]; exact Hb
    · obtain rfl : false = r := by
        rw [← Hr]; exact (decide_false_of fun isKey => Hb (isKey.2.2 b (by simp))).symm
      rw [decide_false_of Hb]
      wp_auto
      wp_for_post
      iapply HΦ; itrivial

theorem wp_isAmount (amount : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isAmount)) (Val #amount))
    {{ RET #(decide (Shop.IsAmount amount)); True }} := by
  wp_start
  generalize Hr : decide (Shop.IsAmount amount) = r
  wp_auto
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hs" ∷ ⌜amount = pre ++ post⌝ ∗ "%Hpre" ∷ ⌜∀ byte ∈ pre, Byte.isDigit byte⌝ :
      IProp GF) $$ [i]
  · iexists [], amount
    iframe i
    ipureintro; simp
  wp_for HI
  subst Hs
  wp_apply wp_string_len as %Hl
  cases post with
  | nil =>
    rw [loop_end]
    simp only [List.append_nil] at Hr Hl ⊢
    wp_auto
    by_cases isEmpty : pre = []
    · obtain rfl : false = r := by
        rw [← Hr, isEmpty]; rfl
      rw [decide_true_of isEmpty]
      wp_auto
      iapply HΦ; itrivial
    · have isSome : 1 ≤ pre.length := List.length_pos_iff.2 isEmpty
      rw [decide_false_of isEmpty]
      wp_auto
      wp_apply wp_string_len as %_
      obtain rfl : decide (uint.Z (W64 (pre.length : Int)) ≤ uint.Z (W64 18)) = r := by
        rw [← Hr]
        exact decide_eq_decide.2 ⟨fun h => ⟨isSome, by word, Hpre⟩, fun h => by have := h.2.1; word⟩
      iapply HΦ; itrivial
  | cons b post =>
    rw [loop_body Hl]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    have isDigit_iff : Byte.isDigit b ↔
        ¬ uint.Z b < uint.Z (W8 48) ∧ ¬ uint.Z (W8 57) < uint.Z b := by
      simp only [Byte.isDigit, Bool.and_eq_true, decide_eq_true_eq]
      constructor <;> intro h <;> word
    have notDigit (h : ¬ Byte.isDigit b) : false = r := by
      rw [← Hr]; exact (decide_false_of fun isAmount => h (isAmount.2.2 b (by simp))).symm
    wp_if_destruct
    · obtain rfl := notDigit fun h => (isDigit_iff.1 h).1 Hif
      wp_for_post
      iapply HΦ; itrivial
    · have notBelow := Hif
      rw [byte_at Hl]
      wp_auto
      wp_if_destruct
      · obtain rfl := notDigit fun h => (isDigit_iff.1 h).2 Hif
        wp_for_post
        iapply HΦ; itrivial
      · wp_for_post
        iframe
        iexists pre ++ [b], post
        rw [next_index]
        iframe
        ipureintro
        refine ⟨by simp, fun byte mem => ?_⟩
        rcases List.mem_append.1 mem with mem | mem
        · exact Hpre byte mem
        · rw [List.mem_singleton.1 mem]; exact isDigit_iff.2 ⟨notBelow, Hif⟩

/-! ## The call of the provider -/

section call
variable {State Action Result : Type} [Pos.Countable State] [Pos.Countable Result]
variable {initial : State} {step : State → Action → Result → State → Prop}
  {procedure : Wandler.Request → Procedure (CallAction Action) (CallResult Result)}
variable (names : CallNames)

theorem wp_readLine (c : w64) (call : Call) (number : Nat) (sent : Bytes) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop ∗
        callsInv State names ∗ onCall names c call number sent [] }}
      (App (Val (@! readLine)) (Val #c))
    {{ (line : GoString) (ok : Bool), RET (PairV #line #ok);
        ∃ received : Bytes, ⌜line = if ok then received else []⌝ ∗
          onCall names c call number sent received }} := by
  wp_start as ⟨#Hcalls, Hcall⟩
  wp_auto
  ihave HI : (∃ line : GoString, "line" ∷ line_ptr ↦ line ∗
      "Hcall" ∷ onCall names c call number sent line : IProp GF) $$ [line Hcall]
  · iexists []
    iframe
  wp_for HI
  wp_apply wp_string_len as %Hl
  by_cases short : line.length < 100
  · rw [decide_true_of (P := uint.Z (W64 (line.length : Int)) < uint.Z (W64 100)) (by word),
      loop_true]
    wp_auto
    wp_apply tcp.wp_ReadDialed names c (W64 100) call number sent line $$ [$Hcalls $Hcall]
      as %data %ok Hread
    cases ok with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ $$ %(go!"") %false
      iexists line
      simp only [Bool.false_eq_true, ↓reduceIte]
      iframe Hread
    | true =>
    simp only [↓reduceIte]
    icases Hread with ⟨%got, Hcall⟩
    wp_auto
    wp_apply wp_string_len as %Hdata
    obtain ⟨before, last, rfl⟩ : ∃ before last, data = before ++ [last] :=
      ⟨data.dropLast, data.getLast got.1, (List.dropLast_concat_getLast got.1).symm⟩
    have Hlength : before.length + 1 ≤ 100 := by simpa using got.2
    rw [byte_at_word (k := before.length) (b := last)
      (by simp only [List.length_append, List.length_cons, List.length_nil]; word) (by simp)]
    wp_auto
    wp_if_destruct
    · wp_for_post
      iapply HΦ $$ %(line ++ (before ++ [W8 10])) %true
      iexists line ++ (before ++ [W8 10])
      iframe Hcall
      ipureintro; rfl
    · wp_for_post
      iframe
      iexists line ++ (before ++ [last])
      iframe
  · rw [decide_false_of (P := uint.Z (W64 (line.length : Int)) < uint.Z (W64 100)) (by word),
      loop_false]
    wp_auto
    iapply HΦ $$ %(go!"") %false
    iexists line
    iframe Hcall
    ipureintro; rfl

/-- A whole call: what is left to do after it is what the model does with the answer. Without an
answer, `ask` returns the empty string. -/
theorem wp_ask (requestId : ReqId) (address message : GoString)
    (next : Option Bytes → Procedure (CallAction Action) (CallResult Result)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop ∗
        callsInv State names ∗ (App.withCalls initial step procedure).isApp names.app ∗
        (App.withCalls initial step procedure).remaining names.app requestId
          (.ask ⟨address, message⟩ next) }}
      (App (App (Val (@! ask)) (Val #address)) (Val #message))
    {{ (answer : Option Bytes), RET (PairV #(answer.getD []) #answer.isSome);
        (App.withCalls initial step procedure).remaining names.app requestId (next answer) }} := by
  wp_start as ⟨#Hcalls, #Happ, Hleft⟩
  have noAnswer : (PairV #(go!"") #false : val) =
      PairV #((none : Option Bytes).getD []) #(none : Option Bytes).isSome := rfl
  wp_auto
  wp_apply tcp.wp_Dial names requestId ⟨address, message⟩ next $$ [$Hcalls $Happ $Hleft]
    as %c %ok Hleft
  cases ok with
  | false =>
    wp_auto
    rw [noAnswer]
    iapply HΦ $$ %none
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hleft
  | true =>
  simp only [↓reduceIte]
  icases Hleft with ⟨%number, Hcall, Hleft⟩
  wp_auto
  wp_apply tcp.wp_WriteDialed names c message ⟨address, message⟩ number [] [] (by simp)
    $$ [$Hcalls $Hcall] as %ok ⟨%sent, %whole, Hcall⟩
  cases ok with
  | false =>
    wp_auto
    imod App.failCall names requestId c _ number _ _ next $$ Hcalls Happ Hcall Hleft with Hleft
    wp_apply tcp.wp_CloseDialed names c $$ [$Hcalls]
    rw [noAnswer]
    iapply HΦ $$ %none
    iexact Hleft
  | true =>
  rw [show sent = message from whole rfl]
  wp_auto
  wp_apply wp_readLine names c ⟨address, message⟩ number _ $$ [$Hcalls $Hcall]
    as %line %ok ⟨%received, %same, Hcall⟩
  subst same
  cases ok with
  | false =>
    imod App.failCall names requestId c _ number _ _ next $$ Hcalls Happ Hcall Hleft with Hleft
    wp_apply tcp.wp_CloseDialed names c $$ [$Hcalls]
    rw [noAnswer]
    iapply HΦ $$ %none
    iexact Hleft
  | true =>
    imod App.answerCall names requestId c ⟨address, message⟩ number _ next
      $$ Hcalls Happ Hcall Hleft with Hleft
    wp_apply tcp.wp_CloseDialed names c $$ [$Hcalls]
    rw [show (PairV #received #true : val) =
      PairV #((some received).getD []) #(some received).isSome from rfl]
    iapply HΦ $$ %(some received)
    iexact Hleft

end call

/-! ## The transactions -/

variable (settings : Shop.Settings) (provider : Bytes) (initial : Shop.State) (names : CallNames)

/-- The response for an order that is settled, by its state in the database. -/
theorem wp_writeOutcome (w : Loc) (now : Shop.Seconds) (text : GoString) :
    {{ (ownWriter w (timed now) : IProp GF) }}
      (App (App (Val (@! writeOutcome)) (Val #w)) (Val #text))
    {{ RET #(); ownWriter w ((Shop.settledResult text).responseAt now) }} := by
  wp_start as Hw
  wp_auto
  by_cases isPaid : text = ascii "paid"
  · subst isPaid
    rw [decide_true_of (by rfl)]
    wp_auto
    wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
    rw [show (Shop.settledResult (ascii "paid")).responseAt now =
      { status := 200, fields := [Shop.timeField now], body := [] ++ go!"paid\n" } from rfl]
    iapply HΦ $$ Hw
  rw [decide_false_of (show ¬ text = go!"paid" from isPaid)]
  wp_auto
  by_cases isDeclined : text = ascii "declined"
  · subst isDeclined
    rw [decide_true_of (by rfl)]
    wp_auto
    wp_apply wp_ResponseWriter_WriteHeader w _ 402 (by omega) $$ [$Hw] as Hw
    wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
    rw [show (Shop.settledResult (ascii "declined")).responseAt now =
      { status := 402, fields := [Shop.timeField now], body := [] ++ go!"declined\n" } from rfl]
    iapply HΦ $$ Hw
  rw [decide_false_of (show ¬ text = go!"declined" from isDeclined)]
  wp_auto
  wp_apply wp_unavailable $$ [$Hw] as Hw
  rw [Shop.settledResult_of_ne isPaid isDeclined]
  iapply HΦ $$ Hw

theorem wp_settle (s w : Loc) (now : Shop.Seconds) (tenant key : GoString)
    (outcome : Shop.Outcome) :
    Answers (GF := GF) settings provider initial names s w now
      (.settle tenant key outcome)
      (App (App (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"settle")) (Val #w))
        (Val #tenant)) (Val #key)) (Val #(outcome.text : GoString))) := by
  intro requestId
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  icases isServer_db settings provider initial names s $$ Hserver with ⟨#Happ, #Hcalls, #Hdb⟩
  unfold Shop.answer
  wp_auto
  ipersist tenant
  ipersist key
  ipersist outcome
  ihave Hstate : (∃ state : GoString, state_ptr ↦ state : IProp GF) $$ [state]
  · iexists _
    iframe
  wp_apply wp_transact settings provider initial names s requestId (.settle tenant key outcome) _ _
    iprop(∃ state : GoString, state_ptr ↦ state)
    (fun result => iprop(∃ state : GoString, state_ptr ↦ state ∗ ⌜result = Shop.settledResult state⌝))
    (fun result => by iintro ⟨%state, state, -⟩; iexists state; iframe)
    $$ [$Hpkg $Hserver $Hleft $Hstate] as %committed Hout
  · iintro !> %t %Ψ !> ⟨⟨%before, state⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    rw [show (go!"states/" : GoString) = ascii "states/" from rfl]
    wp_apply kv.wp_GetOwn names (Shop.Stores settings) $$ [$Hdb $Hcalls $Happ $Ht] as %seen Ht
    by_cases waits : seen.join.getD [] = ascii "placed"
    · rw [decide_true_of (show seen.join.getD (go!"") = go!"placed" from waits)]
      wp_auto
      wp_apply kv.wp_Put $$ [$Ht] as Ht
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro; exact Shop.commits_settle waits
      iexists _
      iframe state
      ipureintro; exact (Shop.settledResult_text outcome).symm
    · rw [decide_false_of (show ¬ seen.join.getD (go!"") = go!"placed" from waits)]
      wp_auto
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro; exact Shop.commits_settleAgain waits
      iexists _
      iframe state
      ipureintro; rfl
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    iapply HΦ $$ %(Shop.Result.unavailable.responseAt now)
    iframe
    ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %state, state, %Hresult⟩
    subst Hresult
    wp_auto
    wp_apply wp_writeOutcome $$ [$Hw] as Hw
    iapply HΦ $$ %((Shop.settledResult state).responseAt now)
    iframe
    ipureintro; exact responseAt_valid _ _ fun _ h => absurd h (Shop.settledResult_ne_issued _ _)

/-- What is left of a `PUT` when it has read `now` on the clock. -/
def placing (provider : Bytes) (token : Shop.Token) (key : Shop.OrderKey) (amount : Shop.Amount)
    (now : Shop.Seconds) : Shop.ShopProcedure :=
  Shop.act (.place token key amount now) fun
    | .charge tenant =>
      .ask (Shop.chargeCall provider tenant key amount) (Shop.settleProcedure now tenant key)
    | result => .respond (result.responseAt now)

/-- `place` places the order. If the order then waits for the provider, the provider is to be asked,
and there is no response yet. Otherwise the request is answered. -/
theorem wp_place (s w : Loc) (requestId : ReqId) (token key amount : GoString)
    (now : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop ∗
        isServer settings provider initial names s ∗
        ownWriter w (timed (uint.nat now)) ∗
        (app settings provider initial).remaining names.app requestId
          (placing provider token key amount (uint.nat now)) }}
      (App (App (App (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"place"))
        (Val #w)) (Val #token)) (Val #key)) (Val #amount)) (Val #now))
    {{ (tenant : GoString) (isPlaced : Bool), RET (PairV #tenant #isPlaced);
        if isPlaced then
          ownWriter w (timed (uint.nat now)) ∗
          (app settings provider initial).remaining names.app requestId
            (.ask (Shop.chargeCall provider tenant key amount)
              (Shop.settleProcedure (uint.nat now) tenant key))
        else
          ∃ response : Response, ownWriter w response ∗ ⌜response.Valid⌝ ∗
            (app settings provider initial).remaining names.app requestId
              (.respond response) }} := by
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  unfold placing
  icases isServer_db settings provider initial names s $$ Hserver with ⟨#Happ, #Hcalls, #Hdb⟩
  wp_auto
  ipersist token
  ipersist key
  ipersist amount
  ipersist now
  ihave Hfound : (∃ (tenant placedAmount state : GoString) (found isPlaced : Bool),
      tenant_ptr ↦ tenant ∗ placedAmount_ptr ↦ placedAmount ∗ state_ptr ↦ state ∗
      found_ptr ↦ found ∗ isPlaced_ptr ↦ isPlaced : IProp GF)
    $$ [tenant placedAmount state found isPlaced]
  · iexists _, _, _, _, _
    iframe
  wp_apply wp_transact settings provider initial names s requestId
    (.place token key amount (uint.nat now)) _ _
    iprop(∃ (tenant placedAmount state : GoString) (found isPlaced : Bool),
      tenant_ptr ↦ tenant ∗ placedAmount_ptr ↦ placedAmount ∗ state_ptr ↦ state ∗
      found_ptr ↦ found ∗ isPlaced_ptr ↦ isPlaced)
    (fun result => iprop(∃ (tenant placedAmount state : GoString) (found isPlaced : Bool),
      tenant_ptr ↦ tenant ∗ placedAmount_ptr ↦ placedAmount ∗ state_ptr ↦ state ∗
      found_ptr ↦ found ∗ isPlaced_ptr ↦ isPlaced ∗
      ⌜result = if found then
        if isPlaced then Shop.placeResult tenant amount placedAmount state else .charge tenant
        else .refused⌝))
    (fun result => by
      iintro ⟨%tenant, %placedAmount, %state, %found, %isPlaced, tenant, placedAmount, state, found,
        isPlaced, -⟩
      iexists _, _, _, _, _
      iframe)
    $$ [$Hpkg $Hserver $Hleft $Hfound] as %committed Hout
  · iintro !> %t %Ψ !> ⟨⟨%tenant, %placedAmount, %state, %found, %isPlaced, tenant, placedAmount, state,
      found, isPlaced⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    rw [show (go!"amounts/" : GoString) = ascii "amounts/" from rfl,
      show (go!"states/" : GoString) = ascii "states/" from rfl]
    wp_apply wp_tenantOf settings provider initial names $$ [$Hdb $Hcalls $Happ $Ht]
      as %owner %txn ⟨Ht, %Hfinds⟩
    cases owner with
    | none =>
      simp only [Option.isSome_none, Option.getD_none]
      wp_auto
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro; exact Hfinds _ ⟨rfl, rfl⟩
      iexists _, _, _, false, _
      iframe
      ipureintro; rfl
    | some owner =>
      simp only [Option.isSome_some, Option.getD_some]
      wp_auto
      wp_apply kv.wp_GetOwn names (Shop.Stores settings) $$ [$Hdb $Hcalls $Happ $Ht] as %seen Ht
      cases Hseen : seen.join with
      | none =>
        simp only [Option.isSome_none, Option.getD_none]
        wp_auto
        rw [show (go!"placed" : GoString) = ascii "placed" from rfl]
        wp_apply kv.wp_Put $$ [$Ht] as Ht
        wp_apply kv.wp_Put $$ [$Ht] as Ht
        iapply HΨ $$ %true %_
        iframe Ht
        simp only [↓reduceIte]
        iexists _
        isplitr
        · ipureintro; exact Hfinds.commits_place key amount Hseen
        iexists _, _, _, true, false
        iframe
        ipureintro; rfl
      | some there =>
        simp only [Option.isSome_some, Option.getD_some]
        wp_auto
        wp_apply kv.wp_GetOwn names (Shop.Stores settings) $$ [$Hdb $Hcalls $Happ $Ht] as %text Ht
        iapply HΨ $$ %true %_
        iframe Ht
        simp only [↓reduceIte]
        iexists _
        isplitr
        · ipureintro; exact Hfinds.commits_placeAgain key amount Hseen
        iexists _, _, _, true, true
        iframe
        ipureintro; rfl
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    iapply HΦ $$ %(go!"") %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists (Shop.Result.unavailable.responseAt (uint.nat now))
    iframe
    ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h
  | true =>
  simp only [↓reduceIte]
  icases Hout with ⟨%result, Hleft, %tenant, %placedAmount, %state, %found, %isPlaced, tenant,
    placedAmount, state, found, isPlaced, %Hresult⟩
  subst Hresult
  cases found with
  | false =>
    wp_auto
    unfold timed
    wp_apply wp_forbid w [Shop.timeField (uint.nat now)] $$ [$Hw] as Hw
    iapply HΦ $$ %(go!"") %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists (Shop.Result.refused.responseAt (uint.nat now))
    iframe
    ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h
  | true =>
  cases isPlaced with
  | false =>
    wp_auto
    iapply HΦ $$ %tenant %true
    simp only [↓reduceIte]
    iframe
  | true =>
    simp only [↓reduceIte]
    wp_auto
    by_cases same : amount = placedAmount
    case neg =>
      rw [decide_false_of same, Shop.placeResult_conflict same]
      wp_auto
      wp_apply wp_ResponseWriter_WriteHeader w _ 409 (by omega) $$ [$Hw] as Hw
      wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
      iapply HΦ $$ %(go!"") %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexists (Shop.Result.conflict.responseAt (uint.nat now))
      iframe
      ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h
    subst same
    rw [decide_true_of rfl]
    wp_auto
    by_cases waits : state = ascii "placed"
    · rw [decide_true_of (show state = go!"placed" from waits), waits,
        Shop.placeResult_placed]
      wp_auto
      iapply HΦ $$ %tenant %true
      simp only [↓reduceIte]
      iframe
    · rw [decide_false_of (show ¬ state = go!"placed" from waits),
        Shop.placeResult_settled waits]
      wp_auto
      wp_apply wp_writeOutcome $$ [$Hw] as Hw
      iapply HΦ $$ %(go!"") %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases Shop.settledResult_cases (state) with ⟨outcome, isSettled⟩ | isNone
      · rw [isSettled]
        iexists ((Shop.Result.settled outcome).responseAt (uint.nat now))
        iframe
        ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h
      · rw [isNone]
        iexists (Shop.Result.unavailable.responseAt (uint.nat now))
        iframe
        ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h

/-! ## The routes -/

theorem wp_requireToken (w r : Loc) (request : Wandler.Request) :
    {{ (ownRequest r request ∗ ownWriter w .initial : IProp GF) }}
      (App (App (Val (@! requireToken)) (Val #w)) (Val #r))
    {{ RET (PairV #(Shop.tokenOf request) #(decide (Shop.tokenOf request ≠ [])));
        ownRequest r request ∗
        ownWriter w (if Shop.tokenOf request = [] then Shop.Result.refused.response
          else .initial) }} := by
  wp_start as ⟨Hr, Hw⟩
  wp_auto
  wp_apply wp_Request_Cookie $$ [$Hr] as Hr
  rw [show request.cookie go!"token" = Shop.tokenOf request from rfl]
  by_cases isEmpty : Shop.tokenOf request = []
  · rw [decide_true_of isEmpty, ite_eq_left isEmpty, decide_false_of (not_not_intro isEmpty),
      isEmpty]
    wp_auto
    unfold Response.initial
    wp_apply wp_forbid w [] $$ [$Hw] as Hw
    iapply HΦ
    iframe
  · rw [decide_false_of isEmpty, ite_eq_right isEmpty, decide_true_of isEmpty]
    wp_auto
    iapply HΦ
    iframe

theorem serveLogin_does (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop -∗
      isServer settings provider initial names s -∗
      (app settings provider initial).does names.app
        (methods (go.GoType.PointerType Server.ty) go!"serveLogin" #s)
        fun request values =>
          Shop.actOnce (.login (segmentOf values (ascii "user")) request.body ·) := by
  iintro #Hpkg #Hserver
  unfold App.does
  iintro !> %w %r %requestId %request %vs %values %Φ !> ⟨Hr, Hw, Hvalues, Hleft⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
  rw [show (Param.values values go!"user").headD [] = segmentOf values (ascii "user") from rfl]
  unfold ownRequest
  icases Hr with ⟨%fields, %addr, Hr, Hfields⟩
  wp_auto
  icases isServer_db settings provider initial names s $$ Hserver with ⟨#Happ, #Hcalls, #Hdb⟩
  unfold Shop.actOnce
  wp_apply wp_look settings provider initial names w requestId _
    $$ [$Hpkg $Hdb $Hcalls $Happ $Hw $Hleft] as %now ⟨%Hnow, Hw, Hleft⟩
  wp_apply wp_login settings provider initial names s w _ _ now Hnow
    $$ [$Hpkg $Hserver $Hw $Hleft] as %response Hanswer
  iapply HΦ $$ Hanswer

theorem serveLogout_does (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop -∗
      isServer settings provider initial names s -∗
      (app settings provider initial).does names.app
        (methods (go.GoType.PointerType Server.ty) go!"serveLogout" #s)
        fun request _ => Shop.withToken request fun token => Shop.actOnce (.logout token ·) := by
  iintro #Hpkg #Hserver
  unfold App.does
  iintro !> %w %r %requestId %request %vs %values %Φ !> ⟨Hr, Hw, Hvalues, Hleft⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_requireToken $$ [$Hr $Hw] as ⟨Hr, Hw⟩
  by_cases isEmpty : Shop.tokenOf request = []
  · simp only [Shop.withToken, isEmpty, ↓reduceIte, _root_.decide_true, Bool.not_true]
    wp_auto
    iapply HΦ $$ %Shop.Result.refused.response
    iframe
    ipureintro; decide
  · simp only [Shop.withToken, isEmpty, ↓reduceIte, _root_.decide_false, Bool.not_false]
    wp_auto
    icases isServer_db settings provider initial names s $$ Hserver with ⟨#Happ, #Hcalls, #Hdb⟩
    unfold Shop.actOnce
    wp_apply wp_look settings provider initial names w requestId _
      $$ [$Hpkg $Hdb $Hcalls $Happ $Hw $Hleft] as %now ⟨%Hnow, Hw, Hleft⟩
    wp_apply wp_logout $$ [$Hpkg $Hserver $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer

theorem serveRead_does (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop -∗
      isServer settings provider initial names s -∗
      (app settings provider initial).does names.app
        (methods (go.GoType.PointerType Server.ty) go!"serveRead" #s)
        fun request values => Shop.withToken request fun token =>
          let key := segmentOf values (ascii "key")
          if Shop.IsKey key then Shop.actOnce (.read token key ·) else .respond Shop.badRequest := by
  iintro #Hpkg #Hserver
  unfold App.does
  iintro !> %w %r %requestId %request %vs %values %Φ !> ⟨Hr, Hw, Hvalues, Hleft⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_requireToken $$ [$Hr $Hw] as ⟨Hr, Hw⟩
  by_cases isEmpty : Shop.tokenOf request = []
  · simp only [Shop.withToken, isEmpty, ↓reduceIte, _root_.decide_true, Bool.not_true]
    wp_auto
    iapply HΦ $$ %Shop.Result.refused.response
    iframe
    ipureintro; decide
  · simp only [Shop.withToken, isEmpty, ↓reduceIte, _root_.decide_false, Bool.not_false]
    wp_auto
    wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
    rw [show (Param.values values go!"key").headD [] = segmentOf values (ascii "key") from rfl]
    wp_apply wp_isKey
    by_cases isKey : Shop.IsKey (segmentOf values (ascii "key"))
    · rw [decide_true_of isKey, ite_eq_left isKey]
      wp_auto
      icases isServer_db settings provider initial names s $$ Hserver with ⟨#Happ, #Hcalls, #Hdb⟩
      unfold Shop.actOnce
      wp_apply wp_look settings provider initial names w requestId _
        $$ [$Hpkg $Hdb $Hcalls $Happ $Hw $Hleft] as %now ⟨%Hnow, Hw, Hleft⟩
      wp_apply wp_read $$ [$Hpkg $Hserver $Hw $Hleft] as %response Hanswer
      iapply HΦ $$ Hanswer
    · rw [decide_false_of isKey, ite_eq_right isKey]
      wp_auto
      wp_apply wp_reject $$ [$Hw] as Hw
      iapply HΦ $$ %Shop.badRequest
      iframe
      ipureintro; decide

/-- What is left after the call of the provider, by its answer. Without one, `ask` returns the empty
string, which the shop does not understand. -/
theorem settleProcedure_eq (now : Shop.Seconds) (tenant key : GoString) (answer : Option Bytes) :
    Shop.settleProcedure now tenant key answer =
      if answer.getD [] = ascii "paid\n" then Shop.answer now (.settle tenant key .paid)
      else if answer.getD [] = ascii "declined\n" then Shop.answer now (.settle tenant key .declined)
      else .respond ((Shop.Result.charge tenant).responseAt now) := by
  cases answer with
  | none => rfl
  | some answer =>
    unfold Shop.settleProcedure Shop.outcomeOf
    rw [Option.bind_some, Option.getD_some,
      show Shop.Outcome.paid.line = ascii "paid\n" from rfl,
      show Shop.Outcome.declined.line = ascii "declined\n" from rfl]
    by_cases isPaid : answer = ascii "paid\n"
    · rw [ite_eq_left isPaid, ite_eq_left isPaid]
    rw [ite_eq_right isPaid, ite_eq_right isPaid]
    by_cases isDeclined : answer = ascii "declined\n"
    · rw [ite_eq_left isDeclined, ite_eq_left isDeclined]
    · rw [ite_eq_right isDeclined, ite_eq_right isDeclined]

theorem serveOrder_does (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop -∗
      isServer settings provider initial names s -∗
      (app settings provider initial).does names.app
        (methods (go.GoType.PointerType Server.ty) go!"serveOrder" #s)
        fun request values => Shop.withToken request fun token =>
          let key := segmentOf values (ascii "key")
          if Shop.IsKey key ∧ Shop.IsAmount request.body
          then Shop.placeProcedure provider token key request.body
          else .respond Shop.badRequest := by
  iintro #Hpkg #Hserver
  unfold App.does
  iintro !> %w %r %requestId %request %vs %values %Φ !> ⟨Hr, Hw, Hvalues, Hleft⟩ HΦ
  icases isServer_provider settings provider initial names s $$ Hserver
    with ⟨%server, #Hs, %Hprovider⟩
  iStructNamed Hs
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_requireToken $$ [$Hr $Hw] as ⟨Hr, Hw⟩
  by_cases isEmpty : Shop.tokenOf request = []
  · simp only [Shop.withToken, isEmpty, ↓reduceIte, _root_.decide_true, Bool.not_true]
    wp_auto
    iapply HΦ $$ %Shop.Result.refused.response
    iframe
    ipureintro; decide
  simp only [Shop.withToken, isEmpty, ↓reduceIte, _root_.decide_false, Bool.not_false]
  wp_auto
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
  rw [show (Param.values values go!"key").headD [] = segmentOf values (ascii "key") from rfl]
  generalize segmentOf values (ascii "key") = key
  unfold ownRequest
  icases Hr with ⟨%fields, %addr, Hr, Hfields⟩
  wp_auto
  wp_apply wp_isKey
  by_cases isKey : Shop.IsKey key
  case neg =>
    rw [decide_false_of isKey, ite_eq_right (fun h => isKey h.1)]
    wp_auto
    wp_apply wp_reject $$ [$Hw] as Hw
    iapply HΦ $$ %Shop.badRequest
    iframe
    ipureintro; decide
  rw [decide_true_of isKey]
  wp_auto
  wp_apply wp_isAmount
  by_cases isAmount : Shop.IsAmount request.body
  case neg =>
    rw [decide_false_of isAmount, ite_eq_right (fun h => isAmount h.2)]
    wp_auto
    wp_apply wp_reject $$ [$Hw] as Hw
    iapply HΦ $$ %Shop.badRequest
    iframe
    ipureintro; decide
  rw [decide_true_of isAmount, ite_eq_left ⟨isKey, isAmount⟩]
  wp_auto
  icases isServer_db settings provider initial names s $$ Hserver with ⟨#Happ, #Hcalls, #Hdb⟩
  rw [show Shop.placeProcedure provider (Shop.tokenOf request) key request.body =
    Shop.atTime (placing provider (Shop.tokenOf request) key request.body) from rfl]
  wp_apply wp_look settings provider initial names w requestId _
    $$ [$Hpkg $Hdb $Hcalls $Happ $Hw $Hleft] as %now ⟨%Hnow, Hw, Hleft⟩
  wp_apply wp_place $$ [$Hpkg $Hserver $Hw $Hleft] as %tenant %isPlaced Hplaced
  cases isPlaced with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hplaced with ⟨%response, Hanswer⟩
    wp_auto
    iapply HΦ $$ Hanswer
  | true =>
  simp only [↓reduceIte]
  icases Hplaced with ⟨Hw, Hleft⟩
  wp_auto
  rw [Hprovider, show Shop.chargeCall provider tenant key request.body = ⟨provider,
    go!"charge " ++ tenant ++ go!" " ++ key ++ go!" " ++ request.body ++ go!"\n"⟩ from rfl]
  wp_apply wp_ask (initial := initial) (step := Shop.Step settings)
    (procedure := routedProcedure (Shop.routes provider)) names requestId provider _
    (Shop.settleProcedure (uint.nat now) tenant key)
    $$ [$Hpkg $Hcalls $Happ $Hleft] as %answer Hleft
  rw [settleProcedure_eq]
  generalize answer.getD [] = answer
  by_cases isPaid : answer = ascii "paid\n"
  · rw [ite_eq_left isPaid, decide_true_of (show answer = go!"paid\n" from isPaid)]
    wp_auto
    rw [show (go!"paid" : GoString) = Shop.Outcome.paid.text from rfl]
    wp_apply wp_settle settings provider initial names s w _ tenant key .paid
      $$ [$Hpkg $Hserver $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer
  rw [ite_eq_right isPaid, decide_false_of (show ¬ answer = go!"paid\n" from isPaid)]
  wp_auto
  by_cases isDeclined : answer = ascii "declined\n"
  · rw [ite_eq_left isDeclined, decide_true_of (show answer = go!"declined\n" from isDeclined)]
    wp_auto
    rw [show (go!"declined" : GoString) = Shop.Outcome.declined.text from rfl]
    wp_apply wp_settle settings provider initial names s w _ tenant key .declined
      $$ [$Hpkg $Hserver $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer
  rw [ite_eq_right isDeclined,
    decide_false_of (show ¬ answer = go!"declined\n" from isDeclined)]
  wp_auto
  wp_apply wp_ResponseWriter_WriteHeader w _ 202 (by omega) $$ [$Hw] as Hw
  wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
  iapply HΦ $$ %((Shop.Result.charge tenant).responseAt (uint.nat now))
  iframe
  ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h

/-- `serveHealth` answers 200 or 503, as `Serving` says. The model allows both. -/
theorem serveHealth_does (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop -∗
      isServer settings provider initial names s -∗
      (app settings provider initial).does names.app
        (methods (go.GoType.PointerType Server.ty) go!"serveHealth" #s)
        fun _ _ => Shop.actOnce fun _ => .health := by
  iintro #Hpkg #Hserver
  unfold App.does isServer
  iNamed Hserver
  iStructNamed Hs
  iintro !> %w %r %requestId %request %vs %values %Φ !> ⟨Hr, Hw, Hvalues, Hleft⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  unfold Shop.actOnce
  wp_apply wp_look settings provider initial names w requestId _
    $$ [$Hpkg $Hdb $Hcalls $Happ $Hw $Hleft] as %now ⟨%Hnow, Hw, Hleft⟩
  wp_apply wandler.wp_Health_Serving $$ [$Hhealth] as %serving _
  cases serving with
  | false =>
    wp_auto
    unfold Shop.answer Shop.act
    iapply wp_fupd
    wp_apply wp_unavailable $$ [$Hw] as Hw
    imod App.refuseOwn names (Shop.Stores settings) requestId _ _ .unavailable
      (fun _ => .unavailable) $$ Hdb Hcalls Happ Hleft with Hleft
    imodintro
    iapply HΦ $$ %(Shop.Result.unavailable.responseAt (uint.nat now))
    iframe
    ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h
  | true =>
    wp_auto
    unfold Shop.answer Shop.act
    iapply wp_fupd
    wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
    imod App.refuseOwn names (Shop.Stores settings) requestId _ _ .healthy
      (fun _ => .health) $$ Hdb Hcalls Happ Hleft with Hleft
    imodintro
    iapply HΦ $$ %(Shop.Result.healthy.responseAt (uint.nat now))
    iframe
    ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h

/-! ## The server -/

/-- Each function does what the model says of its route. -/
theorem serverRoutes_do (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop -∗
      isServer settings provider initial names s -∗
      [∗list] route ∈ serverRoutes (GF := GF) provider s,
        (app settings provider initial).does names.app route.handler.1 route.handler.2 := by
  iintro #Hpkg #Hserver
  unfold serverRoutes Shop.routes
  simp only [List.zipWith, Route.map]
  iapply BigSepL.bigSepL_cons.2
  isplitl []
  · iapply serveLogin_does settings provider initial names s $$ Hpkg Hserver
  iapply BigSepL.bigSepL_cons.2
  isplitl []
  · iapply serveLogout_does settings provider initial names s $$ Hpkg Hserver
  iapply BigSepL.bigSepL_cons.2
  isplitl []
  · iapply serveOrder_does settings provider initial names s $$ Hpkg Hserver
  iapply BigSepL.bigSepL_cons.2
  isplitl []
  · iapply serveRead_does settings provider initial names s $$ Hpkg Hserver
  iapply BigSepL.bigSepL_cons.2
  isplitl []
  · iapply serveHealth_does settings provider initial names s $$ Hpkg Hserver
  iapply BigSepL.bigSepL_nil.2
  iempintro

theorem wp_ServeHTTP (s w r : Loc) (request : Wandler.Request) :
    ∀ requestId : ReqId,
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop ∗
        isServer settings provider initial names s ∗ ownRequest r request ∗ ownWriter w .initial ∗
        (app settings provider initial).remaining names.app requestId
          (routedProcedure (Shop.routes provider) request) }}
      (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"ServeHTTP")) (Val #w)) (Val #r))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        (app settings provider initial).remaining names.app requestId (.respond response) }} := by
  intro requestId
  wp_start as ⟨#Hserver, Hr, Hw, Hleft⟩
  ihave #Hroutes := serverRoutes_do settings provider initial names s $$ Hpkg Hserver
  unfold isServer
  iNamed Hserver
  ihave #Hhandler := (app settings provider initial).mux_isHandler names.app server.mux'
    (serverRoutes provider s) rfl
    $$ Hmux Hroutes
  iStructNamed Hs
  wp_auto
  unfold isHandler
  rw [show (Contract.ofApp (GF := GF) (app settings provider initial) names.app).pre =
      fun requestId request => (app settings provider initial).remaining names.app requestId
        (routedProcedure (Shop.routes provider) request) from rfl,
    show (Contract.ofApp (GF := GF) (app settings provider initial) names.app).post =
      fun requestId _ response =>
        (app settings provider initial).remaining names.app requestId (.respond response) from rfl]
  wp_apply Hhandler $$ [$Hr $Hw $Hleft] as %response Hanswer
  iapply HΦ $$ Hanswer

/-- `New` makes a server for a database that holds the state of the model. Its provider is the
server to which the model makes its calls. -/
theorem wp_New (lifetime : w64) (newToken stop : GoFunc) (health : Loc)
    (Hlifetime : uint.nat lifetime = settings.lifetime ∧ settings.lifetime < 2 ^ 63) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop ∗
        examples.docs.isTokenSource newToken ∗ isStop stop ∗ wandler.isHealth health ∗
        (app settings provider initial).isApp names.app ∗ callsInv Shop.State names ∗
        inDatabase settings provider initial names }}
      (App (App (App (App (App (Val (@! New)) (Val #(provider : GoString))) (Val #lifetime))
        (Val #newToken)) (Val #stop)) (Val #health))
    {{ (s : Loc), RET #s; isServer settings provider initial names s }} := by
  wp_start as ⟨#HnewToken, #Hstop, #Hhealth, #Happ, #Hcalls, #Hdb⟩
  wp_auto
  iapply wp_fupd
  wp_apply wandler.wp_NewMux as %m Hmux
  irename «$r0» => Hs
  generalize «$r0_ptr» = server at *
  wp_apply wandler.wp_Mux_Handle m _ go!"/login/{user}"
    ⟨go!"POST", [.constant go!"login", .named go!"user"],
      methods (go.GoType.PointerType Server.ty) go!"serveLogin" #server⟩
    rfl (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  wp_apply wandler.wp_Mux_Handle m _ go!"/logout" ⟨go!"POST", [.constant go!"logout"],
    methods (go.GoType.PointerType Server.ty) go!"serveLogout" #server⟩
    rfl (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  wp_apply wandler.wp_Mux_Handle m _ go!"/orders/{key}"
    ⟨go!"PUT", [.constant go!"orders", .named go!"key"],
      methods (go.GoType.PointerType Server.ty) go!"serveOrder" #server⟩
    rfl (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  wp_apply wandler.wp_Mux_Handle m _ go!"/orders/{key}"
    ⟨go!"GET", [.constant go!"orders", .named go!"key"],
      methods (go.GoType.PointerType Server.ty) go!"serveRead" #server⟩
    rfl (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  wp_apply wandler.wp_Mux_Handle m _ go!"/healthz" ⟨go!"GET", [.constant go!"healthz"],
    methods (go.GoType.PointerType Server.ty) go!"serveHealth" #server⟩
    rfl (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  have fold {routes : List (Route GoFunc)}
      (h : routes = (serverRoutes (GF := GF) provider server).map (Route.map (·.1))) :
      wandler.ownMux (GF := GF) m routes ⊢
        wandler.ownMux m ((serverRoutes (GF := GF) provider server).map (Route.map (·.1))) :=
    h ▸ .rfl
  ihave Hmux : wandler.ownMux m ((serverRoutes (GF := GF) provider server).map (Route.map (·.1)))
    $$ [Hmux]
  · iapply fold ?_ $$ Hmux
    rfl
  imod wandler.ownMux_isMux $$ Hmux with #Hmux
  ipersist Hs
  imodintro
  iapply HΦ
  unfold isServer
  iexists _
  iframe #
  ipureintro; exact ⟨rfl, Hlifetime⟩

/-- The server is a handler for the contract of the model. -/
theorem isServer_isHandler (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop -∗
      isServer settings provider initial names s -∗
      isHandler (Contract.ofApp (app settings provider initial) names.app).pre
        (Contract.ofApp (app settings provider initial) names.app).post
        (interface.mk (go.PointerType Server.ty) #s) := by
  iintro #Hpkg #Hserver
  unfold isHandler
  rw [show (Contract.ofApp (GF := GF) (app settings provider initial) names.app).pre =
      fun requestId request => (app settings provider initial).remaining names.app requestId
        (routedProcedure (Shop.routes provider) request) from rfl,
    show (Contract.ofApp (GF := GF) (app settings provider initial) names.app).post =
      fun requestId _ response =>
        (app settings provider initial).remaining names.app requestId (.respond response) from rfl]
  iintro !> %w %r %requestId %request %Φ !> ⟨Hr, Hw, Hleft⟩ HΦ
  wp_apply wp_ServeHTTP settings provider initial names s w r request requestId
    $$ [$Hpkg $Hserver $Hr $Hw $Hleft] as %response Hanswer
  iapply HΦ $$ Hanswer

end proof

end github_com.iasakura.wandler.examples.shop

end Perennial
