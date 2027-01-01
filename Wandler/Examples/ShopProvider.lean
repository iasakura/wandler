/-
How the shop asks the payment provider: the methods of `Provider` in examples/shop/provider.go follow
`Shop.chargeRequest` and `Shop.outcomeOf` of the model.

`wp_Provider_ask` has the whole call in one step, `Shop.chargeProcedure`, by `wandler.wp_AskAs`
(`Wandler/Proof/HttpClient.lean`). It is for an `Actor`, a request or a job.
-/
module

public import Wandler.Examples.ShopProof
public import Wandler.Proof.HttpClient
public import Wandler.Proof.Json.Access
public import Wandler.Proof.Json.Parse
public import Wandler.Service.Asker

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

theorem wp_Provider_question (p : Provider) (provider : Shop.Provider) (isProvider : p.Is provider)
    (tenant key amount : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop }}
      (App (App (App (Val (p @!! Provider.ty @!! go!"question")) (Val #tenant)) (Val #key))
        (Val #amount))
    {{ (r : Loc), RET #r;
        ownRequest r { Shop.chargeRequest provider tenant key amount with proto := go!"" } }} := by
  wp_start
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fields ⟨Hfields, -⟩
  have both (first second : github_com.iasakura.wandler.Field) :
      [first, zero_val github_com.iasakura.wandler.Field].set (sint.nat (W64 (0 + 1))) second =
        [first, second] := rfl
  rw [both]
  wp_auto
  iapply HΦ
  unfold ownRequest
  iexists _, go!""
  rw [show Shop.chargeRequest provider tenant key amount =
      Wandler.Request.mk go!"PUT" (go!"/charges/" ++ tenant ++ go!"/" ++ key)
        [⟨go!"authorization", go!"Bearer " ++ p.Key'⟩, ⟨go!"content-type", go!"application/json"⟩]
        (go!"{\"amount\":\"" ++ amount ++ go!"\"}")
        (Shop.chargeRequest provider tenant key amount).proto by rw [isProvider.2]; rfl,
    show List.map Wandler.Field.toGo
        [⟨go!"authorization", go!"Bearer " ++ p.Key'⟩, ⟨go!"content-type", go!"application/json"⟩] =
      [github_com.iasakura.wandler.Field.mk go!"authorization" (go!"Bearer " ++ p.Key'),
        github_com.iasakura.wandler.Field.mk go!"content-type" go!"application/json"] from rfl]
  iframe

/-- What the Go code says for an outcome, or for none. -/
def outcomeText : Option Shop.Outcome → GoString
  | some outcome => outcome.text
  | none => go!""

theorem wp_outcomeOf (response : Response) (status : response.status = 200 ∨ response.status = 201) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop }}
      (App (Val (@! outcomeOf)) (Val #(response.body : GoString)))
    {{ RET #(outcomeText (Shop.outcomeOf response)); (True : IProp GF) }} := by
  wp_start
  wp_auto
  have unread (notOutcome : Shop.outcomeOf response = none) :
      outcomeText (Shop.outcomeOf response) = go!"" := by
    rw [notOutcome]; rfl
  wp_apply json.wp_Parse as %v %ok Hv
  cases parsed : Wandler.Json.parse 128 response.body with
  | none =>
    dsimp only
    icases Hv with %notOk
    subst notOk
    wp_auto
    rw [unread (by simp [Shop.outcomeOf, parsed])]
    iapply HΦ
    ipureintro; trivial
  | some answer =>
  dsimp only
  icases Hv with ⟨%isOk, #Hv⟩
  subst isOk
  wp_auto
  wp_apply json.wp_Value_AsObject $$ [$Hv] as %s %isObject Hobject
  have isNone (differs : ∀ outcome : Shop.Outcome, answer ≠ outcome.json) :
      Shop.outcomeOf response = none := by
    simp [Shop.outcomeOf, parsed, differs .paid, differs .declined]
  cases isObject with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hobject with %notObject
    wp_auto
    rw [unread (isNone fun outcome same => by subst same; cases notObject)]
    iapply HΦ
    ipureintro; trivial
  | true =>
  simp only [↓reduceIte]
  icases Hobject with ⟨%vs, %members, %isObject, #Hs, #Hmembers⟩
  subst isObject
  wp_auto
  ihave %sameLength := json.areMembers_length members vs $$ Hmembers
  ihave %Hlen := ownSlice_len $$ Hs
  have isNone (differs : ∀ outcome : Shop.Outcome, members ≠ [(ascii "state", .string outcome.text)]) :
      outcomeText (Shop.outcomeOf response) = go!"" :=
    unread (isNone fun outcome same => differs outcome (by cases same; rfl))
  by_cases one : members.length = 1
  rotate_left
  · rw [decide_false_of (show ¬ s.len = W64 1 by word)]
    wp_auto
    rw [isNone fun outcome same => one (by rw [same]; rfl)]
    iapply HΦ
    ipureintro; trivial
  obtain ⟨⟨name, value⟩, rfl⟩ := List.length_eq_one_iff.1 one
  have length : sint.nat s.len = 1 := by rw [← Hlen.1, sameLength]; rfl
  rw [decide_true_of (show s.len = W64 1 by word)]
  wp_auto
  rw [json.areMembers]
  icases Hmembers with ⟨%w, %rest, %isCons, #Hw, #Hrest⟩
  rw [json.areMembers]
  icases Hrest with %noRest
  subst noRest
  subst isCons
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index s _ _ DFrac.discard (json.Member.mk name w) (by word) $$ []
  · iframe Hs
    ipureintro; rfl
  iintro -
  wp_auto
  by_cases isState : name = go!"state"
  rotate_left
  · rw [decide_false_of isState]
    wp_auto
    rw [isNone fun outcome same => isState (by cases same; decide)]
    iapply HΦ
    ipureintro; trivial
  subst isState
  rw [decide_true_of rfl]
  wp_auto
  wp_apply json.wp_Value_AsString $$ [$Hw] as %state %isString %Hstate
  cases isString with
  | false =>
    wp_auto
    rw [isNone fun outcome same => by cases same; cases Hstate]
    iapply HΦ
    ipureintro; trivial
  | true =>
  have isText : value = .string state := by
    cases value <;> cases Hstate
    rfl
  subst isText
  have understood (outcome : Shop.Outcome) (is : state = outcome.text) :
      outcomeText (Shop.outcomeOf response) = state := by
    subst is
    have differ : Shop.Outcome.declined.json ≠ Shop.Outcome.paid.json := by decide
    have same : Json.object [(go!"state", .string outcome.text)] = outcome.json := rfl
    rw [same] at parsed
    unfold outcomeText Shop.outcomeOf
    rw [ite_eq_left status, parsed]
    cases outcome with
    | paid => rfl
    | declined => simp [differ]
  wp_auto
  by_cases isPaid : state = go!"paid"
  · rw [decide_true_of isPaid]
    wp_auto
    rw [understood .paid isPaid]
    iapply HΦ
    ipureintro; trivial
  rw [decide_false_of isPaid]
  wp_auto
  by_cases isDeclined : state = go!"declined"
  · rw [decide_true_of isDeclined]
    wp_auto
    rw [understood .declined isDeclined]
    iapply HΦ
    ipureintro; trivial
  rw [decide_false_of isDeclined]
  wp_auto
  rw [isNone fun outcome same => by
    cases outcome with
    | paid => cases same; exact isPaid rfl
    | declined => cases same; exact isDeclined rfl]
  iapply HΦ
  ipureintro; trivial

/-! ## The call -/

variable (settings : Shop.Settings) (provider : Shop.Provider) (initial : Shop.State) (names : JobNames)

/-- `ask` has an order charged, for a request or a job, and returns what the provider has said. What is left
is to settle the order with it, if it is something, and to go on. -/
theorem wp_Provider_ask (p : Provider) (isProvider : p.Is provider) (actor : Actor)
    (tenant key amount : GoString) (next : Shop.Result → Shop.ShopProcedure) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop ∗
        (app settings provider initial).isApp names.calls.app ∗ callsMade names ∗
        inDatabase settings provider initial names ∗
        left settings provider initial names actor
          (Shop.chargeProcedure provider tenant key amount next) }}
      (App (App (App (Val (p @!! Provider.ty @!! go!"ask")) (Val #tenant)) (Val #key))
        (Val #amount))
    {{ (said : Option Shop.Outcome), RET #(outcomeText said);
        left settings provider initial names actor
          (match said with
            | some outcome => Shop.act (.settle tenant key outcome) next
            | none => next (.charge tenant)) }} := by
  wp_start as ⟨#Happ, #Hcalls, #Hdb, Hleft⟩
  wp_auto
  wp_apply wp_Provider_question p provider isProvider $$ [$Hpkg] as %r Hr
  unfold Shop.chargeProcedure
  ihave #Hasks := App.mayAsk_actor names (Shop.Stores settings) actor $$ Hdb Hcalls Happ
  rw [isProvider.1]
  wp_apply wandler.wp_AskAs (State := WithJobs Shop.State Shop.OrderJob (CallResult Shop.Result))
    names.calls _ provider.address r (Shop.chargeRequest provider tenant key amount) go!"" _
    (Shop.settleProcedure tenant key next) $$ [$Hasks $Hr $Hleft] as %answer %ok ⟨-, Hanswer⟩
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    rw [show (go!"" : GoString) = outcomeText none from rfl]
    iapply HΦ
    rw [show Shop.settleProcedure tenant key next none = next (.charge tenant) from rfl]
    iexact Hanswer
  | true =>
  simp only [↓reduceIte]
  icases Hanswer with ⟨%response, Hv, Hleft⟩
  unfold ownAnswer
  icases Hv with ⟨%fields, Hv, -, %small⟩
  wp_auto
  by_cases status : response.status = 200 ∨ response.status = 201
  rotate_left
  · obtain ⟨not200, not201⟩ := not_or.1 status
    rw [decide_false_of (show ¬ W64 (response.status : Int) = W64 200 by word)]
    wp_auto
    rw [decide_false_of (show ¬ W64 (response.status : Int) = W64 201 by word)]
    wp_auto
    rw [show (go!"" : GoString) = outcomeText none from rfl]
    iapply HΦ
    rw [show Shop.settleProcedure tenant key next (some response) = next (.charge tenant) by
      simp [Shop.settleProcedure, Shop.outcomeOf, status]]
    iexact Hleft
  have settle : Shop.settleProcedure tenant key next (some response) =
      match Shop.outcomeOf response with
      | some outcome => Shop.act (.settle tenant key outcome) next
      | none => next (.charge tenant) := rfl
  by_cases is200 : response.status = 200
  · rw [decide_true_of (show W64 (response.status : Int) = W64 200 by rw [is200]; rfl)]
    wp_auto
    wp_apply wp_outcomeOf response status $$ [$Hpkg]
    iapply HΦ
    rw [settle]
    iexact Hleft
  rw [decide_false_of (show ¬ W64 (response.status : Int) = W64 200 by word)]
  wp_auto
  rw [decide_true_of (show W64 (response.status : Int) = W64 201 by
    rw [status.resolve_left is200]; rfl)]
  wp_auto
  wp_apply wp_outcomeOf response status $$ [$Hpkg]
  iapply HΦ
  rw [settle]
  iexact Hleft

end proof

end github_com.iasakura.wandler.examples.shop

end Perennial
