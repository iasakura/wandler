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
  wp_apply github_com.iasakura.wandler.wp_PercentEncode
  wp_apply github_com.iasakura.wandler.wp_PercentEncode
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
  have target : encodePath [ascii "charges", tenant, key] =
      go!"/charges/" ++ percentEncode tenant ++ go!"/" ++ percentEncode key := by
    have charges : Byte.slash :: percentEncode (ascii "charges") ++ [Byte.slash] = go!"/charges/" := by
      decide
    rw [← charges, show go!"/" = [Byte.slash] from rfl]
    simp [encodePath]
  rw [show Shop.chargeRequest provider tenant key amount =
      Wandler.Request.mk go!"PUT" (go!"/charges/" ++ percentEncode tenant ++ go!"/" ++ percentEncode key)
        [⟨go!"authorization", go!"Bearer " ++ p.Key'⟩, ⟨go!"content-type", go!"application/json"⟩]
        (go!"{\"amount\":\"" ++ amount ++ go!"\"}")
        (Shop.chargeRequest provider tenant key amount).proto by rw [isProvider.2, ← target]; rfl,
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
  wp_apply json.wp_Parse as %v %ok Hv
  cases parsed : Wandler.Json.parse 128 response.body with
  | none =>
    dsimp only
    icases Hv with %notOk
    subst notOk
    wp_auto
    rw [show outcomeText (Shop.outcomeOf response) = go!"" by simp [Shop.outcomeOf, parsed, outcomeText]]
    iapply HΦ
    ipureintro; trivial
  | some answer =>
  dsimp only
  icases Hv with ⟨%isOk, #Hv⟩
  subst isOk
  wp_auto
  wp_apply json.wp_Value_Get $$ [$Hv] as %member #Hmember
  wp_apply json.wp_Value_AsString $$ [$Hmember] as %state %isString %Hstate
  have found : ((Wandler.Json.parse 128 response.body).bind (·.lookup (ascii "state"))).bind
      Wandler.Json.string? = if isString then some state else none := by
    rw [← Hstate, parsed, Option.bind_some, Wandler.Json.get,
      show go!"state" = ascii "state" by decide]
    cases answer.lookup (ascii "state") <;> rfl
  have says : Shop.outcomeOf response = match (if isString then some state else none) with
      | some state =>
        if state = Shop.Outcome.paid.text then some Shop.Outcome.paid
        else if state = Shop.Outcome.declined.text then some .declined
        else none
      | none => none := by
    unfold Shop.outcomeOf
    rw [ite_eq_left status, found]
    cases isString <;> rfl
  cases isString with
  | false =>
    wp_auto
    rw [show outcomeText (Shop.outcomeOf response) = go!"" by rw [says]; rfl]
    iapply HΦ
    ipureintro; trivial
  | true =>
  simp only [↓reduceIte] at says
  wp_auto
  by_cases isPaid : state = go!"paid"
  · subst isPaid
    rw [decide_true_of rfl]
    wp_auto
    rw [show outcomeText (Shop.outcomeOf response) = go!"paid" by
      rw [says, ite_eq_left (show go!"paid" = Shop.Outcome.paid.text from rfl)]; rfl]
    iapply HΦ
    ipureintro; trivial
  rw [ite_eq_right (show ¬ state = Shop.Outcome.paid.text from isPaid)] at says
  rw [decide_false_of isPaid]
  wp_auto
  by_cases isDeclined : state = go!"declined"
  · subst isDeclined
    rw [decide_true_of rfl]
    wp_auto
    rw [show outcomeText (Shop.outcomeOf response) = go!"declined" by
      rw [says, ite_eq_left (show go!"declined" = Shop.Outcome.declined.text from rfl)]; rfl]
    iapply HΦ
    ipureintro; trivial
  rw [ite_eq_right (show ¬ state = Shop.Outcome.declined.text from isDeclined)] at says
  rw [decide_false_of isDeclined]
  wp_auto
  rw [show outcomeText (Shop.outcomeOf response) = go!"" by rw [says]; rfl]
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
