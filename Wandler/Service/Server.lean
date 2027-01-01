/-
What the theorems about the executions of a service use of the framework.

`HttpServer` (`Wandler/App/Server.lean`) has what the theorems about executions use of `Serve` and
of `ServeAll`. For a model that calls other servers, these theorems say more: the HTTP history and
the connections that the program opened come from one run of the model
(`App.ProducesWithCalls`). `CallsServer` is `HttpServer` with this fact too, next to
`HttpServer.good`. `CallsServer.http1` is the one of `Serve`, and `CallsServer.all` that of
`ServeAll`.
-/
module

public import Wandler.App.ServerAll
public import Wandler.Dial.CallsAdequacy

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt dialExt]
variable [GoGlobalContext]
variable {GF : BundledGFunctors}
variable {State Action Result : Type} [Pos.Countable State] [Pos.Countable Result]

/-- A kind of server for the model `App.withCalls initial step procedure`, which calls other
servers: `HttpServer`, and what its invariant is for when the model has calls. -/
structure CallsServer (GF : BundledGFunctors) (initial : State)
    (step : State → Action → Result → State → Prop)
    (procedure : Request → Procedure (CallAction Action) (CallResult Result))
    (environment : WithCalls State → WithCalls State → Prop := fun _ _ => False)
    extends HttpServer GF (App.withCalls initial step procedure environment) where
  /-- At any moment, the HTTP history computed from the network's record is well-formed, and it and
  the record of the connections that the program opened are those of one run of the model. -/
  callsGood : ∀ [HeapGS .hasLC GF] (names : CallNames) (networkHistory : List NetEvent)
      (dialed : List DialEvent),
    ⊢ invariant names.app -∗ (App.withCalls initial step procedure environment).isApp names.app -∗
      callsInv State names -∗
      tcpHalf (extGlobalGS tcpExt) networkHistory -∗
      dialHalf (extGlobalGS dialExt) dialed ={⊤, ∅}=∗
      ⌜Wf (history networkHistory) ∧
        (App.withCalls initial step procedure environment).ProducesWithCalls WithCalls.calls
          (history networkHistory) (exchanges dialed)⌝

variable {initial : State} {step : State → Action → Result → State → Prop}
  {procedure : Request → Procedure (CallAction Action) (CallResult Result)}
  {environment : WithCalls State → WithCalls State → Prop}

/-- What the contract of a model with calls holds of a history on the wire, with the record of the
connections that the program opened: both are of one run of the model. Both versions of the
framework's invariant hold this. -/
theorem App.calls_produces [hG : HeapGS .hasLC GF] (names : CallNames) (history : List Event)
    (dialed : List DialEvent) :
    ⊢ (App.withCalls initial step procedure environment).isApp (GF := GF) names.app -∗
      callsInv State names -∗
      dialHalf (extGlobalGS dialExt) dialed -∗
      ▷ (∃ answers,
          (Contract.ofApp
            (App.withCalls initial step procedure environment) names.app).inv answers ∗
          ⌜wire answers = history⌝) ={⊤ ∖ ↑httpN, ∅}=∗
      ⌜(App.withCalls initial step procedure environment).ProducesWithCalls WithCalls.calls history
        (exchanges dialed)⌝ := by
  iintro #Happ #Hcalls Hdial ⟨%answers, Hanswers, >%Hwire⟩
  rw [ofApp_inv]
  icases Hanswers with ⟨>Hh, -⟩
  unfold App.isApp callsInv
  imod inv_acc (E := ⊤ ∖ ↑httpN) (N := appN) appN_sub $$ Happ with ⟨>Hbody, -⟩
  imod inv_acc (E := (⊤ ∖ ↑httpN) ∖ ↑appN) (N := callN) callN_sub $$ Hcalls with ⟨>Hmade, -⟩
  unfold App.body callsBody
  icases Hbody with ⟨%H, %stream, %state, %log, Hh', -, Hstate, -, ⟨%trace, %Hrun, %HT, -⟩, -⟩
  icases Hmade with ⟨%value, %calls, %dialed', %unfinished, Hdial', Hstate', -, -, %agree⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hh Hh' with %Heq
  subst Heq
  icases ghostVar_agree _ _ _ _ _ $$ Hstate Hstate' with %Heq
  subst Heq
  icases dialHalf_agree _ _ _ $$ Hdial Hdial' with %Heq
  subst Heq
  iapply fupd_mask_intro_discard Std.LawfulSet.empty_subset
  ipureintro
  exact ⟨trace, _, _, Hrun, by rw [HT]; exact Hwire, agree.carried⟩

/-- `App.calls_good`, for the invariant that `ServeAll` keeps. -/
theorem App.calls_good_all [hG : HeapGS .hasLC GF] (names : CallNames) (limits : Limits)
    (networkHistory : List NetEvent) (dialed : List DialEvent) :
    ⊢ httpInvAll (GF := GF) limits
        (Contract.ofApp (App.withCalls initial step procedure environment) names.app).onWire -∗
      (App.withCalls initial step procedure environment).isApp names.app -∗ callsInv State names -∗
      tcpHalf (extGlobalGS tcpExt) networkHistory -∗
      dialHalf (extGlobalGS dialExt) dialed ={⊤, ∅}=∗
      ⌜Wf (historyOf limits H2.hpack networkHistory) ∧
        (App.withCalls initial step procedure environment).ProducesWithCalls WithCalls.calls
          (historyOf limits H2.hpack networkHistory) (exchanges dialed)⌝ := by
  iintro #Hinv #Happ #Hcalls Hnet Hdial
  iapply httpInvAll_good limits _ (fun history =>
    (App.withCalls initial step procedure environment).ProducesWithCalls WithCalls.calls history
      (exchanges dialed)) ∅ networkHistory $$ Hinv [Hdial] Hnet
  rw [Contract.onWire_inv]
  iapply App.calls_produces names $$ Happ Hcalls Hdial

variable (initial step procedure)

/-- The server of `Serve`, whose connections speak HTTP/1.1, for a model that calls other
servers. -/
def CallsServer.http1 (limits : Limits)
    (environment : WithCalls State → WithCalls State → Prop := fun _ _ => False) :
    CallsServer GF initial step procedure environment where
  toHttpServer := HttpServer.http1 (App.withCalls initial step procedure environment) limits
  callsGood names networkHistory dialed := App.calls_good names limits networkHistory dialed

/-- The server of `ServeAll`, each of whose connections speaks HTTP/1.1 or HTTP/2, for a model that
calls other servers. -/
def CallsServer.all (limits : Limits)
    (environment : WithCalls State → WithCalls State → Prop := fun _ _ => False) :
    CallsServer GF initial step procedure environment where
  toHttpServer := HttpServer.all (App.withCalls initial step procedure environment) limits
  callsGood names networkHistory dialed := App.calls_good_all names limits networkHistory dialed

end Wandler
