/-
Who may call other servers, in proofs: a request, or a job.

`Procedure.ask` is a call of another server in a model. A request takes its actions with
`App.remaining` (`Wandler/Dial/App.lean`), and a job with `jobLeft` (`Wandler/Service/Jobs.lean`).
A Go function that makes a call does the same for both. So its proof is about anybody for whom
something is left to do: `Left procedure` says that `procedure` is left, and `mayAsk Own names Left`
that they can take the actions of a call. The rule for the function says then

    {{ mayAsk Own names Left ∗ Left (.ask call next) }} … {{ …; Left (next answer) }}

* `App.mayAsk_request`: a request may ask, in every model with calls.
* `App.mayAsk_job` and `App.mayAsk_actor` (`Wandler/Service/Asker.lean`): so may a job, and so may
  whoever of the two it is, in an application with jobs that keeps its state in the database.
-/
module

public import Wandler.Dial.App

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section asker
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt dialExt]
variable [go_gctx : GoGlobalContext] [go.IntoValInj GoString] [go.IntoValInj w64]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable {State Action Result : Type} [Pos.Countable State]

/-- Somebody for whom `Left procedure` says what is left to do can make a call, as the model says it
(`Procedure.ask`). The state of the application itself has the type `State`. There are four moments
at which they can take an action of the model:

* `Dial(call.address)` starts the call. What is left is to wait for the answer, and the connection
  is for this call (`onCall`). Or there is no connection, and the call is still to be made.
* Before the call was started, they decide not to make it, and go on without an answer.
* When the whole message was sent, they take what was received for the answer.
* At any moment they stop to wait, and go on without an answer. -/
def mayAsk (State : Type) [Pos.Countable State] (names : CallNames)
    (Left : Procedure (CallAction Action) (CallResult Result) → IProp GF) : IProp GF :=
  iprop(callsInv State names ∗
    □ (∀ (call : Call) (next : Option Bytes → Procedure (CallAction Action) (CallResult Result))
        (Φ : val → IProp GF),
      Left (.ask call next) -∗
      ((Left (.ask call next) -∗ Φ (PairV #(W64 0) #false)) ∧
        (∀ (c : w64) (number : Nat), onCall names c call number [] [] -∗
          Left (.await number next) -∗ Φ (PairV #c #true))) -∗
      WP (ExternalOp dialExt.name "Dial" (Val #(call.address : GoString))) {{ Φ }}) ∗
    □ (∀ (call : Call) (next : Option Bytes → Procedure (CallAction Action) (CallResult Result)),
      Left (.ask call next) ={⊤}=∗ Left (next none)) ∗
    □ (∀ (call : Call) (next : Option Bytes → Procedure (CallAction Action) (CallResult Result))
        (c : w64) (number : Nat) (received : Bytes),
      onCall names c call number call.message received -∗ Left (.await number next) ={⊤}=∗
        Left (next (some received))) ∗
    □ (∀ (call : Call) (next : Option Bytes → Procedure (CallAction Action) (CallResult Result))
        (c : w64) (number : Nat) (sent received : Bytes),
      onCall names c call number sent received -∗ Left (.await number next) ={⊤}=∗
        Left (next none)))

instance mayAsk_persistent (names : CallNames)
    (Left : Procedure (CallAction Action) (CallResult Result) → IProp GF) :
    Persistent (mayAsk State names Left) := by
  unfold mayAsk; infer_instance

section parts
variable (names : CallNames) (Left : Procedure (CallAction Action) (CallResult Result) → IProp GF)

theorem mayAsk_calls : ⊢ mayAsk State names Left -∗ callsInv (GF := GF) State names := by
  unfold mayAsk
  iintro ⟨#Hcalls, -⟩
  iexact Hcalls

/-- There is no call: in the model, there may always be no connection. -/
theorem mayAsk_skip (call : Call)
    (next : Option Bytes → Procedure (CallAction Action) (CallResult Result)) :
    ⊢ mayAsk State names Left -∗ Left (.ask call next) ={⊤}=∗ Left (next none) := by
  unfold mayAsk
  iintro ⟨-, -, #Hskip, -, -⟩ Hleft
  iapply Hskip $$ Hleft

/-- What was received is the answer. -/
theorem mayAsk_answer (call : Call)
    (next : Option Bytes → Procedure (CallAction Action) (CallResult Result)) (c : w64)
    (number : Nat) (received : Bytes) :
    ⊢ mayAsk State names Left -∗ onCall names c call number call.message received -∗
      Left (.await number next) ={⊤}=∗ Left (next (some received)) := by
  unfold mayAsk
  iintro ⟨-, -, -, #Hanswer, -⟩ Hcall Hleft
  iapply Hanswer $$ Hcall Hleft

/-- There will be no answer. -/
theorem mayAsk_fail (call : Call)
    (next : Option Bytes → Procedure (CallAction Action) (CallResult Result)) (c : w64)
    (number : Nat) (sent received : Bytes) :
    ⊢ mayAsk State names Left -∗ onCall names c call number sent received -∗
      Left (.await number next) ={⊤}=∗ Left (next none) := by
  unfold mayAsk
  iintro ⟨-, -, -, -, #Hfail⟩ Hcall Hleft
  iapply Hfail $$ Hcall Hleft

end parts

variable [Pos.Countable Result] {initial : State} {step : State → Action → Result → State → Prop}
  {procedure : Request → Procedure (CallAction Action) (CallResult Result)}
  {environment : WithCalls State → WithCalls State → Prop}

/-- A request may ask. -/
theorem App.mayAsk_request [HasExt tcpExt] (names : CallNames) (requestId : ReqId) :
    ⊢ callsInv (GF := GF) State names -∗
      (App.withCalls initial step procedure environment).isApp names.app -∗
      mayAsk State names
        ((App.withCalls initial step procedure environment).remaining names.app requestId) := by
  iintro #Hcalls #Happ
  unfold mayAsk
  iframe Hcalls
  isplit
  · iintro !> %call %next %Φ Hleft HΦ
    unfold Procedure.ask
    iapply App.wp_tryCall names requestId call _ Φ $$ Hcalls Happ Hleft
    isplit
    · icases HΦ with ⟨HΦ, -⟩
      iexact HΦ
    · icases HΦ with ⟨-, HΦ⟩
      iexact HΦ
  isplit
  · iintro !> %call %next Hleft
    unfold Procedure.ask
    iapply App.noCall names requestId call _ $$ Hcalls Happ Hleft
  isplit
  · iintro !> %call %next %c %number %received Hcall Hleft
    iapply App.answerCall names requestId c call number received next $$ Hcalls Happ Hcall Hleft
  · iintro !> %call %next %c %number %sent %received Hcall Hleft
    iapply App.failCall names requestId c call number sent received next
      $$ Hcalls Happ Hcall Hleft

end asker

end Wandler
