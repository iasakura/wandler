/-
Applications that call other servers (`Wandler/App/Calls.lean`).

In the proof of such an application nobody owns the state of the model. It is in an invariant, with
the record of the connections that the program opened: `callsInv` says that at any moment the
`n`-th connection of the record carries the `n`-th call of the model (`Exchange.Carries`). So a
program cannot open a connection without an action of its model, and cannot send there anything but
the message that the action names.

A handler has `onCall names c call number sent received` while it talks to another server: the
connection `c` is for the call `number`, and so much was `sent` and `received` there. The rules, one
for each operation of `tcp/dial.go`:

* `App.wp_startCall`, for `Dial`: takes the action `start` at the step that opens the connection.
  `App.wp_tryCall` is the same for a program that does something else if there is no connection.
* `wp_sendCall`, for `WriteDialed`: what was sent stays a part of the message.
* `wp_receiveCall`, for `ReadDialed`.
* `wp_closeCall`, for `CloseDialed`: may be called at any time.

`App.answerCall` and `App.failCall` take the action `finish`. It is no step of the network: the
handler decides that what it received is the answer, or that it waits no longer. `App.noCall` takes the
action `start` without a connection, when the handler does not want to call.

An application with a state of its own keeps it as before, in the place of `App.modelState`:
`ownState names value` belongs to whatever protects its data, and `App.commitOwn` takes an action
of its own.
-/
module

public import Perennial.Ghost.GhostMap
public import Wandler.App.Wire
public import Wandler.Dial.Calls
public import Wandler.Dial.Specs

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-- Clients may see `history` of a server for `A` while the network carries `exchanges` for the calls
of `A`: both are of one run. `callsOf` reads the calls off the state of `A`. -/
def App.ProducesWithCalls (A : App) (callsOf : A.State → List Called) (history : List Event)
    (exchanges : List Exchange) : Prop :=
  ∃ (trace : List (TraceItem A)) (state : A.State) (pending : A.Pending),
    A.Run trace state pending ∧ wire (httpEvents trace) = history ∧
    List.Forall₂ Exchange.Carries exchanges (callsOf state)

theorem App.ProducesWithCalls.producesOnWire {A : App} {callsOf : A.State → List Called}
    {history : List Event} {exchanges : List Exchange}
    (produces : A.ProducesWithCalls callsOf history exchanges) : A.ProducesOnWire history :=
  let ⟨trace, state, pending, run, onWire, _⟩ := produces
  ⟨httpEvents trace, ⟨trace, state, pending, run, rfl⟩, onWire⟩

/-! ## Countable types, for the ghost state -/

instance call_countable : Pos.Countable Call :=
  .ofInjective (fun c => Pos.Countable.encode (c.address, c.message)) fun c d h => by
    have h := Pos.encode_inj h
    cases c; cases d; cases h; rfl

instance callStatus_countable : Pos.Countable CallStatus :=
  .ofInjective (fun
    | .waiting => Pos.Countable.encode (none : Option (Option Bytes))
    | .failed => Pos.Countable.encode (some none : Option (Option Bytes))
    | .answered answer => Pos.Countable.encode (some (some answer) : Option (Option Bytes)))
    fun s t h => by
      cases s <;> cases t <;> have h := Pos.encode_inj h <;> simp_all

instance called_countable : Pos.Countable Called :=
  .ofInjective (fun c => Pos.Countable.encode (c.call, c.status)) fun c d h => by
    have h := Pos.encode_inj h
    cases c; cases d; cases h; rfl

instance callProgress_countable : Pos.Countable CallProgress :=
  .ofInjective (fun p => Pos.Countable.encode (p.number, (p.call, (p.sent, p.received))))
    fun p q h => by
      have h := Pos.encode_inj h
      cases p; cases q; cases h; rfl

instance withCalls_countable {State : Type} [Pos.Countable State] :
    Pos.Countable (WithCalls State) :=
  .ofInjective (fun s => Pos.Countable.encode (s.value, s.calls)) fun s t h => by
    have h := Pos.encode_inj h
    cases s; cases t; cases h; rfl

/-- A result of a call in a type that is known to be countable. -/
def CallResult.code {Result : Type} : CallResult Result → Option (Result ⊕ (Nat ⊕ Bytes))
  | .own result => some (.inl result)
  | .started number => some (.inr (.inl number))
  | .answered answer => some (.inr (.inr answer))
  | .failed => none

instance callResult_countable {Result : Type} [Pos.Countable Result] :
    Pos.Countable (CallResult Result) :=
  .ofInjective (fun result => Pos.Countable.encode result.code) fun x y h => by
    have h := Pos.encode_inj h
    cases x <;> cases y <;> simp_all [CallResult.code]

/-! ## The invariant -/

/-- The namespace of the invariant of the calls. -/
def callN : Namespace := nroot.@"wandler.calls"

theorem appN_sub_call : (↑appN : CoPset) ⊆ ⊤ ∖ ↑callN := by
  unfold appN callN; solve_ndisj

/-- The names of the ghost state of the calls, next to those of the model. -/
structure CallNames where
  app : AppNames
  /-- The state of the application itself. -/
  own : GName
  /-- The calls that are not finished, by their connections. -/
  unfinished : GName

section app
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt dialExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable {State Action Result : Type} [Pos.Countable State] [Pos.Countable Result]
variable {initial : State} {step : State → Action → Result → State → Prop}
  {procedure : Request → Procedure (CallAction Action) (CallResult Result)}
  {environment : WithCalls State → WithCalls State → Prop}
variable (names : CallNames)

/-- The application itself is in the state `value`. -/
def ownState (value : State) : IProp GF := ghostVar names.own (1 : Qp).half value

/-- The connection `c` is for the call `number`, which is `call`. So far, `sent` was sent on it and
`received` was received. -/
def onCall (c : w64) (call : Call) (number : Nat) (sent received : Bytes) : IProp GF :=
  dialConn GF c ↪[names.unfinished] (⟨number, call, sent, received⟩ : CallProgress)

variable (State) in
/-- What the invariant of the calls holds. The second resource is the state of the model
(`App.modelState`). -/
def callsBody : IProp GF :=
  iprop(∃ (value : State) (calls : List Called) (dialed : List DialEvent)
      (unfinished : GMap Conn CallProgress),
    dialHist dialed ∗
    ghostVar names.app.state (1 : Qp).half (⟨value, calls⟩ : WithCalls State) ∗
    ownState names value ∗
    ghostMapAuth names.unfinished 1 unfinished ∗
    ⌜CallsAgree calls dialed unfinished⌝)

instance callsBody_timeless : Timeless (callsBody (GF := GF) State names) := by
  unfold callsBody ownState; infer_instance

variable (State) in
/-- At any moment, the record of the connections that the program opened is that of the calls of the
model. -/
def callsInv : IProp GF := inv callN (callsBody State names)

instance callsInv_persistent : Persistent (callsInv (GF := GF) State names) := by
  unfold callsInv; infer_instance

/-- When the server starts, the program has opened no connection, and the model has made no call. -/
theorem callsInv_alloc (app : AppNames) (value : State) :
    ⊢ dialHist (GF := GF) [] -∗ ghostVar app.state (1 : Qp).half (⟨value, []⟩ : WithCalls State)
      ={⊤}=∗ ∃ names : CallNames, ⌜names.app = app⌝ ∗ callsInv State names ∗
        ownState names value := by
  iintro Hdial Hstate
  imod ghostVar_alloc (GF := GF) value with ⟨%own, Hown⟩
  imod ghost_map_alloc_empty (GF := GF) (K := Conn) (V := CallProgress) with ⟨%unfinished, HM⟩
  icases (ghostVar_split_half own 1 value).1 $$ Hown with ⟨Hown, Hown'⟩
  imod inv_alloc callN ⊤ (callsBody (GF := GF) State ⟨app, own, unfinished⟩)
    $$ [Hdial Hstate Hown' HM] with #Hinv
  · inext
    unfold callsBody ownState
    iexists value, [], [], ∅
    iframe Hdial Hstate Hown' HM
    ipureintro; exact .start
  imodintro
  iexists ⟨app, own, unfinished⟩
  unfold callsInv ownState
  iframe Hinv Hown
  ipureintro; rfl

/-! ## Actions -/

section actions
variable [HasExt tcpExt]

/-- The commit rule for an action of the application itself. -/
theorem App.commitOwn (requestId : ReqId) (action : Action)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (stateBefore stateAfter : State) (result : Result)
    (allowed : step stateBefore action result stateAfter) :
    ⊢ callsInv (GF := GF) State names -∗
      (App.withCalls initial step procedure environment).isApp names.app -∗
      ownState names stateBefore -∗
      (App.withCalls initial step procedure environment).remaining names.app requestId
        (.perform (.own action) next) ={⊤}=∗
      ownState names stateAfter ∗
      (App.withCalls initial step procedure environment).remaining names.app requestId
        (next (.own result)) := by
  iintro #Hcalls #Happ Hown Hleft
  unfold callsInv
  imod inv_acc (E := ⊤) (N := callN) (fun _ _ => CoPset.mem_full) $$ Hcalls with ⟨>Hbody, Hclose⟩
  unfold callsBody ownState
  icases Hbody with ⟨%value, %calls, %dialed, %unfinished, Hdial, Hstate, Hown', HM, %agree⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hown Hown' with %same
  subst same
  imod ghostVar_update_halves stateAfter _ _ _ $$ Hown Hown' with ⟨Hown, Hown'⟩
  imod (App.withCalls initial step procedure environment).commit names.app appN_sub_call requestId
    (.own action) next ⟨stateBefore, calls⟩ ⟨stateAfter, calls⟩ (.own result) (.own allowed)
    $$ Happ [Hstate] Hleft with ⟨Hstate, Hleft⟩
  · unfold App.modelState; iexact Hstate
  imod Hclose $$ [Hdial Hstate Hown' HM] with -
  · inext
    iexists stateAfter, calls, dialed, unfinished
    unfold App.modelState
    iframe Hdial Hstate Hown' HM
    ipureintro; exact agree
  imodintro
  iframe Hown Hleft

/-- The action `finish`, with any status that the record bears out. -/
theorem App.finishCall (requestId : ReqId) (c : w64) (call : Call) (number : Nat)
    (sent received : Bytes)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (status : CallStatus) (result : CallResult Result)
    (allowed : ∀ (value : State) (calls : List Called), calls[number]? = some ⟨call, .waiting⟩ →
      CallStep step ⟨value, calls⟩ (.finish number) result
        ⟨value, calls.set number ⟨call, status⟩⟩)
    (answer : ∀ answer : Bytes, status = .answered answer →
      sent = call.message ∧ received = answer) :
    ⊢ callsInv (GF := GF) State names -∗
      (App.withCalls initial step procedure environment).isApp names.app -∗
      onCall names c call number sent received -∗
      (App.withCalls initial step procedure environment).remaining names.app requestId
        (.perform (.finish number) next) ={⊤}=∗
      (App.withCalls initial step procedure environment).remaining names.app requestId (next result)
        := by
  iintro #Hcalls #Happ Hcall Hleft
  unfold callsInv onCall
  imod inv_acc (E := ⊤) (N := callN) (fun _ _ => CoPset.mem_full) $$ Hcalls with ⟨>Hbody, Hclose⟩
  unfold callsBody
  icases Hbody with ⟨%value, %calls, %dialed, %unfinished, Hdial, Hstate, Hown, HM, %agree⟩
  icases Perennial.ghost_map_lookup $$ HM Hcall with %here
  imod Perennial.ghost_map_delete $$ HM Hcall with HM
  imod (App.withCalls initial step procedure environment).commit names.app appN_sub_call requestId
    (.finish number) next ⟨value, calls⟩ ⟨value, calls.set number ⟨call, status⟩⟩ result
    (allowed value calls (agree.progress _ _ here).2.1) $$ Happ [Hstate] Hleft
    with ⟨Hstate, Hleft⟩
  · unfold App.modelState; iexact Hstate
  imod Hclose $$ [Hdial Hstate Hown HM] with -
  · inext
    iexists value, calls.set number ⟨call, status⟩, dialed, unfinished.delete (dialConn GF c)
    unfold App.modelState
    iframe Hdial Hstate Hown HM
    ipureintro; exact agree.finish here status answer
  imodintro
  iexact Hleft

/-- The whole message was sent, and the handler takes what was received for the answer. -/
theorem App.answerCall (requestId : ReqId) (c : w64) (call : Call) (number : Nat)
    (received : Bytes)
    (next : Option Bytes → Procedure (CallAction Action) (CallResult Result)) :
    ⊢ callsInv (GF := GF) State names -∗
      (App.withCalls initial step procedure environment).isApp names.app -∗
      onCall names c call number call.message received -∗
      (App.withCalls initial step procedure environment).remaining names.app requestId
        (.await number next) ={⊤}=∗
      (App.withCalls initial step procedure environment).remaining names.app requestId
        (next (some received)) := by
  unfold Procedure.await
  exact App.finishCall names requestId c call number call.message received
    (fun | .answered answer => next (some answer) | _ => next none)
    (.answered received) (.answered received) (fun _ _ waiting => .answered waiting)
    fun _ same => ⟨rfl, by cases same; rfl⟩

/-- The handler waits no longer for an answer. -/
theorem App.failCall (requestId : ReqId) (c : w64) (call : Call) (number : Nat)
    (sent received : Bytes)
    (next : Option Bytes → Procedure (CallAction Action) (CallResult Result)) :
    ⊢ callsInv (GF := GF) State names -∗
      (App.withCalls initial step procedure environment).isApp names.app -∗
      onCall names c call number sent received -∗
      (App.withCalls initial step procedure environment).remaining names.app requestId
        (.await number next) ={⊤}=∗
      (App.withCalls initial step procedure environment).remaining names.app requestId (next none)
        := by
  unfold Procedure.await
  exact App.finishCall names requestId c call number sent received
    (fun | .answered answer => next (some answer) | _ => next none)
    .failed .failed (fun _ _ waiting => .noAnswer waiting) fun _ same => nomatch same

/-- The handler does not make the call. It is no step of the network: in the model, there may always be no
connection. -/
theorem App.noCall (requestId : ReqId) (call : Call)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result)) :
    ⊢ callsInv (GF := GF) State names -∗
      (App.withCalls initial step procedure environment).isApp names.app -∗
      (App.withCalls initial step procedure environment).remaining names.app requestId
        (.perform (.start call) next) ={⊤}=∗
      (App.withCalls initial step procedure environment).remaining names.app requestId
        (next .failed) := by
  iintro #Hcalls #Happ Hleft
  unfold callsInv
  imod inv_acc (E := ⊤) (N := callN) (fun _ _ => CoPset.mem_full) $$ Hcalls with ⟨>Hbody, Hclose⟩
  unfold callsBody
  icases Hbody with ⟨%value, %calls, %dialed, %unfinished, Hdial, Hstate, Hown, HM, %agree⟩
  imod (App.withCalls initial step procedure environment).commit names.app appN_sub_call requestId
    (.start call) next ⟨value, calls⟩ ⟨value, calls⟩ .failed .noConnection
    $$ Happ [Hstate] Hleft with ⟨Hstate, Hleft⟩
  · unfold App.modelState; iexact Hstate
  imod Hclose $$ [Hdial Hstate Hown HM] with -
  · inext
    iexists value, calls, dialed, unfinished
    unfold App.modelState
    iframe Hdial Hstate Hown HM
    ipureintro; exact agree
  imodintro
  iexact Hleft

end actions

/-! ## The operations of the network -/

section operations
variable [go.IntoValInj GoString] [go.IntoValInj w64]

/-- `Dial(call.address)` takes the action `start call`, or does nothing. -/
theorem App.wp_tryCall [HasExt tcpExt] (requestId : ReqId) (call : Call)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (Φ : val → IProp GF) :
    ⊢ callsInv State names -∗ (App.withCalls initial step procedure environment).isApp names.app -∗
      (App.withCalls initial step procedure environment).remaining names.app requestId
        (.perform (.start call) next) -∗
      (((App.withCalls initial step procedure environment).remaining names.app requestId
            (.perform (.start call) next) -∗
          Φ (PairV #(W64 0) #false)) ∧
       (∀ (c : w64) (number : Nat), onCall names c call number [] [] -∗
          (App.withCalls initial step procedure environment).remaining names.app requestId
            (next (.started number)) -∗
          Φ (PairV #c #true))) -∗
      WP (ExternalOp dialExt.name "Dial" (Val #(call.address : GoString))) {{ Φ }} := by
  iintro #Hcalls #Happ Hleft HΦ
  iapply wp_dialDial
  rw [Std.LawfulSet.diff_empty]
  inext
  unfold callsInv
  imod inv_acc (E := ⊤) (N := callN) (fun _ _ => CoPset.mem_full) $$ Hcalls with ⟨>Hbody, Hclose⟩
  unfold callsBody
  icases Hbody with ⟨%value, %calls, %dialed, %unfinished, Hdial, Hstate, Hown, HM, %agree⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists dialed
  iframe Hdial
  iintro %c %ok ⟨-, Hdial⟩
  cases ok with
  | false =>
    rw [ite_eq_right (by decide)]
    icases Hdial with ⟨%zero, Hdial⟩
    subst zero
    imod Hmask
    imod Hclose $$ [Hdial Hstate Hown HM] with -
    · inext
      iexists value, calls, dialed, unfinished
      iframe Hdial Hstate Hown HM
      ipureintro; exact agree
    iintro !> -
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ Hleft
  | true =>
    rw [ite_eq_left rfl]
    icases Hdial with ⟨%fresh, Hdial⟩
    obtain ⟨unknown, agree⟩ := agree.dial fresh call
    imod Hmask
    imod Perennial.ghost_map_insert (dialConn GF c) (⟨calls.length, call, [], []⟩ : CallProgress)
      unknown $$ HM with ⟨HM, Hcall⟩
    imod (App.withCalls initial step procedure environment).commit names.app appN_sub_call requestId
      (.start call) next ⟨value, calls⟩ ⟨value, calls ++ [⟨call, .waiting⟩]⟩
      (.started calls.length) .started $$ Happ [Hstate] Hleft with ⟨Hstate, Hleft⟩
    · unfold App.modelState; iexact Hstate
    imod Hclose $$ [Hdial Hstate Hown HM] with -
    · inext
      iexists value, calls ++ [⟨call, .waiting⟩], dialed ++ [.dial (dialConn GF c) call.address], _
      unfold App.modelState
      iframe Hdial Hstate Hown HM
      ipureintro; exact agree
    iintro !> -
    icases HΦ with ⟨-, HΦ⟩
    unfold onCall
    iapply HΦ $$ Hcall Hleft

/-- `Dial(call.address)` takes the action `start call`. -/
theorem App.wp_startCall [HasExt tcpExt] (requestId : ReqId) (call : Call)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (Φ : val → IProp GF) :
    ⊢ callsInv State names -∗ (App.withCalls initial step procedure environment).isApp names.app -∗
      (App.withCalls initial step procedure environment).remaining names.app requestId
        (.perform (.start call) next) -∗
      (((App.withCalls initial step procedure environment).remaining names.app requestId
        (next .failed) -∗
          Φ (PairV #(W64 0) #false)) ∧
       (∀ (c : w64) (number : Nat), onCall names c call number [] [] -∗
          (App.withCalls initial step procedure environment).remaining names.app requestId
            (next (.started number)) -∗
          Φ (PairV #c #true))) -∗
      WP (ExternalOp dialExt.name "Dial" (Val #(call.address : GoString))) {{ Φ }} := by
  iintro #Hcalls #Happ Hleft HΦ
  iapply wp_fupd
  iapply App.wp_tryCall names requestId call next _ $$ Hcalls Happ Hleft
  isplit
  · iintro Hleft
    imod App.noCall names requestId call next $$ Hcalls Happ Hleft with Hleft
    icases HΦ with ⟨HΦ, -⟩
    imodintro
    iapply HΦ $$ Hleft
  · iintro %c %number Hcall Hleft
    icases HΦ with ⟨-, HΦ⟩
    imodintro
    iapply HΦ $$ Hcall Hleft

/-- `ReadDialed(c, max)` receives something for the call, or fails. -/
theorem wp_receiveCall (c max : w64) (call : Call) (number : Nat) (sent received : Bytes)
    (Φ : val → IProp GF) :
    ⊢ callsInv State names -∗ onCall names c call number sent received -∗
      ((onCall names c call number sent received -∗ Φ (PairV #(go!"") #false)) ∧
       (∀ data : GoString, ⌜data ≠ [] ∧ data.length ≤ max.toNat⌝ -∗
          onCall names c call number sent (received ++ data) -∗ Φ (PairV #data #true))) -∗
      WP (ExternalOp dialExt.name "Read" (Val (PairV #c #max))) {{ Φ }} := by
  iintro #Hcalls Hcall HΦ
  iapply wp_dialRead
  rw [Std.LawfulSet.diff_empty]
  inext
  unfold callsInv onCall
  imod inv_acc (E := ⊤) (N := callN) (fun _ _ => CoPset.mem_full) $$ Hcalls with ⟨>Hbody, Hclose⟩
  unfold callsBody
  icases Hbody with ⟨%value, %calls, %dialed, %unfinished, Hdial, Hstate, Hown, HM, %agree⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists dialed
  iframe Hdial
  iintro %data %ok ⟨-, Hdial⟩
  cases ok with
  | false =>
    rw [ite_eq_right (by decide)]
    icases Hdial with ⟨%nothing, Hdial⟩
    subst nothing
    imod Hmask
    imod Hclose $$ [Hdial Hstate Hown HM] with -
    · inext
      iexists value, calls, dialed, unfinished
      iframe Hdial Hstate Hown HM
      ipureintro; exact agree
    iintro !> -
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ Hcall
  | true =>
    rw [ite_eq_left rfl]
    icases Hdial with ⟨%got, Hdial⟩
    icases Perennial.ghost_map_lookup $$ HM Hcall with %here
    imod Hmask
    imod Perennial.ghost_map_update (⟨number, call, sent, received ++ data⟩ : CallProgress)
      $$ HM Hcall with ⟨HM, Hcall⟩
    imod Hclose $$ [Hdial Hstate Hown HM] with -
    · inext
      iexists value, calls, dialed ++ [.recv (dialConn GF c) data], _
      iframe Hdial Hstate Hown HM
      ipureintro; exact agree.recv here data (agree.sent_prefix here)
    iintro !> -
    icases HΦ with ⟨-, HΦ⟩
    iapply HΦ $$ %data %(⟨got.1, got.2.1⟩ : _ ∧ _) Hcall

/-- `WriteDialed(c, data)` sends what comes next in the message. If it fails, a part of `data` may
have been sent. -/
theorem wp_sendCall (c : w64) (data : GoString) (call : Call) (number : Nat)
    (sent received : Bytes) (message : sent ++ data <+: call.message) (Φ : val → IProp GF) :
    ⊢ callsInv State names -∗ onCall names c call number sent received -∗
      ((onCall names c call number (sent ++ data) received -∗ Φ #true) ∧
       (∀ some : Bytes, onCall names c call number some received -∗ Φ #false)) -∗
      WP (ExternalOp dialExt.name "Write" (Val (PairV #c #data))) {{ Φ }} := by
  iintro #Hcalls Hcall HΦ
  iapply wp_dialWrite c data (fun rest => iprop(∃ done : GoString, ⌜done ++ rest = data⌝ ∗
    onCall names c call number (sent ++ done) received)) Φ $$ [] [Hcall] [HΦ]
  · iintro !> %d₁ %d₂ - ⟨%done, %split, Hcall⟩ -
    unfold callsInv onCall
    imod inv_acc (E := ⊤) (N := callN) (fun _ _ => CoPset.mem_full) $$ Hcalls
      with ⟨>Hbody, Hclose⟩
    unfold callsBody
    icases Hbody with ⟨%value, %calls, %dialed, %unfinished, Hdial, Hstate, Hown, HM, %agree⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    iexists dialed
    iframe Hdial
    iintro - Hdial
    icases Perennial.ghost_map_lookup $$ HM Hcall with %here
    imod Hmask
    imod Perennial.ghost_map_update
      (⟨number, call, (sent ++ done) ++ d₁, received⟩ : CallProgress)
      $$ HM Hcall with ⟨HM, Hcall⟩
    imod Hclose $$ [Hdial Hstate Hown HM] with -
    · inext
      iexists value, calls, dialed ++ [.send (dialConn GF c) d₁], _
      iframe Hdial Hstate Hown HM
      ipureintro
      refine agree.send here d₁ (List.IsPrefix.trans ?_ message)
      subst split
      exact ⟨d₂, by simp⟩
    imodintro
    iexists done ++ d₁
    rw [List.append_assoc sent done d₁]
    iframe Hcall
    ipureintro
    rw [← split]; simp
  · iexists []
    rw [List.append_nil]
    iframe Hcall
    ipureintro; rfl
  · isplit
    · iintro ⟨%done, %split, Hcall⟩
      rw [List.append_nil] at split
      subst split
      icases HΦ with ⟨HΦ, -⟩
      iapply HΦ $$ Hcall
    · iintro %rest ⟨%done, -, Hcall⟩
      icases HΦ with ⟨-, HΦ⟩
      iapply HΦ $$ Hcall

/-- `CloseDialed(c)` is no action of the model. -/
theorem wp_closeCall (c : w64) (Φ : val → IProp GF) :
    ⊢ callsInv State names -∗ Φ #() -∗
      WP (ExternalOp dialExt.name "Close" (Val #c)) {{ Φ }} := by
  iintro #Hcalls HΦ
  iapply wp_dialClose
  rw [Std.LawfulSet.diff_empty]
  inext
  unfold callsInv
  imod inv_acc (E := ⊤) (N := callN) (fun _ _ => CoPset.mem_full) $$ Hcalls with ⟨>Hbody, Hclose⟩
  unfold callsBody
  icases Hbody with ⟨%value, %calls, %dialed, %unfinished, Hdial, Hstate, Hown, HM, %agree⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists dialed
  iframe Hdial
  iintro ⟨-, Hdial⟩
  imod Hmask
  imod Hclose $$ [Hdial Hstate Hown HM] with -
  · inext
    iexists value, calls, _, unfinished
    iframe Hdial Hstate Hown HM
    ipureintro
    split
    · exact agree.close _
    · exact agree
  iintro !> -
  iexact HΦ

end operations

end app

end Wandler
