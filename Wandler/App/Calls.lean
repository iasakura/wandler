/-
Models of applications that ask other servers.

A call is a message for another server, and the answer that may come. In a model it is two actions of
the request that makes it: `start`, when there is a connection and the message may begin to leave,
and `finish`, when the server has the answer or has given up. They are two, because a call takes time,
and other requests act between them. If a call were one action at the moment of the answer, the model
would have sent nothing while the message was already on its way. Most procedures need not know this:
`Procedure.ask` is a whole call.

What another server does is not in the model. It may give any answer, or none.

`App.withCalls` adds these two actions to the actions of an application, and the calls made so far to
its state. `Exchange.Carries` says what the network carried for a call. With it, the calls of the
model are compared with the record of the connections that the program opened
(`App.ProducesWithCalls` in `Wandler/Dial/App.lean`).
-/
module

public import Batteries.Data.List.Basic
public import Wandler.App.Facts
public import Wandler.Dial.History

@[expose] public section

namespace Wandler

/-! ## Calls -/

/-- A message for the server at `address`. -/
structure Call where
  address : Bytes
  message : Bytes
deriving Repr, DecidableEq

inductive CallStatus where
  /-- There is a connection, and no answer yet. The message may have been sent, or a part of it. -/
  | waiting
  | answered (answer : Bytes)
  /-- The server waits no longer. The other server may have got the message, or not. -/
  | failed
deriving Repr, DecidableEq

/-- A call for which there was a connection. -/
structure Called where
  call : Call
  status : CallStatus
deriving Repr, DecidableEq

/-- `exchange` is what the network has carried for the call `called`. -/
structure Exchange.Carries (exchange : Exchange) (called : Called) : Prop where
  address : exchange.address = called.call.address
  /-- Nothing is sent but the message, from its start on. -/
  message : exchange.sent <+: called.call.message
  /-- An answer comes after the whole message was sent, and is all that was received. -/
  answer : ∀ answer : Bytes, called.status = .answered answer →
    exchange.sent = called.call.message ∧ exchange.received = answer

/-! ## Models -/

/-- The state of an application, and the calls that it has made, the first one first. -/
structure WithCalls (State : Type) where
  value : State
  calls : List Called

inductive CallAction (Action : Type) where
  /-- An action of the application itself. -/
  | own (action : Action)
  /-- Connect to `call.address`, to send `call.message`. -/
  | start (call : Call)
  /-- Get the answer to the call `number`, counted from 0. -/
  | finish (number : Nat)

inductive CallResult (Result : Type) where
  | own (result : Result)
  | started (number : Nat)
  | answered (answer : Bytes)
  /-- There is no connection, or no answer. -/
  | failed

/-- What the actions do, where `step` says it for the actions of the application itself. -/
inductive CallStep {State Action Result : Type}
    (step : (stateBefore : State) → (action : Action) → (result : Result) →
      (stateAfter : State) → Prop) :
    (stateBefore : WithCalls State) → (action : CallAction Action) →
    (result : CallResult Result) → (stateAfter : WithCalls State) → Prop
  | own {stateBefore stateAfter : State} {calls : List Called} {action : Action}
      {result : Result} :
      step stateBefore action result stateAfter →
      CallStep step ⟨stateBefore, calls⟩ (.own action) (.own result) ⟨stateAfter, calls⟩
  | started {value : State} {calls : List Called} {call : Call} :
      CallStep step ⟨value, calls⟩ (.start call) (.started calls.length)
        ⟨value, calls ++ [⟨call, .waiting⟩]⟩
  | noConnection {state : WithCalls State} {call : Call} :
      CallStep step state (.start call) .failed state
  | answered {value : State} {calls : List Called} {number : Nat} {call : Call} {answer : Bytes} :
      calls[number]? = some ⟨call, .waiting⟩ →
      CallStep step ⟨value, calls⟩ (.finish number) (.answered answer)
        ⟨value, calls.set number ⟨call, .answered answer⟩⟩
  | noAnswer {value : State} {calls : List Called} {number : Nat} {call : Call} :
      calls[number]? = some ⟨call, .waiting⟩ →
      CallStep step ⟨value, calls⟩ (.finish number) .failed
        ⟨value, calls.set number ⟨call, .failed⟩⟩

/-- A model whose requests may also call other servers. `step` is for the actions of the application
itself, which see nothing of the calls. `environment` says how the state may change without a
request. Without it, as in a model of requests only, it does not change so. -/
abbrev App.withCalls {State Action Result : Type} (initial : State)
    (step : (stateBefore : State) → (action : Action) → (result : Result) →
      (stateAfter : State) → Prop)
    (procedure : (request : Request) → Procedure (CallAction Action) (CallResult Result))
    (environment : (stateBefore : WithCalls State) → (stateAfter : WithCalls State) → Prop :=
      fun _ _ => False) :
    App where
  State := WithCalls State
  Action := CallAction Action
  Result := CallResult Result
  initial := ⟨initial, []⟩
  step := CallStep step
  procedure := procedure
  environment := environment

/-- Wait for the answer to the call `number`, and go on with it, or with `none` if there is none. -/
def Procedure.await {Action Result : Type} (number : Nat)
    (next : (answer : Option Bytes) → Procedure (CallAction Action) (CallResult Result)) :
    Procedure (CallAction Action) (CallResult Result) :=
  .perform (.finish number) fun
    | .answered answer => next (some answer)
    | _ => next none

/-- Make the call, and go on with the answer, or with `none` if there is none. -/
def Procedure.ask {Action Result : Type} (call : Call)
    (next : (answer : Option Bytes) → Procedure (CallAction Action) (CallResult Result)) :
    Procedure (CallAction Action) (CallResult Result) :=
  .perform (.start call) fun
    | .started number => .await number next
    | _ => next none

/-- The call that an action starts is `allowed`. -/
def CallAction.Allowed {Action : Type} (allowed : Call → Prop) : CallAction Action → Prop
  | .start call => allowed call
  | _ => True

theorem Procedure.ask_allowed {Action Result : Type} {allowed : Call → Prop} {call : Call}
    {next : Option Bytes → Procedure (CallAction Action) (CallResult Result)}
    (ok : allowed call)
    (rest : ∀ answer, (next answer).AllActions (CallAction.Allowed allowed)) :
    (Procedure.ask call next).AllActions (CallAction.Allowed allowed) := by
  refine ⟨ok, fun started => ?_⟩
  cases started with
  | started number =>
    refine ⟨trivial, fun finished => ?_⟩
    cases finished <;> exact rest _
  | _ => exact rest _

/-! ## What holds for every model with calls -/

section facts
variable {State Action Result : Type} {initial : State}
  {step : State → Action → Result → State → Prop}
  {procedure : Request → Procedure (CallAction Action) (CallResult Result)}
  {trace : List (TraceItem (App.withCalls initial step procedure))}
  {state : WithCalls State} {pending : (App.withCalls initial step procedure).Pending}

/-- The number that a request got for a call is that of the call, whatever became of it. -/
theorem App.Run.started (run : (App.withCalls initial step procedure).Run trace state pending)
    {requestId : ReqId} {call : Call} {number : Nat}
    (performed : Performed trace requestId (.start call) (.started number)) :
    ∃ status : CallStatus, state.calls[number]? = some ⟨call, status⟩ := by
  obtain ⟨before, performed⟩ := performed
  obtain ⟨first, later, rfl⟩ := List.append_of_mem performed
  rw [List.append_cons] at run
  refine App.Run.stable (A := App.withCalls initial step procedure)
    (fun state : WithCalls State => ∃ status : CallStatus,
      state.calls[number]? = some ⟨call, status⟩) ?_ ?_ run
  · rintro _ _ _ _ acts ⟨status, here⟩
    cases acts with
    | own _ => exact ⟨status, here⟩
    | started => exact ⟨status, by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 here).1]; exact here⟩
    | noConnection => exact ⟨status, here⟩
    | @answered _ _ other _ answer waiting | @noAnswer _ _ other _ waiting =>
      by_cases same : other = number
      · subst same
        rw [waiting] at here
        cases here
        exact ⟨_, by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 waiting).1]⟩
      · exact ⟨status, by rw [List.getElem?_set_ne same]; exact here⟩
  · intro _ _ run
    obtain ⟨_, _, _, -, acts⟩ := run.snoc
    cases acts
    exact ⟨.waiting, by simp⟩

/-- The answer that a request got is that of the call. -/
theorem App.Run.answered (run : (App.withCalls initial step procedure).Run trace state pending)
    {requestId : ReqId} {number : Nat} {answer : Bytes}
    (performed : Performed trace requestId (.finish number) (.answered answer)) :
    ∃ call : Call, state.calls[number]? = some ⟨call, .answered answer⟩ := by
  obtain ⟨before, performed⟩ := performed
  obtain ⟨first, later, rfl⟩ := List.append_of_mem performed
  rw [List.append_cons] at run
  refine App.Run.stable (A := App.withCalls initial step procedure)
    (fun state : WithCalls State => ∃ call : Call,
      state.calls[number]? = some ⟨call, .answered answer⟩) ?_ ?_ run
  · rintro _ _ _ _ acts ⟨call, here⟩
    refine ⟨call, ?_⟩
    cases acts with
    | own _ => exact here
    | started =>
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 here).1]; exact here
    | noConnection => exact here
    | @answered _ _ other _ _ waiting | @noAnswer _ _ other _ waiting =>
      by_cases same : other = number
      · subst same
        rw [waiting] at here
        cases here
      · rw [List.getElem?_set_ne same]; exact here
  · intro _ _ run
    obtain ⟨_, _, _, -, acts⟩ := run.snoc
    cases acts with
    | answered waiting =>
      exact ⟨_, by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 waiting).1]⟩

/-- Two requests never have the same call. -/
theorem App.Run.started_once (run : (App.withCalls initial step procedure).Run trace state pending)
    {requestId requestId' : ReqId} {call call' : Call} {number : Nat}
    (performed : Performed trace requestId (.start call) (.started number))
    (performed' : Performed trace requestId' (.start call') (.started number)) :
    requestId = requestId' := by
  induction trace using snocInduction generalizing state pending with
  | nil => obtain ⟨_, h⟩ := performed; cases h
  | snoc trace item ih =>
    obtain ⟨before, _, runBefore, moves⟩ := run.snoc
    -- the last item of the trace starts a call whose number no call had before
    have fresh : ∀ {i j : ReqId} {call call' : Call} {state : WithCalls State},
        Performed trace i (.start call) (.started number) →
        item = .action j (.start call') (.started number) state → False := by
      rintro i j call call' seen earlier rfl
      obtain ⟨_, here⟩ := runBefore.started earlier
      obtain ⟨rfl, acts⟩ := moves
      cases acts
      simp at here
    obtain ⟨seen, h⟩ := performed
    obtain ⟨seen', h'⟩ := performed'
    rcases List.mem_append.1 h with h | h <;> rcases List.mem_append.1 h' with h' | h'
    · exact ih runBefore ⟨seen, h⟩ ⟨seen', h'⟩
    · exact (fresh ⟨seen, h⟩ (List.mem_singleton.1 h').symm).elim
    · exact (fresh ⟨seen', h'⟩ (List.mem_singleton.1 h).symm).elim
    · cases (List.mem_singleton.1 h).trans (List.mem_singleton.1 h').symm
      rfl

/-- A request that made a call and has its response: the response is computed from the answer to
that call, or the call failed. -/
theorem App.Run.asked (run : (App.withCalls initial step procedure).Run trace state pending)
    {requestId : ReqId} {call : Call}
    {next : Option Bytes → Procedure (CallAction Action) (CallResult Result)} {response : Response}
    (reaches : (Procedure.ask call next).Reaches (Performed trace requestId) response) :
    (∃ (number : Nat) (answer : Bytes),
      Performed trace requestId (.start call) (.started number) ∧
      state.calls[number]? = some ⟨call, .answered answer⟩ ∧
      (next (some answer)).Reaches (Performed trace requestId) response) ∨
    (next none).Reaches (Performed trace requestId) response := by
  rcases Procedure.Follows.head reaches with h | ⟨result, started, rest⟩
  · cases h
  cases result with
  | started number =>
    rcases Procedure.Follows.head rest with h | ⟨result, finished, rest⟩
    · cases h
    cases result with
    | answered answer =>
      obtain ⟨status, here⟩ := run.started started
      obtain ⟨call', here'⟩ := run.answered finished
      rw [here] at here'
      cases here'
      exact .inl ⟨number, answer, started, here, rest⟩
    | _ => exact .inr rest
  | _ => exact .inr rest

/-- Every call was started by a request that had arrived. -/
theorem App.Run.caller (run : (App.withCalls initial step procedure).Run trace state pending)
    {called : Called} (made : called ∈ state.calls) :
    ∃ (requestId : ReqId) (number : Nat),
      Performed trace requestId (.start called.call) (.started number) := by
  induction trace using snocInduction generalizing state pending called with
  | nil =>
    generalize isEmpty : ([] : List (TraceItem (App.withCalls initial step procedure))) = trace
      at run
    cases run with
    | start => cases made
    | _ => simp at isEmpty
  | snoc trace item ih =>
    obtain ⟨before, _, run, moves⟩ := run.snoc
    have earlier : ∀ {called' : Called}, called' ∈ before.calls → called'.call = called.call →
        ∃ (requestId : ReqId) (number : Nat),
          Performed (trace ++ [item]) requestId (.start called.call) (.started number) :=
      fun made' same =>
        let ⟨requestId, number, performed⟩ := ih run made'
        ⟨requestId, number, same ▸ performed.append _⟩
    cases item with
    | http _ => cases moves; exact earlier made rfl
    | environment _ _ => exact moves.2.2.elim
    | action requestId action result stateBefore =>
      obtain ⟨rfl, acts⟩ := moves
      cases acts with
      | own _ => exact earlier made rfl
      | noConnection => exact earlier made rfl
      | started =>
        rcases List.mem_append.1 made with made | made
        · exact earlier made rfl
        · cases List.mem_singleton.1 made
          exact ⟨requestId, _, _, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩
      | answered waiting | noAnswer waiting =>
        rcases List.mem_or_eq_of_mem_set made with made | rfl
        · exact earlier made rfl
        · exact earlier (List.mem_of_getElem? waiting) rfl

end facts

end Wandler
