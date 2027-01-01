/-
The specification of an application: an abstract model of it.

An `App` is a small state machine: a state, the atomic actions on it with their meaning and
permissions (`step`), and for each request the actions it takes and the response it computes from
their results (`procedure`). The two are separate because handling a request need not be atomic:
other requests may act between two of its actions.

The state may also change without a request: another program writes to the same database, or the
server itself does something at a certain time. `environment` says which of these changes there may
be. That the server's own changes are among them is proved (`App.commitEnvironment`). That those of
another program are is an assumption, which the reader of the specification has to check. A model
that does not mention `environment` allows none.

`A.Run trace state pending` says that `A` can behave as `trace`, a list of HTTP events, actions and
changes without a request, in the order they happened. `A.Produces history` keeps the HTTP events
only, because a client cannot see the others.
The main theorem, `ofApp_good` in `Wandler/App/Contract.lean`, says that every HTTP history of the
server is one that the model produces. Authentication, authorization and the like are theorems
about the model alone, in plain Lean (`Wandler/Examples/Docs.lean`).

Where every request takes exactly one action (`App.SingleAction`), each response is explained by one
moment between the request's arrival and the response, as linearizability asks. An application whose
requests take more actions is specified in the same way.
-/
module

public import Wandler.Http.History

@[expose] public section

namespace Wandler

/-- What is left to do for a request: respond, or act once and go on according to the result. -/
inductive Procedure (Action Result : Type) where
  | respond (response : Response)
  | perform (action : Action) (next : Result → Procedure Action Result)

/-- The abstract model of an application. -/
structure App where
  State : Type
  Action : Type
  Result : Type
  /-- The state when the server starts. -/
  initial : State
  /-- `step stateBefore action result stateAfter`: in `stateBefore`, `action` may give `result` and
  leave `stateAfter`. An action that is not permitted is one for which this does not hold. -/
  step : (stateBefore : State) → (action : Action) → (result : Result) → (stateAfter : State) → Prop
  /-- What a request does. It is computed from the request alone. -/
  procedure : (request : Request) → Procedure Action Result
  /-- `environment stateBefore stateAfter`: whenever the state is `stateBefore`, it may change to
  `stateAfter` without a request. -/
  environment : (stateBefore : State) → (stateAfter : State) → Prop := fun _ _ => False

/-- What happens in a run: HTTP events, actions of the application, changes without a request. -/
inductive TraceItem (A : App) where
  | http (event : Event)
  /-- The request `requestId` performed `performed` in the state `stateBefore`, and got `result`. -/
  | action (requestId : ReqId) (performed : A.Action) (result : A.Result) (stateBefore : A.State)
  /-- The state changed from `stateBefore` to `stateAfter` without a request. -/
  | environment (stateBefore stateAfter : A.State)

/-- The HTTP events of a trace. -/
def httpEvents {A : App} (trace : List (TraceItem A)) : List Event :=
  trace.filterMap fun
    | .http event => some event
    | .action .. => none
    | .environment .. => none

/-- What is left to do for each request that has no response yet. -/
abbrev App.Pending (A : App) : Type := ReqId → Option (Procedure A.Action A.Result)

/-- `pending`, except that `requestId` has `entry`. -/
def App.Pending.set {A : App} (pending : A.Pending) (requestId : ReqId)
    (entry : Option (Procedure A.Action A.Result)) : A.Pending :=
  fun otherId => if otherId = requestId then entry else pending otherId

/-- `A` can behave as `trace`, and is then in the state `state` with `pending` left to do. -/
inductive App.Run (A : App) : List (TraceItem A) → A.State → A.Pending → Prop
  | start : A.Run [] A.initial fun _ => none
  | requestArrives {trace : List (TraceItem A)} {state : A.State} {pending : A.Pending}
      (requestId : ReqId) (request : Request) :
      A.Run trace state pending →
      A.Run (trace ++ [.http (.req requestId request)]) state
        (pending.set requestId (some (A.procedure request)))
  | actionHappens {trace : List (TraceItem A)} {stateBefore stateAfter : A.State}
      {pending : A.Pending} {requestId : ReqId} {action : A.Action}
      {next : A.Result → Procedure A.Action A.Result} {result : A.Result} :
      A.Run trace stateBefore pending →
      pending requestId = some (.perform action next) →
      A.step stateBefore action result stateAfter →
      A.Run (trace ++ [.action requestId action result stateBefore]) stateAfter
        (pending.set requestId (some (next result)))
  | responseLeaves {trace : List (TraceItem A)} {state : A.State} {pending : A.Pending}
      {requestId : ReqId} {response : Response} :
      A.Run trace state pending →
      pending requestId = some (.respond response) →
      A.Run (trace ++ [.http (.resp requestId response)]) state (pending.set requestId none)
  /-- Bytes that the framework refuses arrive. The application does not see them. -/
  | refusedArrives {trace : List (TraceItem A)} {state : A.State} {pending : A.Pending}
      (requestId : ReqId) (why : Refusal) :
      A.Run trace state pending →
      A.Run (trace ++ [.http (.bad requestId why)]) state pending
  /-- The framework's answer to them leaves: 400, 431 or 413, as `why` says. -/
  | refusalLeaves {trace : List (TraceItem A)} {state : A.State} {pending : A.Pending}
      {requestId : ReqId} {why : Refusal} :
      A.Run trace state pending →
      .bad requestId why ∈ httpEvents trace →
      A.Run (trace ++ [.http (.resp requestId (.refusal why))]) state pending
  /-- The state changes without a request. No request goes on. -/
  | environmentActs {trace : List (TraceItem A)} {stateBefore stateAfter : A.State}
      {pending : A.Pending} :
      A.Run trace stateBefore pending →
      A.environment stateBefore stateAfter →
      A.Run (trace ++ [.environment stateBefore stateAfter]) stateAfter pending

/-- `history` is the HTTP history of a run of `A`. -/
def App.Produces (A : App) (history : List Event) : Prop :=
  ∃ (trace : List (TraceItem A)) (state : A.State) (pending : A.Pending),
    A.Run trace state pending ∧ httpEvents trace = history

/-! ## What can be said of procedures -/

/-- Every action that the procedure may take, whatever the results before it, is `allowed`. -/
def Procedure.AllActions {Action Result : Type} (allowed : Action → Prop) :
    Procedure Action Result → Prop
  | .respond _ => True
  | .perform action next => allowed action ∧ ∀ result, (next result).AllActions allowed

/-- `procedure.Follows possible rest`: after some actions with `possible` results, `rest` is what is
left of `procedure`. -/
inductive Procedure.Follows {Action Result : Type} (possible : Action → Result → Prop)
    (procedure : Procedure Action Result) : Procedure Action Result → Prop
  | start : procedure.Follows possible procedure
  | perform {action : Action} {next : Result → Procedure Action Result} {result : Result} :
      procedure.Follows possible (.perform action next) →
      possible action result →
      procedure.Follows possible (next result)

/-- Taking only actions with `possible` results, `procedure` gives `response`. -/
def Procedure.Reaches {Action Result : Type} (possible : Action → Result → Prop)
    (procedure : Procedure Action Result) (response : Response) : Prop :=
  procedure.Follows possible (.respond response)

/-- In `trace`, the request `requestId` performed `action` and got `result`. -/
def Performed {A : App} (trace : List (TraceItem A)) (requestId : ReqId) (action : A.Action)
    (result : A.Result) : Prop :=
  ∃ stateBefore : A.State, .action requestId action result stateBefore ∈ trace

/-- Every request performs `actionOf request`, and nothing else. -/
def App.SingleAction (A : App) (actionOf : Request → A.Action)
    (responseOf : Request → A.Result → Response) : Prop :=
  ∀ request : Request,
    A.procedure request =
      .perform (actionOf request) fun result => .respond (responseOf request result)

/-! ## Actions that know their request -/

/-- `procedure`, with `request` attached to each of its actions. -/
def Procedure.tag {Action Result : Type} (request : Request) :
    Procedure Action Result → Procedure (Request × Action) Result
  | .respond response => .respond response
  | .perform action next => .perform (request, action) fun result => (next result).tag request

/-- A model whose `step` sees the request that acts. If `step` reads the credentials off the
request, no procedure can act with others: it needs no proof for each procedure, as
`App.Run.action_allowed` does. That the request is the one that arrived is
`App.withRequest_request`. -/
def App.withRequest {State Action Result : Type} (initial : State)
    (step : State → Request → Action → Result → State → Prop)
    (procedure : Request → Procedure Action Result)
    (environment : State → State → Prop := fun _ _ => False) : App where
  State := State
  Action := Request × Action
  Result := Result
  initial := initial
  step stateBefore tagged result stateAfter :=
    step stateBefore tagged.1 tagged.2 result stateAfter
  procedure request := (procedure request).tag request
  environment := environment

end Wandler
