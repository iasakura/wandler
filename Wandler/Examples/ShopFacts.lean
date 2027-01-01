/-
Facts about the runs of the shop (`Wandler/Examples/Shop.lean`), for the theorems in
`Wandler/Examples/ShopHistory.lean`.

There is one idea in them. What an action learns about a token or an order stays true: a token
belongs to one user for ever (`same_user`), and an order keeps its amount and its outcome
(`HasAmount`, `IsSettled`). So two requests that learn something about the same order learn the same,
whichever of them acts first, and a request that arrives after the response to another one finds
what that one has learned (`learns_apart`).
-/
module

public import Wandler.Examples.Shop

@[expose] public section

noncomputable section

namespace Wandler.Shop

open Perennial

/-! ## What a request does -/

section requests
variable {request : Request}

/-- The only route that matches a request gets it. -/
theorem routedProcedure_only {Action Result : Type}
    {routes : List (Route (RouteProcedure Action Result))} (unambiguous : Unambiguous routes)
    {segments : List Bytes} (path : request.pathSegments = some segments)
    {route : Route (RouteProcedure Action Result)} (mem : route ∈ routes)
    (isMatch : route.matches request.method segments)
    (only : ∀ other ∈ routes, other.matches request.method segments → other = route) :
    routedProcedure routes request = route.handler request (route.pattern.values segments) := by
  obtain ⟨chosen, found⟩ :=
    Option.isSome_iff_exists.1 (chosenRoute_isSome unambiguous mem isMatch)
  obtain ⟨mem', isMatch', -⟩ := chosenRoute_spec found
  cases only chosen mem' isMatch'
  unfold routedProcedure routing
  simp only [path, found]

theorem routes_unambiguous : Unambiguous routes := by
  simp only [Unambiguous, routes, List.pairwise_cons]
  simp [ascii]; decide

theorem procedure_login {user : UserName} (method : request.method = ascii "POST")
    (path : request.pathSegments = some [ascii "login", user]) (nonempty : user ≠ []) :
    routedProcedure routes request = actOnce (.login user request.body) := by
  refine (routedProcedure_only (route := routes[0]) routes_unambiguous path (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, nonempty]
  · simp [routes, Route.matches, Pattern.matches, method, ascii]
  · simp [routes, Pattern.values, segmentOf, Param.values]

theorem procedure_login_empty (path : request.pathSegments = some [ascii "login", []]) :
    routedProcedure routes request = .respond { status := 404, body := ascii "Not Found\n" } := by
  unfold routedProcedure routing
  simp [path, chosenRoute, allowedMethods, routes, Route.matches, Pattern.matches,
    PatternSegment.matches, ascii]

theorem procedure_logout (method : request.method = ascii "POST")
    (path : request.pathSegments = some [ascii "logout"]) :
    routedProcedure routes request = withToken request fun token => actOnce (.logout token) := by
  refine (routedProcedure_only (route := routes[1]) routes_unambiguous path (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method]
  · simp [routes, Route.matches, Pattern.matches, method, ascii]
  · simp [routes]

theorem procedure_place {key : OrderKey} (method : request.method = ascii "PUT")
    (path : request.pathSegments = some [ascii "orders", key]) (nonempty : key ≠ []) :
    routedProcedure routes request = withToken request fun token =>
      if IsKey key ∧ IsAmount request.body then placeProcedure token key request.body
      else .respond badRequest := by
  refine (routedProcedure_only (route := routes[2]) routes_unambiguous path (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, nonempty]
  · simp [routes, Route.matches, method, ascii]
  · simp [routes, Pattern.values, segmentOf, Param.values]

theorem procedure_read {key : OrderKey} (method : request.method = ascii "GET")
    (path : request.pathSegments = some [ascii "orders", key]) (nonempty : key ≠ []) :
    routedProcedure routes request = withToken request fun token =>
      if IsKey key then actOnce (.read token key) else .respond badRequest := by
  refine (routedProcedure_only (route := routes[3]) routes_unambiguous path (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, nonempty]
  · simp [routes, Route.matches, method, ascii]
  · simp [routes, Pattern.values, segmentOf, Param.values]

/-- What a request may ask for. Whatever it does, it does with the user name, the password, the token
and the amount that came with it. -/
def Asks (request : Request) : Action → Prop
  | .login user password =>
    request.method = ascii "POST" ∧ request.pathSegments = some [ascii "login", user] ∧
      request.body = password
  | .logout token => tokenOf request = token
  | .place token key amount =>
    request.method = ascii "PUT" ∧ request.pathSegments = some [ascii "orders", key] ∧ key ≠ [] ∧
      tokenOf request = token ∧ request.body = amount ∧ IsKey key ∧ IsAmount amount
  | .settle _ key _ =>
    request.method = ascii "PUT" ∧ request.pathSegments = some [ascii "orders", key] ∧ key ≠ []
  | .read token _ => tokenOf request = token

/-- The cases of what a request does. -/
inductive ShopRequest (request : Request) : ShopProcedure → Prop
  | once {action : Action} : Asks request action →
      (∀ (token : Token) (key : OrderKey) (amount : Amount), action ≠ .place token key amount) →
      (∀ (tenant : TenantName) (key : OrderKey) (outcome : Outcome),
        action ≠ .settle tenant key outcome) →
      ShopRequest request (actOnce action)
  | place {key : OrderKey} : Asks request (.place (tokenOf request) key request.body) →
      ShopRequest request (placeProcedure (tokenOf request) key request.body)
  | respond {response : Response} : ShopRequest request (.respond response)

theorem procedure_cases (request : Request) :
    ShopRequest request (routedProcedure routes request) := by
  rcases routedProcedure_cases routes request with
    ⟨route, mem, values, ⟨method, segments, path, hmatch, rfl⟩, does⟩ | ⟨response, _, does⟩
  · rw [does]
    simp only [routes, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · obtain ⟨user, rfl, -, value⟩ := Pattern.matches_constant_named hmatch
      dsimp only; rw [value]
      exact .once ⟨method, path, rfl⟩ (by simp) (by simp)
    · dsimp only [withToken]
      split
      · exact .respond
      · exact .once rfl (by simp) (by simp)
    all_goals
      obtain ⟨key, rfl, nonempty, value⟩ := Pattern.matches_constant_named hmatch
      dsimp only [withToken]; rw [value]
      split
      · exact .respond
      split
    · next valid => exact .place ⟨method, path, nonempty, rfl, rfl, valid.1, valid.2⟩
    · exact .respond
    · exact .once rfl (by simp) (by simp)
    · exact .respond
  · rw [does]; exact .respond

end requests

/-! ## How far a procedure has got -/

section procedures
variable {possible : CallAction Action → CallResult Result → Prop} {token : Token} {key : OrderKey}
  {amount : Amount} {rest : ShopProcedure}

/-- What is left of a procedure with one action. -/
inductive OnceAt (possible : CallAction Action → CallResult Result → Prop) (action : Action) :
    ShopProcedure → Prop
  | start : OnceAt possible action (actOnce action)
  | answered {result : Result} : possible (.own action) (.own result) →
      OnceAt possible action (.respond result.response)
  | failed : OnceAt possible action (.respond Result.unavailable.response)

theorem onceAt {action : Action} (follows : (actOnce action).Follows possible rest) :
    OnceAt possible action rest := by
  rcases Procedure.Follows.head follows with rfl | ⟨result, happened, follows⟩
  · exact .start
  · cases result <;> cases Procedure.Follows.of_respond follows
    · exact .answered happened
    all_goals exact .failed

/-- What is left of a `PUT`, and what has happened until then. -/
inductive PlaceAt (possible : CallAction Action → CallResult Result → Prop) (token : Token)
    (key : OrderKey) (amount : Amount) : ShopProcedure → Prop
  | start : PlaceAt possible token key amount (placeProcedure token key amount)
  | answered {result : Result} : possible (.own (.place token key amount)) (.own result) →
      PlaceAt possible token key amount (.respond result.response)
  | failed : PlaceAt possible token key amount (.respond Result.unavailable.response)
  | asks {tenant : TenantName} :
      possible (.own (.place token key amount)) (.own (.charge tenant)) →
      PlaceAt possible token key amount
        (.ask (chargeCall tenant key amount) (settleProcedure tenant key))
  | waits {tenant : TenantName} {number : Nat} :
      possible (.own (.place token key amount)) (.own (.charge tenant)) →
      possible (.start (chargeCall tenant key amount)) (.started number) →
      PlaceAt possible token key amount (.await number (settleProcedure tenant key))
  | settles {tenant : TenantName} {number : Nat} {answer : Bytes} {outcome : Outcome}
      {rest : ShopProcedure} :
      possible (.own (.place token key amount)) (.own (.charge tenant)) →
      possible (.start (chargeCall tenant key amount)) (.started number) →
      possible (.finish number) (.answered answer) → outcomeOf answer = some outcome →
      OnceAt possible (.settle tenant key outcome) rest → PlaceAt possible token key amount rest

theorem placeAt (follows : (placeProcedure token key amount).Follows possible rest) :
    PlaceAt possible token key amount rest := by
  rcases Procedure.Follows.head follows with rfl | ⟨result, placed, follows⟩
  · exact .start
  cases result with
  | own result =>
    cases result with
    | charge tenant =>
      rcases Procedure.Follows.head follows with rfl | ⟨result, started, follows⟩
      · exact .asks placed
      have noAnswer (follows : (settleProcedure tenant key none).Follows possible rest) :
          PlaceAt possible token key amount rest := by
        cases Procedure.Follows.of_respond follows
        exact .answered placed
      cases result with
      | started number =>
        rcases Procedure.Follows.head follows with rfl | ⟨result, finished, follows⟩
        · exact .waits placed started
        cases result with
        | answered answer =>
          change (settleProcedure tenant key (some answer)).Follows possible rest at follows
          unfold settleProcedure at follows
          rw [Option.bind_some] at follows
          split at follows
          · next outcome understood =>
            exact .settles placed started finished understood (onceAt follows)
          · cases Procedure.Follows.of_respond follows
            exact .answered placed
        | _ => exact noAnswer follows
      | _ => exact noAnswer follows
    | _ =>
      cases Procedure.Follows.of_respond follows
      exact .answered placed
  | _ =>
    cases Procedure.Follows.of_respond follows
    exact .failed

end procedures

/-! ## What an action learns stays true -/

/-- Some order is at `place`, a tenant and a key, and has this amount. -/
def HasAmount (place : TenantName × OrderKey) (amount : Amount) (state : State) : Prop :=
  ∃ orderState : OrderState, state.orders !! place = some ⟨amount, orderState⟩

/-- Some order is at `place`, and is settled so. -/
def IsSettled (place : TenantName × OrderKey) (outcome : Outcome) (state : State) : Prop :=
  ∃ amount : Amount, state.orders !! place = some ⟨amount, .settled outcome⟩

/-- No action of the shop undoes `fact`. -/
def Lasts (settings : Settings) (fact : State → Prop) : Prop :=
  ∀ (before after : State) (action : Action) (result : Result),
    Step settings before action result after → fact before → fact after

section steps
variable {settings : Settings} {before after : State} {action : Action} {result : Result}

theorem hasAmount_lasts (place : TenantName × OrderKey) (amount : Amount) :
    Lasts settings (HasAmount place amount) := by
  rintro before after action result step ⟨orderState, here⟩
  cases step with
  | @place _ key _ tenant _ none =>
    refine ⟨orderState, ?_⟩
    rw [GMap.lookup_insert_ne _ _ (fun same => by rw [same, here] at none; cases none)]
    exact here
  | @settle tenant key _ outcome placed =>
    unfold HasAmount
    rw [GMap.lookup_insert_eq_iff]
    split
    · next same =>
      rw [same, here] at placed
      cases placed
      exact ⟨_, rfl⟩
    · exact ⟨_, here⟩
  | _ => exact ⟨_, here⟩

theorem isSettled_lasts (place : TenantName × OrderKey) (outcome : Outcome) :
    Lasts settings (IsSettled place outcome) := by
  rintro before after action result step ⟨amount, here⟩
  refine ⟨amount, ?_⟩
  cases step with
  | place _ none =>
    rw [GMap.lookup_insert_ne _ _ (fun same => by rw [same, here] at none; cases none)]
    exact here
  | settle placed =>
    rw [GMap.lookup_insert_ne _ _ (fun same => by rw [same, here] at placed; cases placed)]
    exact here
  | _ => exact here

/-- Once the token is a session of `user`, it is that or no session. -/
theorem session_lasts (token : Token) (user : UserName) :
    Lasts settings fun state =>
      state.sessions !! token = some (.of user) ∨ state.sessions !! token = some .ended := by
  intro before after action result step here
  cases step with
  | login _ unused =>
    rw [GMap.lookup_insert_ne _ _ (fun same => by
      rw [same] at unused; rcases here with here | here <;> rw [unused] at here <;> cases here)]
    exact here
  | logout _ =>
    rw [GMap.lookup_insert_eq_iff]
    split
    · exact .inr rfl
    · exact here
  | _ => exact here

theorem ended_lasts (token : Token) :
    Lasts settings fun state => state.sessions !! token = some .ended := by
  intro before after action result step here
  cases step with
  | login _ unused =>
    rw [GMap.lookup_insert_ne _ _ (fun same => by rw [same, here] at unused; cases unused)]
    exact here
  | logout _ =>
    rw [GMap.lookup_insert_eq_iff]
    split
    · rfl
    · exact here
  | _ => exact here

theorem State.tenantOf_eq {state : State} {token : Token} {tenant : TenantName} :
    state.tenantOf settings token = some tenant ↔
      ∃ user : UserName, state.sessions !! token = some (.of user) ∧
        settings.tenantOf user = some tenant := by
  unfold State.tenantOf
  split
  · next user session => simp [session]
  · next none =>
    constructor
    · intro h; cases h
    · rintro ⟨user, session, -⟩; exact absurd session (none user)

end steps

/-! ## Runs -/

section runs
variable {settings : Settings} {initial : State} {trace : List (TraceItem (app settings initial))}
  {state : WithCalls State} {pending : (app settings initial).Pending}

/-- In `trace`, the request `requestId` took an action of the shop, in the state `stateBefore`. -/
def Did (trace : List (TraceItem (app settings initial))) (requestId : ReqId) (action : Action)
    (result : Result) (stateBefore : State) : Prop :=
  ∃ calls : List Called,
    .action requestId (.own action) (.own result) ⟨stateBefore, calls⟩ ∈ trace

theorem Did.append {requestId : ReqId} {action : Action} {result : Result} {stateBefore : State}
    (did : Did trace requestId action result stateBefore)
    (trace' : List (TraceItem (app settings initial))) :
    Did (trace ++ trace') requestId action result stateBefore :=
  let ⟨calls, here⟩ := did; ⟨calls, List.mem_append_left _ here⟩

theorem did_of_performed {requestId : ReqId} {action : Action} {result : Result}
    (performed : Performed trace requestId (.own action) (.own result)) :
    ∃ stateBefore : State, Did trace requestId action result stateBefore :=
  let ⟨⟨stateBefore, calls⟩, here⟩ := performed; ⟨stateBefore, calls, here⟩

/-- Every action is allowed in the state in which it is taken. -/
theorem Did.step (run : (app settings initial).Run trace state pending) {requestId : ReqId}
    {action : Action} {result : Result} {stateBefore : State}
    (did : Did trace requestId action result stateBefore) :
    ∃ stateAfter : State, Step settings stateBefore action result stateAfter := by
  obtain ⟨calls, here⟩ := did
  obtain ⟨past, rest, rfl⟩ := List.append_of_mem here
  obtain ⟨_, _, _, -, -, step⟩ := run.at_action
  cases step with
  | own step => exact ⟨_, step⟩

/-- What the request asked for. -/
theorem Did.asked (run : (app settings initial).Run trace state pending) {requestId : ReqId}
    {action : Action} {result : Result} {stateBefore : State}
    (did : Did trace requestId action result stateBefore) :
    ∃ request : Request, .req requestId request ∈ httpEvents trace ∧ Asks request action := by
  obtain ⟨calls, here⟩ := did
  refine run.action_allowed (allowed := fun request (action : CallAction Action) =>
    ∀ own : Action, action = .own own → Asks request own) (fun request => ?_) here |>.imp
    fun request => And.imp_right fun asks => asks _ rfl
  have cases := procedure_cases request
  change (routedProcedure routes request).AllActions _
  generalize routedProcedure routes request = procedure at cases
  have once {action : Action} (asks : Asks request action) :
      (actOnce action).AllActions fun action => ∀ own : Action, action = .own own →
        Asks request own :=
    ⟨fun _ same => by cases same; exact asks, fun result => by cases result <;> trivial⟩
  cases cases with
  | once asks _ _ => exact once asks
  | respond => trivial
  | @place key asks =>
    refine ⟨fun _ same => by cases same; exact asks, fun result => ?_⟩
    have settles (tenant : TenantName) (answer : Option Bytes) :
        (settleProcedure tenant key answer).AllActions fun action => ∀ own : Action,
          action = .own own → Asks request own := by
      unfold settleProcedure
      split
      · exact once ⟨asks.1, asks.2.1, asks.2.2.1⟩
      · trivial
    cases result with
    | own result =>
      cases result with
      | charge tenant =>
        refine ⟨(fun _ same => by cases same), fun result => ?_⟩
        cases result with
        | started number =>
          refine ⟨(fun _ same => by cases same), fun result => ?_⟩
          cases result <;> exact settles tenant _
        | _ => exact settles tenant none
      | _ => trivial
    | _ => trivial

/-- The request has learned `fact`: it was true after an action of the request. -/
def Learned (trace : List (TraceItem (app settings initial))) (requestId : ReqId)
    (fact : State → Prop) : Prop :=
  ∃ (action : Action) (result : Result) (stateBefore : State),
    Did trace requestId action result stateBefore ∧
      ∀ stateAfter : State, Step settings stateBefore action result stateAfter → fact stateAfter

/-- What a request has learned is true from then on. -/
theorem Learned.now {fact : State → Prop} {requestId : ReqId}
    (learned : Learned trace requestId fact) (lasts : Lasts settings fact)
    (run : (app settings initial).Run trace state pending) : fact state.value := by
  obtain ⟨action, result, stateBefore, ⟨calls, here⟩, known⟩ := learned
  obtain ⟨past, rest, rfl⟩ := List.append_of_mem here
  rw [List.append_cons] at run
  refine App.Run.stable (A := app settings initial) (fun state : WithCalls State => fact state.value)
    (fun _ _ _ _ acts held => ?_) (fun _ _ run => ?_) run
  · cases acts with
    | own step => exact lasts _ _ _ _ step held
    | _ => exact held
  · obtain ⟨_, _, _, -, acts⟩ := run.snoc
    cases acts with
    | own step => exact known _ step

/-- So it is true in the state in which another request acts later. -/
theorem Learned.later {fact : State → Prop} {trace' : List (TraceItem (app settings initial))}
    {requestId laterId : ReqId} (learned : Learned trace requestId fact)
    (lasts : Lasts settings fact)
    (run : (app settings initial).Run (trace ++ trace') state pending) {action : Action}
    {result : Result} {stateBefore : State} (did : Did trace' laterId action result stateBefore) :
    fact stateBefore := by
  obtain ⟨calls, here⟩ := did
  obtain ⟨past, rest, rfl⟩ := List.append_of_mem here
  rw [← List.append_assoc] at run
  obtain ⟨_, _, _, run, -, -⟩ := run.at_action
  obtain ⟨action, result, stateBefore, did, known⟩ := learned
  exact Learned.now ⟨action, result, stateBefore, did.append past, known⟩ lasts run

/-! ### Tokens -/

theorem Did.login_learns {requestId : ReqId} {user : UserName} {password : Password} {token : Token}
    {stateBefore : State}
    (did : Did trace requestId (.login user password) (.issued token) stateBefore) :
    Learned trace requestId fun state =>
      state.sessions !! token = some (.of user) ∨ state.sessions !! token = some .ended :=
  ⟨_, _, _, did, fun stateAfter step => by cases step; exact .inl (GMap.lookup_insert _ _ _)⟩

theorem Did.logout_learns {requestId : ReqId} {token : Token} {stateBefore : State}
    (did : Did trace requestId (.logout token) .loggedOut stateBefore) :
    Learned trace requestId fun state => state.sessions !! token = some .ended :=
  ⟨_, _, _, did, fun stateAfter step => by cases step; exact GMap.lookup_insert _ _ _⟩

/-- A token is issued to one user. Whoever acts with it, at any time, acts as this user. -/
theorem same_user (run : (app settings initial).Run trace state pending)
    {loginId requestId : ReqId} {user other : UserName} {password : Password} {token : Token}
    {action : Action} {result : Result} {stateAtLogin stateBefore : State}
    (issued : Did trace loginId (.login user password) (.issued token) stateAtLogin)
    (did : Did trace requestId action result stateBefore)
    (session : stateBefore.sessions !! token = some (.of other)) : other = user := by
  obtain ⟨calls, here⟩ := did
  obtain ⟨past, rest, rfl⟩ := List.append_of_mem here
  obtain ⟨callsAtLogin, here'⟩ := issued
  rcases List.mem_append.1 here' with early | late
  · -- the login came first
    have := (Did.login_learns ⟨_, early⟩).later (session_lasts token user) run
      (action := action) (result := result) (stateBefore := stateBefore) (laterId := requestId)
      ⟨_, List.mem_cons_self⟩
    rw [session] at this
    rcases this with h | h <;> cases h
    rfl
  exfalso
  have unused {stateAfter : State} (step : Step settings stateAtLogin (.login user password)
      (.issued token) stateAfter) : stateAtLogin.sessions !! token = none := by
    cases step; assumption
  rcases List.mem_cons.1 late with same | late
  · cases same
    obtain ⟨_, step⟩ := Did.step run ⟨_, here⟩
    rw [unused step] at session
    cases session
  · -- the action came first, and the token was in use
    obtain ⟨_, step⟩ := Did.step run ⟨callsAtLogin, here'⟩
    rw [List.append_cons] at run
    have := Learned.later (trace := past ++ [_]) (requestId := requestId)
      (fact := fun state =>
        state.sessions !! token = some (.of other) ∨ state.sessions !! token = some .ended)
      ⟨action, result, stateBefore, ⟨calls, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩,
        fun _ step => session_lasts token other _ _ _ _ step (.inl session)⟩
      (session_lasts token other) run ⟨_, late⟩
    rw [unused step] at this
    rcases this with h | h <;> cases h

/-- The run before an action. -/
theorem Did.before (run : (app settings initial).Run trace state pending) {requestId : ReqId}
    {action : Action} {result : Result} {stateBefore : State}
    (did : Did trace requestId action result stateBefore) :
    ∃ (past rest : List (TraceItem (app settings initial))) (calls : List Called)
      (pendingBefore : (app settings initial).Pending)
      (next : CallResult Result → ShopProcedure),
      trace = past ++ .action requestId (.own action) (.own result) ⟨stateBefore, calls⟩ :: rest ∧
      (app settings initial).Run past ⟨stateBefore, calls⟩ pendingBefore ∧
      pendingBefore requestId = some (.perform (.own action) next) := by
  obtain ⟨calls, here⟩ := did
  obtain ⟨past, rest, rfl⟩ := List.append_of_mem here
  obtain ⟨pendingBefore, _, next, run, left, -⟩ := run.at_action
  exact ⟨past, rest, calls, pendingBefore, next, rfl, run, left⟩

theorem run_nil {state : WithCalls State} (run : (app settings initial).Run [] state pending) :
    state = ⟨initial, []⟩ := by
  generalize isEmpty : ([] : List (TraceItem (app settings initial))) = trace at run
  cases run with
  | start => rfl
  | _ => simp at isEmpty

/-- Every session comes from a login with the right password. -/
theorem session_from_login (noSessions : ∀ token : Token, initial.sessions !! token = none)
    (run : (app settings initial).Run trace state pending) {token : Token} {user : UserName}
    (session : state.value.sessions !! token = some (.of user)) :
    ∃ (loginId : ReqId) (password : Password) (stateBefore : State),
      settings.passwordOf user = some password ∧
      Did trace loginId (.login user password) (.issued token) stateBefore := by
  induction trace using snocInduction generalizing state pending with
  | nil => rw [run_nil run, noSessions] at session; cases session
  | snoc trace item ih =>
    obtain ⟨before, _, run, moves⟩ := run.snoc
    have old (session : before.value.sessions !! token = some (.of user)) :=
      (ih run session).imp fun _ => Exists.imp fun _ => Exists.imp fun _ =>
        And.imp_right (·.append [item])
    cases item with
    | http _ => cases moves; exact old session
    | environment _ _ => exact moves.2.2.elim
    | action requestId action result stateBefore =>
      obtain ⟨rfl, acts⟩ := moves
      cases acts with
      | @own before after calls action result step =>
        cases step with
        | @login user' password token' right unused =>
          simp only at session
          rw [GMap.lookup_insert_eq_iff] at session
          split at session
          · next same =>
            cases same; cases session
            exact ⟨requestId, password, before, right, calls,
              List.mem_append_right _ (List.mem_singleton.2 rfl)⟩
          · exact old session
        | logout _ =>
          simp only at session
          rw [GMap.lookup_insert_eq_iff] at session
          split at session
          · cases session
          · exact old session
        | _ => exact old session
      | _ => exact old session

/-! ### Orders -/

/-- Every order comes from a `PUT` with its amount, with a token of its tenant. -/
theorem order_from_place (noOrders : ∀ place, initial.orders !! place = none)
    (run : (app settings initial).Run trace state pending) {tenant : TenantName} {key : OrderKey}
    {order : Order} (here : state.value.orders !! (tenant, key) = some order) :
    ∃ (requestId : ReqId) (token : Token) (stateBefore : State),
      Did trace requestId (.place token key order.amount) (.charge tenant) stateBefore ∧
      stateBefore.tenantOf settings token = some tenant := by
  induction trace using snocInduction generalizing state pending order with
  | nil => rw [run_nil run, noOrders] at here; cases here
  | snoc trace item ih =>
    obtain ⟨before, _, run, moves⟩ := run.snoc
    have old {order' : Order} (here : before.value.orders !! (tenant, key) = some order')
        (same : order'.amount = order.amount) :=
      (ih run here).imp fun _ => Exists.imp fun _ => Exists.imp fun _ =>
        And.imp_left fun did => (same ▸ did).append [item]
    cases item with
    | http _ => cases moves; exact old here rfl
    | environment _ _ => exact moves.2.2.elim
    | action requestId action result stateBefore =>
      obtain ⟨rfl, acts⟩ := moves
      cases acts with
      | @own before after calls action result step =>
        cases step with
        | @place token key' amount tenant' session unused =>
          simp only at here
          rw [GMap.lookup_insert_eq_iff] at here
          split at here
          · next same =>
            cases same; cases here
            exact ⟨requestId, token, before,
              ⟨calls, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩, session⟩
          · exact old here rfl
        | settle placed =>
          simp only at here
          rw [GMap.lookup_insert_eq_iff] at here
          split at here
          · next same => cases same; cases here; exact old placed rfl
          · exact old here rfl
        | _ => exact old here rfl
      | _ => exact old here rfl

/-- Every settled order was settled by an action that said so. -/
theorem settled_from_settle (noOrders : ∀ place, initial.orders !! place = none)
    (run : (app settings initial).Run trace state pending) {tenant : TenantName} {key : OrderKey}
    {outcome : Outcome} (here : IsSettled (tenant, key) outcome state.value) :
    ∃ (requestId : ReqId) (stateBefore : State),
      Did trace requestId (.settle tenant key outcome) (.settled outcome) stateBefore := by
  induction trace using snocInduction generalizing state pending with
  | nil =>
    obtain ⟨amount, here⟩ := here
    rw [run_nil run, noOrders] at here; cases here
  | snoc trace item ih =>
    obtain ⟨before, _, run, moves⟩ := run.snoc
    have old (here : IsSettled (tenant, key) outcome before.value) :=
      (ih run here).imp fun _ => Exists.imp fun _ did => did.append [item]
    cases item with
    | http _ => cases moves; exact old here
    | environment _ _ => exact moves.2.2.elim
    | action requestId action result stateBefore =>
      obtain ⟨rfl, acts⟩ := moves
      cases acts with
      | @own before after calls action result step =>
        cases step with
        | place _ _ =>
          obtain ⟨amount, here⟩ := here
          simp only at here
          rw [GMap.lookup_insert_eq_iff] at here
          split at here
          · cases here
          · exact old ⟨_, here⟩
        | settle placed =>
          obtain ⟨amount, here⟩ := here
          simp only at here
          rw [GMap.lookup_insert_eq_iff] at here
          split at here
          · next same =>
            cases same; cases here
            exact ⟨requestId, before, calls, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩
          · exact old ⟨_, here⟩
        | _ => exact old here
      | _ => exact old here

/-- The `PUT` that is told to ask the provider has an order with its amount. -/
theorem Did.charge_learns (run : (app settings initial).Run trace state pending) {requestId : ReqId}
    {token : Token} {key : OrderKey} {amount : Amount} {tenant : TenantName} {stateBefore : State}
    (did : Did trace requestId (.place token key amount) (.charge tenant) stateBefore) :
    stateBefore.tenantOf settings token = some tenant ∧
      Learned trace requestId (HasAmount (tenant, key) amount) := by
  obtain ⟨_, step⟩ := Did.step run did
  refine ⟨by cases step <;> assumption, _, _, _, did, fun stateAfter step => ?_⟩
  cases step with
  | place _ _ => exact ⟨_, GMap.lookup_insert _ _ _⟩
  | placeAgain _ here => exact ⟨_, here⟩

end runs

end Wandler.Shop
