/-
A tenant of the shop cannot tell that there are others.

`other_tenants_change_nothing`: take away all requests of the users of other tenants from what
clients see, with the answers to them, and the calls for their orders. What is left is again
something that the shop may do. So no answer to a tenant says anything about what others did, not
even that they did something: the same answers can come when there is nobody else.

The proof runs the shop twice, side by side, once with all requests and once with those that are kept
(`runs_without`). The second shop has the same sessions and orders of the tenant, and no others
(`Hides`).

The theorem is about which answers can come. That they come later when others keep the shop busy, or
that the server chooses tokens in a way that tells how many it has issued, is not ruled out.
-/
module

public import Wandler.Examples.ShopHistory

@[expose] public section

noncomputable section

namespace Wandler.Shop

open Perennial

/-! ## The statement -/

/-- The request `request` is from `user`: it is a login of `user`, or has a token that `user` got. -/
def IsFrom (history : List Event) (request : Request) (user : UserName) : Prop :=
  IsLogin request user ∨
    (∀ other : UserName, ¬ IsLogin request other) ∧ GotToken history user (tokenOf request)

/-- The request that an event is about. -/
def requestOf : Event → ReqId
  | .req requestId _ | .bad requestId _ | .resp requestId _ | .junk requestId => requestId

/-- The part of `history` that is about the requests that are `kept`. -/
def onlyKept (kept : ReqId → Bool) (history : List Event) : List Event :=
  history.filter fun event => kept (requestOf event)

/-! ## Lists of which a part is kept -/

/-- The elements of `list` at the places where `flags` is true. -/
def pick {α : Type} : (flags : List Bool) → (list : List α) → List α
  | true :: flags, a :: list => a :: pick flags list
  | false :: flags, _ :: list => pick flags list
  | _, _ => []

/-- Where the element `number` of a list is in what is kept of it. -/
def position : (flags : List Bool) → (number : Nat) → Nat
  | [], _ => 0
  | _, 0 => 0
  | true :: flags, number + 1 => position flags number + 1
  | false :: flags, number + 1 => position flags number

section pick
variable {α β : Type}

theorem pick_sublist (flags : List Bool) (list : List α) : (pick flags list).Sublist list := by
  induction flags generalizing list with
  | nil => cases list <;> exact List.nil_sublist _
  | cons flag flags ih =>
    cases list with
    | nil => cases flag <;> exact List.nil_sublist _
    | cons a list =>
      cases flag
      · exact (ih list).cons a
      · exact (ih list).cons_cons a

theorem pick_append {flags : List Bool} {list : List α} (length : flags.length = list.length)
    (flag : Bool) (a : α) :
    pick (flags ++ [flag]) (list ++ [a]) = pick flags list ++ if flag then [a] else [] := by
  induction flags generalizing list with
  | nil =>
    cases list with
    | nil => cases flag <;> rfl
    | cons _ _ => cases length
  | cons first flags ih =>
    cases list with
    | nil => cases length
    | cons b list =>
      have ih := ih (Nat.succ.inj length)
      cases first <;> simp [pick, ih]

theorem pick_forall₂ {R : α → β → Prop} {list : List α} {list' : List β}
    (all : List.Forall₂ R list list') (flags : List Bool) :
    List.Forall₂ R (pick flags list) (pick flags list') := by
  induction all generalizing flags with
  | nil => cases flags <;> first | exact .nil | (next flag _ => cases flag <;> exact .nil)
  | cons head _ ih =>
    cases flags with
    | nil => exact .nil
    | cons flag flags =>
      cases flag
      · exact ih flags
      · exact .cons head (ih flags)

theorem position_append {flags : List Bool} {number : Nat} (inside : number < flags.length)
    (more : List Bool) : position (flags ++ more) number = position flags number := by
  induction flags generalizing number with
  | nil => cases inside
  | cons flag flags ih =>
    cases number with
    | zero => cases flag <;> rfl
    | succ number =>
      have ih := ih (Nat.lt_of_succ_lt_succ inside)
      cases flag <;> simp [position, ih]

theorem position_length {flags : List Bool} {list : List α} (length : flags.length = list.length)
    (flag : Bool) : position (flags ++ [flag]) flags.length = (pick flags list).length := by
  induction flags generalizing list with
  | nil =>
    cases list with
    | nil => cases flag <;> rfl
    | cons _ _ => cases length
  | cons first flags ih =>
    cases list with
    | nil => cases length
    | cons _ list =>
      have ih := ih (Nat.succ.inj length)
      cases first <;> simp [position, pick, ih]

theorem pick_kept {flags : List Bool} {list : List α} {number : Nat}
    (kept : flags[number]? = some true) : (pick flags list)[position flags number]? = list[number]? := by
  induction flags generalizing list number with
  | nil => cases kept
  | cons flag flags ih =>
    cases list with
    | nil => cases flag <;> simp [pick]
    | cons a list =>
      cases number with
      | zero => cases kept; rfl
      | succ number => cases flag <;> simpa [pick, position] using ih (by simpa using kept)

theorem pick_set {flags : List Bool} {number : Nat} {flag : Bool}
    (here : flags[number]? = some flag) (list : List α) (a : α) :
    pick flags (list.set number a) =
      if flag then (pick flags list).set (position flags number) a else pick flags list := by
  induction flags generalizing list number with
  | nil => cases here
  | cons first flags ih =>
    cases list with
    | nil => cases first <;> cases flag <;> simp [pick]
    | cons b list =>
      cases number with
      | zero => cases here; cases flag <;> simp [pick, position]
      | succ number =>
        have ih := ih (by simpa using here) list
        cases first <;> cases flag <;> simp [pick, position, ih]

end pick

/-! ## Histories of which a part is kept -/

section histories
variable {kept : ReqId → Bool}

theorem onlyKept_append (history later : List Event) :
    onlyKept kept (history ++ later) = onlyKept kept history ++ onlyKept kept later :=
  List.filter_append ..

theorem onlyKept_kept {event : Event} (keep : kept (requestOf event) = true) :
    onlyKept kept [event] = [event] := by simp [onlyKept, keep]

theorem onlyKept_hidden {event : Event} (hide : kept (requestOf event) = false) :
    onlyKept kept [event] = [] := by simp [onlyKept, hide]

theorem arrived_onlyKept {history : List Event} {requestId : ReqId} (keep : kept requestId = true) :
    Arrived (onlyKept kept history) requestId ↔ Arrived history requestId := by
  simp [Arrived, onlyKept, requestOf, keep]

theorem responded_onlyKept {history : List Event} {requestId : ReqId}
    (keep : kept requestId = true) :
    Responded (onlyKept kept history) requestId ↔ Responded history requestId := by
  simp [Responded, onlyKept, requestOf, keep]

theorem methodIn_onlyKept {history : List Event} {requestId : ReqId} (keep : kept requestId = true) :
    methodIn (onlyKept kept history) requestId = methodIn history requestId := by
  have same : requestIn (onlyKept kept history) requestId = requestIn history requestId := by
    unfold requestIn onlyKept
    rw [List.find?_filter]
    congr 1
    funext event
    cases event with
    | req otherId _ =>
      by_cases same : otherId = requestId
      · simp [same, requestOf, keep]
      · simp [same]
    | _ => simp
  rw [methodIn_eq, methodIn_eq, same]

theorem wf_onlyKept {history : List Event} (wf : Wf history) : Wf (onlyKept kept history) := by
  induction history using snocInduction with
  | nil => exact trivial
  | snoc history event ih =>
    obtain ⟨wf, allowed⟩ := (wf_snoc _ _).1 wf
    rw [onlyKept_append]
    cases keep : kept (requestOf event) with
    | false => rw [onlyKept_hidden keep, List.append_nil]; exact ih wf
    | true =>
      rw [onlyKept_kept keep, wf_snoc]
      refine ⟨ih wf, ?_⟩
      cases event with
      | req _ _ | bad _ _ => exact fun arrived => allowed ((arrived_onlyKept keep).1 arrived)
      | resp _ _ =>
        exact ⟨(arrived_onlyKept keep).2 allowed.1,
          fun responded => allowed.2 ((responded_onlyKept keep).1 responded)⟩
      | junk _ => exact allowed

/-- What clients get of an answer does not depend on other requests. -/
theorem wire_onlyKept (history : List Event) :
    wire (onlyKept kept history) = onlyKept kept (wire history) := by
  induction history using snocInduction with
  | nil => rfl
  | snoc history event ih =>
    have about : requestOf (wireEvent history event) = requestOf event := by cases event <;> rfl
    rw [onlyKept_append, wire_snoc, onlyKept_append]
    cases keep : kept (requestOf event) with
    | false =>
      rw [onlyKept_hidden keep, onlyKept_hidden (about ▸ keep), List.append_nil, List.append_nil, ih]
    | true =>
      rw [onlyKept_kept keep, onlyKept_kept (about ▸ keep), wire_snoc, ih]
      cases event with
      | resp requestId _ =>
        dsimp only [wireEvent]
        rw [methodIn_onlyKept (requestId := requestId) keep]
      | _ => rfl

end histories

/-! ## The state without the other tenants -/

section without
variable {settings : Settings} {tenant : TenantName}
  -- the user that a token is issued to, at some time in the whole run
  {issued : Token → UserName → Prop}

/-- Whatever `issued` says about the token, it is for users of `tenant`. -/
def IsOurs (settings : Settings) (tenant : TenantName) (issued : Token → UserName → Prop)
    (token : Token) : Prop :=
  ∀ user : UserName, issued token user → settings.tenantOf user = some tenant

/-- Actions for users and orders of `tenant`, and those for nobody. -/
def Ours (settings : Settings) (tenant : TenantName) (issued : Token → UserName → Prop) :
    Action → Prop
  | .login user _ => settings.tenantOf user = some tenant
  | .logout token | .place token _ _ | .read token _ => IsOurs settings tenant issued token
  | .settle tenant' _ _ => tenant' = tenant
  | .health => True

/-- `state'` has the sessions and the orders of `tenant` in `state`, and no others. -/
structure Hides (settings : Settings) (tenant : TenantName) (issued : Token → UserName → Prop)
    (state state' : State) : Prop where
  orders (key : OrderKey) : state'.orders !! (tenant, key) = state.orders !! (tenant, key)
  ours (token : Token) : IsOurs settings tenant issued token →
    state'.sessions !! token = state.sessions !! token
  others (token : Token) : ¬ IsOurs settings tenant issued token → state'.sessions !! token = none
  /-- The sessions in `state` are issued. -/
  sound (token : Token) (user : UserName) :
    state.sessions !! token = some (.of user) → issued token user

variable {state state' stateAfter : State} {action : Action} {result : Result}

theorem Hides.tenantOf (hides : Hides settings tenant issued state state') {token : Token}
    (ours : IsOurs settings tenant issued token) :
    state'.tenantOf settings token = state.tenantOf settings token := by
  unfold State.tenantOf
  rw [hides.ours token ours]

theorem Hides.isTenant (hides : Hides settings tenant issued state state') {token : Token}
    {tenant' : TenantName} (ours : IsOurs settings tenant issued token)
    (acts : state.tenantOf settings token = some tenant') : tenant' = tenant := by
  obtain ⟨user, session, ofTenant⟩ := State.tenantOf_eq.1 acts
  have := ours user (hides.sound token user session)
  rw [ofTenant] at this
  exact Option.some.inj this

theorem Hides.notTenant (hides : Hides settings tenant issued state state')
    (one : ∀ {token : Token} {user user' : UserName}, issued token user → issued token user' →
      user = user') {token : Token} {tenant' : TenantName}
    (others : ¬ IsOurs settings tenant issued token)
    (acts : state.tenantOf settings token = some tenant') : tenant' ≠ tenant := by
  rintro rfl
  obtain ⟨user, session, ofTenant⟩ := State.tenantOf_eq.1 acts
  refine others fun user' got => ?_
  rw [one got (hides.sound token user session)]
  exact ofTenant

theorem Hides.setOrder (hides : Hides settings tenant issued state state') (key : OrderKey)
    (order : Order) :
    Hides settings tenant issued { state with orders := <[(tenant, key) := order]> state.orders }
      { state' with orders := <[(tenant, key) := order]> state'.orders } where
  orders key' := by
    dsimp only
    rw [GMap.lookup_insert_eq_iff, GMap.lookup_insert_eq_iff, hides.orders key']
  ours := hides.ours
  others := hides.others
  sound := hides.sound

theorem Hides.setSession (hides : Hides settings tenant issued state state') {token : Token}
    {session : Session} (ours : IsOurs settings tenant issued token)
    (sound : ∀ user : UserName, session = .of user → issued token user) :
    Hides settings tenant issued { state with sessions := <[token := session]> state.sessions }
      { state' with sessions := <[token := session]> state'.sessions } where
  orders := hides.orders
  ours token' ours' := by
    dsimp only
    rw [GMap.lookup_insert_eq_iff, GMap.lookup_insert_eq_iff, hides.ours token' ours']
  others token' others := by
    have apart : token ≠ token' := fun same => others (same ▸ ours)
    dsimp only
    rw [GMap.lookup_insert_ne _ _ apart]
    exact hides.others token' others
  sound token' user here := by
    dsimp only at here
    rw [GMap.lookup_insert_eq_iff] at here
    split at here
    · next same => subst same; exact sound user (Option.some.inj here)
    · exact hides.sound token' user here

/-- An action for `tenant` does without the others what it does with them. -/
theorem Hides.same (hides : Hides settings tenant issued state state')
    (one : ∀ {token : Token} {user user' : UserName}, issued token user → issued token user' →
      user = user')
    (ours : Ours settings tenant issued action)
    (issues : ∀ (user : UserName) (password : Password) (token : Token),
      action = .login user password → result = .issued token → issued token user)
    (step : Step settings state action result stateAfter) :
    ∃ stateAfter' : State, Step settings state' action result stateAfter' ∧
      Hides settings tenant issued stateAfter stateAfter' := by
  cases step with
  | @login user password token right fresh =>
    have got := issues user password token rfl rfl
    have mine : IsOurs settings tenant issued token := fun user' got' => one got got' ▸ ours
    exact ⟨_, .login right (by rw [hides.ours token mine]; exact fresh),
      hides.setSession mine fun user' same => by cases same; exact got⟩
  | @logout token user session =>
    exact ⟨_, .logout (by rw [hides.ours token ours]; exact session),
      hides.setSession ours fun _ same => by cases same⟩
  | place acts none =>
    cases hides.isTenant ours acts
    exact ⟨_, .place (by rw [hides.tenantOf ours]; exact acts) (by rw [hides.orders]; exact none),
      hides.setOrder _ _⟩
  | placeAgain acts here =>
    cases hides.isTenant ours acts
    exact ⟨_, .placeAgain (by rw [hides.tenantOf ours]; exact acts)
      (by rw [hides.orders]; exact here), hides⟩
  | placeSettled acts here =>
    cases hides.isTenant ours acts
    exact ⟨_, .placeSettled (by rw [hides.tenantOf ours]; exact acts)
      (by rw [hides.orders]; exact here), hides⟩
  | placeConflict acts here differs =>
    cases hides.isTenant ours acts
    exact ⟨_, .placeConflict (by rw [hides.tenantOf ours]; exact acts)
      (by rw [hides.orders]; exact here) differs, hides⟩
  | settle here =>
    cases ours
    exact ⟨_, .settle (by rw [hides.orders]; exact here), hides.setOrder _ _⟩
  | settleAgain here =>
    cases ours
    exact ⟨_, .settleAgain (by rw [hides.orders]; exact here), hides⟩
  | read acts here =>
    cases hides.isTenant ours acts
    exact ⟨_, .read (by rw [hides.tenantOf ours]; exact acts) (by rw [hides.orders]; exact here),
      hides⟩
  | readMissing acts none =>
    cases hides.isTenant ours acts
    exact ⟨_, .readMissing (by rw [hides.tenantOf ours]; exact acts)
      (by rw [hides.orders]; exact none), hides⟩
  | refused refuses =>
    refine ⟨_, .refused ?_, hides⟩
    cases action with
    | login _ _ => exact refuses
    | logout token => intro user; rw [hides.ours token ours]; exact refuses user
    | place token _ _ | read token _ => exact (hides.tenantOf ours).trans refuses
    | settle _ _ _ | health => exact refuses
  | health => exact ⟨_, .health, hides⟩
  | unavailable => exact ⟨_, .unavailable, hides⟩

/-- An action for another tenant changes nothing of `tenant`. -/
theorem Hides.other (hides : Hides settings tenant issued state state')
    (one : ∀ {token : Token} {user user' : UserName}, issued token user → issued token user' →
      user = user')
    (others : ¬ Ours settings tenant issued action)
    (issues : ∀ (user : UserName) (password : Password) (token : Token),
      action = .login user password → result = .issued token → issued token user)
    (step : Step settings state action result stateAfter) :
    Hides settings tenant issued stateAfter state' := by
  have setOrder {tenant' : TenantName} (other : tenant' ≠ tenant) (key : OrderKey) (order : Order) :
      Hides settings tenant issued
        { state with orders := <[(tenant', key) := order]> state.orders } state' :=
    { hides with
      orders := fun key' => by
        dsimp only
        rw [GMap.lookup_insert_ne _ _ (fun same => other (congrArg Prod.fst same))]
        exact hides.orders key' }
  have setSession {token : Token} {session : Session}
      (notOurs : ¬ IsOurs settings tenant issued token)
      (sound : ∀ user : UserName, session = .of user → issued token user) :
      Hides settings tenant issued
        { state with sessions := <[token := session]> state.sessions } state' :=
    { hides with
      ours := fun token' ours => by
        have apart : token ≠ token' := fun same => notOurs (same ▸ ours)
        dsimp only
        rw [GMap.lookup_insert_ne _ _ apart]
        exact hides.ours token' ours
      sound := fun token' user here => by
        dsimp only at here
        rw [GMap.lookup_insert_eq_iff] at here
        split at here
        · next same => subst same; exact sound user (Option.some.inj here)
        · exact hides.sound token' user here }
  cases step with
  | @login user password token _ _ =>
    have got := issues user password token rfl rfl
    exact setSession (fun ours => others (ours user got)) fun user' same => by cases same; exact got
  | logout _ => exact setSession others fun _ same => by cases same
  | place acts _ => exact setOrder (hides.notTenant one others acts) _ _
  | settle _ => exact setOrder others _ _
  | _ => exact hides

end without

/-! ## The run without the other tenants -/

section run
variable {settings : Settings} {provider : Bytes} {tenant : TenantName}
  {issued : Token → UserName → Prop}
  {flags : List Bool} {mine : Bool}

/-- What is left to do for a request, in the run with all requests and in the run with those that
are kept. It is the same, but the calls of the second run have other numbers. `mine` says whether it
is for `tenant`, and `flags` which calls are. -/
inductive Left (settings : Settings) (tenant : TenantName) (issued : Token → UserName → Prop)
    (flags : List Bool) (mine : Bool) : ShopProcedure → ShopProcedure → Prop
  | respond (response : Response) :
      Left settings tenant issued flags mine (.respond response) (.respond response)
  | once {action : Action} : (Ours settings tenant issued action ↔ mine = true) →
      Left settings tenant issued flags mine (actOnce action) (actOnce action)
  /-- A health check is for nobody, whatever token comes with it. -/
  | health : Left settings tenant issued flags mine (actOnce .health) (actOnce .health)
  | place {provider : Bytes} {token : Token} {key : OrderKey} {amount : Amount} :
      (IsOurs settings tenant issued token ↔ mine = true) →
      Left settings tenant issued flags mine (placeProcedure provider token key amount)
        (placeProcedure provider token key amount)
  | ask {tenant' : TenantName} {key : OrderKey} {call : Call} : (tenant' = tenant ↔ mine = true) →
      Left settings tenant issued flags mine (.ask call (settleProcedure tenant' key))
        (.ask call (settleProcedure tenant' key))
  | await {tenant' : TenantName} {key : OrderKey} {number : Nat} :
      (tenant' = tenant ↔ mine = true) → flags[number]? = some mine →
      Left settings tenant issued flags mine (.await number (settleProcedure tenant' key))
        (.await (position flags number) (settleProcedure tenant' key))

theorem Left.more {procedure procedure' : ShopProcedure}
    (left : Left settings tenant issued flags mine procedure procedure') (flag : Bool) :
    Left settings tenant issued (flags ++ [flag]) mine procedure procedure' := by
  cases left with
  | respond response => exact .respond response
  | once whose => exact .once whose
  | health => exact .health
  | place whose => exact .place whose
  | ask whose => exact .ask whose
  | @await _ _ number whose here =>
    have inside := (List.getElem?_eq_some_iff.1 here).1
    rw [← position_append inside [flag]]
    exact .await whose (by rw [List.getElem?_append_left inside]; exact here)

theorem Left.settle {tenant' : TenantName} (whose : tenant' = tenant ↔ mine = true)
    (key : OrderKey) (answer : Option Bytes) :
    Left settings tenant issued flags mine (settleProcedure tenant' key answer)
      (settleProcedure tenant' key answer) := by
  unfold settleProcedure
  split
  · exact .once whose
  · exact .respond _

/-- The states of the two runs: `flags` says which calls are of the second run, too. -/
structure Beside (settings : Settings) (tenant : TenantName) (issued : Token → UserName → Prop)
    (flags : List Bool) (state state' : WithCalls State) : Prop where
  hides : Hides settings tenant issued state.value state'.value
  length : flags.length = state.calls.length
  calls : state'.calls = pick flags state.calls

section act
variable {state state' stateAfter : WithCalls State} {action : CallAction Action}
  {result : CallResult Result} {next : CallResult Result → ShopProcedure}
  {procedure' : ShopProcedure}

/-- A request that is kept acts in both runs, and gets the same result, but for the number of a
call. -/
theorem Beside.both (beside : Beside settings tenant issued flags state state')
    (one : ∀ {token : Token} {user user' : UserName}, issued token user → issued token user' →
      user = user')
    (left : Left settings tenant issued flags true (.perform action next) procedure')
    (issues : ∀ (user : UserName) (password : Password) (token : Token),
      action = .own (.login user password) → result = .own (.issued token) → issued token user)
    (step : CallStep (Step settings) state action result stateAfter) :
    ∃ (flags' : List Bool) (action' : CallAction Action) (result' : CallResult Result)
      (next' : CallResult Result → ShopProcedure) (stateAfter' : WithCalls State),
      procedure' = .perform action' next' ∧
      CallStep (Step settings) state' action' result' stateAfter' ∧
      Beside settings tenant issued flags' stateAfter stateAfter' ∧
      Left settings tenant issued flags' true (next result) (next' result') ∧
      (flags' = flags ∨ flags' = flags ++ [true]) := by
  obtain ⟨value, calls⟩ := state
  obtain ⟨value', calls'⟩ := state'
  obtain ⟨hides, length, same⟩ := beside
  dsimp only at hides length same
  subst same
  generalize isNext : Procedure.perform action next = procedure at left
  cases left with
  | respond _ => cases isNext
  | @once own whose =>
    unfold actOnce act at isNext ⊢
    cases isNext
    cases step with
    | own step =>
      obtain ⟨_, step', hides⟩ := hides.same one (whose.2 rfl)
        (fun user password token h h' => issues user password token (h ▸ rfl) (h' ▸ rfl)) step
      exact ⟨flags, _, _, _, _, rfl, .own step', ⟨hides, length, rfl⟩, .respond _, .inl rfl⟩
  | health =>
    unfold actOnce act at isNext ⊢
    cases isNext
    cases step with
    | own step =>
      obtain ⟨_, step', hides⟩ := hides.same one (action := .health) trivial
        (fun _ _ _ h => nomatch h) step
      exact ⟨flags, _, _, _, _, rfl, .own step', ⟨hides, length, rfl⟩, .respond _, .inl rfl⟩
  | @place provider token key amount whose =>
    unfold placeProcedure act at isNext ⊢
    cases isNext
    cases step with
    | own step =>
      have ours := whose.2 rfl
      obtain ⟨_, step', hides'⟩ := hides.same one (action := .place token key amount) ours
        (fun user password token h h' => issues user password token (h ▸ rfl) (h' ▸ rfl)) step
      refine ⟨flags, _, _, _, _, rfl, .own step', ⟨hides', length, rfl⟩, ?_, .inl rfl⟩
      dsimp only
      split
      · next tenant' =>
        refine .ask ⟨fun _ => rfl, fun _ => ?_⟩
        cases step with
        | place acts _ => exact hides.isTenant ours acts
        | placeAgain acts _ => exact hides.isTenant ours acts
      · exact .respond _
  | @ask tenant' key call whose =>
    unfold Procedure.ask at isNext ⊢
    cases isNext
    cases step with
    | noConnection =>
      exact ⟨flags, _, _, _, _, rfl, .noConnection, ⟨hides, length, rfl⟩, .settle whose _ _,
        .inl rfl⟩
    | started =>
      refine ⟨flags ++ [true], _, _, _, _, rfl, .started,
        ⟨hides, by simp [length], (pick_append length true _).symm⟩, ?_, .inr rfl⟩
      have number := position_length length true
      dsimp only
      rw [← number, ← length]
      exact .await whose (by simp)
  | @await tenant' key number whose here =>
    unfold Procedure.await at isNext ⊢
    cases isNext
    cases step with
    | @answered _ _ _ call answer waiting =>
      refine ⟨flags, _, _, _, _, rfl, .answered (call := call) (answer := answer) ?_,
        ⟨hides, by simp [length], ?_⟩, .settle whose _ _, .inl rfl⟩
      · rw [pick_kept here]; exact waiting
      · exact (pick_set here _ _).symm
    | @noAnswer _ _ _ call waiting =>
      refine ⟨flags, _, _, _, _, rfl, .noAnswer (call := call) ?_,
        ⟨hides, by simp [length], ?_⟩, .settle whose _ _, .inl rfl⟩
      · rw [pick_kept here]; exact waiting
      · exact (pick_set here _ _).symm

/-- What a request of another tenant does is nothing in the second run. -/
theorem Beside.first (beside : Beside settings tenant issued flags state state')
    (one : ∀ {token : Token} {user user' : UserName}, issued token user → issued token user' →
      user = user')
    (left : Left settings tenant issued flags false (.perform action next) procedure')
    (issues : ∀ (user : UserName) (password : Password) (token : Token),
      action = .own (.login user password) → result = .own (.issued token) → issued token user)
    (step : CallStep (Step settings) state action result stateAfter) :
    ∃ (flags' : List Bool) (rest : ShopProcedure),
      Beside settings tenant issued flags' stateAfter state' ∧
      Left settings tenant issued flags' false (next result) rest ∧
      (flags' = flags ∨ flags' = flags ++ [false]) := by
  obtain ⟨value, calls⟩ := state
  obtain ⟨value', calls'⟩ := state'
  obtain ⟨hides, length, same⟩ := beside
  dsimp only at hides length same
  subst same
  generalize isNext : Procedure.perform action next = procedure at left
  cases left with
  | respond _ => cases isNext
  | @once own whose =>
    unfold actOnce act at isNext
    cases isNext
    cases step with
    | own step =>
      have hides := hides.other one (fun ours => by cases whose.1 ours)
        (fun user password token h h' => issues user password token (h ▸ rfl) (h' ▸ rfl)) step
      exact ⟨flags, _, ⟨hides, length, rfl⟩, .respond _, .inl rfl⟩
  | health =>
    unfold actOnce act at isNext
    cases isNext
    cases step with
    | own step => cases step <;> exact ⟨flags, _, ⟨hides, length, rfl⟩, .respond _, .inl rfl⟩
  | @place provider token key amount whose =>
    unfold placeProcedure act at isNext
    cases isNext
    cases step with
    | own step =>
      have others : ¬ IsOurs settings tenant issued token := fun ours => by cases whose.1 ours
      have hides' := hides.other one (action := .place token key amount) others
        (fun user password token h h' => issues user password token (h ▸ rfl) (h' ▸ rfl)) step
      dsimp only
      split
      · next tenant' =>
        refine ⟨flags, _, ⟨hides', length, rfl⟩, .ask ⟨fun same => ?_, fun h => by cases h⟩,
          .inl rfl⟩
        cases step with
        | place acts _ => exact (hides.notTenant one others acts same).elim
        | placeAgain acts _ => exact (hides.notTenant one others acts same).elim
      · exact ⟨flags, _, ⟨hides', length, rfl⟩, .respond _, .inl rfl⟩
  | @ask tenant' key call whose =>
    unfold Procedure.ask at isNext
    cases isNext
    cases step with
    | noConnection => exact ⟨flags, _, ⟨hides, length, rfl⟩, .settle whose _ _, .inl rfl⟩
    | started =>
      refine ⟨flags ++ [false], _, ⟨hides, by simp [length], ?_⟩,
        .await whose (by simp [← length]), .inr rfl⟩
      simp [pick_append length]
  | @await tenant' key number whose here =>
    unfold Procedure.await at isNext
    cases isNext
    cases step with
    | answered waiting =>
      exact ⟨flags, _, ⟨hides, by simp [length], by simp [pick_set here]⟩, .settle whose _ _,
        .inl rfl⟩
    | noAnswer waiting =>
      exact ⟨flags, _, ⟨hides, by simp [length], by simp [pick_set here]⟩, .settle whose _ _,
        .inl rfl⟩

end act

/-- What is left to do for a request in the two runs, if anything. -/
inductive LeftFor (settings : Settings) (tenant : TenantName) (issued : Token → UserName → Prop)
    (flags : List Bool) : (mine : Bool) → Option ShopProcedure → Option ShopProcedure → Prop
  | none {mine : Bool} : LeftFor settings tenant issued flags mine none none
  | both {procedure procedure' : ShopProcedure} :
      Left settings tenant issued flags true procedure procedure' →
      LeftFor settings tenant issued flags true (some procedure) (some procedure')
  | first {procedure procedure' : ShopProcedure} :
      Left settings tenant issued flags false procedure procedure' →
      LeftFor settings tenant issued flags false (some procedure) none

theorem LeftFor.more {left left' : Option ShopProcedure} {flags' : List Bool} {flag : Bool}
    (same : LeftFor settings tenant issued flags mine left left')
    (grows : flags' = flags ∨ flags' = flags ++ [flag]) :
    LeftFor settings tenant issued flags' mine left left' := by
  rcases grows with rfl | rfl
  · exact same
  cases same with
  | none => exact .none
  | both left => exact .both (left.more flag)
  | first left => exact .first (left.more flag)

/-- The requests that are kept: the logins of users of `tenant`, and what has no token of another
tenant. -/
def Keeps (settings : Settings) (tenant : TenantName) (issued : Token → UserName → Prop)
    (request : Request) : Prop :=
  (∀ user : UserName, IsLogin request user → settings.tenantOf user = some tenant) ∧
    ((∀ user : UserName, ¬ IsLogin request user) →
      IsOurs settings tenant issued (tokenOf request))

theorem IsLogin.same {request : Request} {user user' : UserName} (isLogin : IsLogin request user)
    (isLogin' : IsLogin request user') : user = user' := by
  have same := isLogin.2.symm.trans isLogin'.2
  simpa using same

theorem keeps_login {request : Request} {user : UserName} (isLogin : IsLogin request user) :
    Keeps settings tenant issued request ↔ settings.tenantOf user = some tenant :=
  ⟨fun keeps => keeps.1 user isLogin,
    fun ofTenant => ⟨fun _ isLogin' => isLogin.same isLogin' ▸ ofTenant,
      fun none => absurd isLogin (none user)⟩⟩

theorem keeps_token {request : Request} (notLogin : ∀ user : UserName, ¬ IsLogin request user) :
    Keeps settings tenant issued request ↔ IsOurs settings tenant issued (tokenOf request) :=
  ⟨fun keeps => keeps.2 notLogin,
    fun ours => ⟨fun user isLogin => absurd isLogin (notLogin user), fun _ => ours⟩⟩

theorem left_procedure {request : Request}
    (keeps : mine = true ↔ Keeps settings tenant issued request) :
    Left settings tenant issued flags mine (routedProcedure (routes provider) request)
      (routedProcedure (routes provider) request) := by
  have cases := procedure_cases provider request
  generalize routedProcedure (routes provider) request = procedure at cases
  cases cases with
  | respond => exact .respond _
  | @once action asks notPlace notSettle =>
    cases action with
    | health => exact .health
    | login user password =>
      exact .once (Iff.trans (keeps_login ⟨asks.1, asks.2.1⟩).symm keeps.symm)
    | logout token =>
      refine .once (Iff.trans ?_ keeps.symm)
      obtain ⟨-, path, rfl⟩ := asks
      exact (keeps_token fun user isLogin => by
        have := path.symm.trans isLogin.2; simp at this).symm
    | read token key =>
      refine .once (Iff.trans ?_ keeps.symm)
      obtain ⟨-, path, rfl, -⟩ := asks
      exact (keeps_token fun user isLogin => by
        have := path.symm.trans isLogin.2; simp [ascii] at this).symm
    | place token key amount => exact absurd rfl (notPlace token key amount)
    | settle tenant' key outcome => exact absurd rfl (notSettle tenant' key outcome)
  | place asks =>
    refine .place (Iff.trans ?_ keeps.symm)
    exact (keeps_token fun user isLogin => by
      have := asks.2.1.symm.trans isLogin.2; simp [ascii] at this).symm

/-- The run without the requests that are not kept. -/
theorem runs_without {kept : ReqId → Bool}
    (one : ∀ {token : Token} {user user' : UserName}, issued token user → issued token user' →
      user = user')
    {trace : List (TraceItem (app settings provider))} {state : WithCalls State}
    {pending : (app settings provider).Pending}
    (run : (app settings provider).Run trace state pending)
    (keeps : ∀ (requestId : ReqId) (request : Request), .req requestId request ∈ httpEvents trace →
      (kept requestId = true ↔ Keeps settings tenant issued request))
    (issues : ∀ (requestId : ReqId) (user : UserName) (password : Password) (token : Token)
      (stateBefore : State), Did trace requestId (.login user password) (.issued token) stateBefore →
      issued token user) :
    ∃ (trace' : List (TraceItem (app settings provider))) (state' : WithCalls State)
      (pending' : (app settings provider).Pending) (flags : List Bool),
      (app settings provider).Run trace' state' pending' ∧
      httpEvents trace' = onlyKept kept (httpEvents trace) ∧
      Beside settings tenant issued flags state state' ∧
      ∀ requestId : ReqId,
        LeftFor settings tenant issued flags (kept requestId) (pending requestId)
          (pending' requestId) := by
  induction run with
  | start =>
    exact ⟨[], _, _, [], .start, rfl,
      ⟨⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ here => by cases here⟩, rfl, rfl⟩,
      fun _ => .none⟩
  | @requestArrives trace state pending requestId request run ih =>
    rw [httpEvents_append, httpEvents_http] at keeps ⊢
    obtain ⟨trace', state', pending', flags, run', same, beside, left⟩ :=
      ih (fun _ _ here => keeps _ _ (List.mem_append_left _ here))
        fun _ _ _ _ _ did => issues _ _ _ _ _ (did.append _)
    have whose := keeps requestId request (by simp)
    have start := left_procedure (provider := provider) (flags := flags) whose
    rw [onlyKept_append, ← same]
    cases keep : kept requestId with
    | true =>
      refine ⟨_, _, _, flags, run'.requestArrives requestId request, ?_, beside, fun otherId => ?_⟩
      · rw [httpEvents_append, httpEvents_http, onlyKept_kept keep]
      · unfold App.Pending.set
        split
        · next same => subst same; rw [keep] at start ⊢; exact .both start
        · exact left otherId
    | false =>
      refine ⟨_, _, _, flags, run', ?_, beside, fun otherId => ?_⟩
      · rw [onlyKept_hidden keep, List.append_nil]
      · unfold App.Pending.set
        split
        · next same =>
          rw [same]
          have here := left requestId
          rw [keep] at start here ⊢
          generalize pending requestId = before at here
          generalize pending' requestId = left' at here ⊢
          cases here <;> exact .first start
        · exact left otherId
  | @actionHappens trace stateBefore stateAfter pending requestId action next result run here step
      ih =>
    obtain ⟨trace', state', pending', flags, run', same, beside, left⟩ :=
      ih (fun _ _ here => keeps _ _ (by rw [httpEvents_append]; exact List.mem_append_left _ here))
        fun _ _ _ _ _ did => issues _ _ _ _ _ (did.append _)
    have issuesNow (user : UserName) (password : Password) (token : Token)
        (isLogin : action = .own (.login user password)) (isToken : result = .own (.issued token)) :
        issued token user := by
      subst isLogin isToken
      exact issues requestId user password token stateBefore.value
        ⟨stateBefore.calls, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩
    have leftHere := left requestId
    rw [here] at leftHere
    rw [httpEvents_append, httpEvents_action, List.append_nil]
    generalize isLeft' : pending' requestId = left' at leftHere
    generalize isKept : kept requestId = keep at leftHere
    cases leftHere with
    | both leftHere =>
      obtain ⟨flags', _, _, _, _, rfl, step', beside', left', grows⟩ :=
        beside.both one leftHere issuesNow step
      refine ⟨_, _, _, flags', run'.actionHappens isLeft' step', ?_, beside', fun otherId => ?_⟩
      · rw [httpEvents_append, httpEvents_action, List.append_nil, same]
      · unfold App.Pending.set
        split
        · next same => subst same; rw [isKept]; exact .both left'
        · exact (left otherId).more grows
    | first leftHere =>
      obtain ⟨flags', _, beside', left', grows⟩ := beside.first one leftHere issuesNow step
      refine ⟨_, _, _, flags', run', same, beside', fun otherId => ?_⟩
      unfold App.Pending.set
      split
      · next same => subst same; rw [isKept, isLeft']; exact .first left'
      · exact (left otherId).more grows
  | @responseLeaves trace state pending requestId response run here ih =>
    rw [httpEvents_append, httpEvents_http] at keeps ⊢
    obtain ⟨trace', state', pending', flags, run', same, beside, left⟩ :=
      ih (fun _ _ here => keeps _ _ (List.mem_append_left _ here))
        fun _ _ _ _ _ did => issues _ _ _ _ _ (did.append _)
    have leftHere := left requestId
    rw [here] at leftHere
    rw [onlyKept_append, ← same]
    generalize isLeft' : pending' requestId = left' at leftHere
    generalize isKept : kept requestId = keep at leftHere
    cases leftHere with
    | @both _ procedure' leftHere =>
      have isResponse : procedure' = .respond response := by
        generalize isHere : Procedure.respond response = procedure at leftHere
        cases leftHere with
        | respond _ => rfl
        | once _ | health => unfold actOnce act at isHere; cases isHere
        | place _ => unfold placeProcedure act at isHere; cases isHere
        | ask _ => cases isHere
        | await _ _ => cases isHere
      subst isResponse
      refine ⟨_, _, _, flags, run'.responseLeaves isLeft', ?_, beside, fun otherId => ?_⟩
      · rw [httpEvents_append, httpEvents_http, onlyKept_kept isKept]
      · unfold App.Pending.set
        split
        · exact .none
        · exact left otherId
    | first leftHere =>
      refine ⟨_, _, _, flags, run', ?_, beside, fun otherId => ?_⟩
      · rw [onlyKept_hidden isKept, List.append_nil]
      · unfold App.Pending.set
        split
        · next same => subst same; rw [isLeft']; exact .none
        · exact left otherId
  | @refusedArrives trace state pending requestId why run ih =>
    rw [httpEvents_append, httpEvents_http] at keeps ⊢
    obtain ⟨trace', state', pending', flags, run', same, beside, left⟩ :=
      ih (fun _ _ here => keeps _ _ (List.mem_append_left _ here))
        fun _ _ _ _ _ did => issues _ _ _ _ _ (did.append _)
    rw [onlyKept_append, ← same]
    cases keep : kept requestId with
    | true =>
      refine ⟨_, _, _, flags, run'.refusedArrives requestId why, ?_, beside, left⟩
      rw [httpEvents_append, httpEvents_http, onlyKept_kept keep]
    | false =>
      exact ⟨_, _, _, flags, run', by rw [onlyKept_hidden keep, List.append_nil], beside, left⟩
  | @refusalLeaves trace state pending requestId why run bad ih =>
    rw [httpEvents_append, httpEvents_http] at keeps ⊢
    obtain ⟨trace', state', pending', flags, run', same, beside, left⟩ :=
      ih (fun _ _ here => keeps _ _ (List.mem_append_left _ here))
        fun _ _ _ _ _ did => issues _ _ _ _ _ (did.append _)
    rw [onlyKept_append]
    cases keep : kept requestId with
    | true =>
      have bad' : .bad requestId why ∈ httpEvents trace' := by
        rw [same]; exact List.mem_filter.2 ⟨bad, keep⟩
      refine ⟨_, _, _, flags, run'.refusalLeaves bad', ?_, beside, left⟩
      rw [httpEvents_append, httpEvents_http, onlyKept_kept keep, same]
    | false =>
      exact ⟨_, _, _, flags, run', by rw [onlyKept_hidden keep, List.append_nil, same], beside,
        left⟩
  | environmentActs _ acts _ => exact acts.elim

end run

/-! ## The theorem -/

/-- A tenant cannot tell that there are others. `kept` is true for the requests of users of `tenant`,
and false for those of other users. For a request that is from nobody, neither a login nor with a
token that somebody got, nothing is said. The `kept` requests and the answers to them are also what
clients of the shop may see if there are no other requests, and then `exchanges'`, a part of
`exchanges`, is what goes over the connections to the provider. -/
theorem other_tenants_change_nothing {settings : Settings} {provider : Bytes} {history : List Event}
    {exchanges : List Exchange} (serves : Serves settings provider history exchanges)
    (tenant : TenantName) :
    ∃ kept : ReqId → Bool,
      (∀ (requestId : ReqId) (request : Request) (user : UserName),
        .req requestId request ∈ history → IsFrom history request user →
          (kept requestId = true ↔ settings.tenantOf user = some tenant)) ∧
      ∃ exchanges' : List Exchange, exchanges'.Sublist exchanges ∧
        Serves settings provider (onlyKept kept history) exchanges' := by
  classical
  obtain ⟨wf, trace, state, pending, run, rfl, carried⟩ := serves
  have wf' := (wf_wire _).1 wf
  let issued (token : Token) (user : UserName) : Prop :=
    ∃ (loginId : ReqId) (password : Password) (stateBefore : State),
      Did trace loginId (.login user password) (.issued token) stateBefore
  have one {token : Token} {user user' : UserName} (got : issued token user)
      (got' : issued token user') : user = user' := by
    obtain ⟨_, _, _, login⟩ := got
    obtain ⟨_, _, _, login'⟩ := got'
    exact issued_once run login login'
  let kept (requestId : ReqId) : Bool :=
    decide (∀ request : Request, .req requestId request ∈ httpEvents trace →
      Keeps settings tenant issued request)
  have keeps (requestId : ReqId) (request : Request)
      (arrived : .req requestId request ∈ httpEvents trace) :
      kept requestId = true ↔ Keeps settings tenant issued request := by
    simp only [kept, decide_eq_true_eq]
    exact ⟨fun all => all request arrived,
      fun keeps _ arrived' => req_unique wf' arrived arrived' ▸ keeps⟩
  refine ⟨kept, fun requestId request user arrived isFrom => ?_, ?_⟩
  · rw [keeps requestId request (mem_wire_req.1 arrived)]
    rcases isFrom with isLogin | ⟨notLogin, got⟩
    · exact keeps_login isLogin
    · rw [keeps_token notLogin]
      have got := got.issued run wf'
      exact ⟨fun ours => ours user got, fun ofTenant user' got' => one got got' ▸ ofTenant⟩
  · obtain ⟨trace', state', pending', flags, run', same, beside, -⟩ :=
      runs_without (kept := kept) (issued := issued) one run keeps
        fun requestId user password token stateBefore did => ⟨requestId, password, stateBefore, did⟩
    refine ⟨pick flags exchanges, pick_sublist _ _, wf_onlyKept wf, trace', state', pending', run',
      ?_, ?_⟩
    · rw [same, wire_onlyKept]
    · rw [beside.calls]; exact pick_forall₂ carried flags

end Wandler.Shop
