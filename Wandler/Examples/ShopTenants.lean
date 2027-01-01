/-
A tenant of the shop cannot tell that there are others.

`other_tenants_change_nothing`: take away all requests of the users of other tenants from what
clients see, with the answers to them, and the calls for their orders, also those of jobs. What is
left is again something that the shop may do. So no answer to a tenant says anything about what
others did, not even that they did something: the same answers can come when there is nobody else.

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
  -- the user that a token with this digest is issued to, at some time in the whole run
  {issued : Digest → UserName → Prop}

/-- Whatever `issued` says about the digest, it is for users of `tenant`. -/
def IsOurs (settings : Settings) (tenant : TenantName) (issued : Digest → UserName → Prop)
    (digest : Digest) : Prop :=
  ∀ user : UserName, issued digest user → settings.tenantOf user = some tenant

/-- Actions for users and orders of `tenant`, and those for nobody. -/
def Ours (settings : Settings) (tenant : TenantName) (issued : Digest → UserName → Prop) :
    Action → Prop
  | .login user _ _ => settings.tenantOf user = some tenant
  | .logout token _ | .place token _ _ _ | .read token _ _ | .list token _ _ =>
    IsOurs settings tenant issued (settings.digest token)
  | .settle tenant' _ _ | .find tenant' _ => tenant' = tenant
  | .clock | .health => True

/-- To read the clock and to check the health is for nobody, whatever token comes with it. -/
def ForNobody : Action → Prop
  | .clock | .health => True
  | .login _ _ _ | .logout _ _ | .place _ _ _ _ | .settle _ _ _ | .find _ _ | .read _ _ _
    | .list _ _ _ => False

theorem ForNobody.ours {action : Action} (forNobody : ForNobody action) :
    Ours settings tenant issued action := by
  cases action <;> trivial

theorem ours_session {action : Action} {token : Token} {now : Seconds}
    (uses : action.session = some (token, now)) :
    Ours settings tenant issued action ↔ IsOurs settings tenant issued (settings.digest token) := by
  cases action <;> cases uses <;> rfl

/-- `state'` has the sessions and the orders of `tenant` in `state`, and no others. -/
structure Hides (settings : Settings) (tenant : TenantName) (issued : Digest → UserName → Prop)
    (state state' : State) : Prop where
  orders (key : OrderKey) : state'.orders !! (tenant, key) = state.orders !! (tenant, key)
  ours (digest : Digest) : IsOurs settings tenant issued digest →
    state'.sessions !! digest = state.sessions !! digest
  others (digest : Digest) : ¬ IsOurs settings tenant issued digest →
    state'.sessions !! digest = none
  /-- The sessions in `state` are issued. -/
  sound (digest : Digest) (user : UserName) (ends : Seconds) :
    state.sessions !! digest = some (.of user ends) → issued digest user

variable {state state' stateAfter : State} {action : Action} {result : Result}

theorem Hides.tenantOf (hides : Hides settings tenant issued state state') {token : Token}
    (ours : IsOurs settings tenant issued (settings.digest token)) (now : Seconds) :
    state'.tenantOf settings token now = state.tenantOf settings token now := by
  unfold State.tenantOf
  rw [hides.ours _ ours]

theorem Hides.isTenant (hides : Hides settings tenant issued state state') {token : Token}
    {now : Seconds} {tenant' : TenantName}
    (ours : IsOurs settings tenant issued (settings.digest token))
    (acts : state.tenantOf settings token now = some tenant') : tenant' = tenant := by
  obtain ⟨user, ends, session, -, ofTenant⟩ := State.tenantOf_eq.1 acts
  have := ours user (hides.sound _ user ends session)
  rw [ofTenant] at this
  exact Option.some.inj this

theorem Hides.notTenant (hides : Hides settings tenant issued state state')
    (one : ∀ {digest : Digest} {user user' : UserName}, issued digest user → issued digest user' →
      user = user') {token : Token} {now : Seconds} {tenant' : TenantName}
    (others : ¬ IsOurs settings tenant issued (settings.digest token))
    (acts : state.tenantOf settings token now = some tenant') : tenant' ≠ tenant := by
  rintro rfl
  obtain ⟨user, ends, session, -, ofTenant⟩ := State.tenantOf_eq.1 acts
  refine others fun user' got => ?_
  rw [one got (hides.sound _ user ends session)]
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

theorem Hides.setSession (hides : Hides settings tenant issued state state') {digest : Digest}
    {session : Session} (ours : IsOurs settings tenant issued digest)
    (sound : ∀ (user : UserName) (ends : Seconds), session = .of user ends → issued digest user) :
    Hides settings tenant issued { state with sessions := <[digest := session]> state.sessions }
      { state' with sessions := <[digest := session]> state'.sessions } where
  orders := hides.orders
  ours digest' ours' := by
    dsimp only
    rw [GMap.lookup_insert_eq_iff, GMap.lookup_insert_eq_iff, hides.ours digest' ours']
  others digest' others := by
    have apart : digest ≠ digest' := fun same => others (same ▸ ours)
    dsimp only
    rw [GMap.lookup_insert_ne _ _ apart]
    exact hides.others digest' others
  sound digest' user ends here := by
    dsimp only at here
    rw [GMap.lookup_insert_eq_iff] at here
    split at here
    · next same => subst same; exact sound user ends (Option.some.inj here)
    · exact hides.sound digest' user ends here

theorem Hides.isPage (hides : Hides settings tenant issued state state') {page : Page}
    {rows : List (OrderKey × Order)} (isPage : state.IsPage tenant page rows) :
    state'.IsPage tenant page rows where
  isHere key order here := by rw [hides.orders]; exact isPage.isHere key order here
  inOrder := isPage.inOrder
  atMost := isPage.atMost
  complete key order here := isPage.complete key order (by rw [← hides.orders]; exact here)

/-- An action for `tenant` does without the others what it does with them. -/
theorem Hides.same (hides : Hides settings tenant issued state state')
    (one : ∀ {digest : Digest} {user user' : UserName}, issued digest user → issued digest user' →
      user = user')
    (ours : Ours settings tenant issued action)
    (issues : ∀ (user : UserName) (password : Password) (start : Seconds) (token : Token),
      action = .login user password start → result = .issued token →
        issued (settings.digest token) user)
    (step : Step settings state action result stateAfter) :
    ∃ stateAfter' : State, Step settings state' action result stateAfter' ∧
      Hides settings tenant issued stateAfter stateAfter' := by
  cases step with
  | clock => exact ⟨_, .clock, hides⟩
  | @login user password token start right fresh =>
    have got := issues user password start token rfl rfl
    have mine : IsOurs settings tenant issued (settings.digest token) :=
      fun user' got' => one got got' ▸ ours
    exact ⟨_, .login right (by rw [hides.ours _ mine]; exact fresh),
      hides.setSession mine fun user' _ same => by cases same; exact got⟩
  | @logout token user _ _ session notOver =>
    exact ⟨_, .logout (by rw [hides.ours _ ours]; exact session) notOver,
      hides.setSession ours fun _ _ same => by cases same⟩
  | @expired _ token user _ _ uses session over =>
    have ours := (ours_session uses).1 ours
    exact ⟨_, .expired uses (by rw [hides.ours _ ours]; exact session) over,
      hides.setSession ours fun _ _ same => by cases same⟩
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
  | find here =>
    cases ours
    exact ⟨_, .find (by rw [hides.orders]; exact here), hides⟩
  | findMissing none =>
    cases ours
    exact ⟨_, .findMissing (by rw [hides.orders]; exact none), hides⟩
  | read acts here =>
    cases hides.isTenant ours acts
    exact ⟨_, .read (by rw [hides.tenantOf ours]; exact acts) (by rw [hides.orders]; exact here),
      hides⟩
  | readMissing acts none =>
    cases hides.isTenant ours acts
    exact ⟨_, .readMissing (by rw [hides.tenantOf ours]; exact acts)
      (by rw [hides.orders]; exact none), hides⟩
  | list acts here =>
    cases hides.isTenant ours acts
    exact ⟨_, .list (by rw [hides.tenantOf ours]; exact acts) (hides.isPage here), hides⟩
  | refused refuses =>
    refine ⟨_, .refused ?_, hides⟩
    cases action with
    | login _ _ _ => exact refuses
    | logout token _ => intro user ends; rw [hides.ours _ ours]; exact refuses user ends
    | place token _ _ _ | read token _ _ | list token _ _ =>
      intro user ends; rw [hides.ours _ ours]; exact refuses user ends
    | clock | settle _ _ _ | find _ _ | health => exact refuses
  | health => exact ⟨_, .health, hides⟩
  | unavailable => exact ⟨_, .unavailable, hides⟩

/-- An action for another tenant changes nothing of `tenant`. -/
theorem Hides.other (hides : Hides settings tenant issued state state')
    (one : ∀ {digest : Digest} {user user' : UserName}, issued digest user → issued digest user' →
      user = user')
    (others : ¬ Ours settings tenant issued action)
    (issues : ∀ (user : UserName) (password : Password) (start : Seconds) (token : Token),
      action = .login user password start → result = .issued token →
        issued (settings.digest token) user)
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
  have setSession {digest : Digest} {session : Session}
      (notOurs : ¬ IsOurs settings tenant issued digest)
      (sound : ∀ (user : UserName) (ends : Seconds), session = .of user ends →
        issued digest user) :
      Hides settings tenant issued
        { state with sessions := <[digest := session]> state.sessions } state' :=
    { hides with
      ours := fun digest' ours => by
        have apart : digest ≠ digest' := fun same => notOurs (same ▸ ours)
        dsimp only
        rw [GMap.lookup_insert_ne _ _ apart]
        exact hides.ours digest' ours
      sound := fun digest' user ends here => by
        dsimp only at here
        rw [GMap.lookup_insert_eq_iff] at here
        split at here
        · next same => subst same; exact sound user ends (Option.some.inj here)
        · exact hides.sound digest' user ends here }
  cases step with
  | @login user password token start _ _ =>
    have got := issues user password start token rfl rfl
    exact setSession (fun ours => others (ours user got)) fun user' _ same => by
      cases same; exact got
  | logout _ _ => exact setSession others fun _ _ same => by cases same
  | expired uses _ _ =>
    exact setSession (fun ours => others ((ours_session uses).2 ours)) fun _ _ same => by cases same
  | place acts _ => exact setOrder (hides.notTenant one others acts) _ _
  | settle _ => exact setOrder others _ _
  | _ => exact hides

/-- An action for nobody changes nothing. -/
theorem ForNobody.same (forNobody : ForNobody action)
    (step : Step settings state action result stateAfter) : stateAfter = state := by
  cases step with
  | @expired action _ _ _ _ uses _ _ =>
    cases action <;> first | exact False.elim forNobody | cases uses
  | login _ _ | logout _ _ | place _ _ | settle _ => exact forNobody.elim
  | _ => rfl

end without

/-! ## The run without the other tenants -/

section run
variable {settings : Settings} {provider : Provider} {tenant : TenantName}
  {issued : Digest → UserName → Prop}
  {flags : List Bool} {mine : Bool}

/-- A `PUT` that has read the clock. -/
def placesAt (provider : Provider) (token : Token) (key : OrderKey) (amount : Amount) (now : Seconds) :
    ShopProcedure :=
  act (.place token key amount now) fun
    | .charge tenant => chargeProcedure provider tenant key amount (respondAt now)
    | result => respondAt now result

theorem placeProcedure_eq (provider : Provider) (token : Token) (key : OrderKey) (amount : Amount) :
    placeProcedure provider token key amount = atTime (placesAt provider token key amount) := rfl

/-- Nothing is left to do after `next`. -/
def Ends (next : Result → ShopProcedure) : Prop :=
  ∀ result : Result, ∃ response : Response, next result = .respond response

theorem ends_respondAt (now : Seconds) : Ends (respondAt now) := fun _ => ⟨_, rfl⟩

/-- What is left to do for a request or a job, in the run with all of them and in the run with those
that are kept. It is the same, but the calls of the second run have other numbers. `mine` says
whether it is for `tenant`, and `flags` which calls are. -/
inductive Left (settings : Settings) (tenant : TenantName) (issued : Digest → UserName → Prop)
    (flags : List Bool) (mine : Bool) : ShopProcedure → ShopProcedure → Prop
  | respond (response : Response) :
      Left settings tenant issued flags mine (.respond response) (.respond response)
  /-- Both runs read the same time. -/
  | timed {next : Seconds → ShopProcedure} :
      (∀ now : Seconds, Left settings tenant issued flags mine (next now) (next now)) →
      Left settings tenant issued flags mine (atTime next) (atTime next)
  | acts {action : Action} {next : Result → ShopProcedure} : Ends next →
      (Ours settings tenant issued action ↔ mine = true) →
      Left settings tenant issued flags mine (act action next) (act action next)
  | nobody {now : Seconds} {action : Action} : ForNobody action →
      Left settings tenant issued flags mine (answer now action) (answer now action)
  | place {provider : Provider} {token : Token} {key : OrderKey} {amount : Amount} {now : Seconds} :
      (IsOurs settings tenant issued (settings.digest token) ↔ mine = true) →
      Left settings tenant issued flags mine (placesAt provider token key amount now)
        (placesAt provider token key amount now)
  | job {provider : Provider} {tenant' : TenantName} {key : OrderKey} :
      (tenant' = tenant ↔ mine = true) →
      Left settings tenant issued flags mine (jobProcedure provider (tenant', key))
        (jobProcedure provider (tenant', key))
  | ask {provider : Provider} {tenant' : TenantName} {key : OrderKey} {amount : Amount} {call : Call}
      {next : Result → ShopProcedure} {after : Option Bytes → ShopProcedure} :
      Ends next → (tenant' = tenant ↔ mine = true) →
      AfterAsking provider tenant' key amount next after →
      Left settings tenant issued flags mine (.ask call after) (.ask call after)
  | await {provider : Provider} {tenant' : TenantName} {key : OrderKey} {amount : Amount}
      {number : Nat} {next : Result → ShopProcedure} {after : Option Bytes → ShopProcedure} :
      Ends next → (tenant' = tenant ↔ mine = true) →
      AfterAsking provider tenant' key amount next after → flags[number]? = some mine →
      Left settings tenant issued flags mine (.await number after)
        (.await (position flags number) after)

/-- After its last action nothing is left. -/
theorem Ends.left {next : Result → ShopProcedure} (ends : Ends next) (result : Result) :
    Left settings tenant issued flags mine (next result) (next result) := by
  obtain ⟨response, same⟩ := ends result
  rw [same]
  exact .respond response

theorem Left.more {procedure procedure' : ShopProcedure}
    (left : Left settings tenant issued flags mine procedure procedure') (flag : Bool) :
    Left settings tenant issued (flags ++ [flag]) mine procedure procedure' := by
  induction left with
  | respond response => exact .respond response
  | timed _ more => exact .timed more
  | acts ends whose => exact .acts ends whose
  | nobody forNobody => exact .nobody forNobody
  | place whose => exact .place whose
  | job whose => exact .job whose
  | ask ends whose isAfter => exact .ask ends whose isAfter
  | @await _ _ _ _ number _ _ ends whose isAfter here =>
    have inside := (List.getElem?_eq_some_iff.1 here).1
    rw [← position_append inside [flag]]
    exact .await ends whose isAfter (by rw [List.getElem?_append_left inside]; exact here)

theorem Left.grown {procedure procedure' : ShopProcedure}
    (left : Left settings tenant issued flags mine procedure procedure') {flags' : List Bool}
    {flag : Bool} (grows : flags' = flags ∨ flags' = flags ++ [flag]) :
    Left settings tenant issued flags' mine procedure procedure' := by
  rcases grows with rfl | rfl
  · exact left
  · exact left.more flag

theorem Left.settle {tenant' : TenantName} (whose : tenant' = tenant ↔ mine = true)
    (key : OrderKey) {next : Result → ShopProcedure} (ends : Ends next) (answer : Option Response) :
    Left settings tenant issued flags mine (settleProcedure tenant' key next answer)
      (settleProcedure tenant' key next answer) := by
  unfold settleProcedure
  split
  · exact .acts ends whose
  · exact ends.left _

/-- After a call. -/
theorem Left.after {provider : Provider} {tenant' : TenantName} {key : OrderKey} {amount : Amount}
    {next : Result → ShopProcedure} {after : Option Bytes → ShopProcedure}
    (whose : tenant' = tenant ↔ mine = true) (ends : Ends next)
    (isAfter : AfterAsking provider tenant' key amount next after) (received : Option Bytes) :
    Left settings tenant issued flags mine (after received) (after received) := by
  rcases isAfter.cases received with same | same <;> rw [same]
  · exact .settle whose key ends _
  · exact .ask ends whose (.second (provider := provider) (amount := amount))

theorem Left.charge {provider : Provider} {tenant' : TenantName} {key : OrderKey} {amount : Amount}
    {next : Result → ShopProcedure} (whose : tenant' = tenant ↔ mine = true) (ends : Ends next) :
    Left settings tenant issued flags mine (chargeProcedure provider tenant' key amount next)
      (chargeProcedure provider tenant' key amount next) := by
  by_cases askable : (chargeRequest provider tenant' key amount).Askable provider.address
  · rw [chargeProcedure_eq askable]; exact .ask ends whose .first
  · rw [chargeProcedure_refused askable]; exact ends.left _

/-- The states of the two runs: `flags` says which calls are of the second run, too. -/
structure Beside (settings : Settings) (tenant : TenantName) (issued : Digest → UserName → Prop)
    (flags : List Bool) (state state' : WithCalls State) : Prop where
  hides : Hides settings tenant issued state.value state'.value
  length : flags.length = state.calls.length
  calls : state'.calls = pick flags state.calls

section act
variable {state state' stateAfter : WithCalls State} {action : CallAction Action}
  {result : CallResult Result} {next : CallResult Result → ShopProcedure}
  {procedure' : ShopProcedure}

/-- A request or a job that is kept acts in both runs, and gets the same result, but for the number
of a call. -/
theorem Beside.both (beside : Beside settings tenant issued flags state state')
    (one : ∀ {digest : Digest} {user user' : UserName}, issued digest user → issued digest user' →
      user = user')
    (left : Left settings tenant issued flags true (.perform action next) procedure')
    (issues : ∀ (user : UserName) (password : Password) (start : Seconds) (token : Token),
      action = .own (.login user password start) → result = .own (.issued token) →
        issued (settings.digest token) user)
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
  | timed all =>
    unfold atTime act at isNext ⊢
    cases isNext
    cases step with
    | own step =>
      cases step with
      | @clock now =>
        exact ⟨flags, _, _, _, _, rfl, .own .clock, ⟨hides, length, rfl⟩, all now, .inl rfl⟩
      | expired uses _ _ => cases uses
      | refused refuses => exact refuses.elim
      | unavailable =>
        exact ⟨flags, _, _, _, _, rfl, .own .unavailable, ⟨hides, length, rfl⟩, .respond _,
          .inl rfl⟩
  | @acts own _ ends whose =>
    unfold act at isNext ⊢
    cases isNext
    cases step with
    | own step =>
      obtain ⟨_, step', hides⟩ := hides.same one (whose.2 rfl)
        (fun user password start token h h' =>
          issues user password start token (h ▸ rfl) (h' ▸ rfl)) step
      exact ⟨flags, _, _, _, _, rfl, .own step', ⟨hides, length, rfl⟩, ends.left _, .inl rfl⟩
  | @job provider tenant' key whose =>
    unfold jobProcedure act at isNext ⊢
    cases isNext
    cases step with
    | own step =>
      obtain ⟨_, step', hides'⟩ := hides.same one (action := .find tenant' key) (whose.2 rfl)
        (fun _ _ _ _ h _ => by cases h) step
      refine ⟨flags, _, _, _, _, rfl, .own step', ⟨hides', length, rfl⟩, ?_, .inl rfl⟩
      dsimp only
      split
      · exact .charge whose fun _ => ⟨_, rfl⟩
      · exact .respond _
  | nobody forNobody =>
    unfold answer act at isNext ⊢
    cases isNext
    cases step with
    | own step =>
      obtain ⟨_, step', hides⟩ := hides.same one forNobody.ours
        (fun _ _ _ _ h _ => by subst h; exact forNobody.elim) step
      exact ⟨flags, _, _, _, _, rfl, .own step', ⟨hides, length, rfl⟩, .respond _, .inl rfl⟩
  | @place provider token key amount now whose =>
    unfold placesAt act at isNext ⊢
    cases isNext
    cases step with
    | own step =>
      have ours := whose.2 rfl
      obtain ⟨_, step', hides'⟩ := hides.same one (action := .place token key amount now) ours
        (fun user password start token h h' =>
          issues user password start token (h ▸ rfl) (h' ▸ rfl)) step
      refine ⟨flags, _, _, _, _, rfl, .own step', ⟨hides', length, rfl⟩, ?_, .inl rfl⟩
      dsimp only
      split
      · next tenant' =>
        refine .charge ⟨fun _ => rfl, fun _ => ?_⟩ (ends_respondAt now)
        cases step with
        | place acts _ => exact hides.isTenant ours acts
        | placeAgain acts _ => exact hides.isTenant ours acts
      · exact .respond _
  | @ask _ tenant' key _ call _ _ ends whose isAfter =>
    unfold Procedure.ask at isNext ⊢
    cases isNext
    cases step with
    | noConnection =>
      exact ⟨flags, _, _, _, _, rfl, .noConnection, ⟨hides, length, rfl⟩, .after whose ends isAfter _,
        .inl rfl⟩
    | started =>
      refine ⟨flags ++ [true], _, _, _, _, rfl, .started,
        ⟨hides, by simp [length], (pick_append length true _).symm⟩, ?_, .inr rfl⟩
      have number := position_length length true
      dsimp only
      rw [← number, ← length]
      exact .await ends whose isAfter (by simp)
  | @await _ tenant' key _ number _ _ ends whose isAfter here =>
    unfold Procedure.await at isNext ⊢
    cases isNext
    cases step with
    | @answered _ _ _ call answer waiting =>
      refine ⟨flags, _, _, _, _, rfl, .answered (call := call) (answer := answer) ?_,
        ⟨hides, by simp [length], ?_⟩, .after whose ends isAfter _, .inl rfl⟩
      · rw [pick_kept here]; exact waiting
      · exact (pick_set here _ _).symm
    | @noAnswer _ _ _ call waiting =>
      refine ⟨flags, _, _, _, _, rfl, .noAnswer (call := call) ?_,
        ⟨hides, by simp [length], ?_⟩, .after whose ends isAfter _, .inl rfl⟩
      · rw [pick_kept here]; exact waiting
      · exact (pick_set here _ _).symm

/-- What a request or a job of another tenant does is nothing in the second run. -/
theorem Beside.first (beside : Beside settings tenant issued flags state state')
    (one : ∀ {digest : Digest} {user user' : UserName}, issued digest user → issued digest user' →
      user = user')
    (left : Left settings tenant issued flags false (.perform action next) procedure')
    (issues : ∀ (user : UserName) (password : Password) (start : Seconds) (token : Token),
      action = .own (.login user password start) → result = .own (.issued token) →
        issued (settings.digest token) user)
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
  | timed all =>
    unfold atTime act at isNext
    cases isNext
    cases step with
    | own step =>
      cases step with
      | @clock now => exact ⟨flags, _, ⟨hides, length, rfl⟩, all now, .inl rfl⟩
      | expired uses _ _ => cases uses
      | refused refuses => exact refuses.elim
      | unavailable => exact ⟨flags, _, ⟨hides, length, rfl⟩, .respond _, .inl rfl⟩
  | @acts own _ ends whose =>
    unfold act at isNext
    cases isNext
    cases step with
    | own step =>
      have hides := hides.other one (fun ours => by cases whose.1 ours)
        (fun user password start token h h' =>
          issues user password start token (h ▸ rfl) (h' ▸ rfl)) step
      exact ⟨flags, _, ⟨hides, length, rfl⟩, ends.left _, .inl rfl⟩
  | @job provider tenant' key whose =>
    unfold jobProcedure act at isNext
    cases isNext
    cases step with
    | own step =>
      have hides' := hides.other one (action := .find tenant' key)
        (fun ours => by cases whose.1 ours) (fun _ _ _ _ h _ => by cases h) step
      dsimp only
      split
      · exact ⟨flags, _, ⟨hides', length, rfl⟩, .charge whose fun _ => ⟨_, rfl⟩, .inl rfl⟩
      · exact ⟨flags, _, ⟨hides', length, rfl⟩, .respond _, .inl rfl⟩
  | nobody forNobody =>
    unfold answer act at isNext
    cases isNext
    cases step with
    | own step =>
      cases forNobody.same step
      exact ⟨flags, _, ⟨hides, length, rfl⟩, .respond _, .inl rfl⟩
  | @place provider token key amount now whose =>
    unfold placesAt act at isNext
    cases isNext
    cases step with
    | own step =>
      have others : ¬ IsOurs settings tenant issued (settings.digest token) :=
        fun ours => by cases whose.1 ours
      have hides' := hides.other one (action := .place token key amount now) others
        (fun user password start token h h' =>
          issues user password start token (h ▸ rfl) (h' ▸ rfl)) step
      dsimp only
      split
      · next tenant' =>
        refine ⟨flags, _, ⟨hides', length, rfl⟩,
          .charge ⟨fun same => ?_, fun h => by cases h⟩ (ends_respondAt now), .inl rfl⟩
        cases step with
        | place acts _ => exact (hides.notTenant one others acts same).elim
        | placeAgain acts _ => exact (hides.notTenant one others acts same).elim
      · exact ⟨flags, _, ⟨hides', length, rfl⟩, .respond _, .inl rfl⟩
  | @ask _ tenant' key _ call _ _ ends whose isAfter =>
    unfold Procedure.ask at isNext
    cases isNext
    cases step with
    | noConnection => exact ⟨flags, _, ⟨hides, length, rfl⟩, .after whose ends isAfter _, .inl rfl⟩
    | started =>
      refine ⟨flags ++ [false], _, ⟨hides, by simp [length], ?_⟩,
        .await ends whose isAfter (by simp [← length]), .inr rfl⟩
      simp [pick_append length]
  | @await _ tenant' key _ number _ _ ends whose isAfter here =>
    unfold Procedure.await at isNext
    cases isNext
    cases step with
    | answered waiting =>
      exact ⟨flags, _, ⟨hides, by simp [length], by simp [pick_set here]⟩, .after whose ends isAfter _,
        .inl rfl⟩
    | noAnswer waiting =>
      exact ⟨flags, _, ⟨hides, by simp [length], by simp [pick_set here]⟩, .after whose ends isAfter _,
        .inl rfl⟩

end act

/-- What is left to do for a request in the two runs, if anything. -/
inductive LeftFor (settings : Settings) (tenant : TenantName) (issued : Digest → UserName → Prop)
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

/-! ### Jobs -/

/-- The jobs that were started in the two runs, each with the results of its actions. Those for
`tenant` are in both, in the same order, and have the same left to do. -/
inductive JobsBeside (settings : Settings) (provider : Provider) (tenant : TenantName)
    (issued : Digest → UserName → Prop) (flags : List Bool) :
    (jobs jobs' : List (OrderJob × List (CallResult Result))) → Prop
  | nil : JobsBeside settings provider tenant issued flags [] []
  | both {job : OrderJob} {results results' : List (CallResult Result)}
      {left left' : ShopProcedure} {jobs jobs' : List (OrderJob × List (CallResult Result))} :
      (jobProcedure provider job).after results = some left →
      (jobProcedure provider job).after results' = some left' →
      Left settings tenant issued flags true left left' →
      JobsBeside settings provider tenant issued flags jobs jobs' →
      JobsBeside settings provider tenant issued flags ((job, results) :: jobs)
        ((job, results') :: jobs')
  | first {job : OrderJob} {results : List (CallResult Result)} {left left' : ShopProcedure}
      {jobs jobs' : List (OrderJob × List (CallResult Result))} :
      (jobProcedure provider job).after results = some left →
      Left settings tenant issued flags false left left' →
      JobsBeside settings provider tenant issued flags jobs jobs' →
      JobsBeside settings provider tenant issued flags ((job, results) :: jobs) jobs'

section jobs
variable {jobs jobs' : List (OrderJob × List (CallResult Result))} {job : OrderJob}
  {results : List (CallResult Result)}

theorem JobsBeside.more (beside : JobsBeside settings provider tenant issued flags jobs jobs')
    {flags' : List Bool} {flag : Bool} (grows : flags' = flags ∨ flags' = flags ++ [flag]) :
    JobsBeside settings provider tenant issued flags' jobs jobs' := by
  rcases grows with rfl | rfl
  · exact beside
  induction beside with
  | nil => exact .nil
  | both isLeft isLeft' left _ ih => exact .both isLeft isLeft' (left.more flag) ih
  | first isLeft left _ ih => exact .first isLeft (left.more flag) ih

/-- A job is started in the first run, and in the second if it is for `tenant`. -/
theorem JobsBeside.starts (beside : JobsBeside settings provider tenant issued flags jobs jobs')
    (job : OrderJob) :
    JobsBeside settings provider tenant issued flags (jobs ++ [(job, [])]) (jobs' ++ [(job, [])]) ∧
        job.1 = tenant ∨
      JobsBeside settings provider tenant issued flags (jobs ++ [(job, [])]) jobs' := by
  by_cases mine : job.1 = tenant
  · refine .inl ⟨?_, mine⟩
    induction beside with
    | nil =>
      exact .both (Procedure.after_nil _) (Procedure.after_nil _)
        (.job (tenant' := job.1) (key := job.2) ⟨fun _ => rfl, fun _ => mine⟩) .nil
    | both isLeft isLeft' left _ ih => exact .both isLeft isLeft' left ih
    | first isLeft left _ ih => exact .first isLeft left ih
  · refine .inr ?_
    induction beside with
    | nil =>
      exact .first (Procedure.after_nil _)
        (.job (tenant' := job.1) (key := job.2) ⟨fun same => absurd same mine, fun h => by cases h⟩)
        .nil
    | both isLeft isLeft' left _ ih => exact .both isLeft isLeft' left ih
    | first isLeft left _ ih => exact .first isLeft left ih

/-- The job `number` of the first run is the job `number'` of the second, or is not there. Then the
jobs are beside each other again when it has acted. -/
theorem JobsBeside.at (beside : JobsBeside settings provider tenant issued flags jobs jobs')
    {number : Nat} (here : jobs[number]? = some (job, results)) {left : ShopProcedure}
    (isLeft : (jobProcedure provider job).after results = some left) :
    (∃ (number' : Nat) (results' : List (CallResult Result)) (left' : ShopProcedure),
      jobs'[number']? = some (job, results') ∧
      (jobProcedure provider job).after results' = some left' ∧
      Left settings tenant issued flags true left left' ∧
      ∀ (flags' : List Bool) (flag : Bool) (after after' : List (CallResult Result))
        (rest rest' : ShopProcedure), (flags' = flags ∨ flags' = flags ++ [flag]) →
        (jobProcedure provider job).after after = some rest →
        (jobProcedure provider job).after after' = some rest' →
        Left settings tenant issued flags' true rest rest' →
        JobsBeside settings provider tenant issued flags' (jobs.set number (job, after))
          (jobs'.set number' (job, after'))) ∨
    (∃ left' : ShopProcedure, Left settings tenant issued flags false left left' ∧
      ∀ (flags' : List Bool) (flag : Bool) (after : List (CallResult Result))
        (rest rest' : ShopProcedure), (flags' = flags ∨ flags' = flags ++ [flag]) →
        (jobProcedure provider job).after after = some rest →
        Left settings tenant issued flags' false rest rest' →
        JobsBeside settings provider tenant issued flags' (jobs.set number (job, after))
          jobs') := by
  induction beside generalizing number with
  | nil => cases here
  | @both _ _ _ _ _ _ _ isLeft₁ isLeft₂ left₁ beside ih =>
    cases number with
    | zero =>
      cases here
      cases isLeft.symm.trans isLeft₁
      exact .inl ⟨0, _, _, rfl, isLeft₂, left₁, fun _ _ _ _ _ _ grows after after' left =>
        .both after after' left (beside.more grows)⟩
    | succ number =>
      rcases ih here with ⟨number', results', left', here', isLeft', left, again⟩ |
        ⟨left', left, again⟩
      · exact .inl ⟨number' + 1, results', left', here', isLeft', left,
          fun _ flag _ _ _ _ grows after after' left =>
            .both isLeft₁ isLeft₂ (left₁.grown grows)
              (again _ flag _ _ _ _ grows after after' left)⟩
      · exact .inr ⟨left', left, fun _ flag _ _ _ grows after left =>
          .both isLeft₁ isLeft₂ (left₁.grown grows) (again _ flag _ _ _ grows after left)⟩
  | @first _ _ _ _ _ _ isLeft₁ left₁ beside ih =>
    cases number with
    | zero =>
      cases here
      cases isLeft.symm.trans isLeft₁
      exact .inr ⟨_, left₁, fun _ _ _ _ _ grows after left =>
        .first after left (beside.more grows)⟩
    | succ number =>
      rcases ih here with ⟨number', results', left', here', isLeft', left, again⟩ |
        ⟨left', left, again⟩
      · exact .inl ⟨number', results', left', here', isLeft', left,
          fun _ flag _ _ _ _ grows after after' left =>
            .first isLeft₁ (left₁.grown grows) (again _ flag _ _ _ _ grows after after' left)⟩
      · exact .inr ⟨left', left, fun _ flag _ _ _ grows after left =>
          .first isLeft₁ (left₁.grown grows) (again _ flag _ _ _ grows after left)⟩

end jobs

/-! ### Requests -/

/-- The requests that are kept: the logins of users of `tenant`, and what has no token of another
tenant. -/
def Keeps (settings : Settings) (tenant : TenantName) (issued : Digest → UserName → Prop)
    (request : Request) : Prop :=
  (∀ user : UserName, IsLogin request user → settings.tenantOf user = some tenant) ∧
    ((∀ user : UserName, ¬ IsLogin request user) →
      IsOurs settings tenant issued (settings.digest (tokenOf request)))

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
    Keeps settings tenant issued request ↔
      IsOurs settings tenant issued (settings.digest (tokenOf request)) :=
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
    refine .timed fun now => ?_
    have asks := asks now
    have notPlace := notPlace now
    have notSettle := notSettle now
    generalize action now = action at asks notPlace notSettle
    cases action with
    | clock | health => exact .nobody trivial
    | login user password _ =>
      exact .acts (ends_respondAt now) (Iff.trans (keeps_login ⟨asks.1, asks.2.1⟩).symm keeps.symm)
    | logout token _ =>
      refine .acts (ends_respondAt now) (Iff.trans ?_ keeps.symm)
      obtain ⟨-, path, rfl⟩ := asks
      exact (keeps_token fun user isLogin => by
        have := path.symm.trans isLogin.2; simp at this).symm
    | read token key _ =>
      refine .acts (ends_respondAt now) (Iff.trans ?_ keeps.symm)
      obtain ⟨-, path, rfl, -⟩ := asks
      exact (keeps_token fun user isLogin => by
        have := path.symm.trans isLogin.2; simp [ascii] at this).symm
    | list token page _ =>
      refine .acts (ends_respondAt now) (Iff.trans ?_ keeps.symm)
      obtain ⟨-, path, rfl, -⟩ := asks
      exact (keeps_token fun user isLogin => by
        have := path.symm.trans isLogin.2; simp at this).symm
    | place token key amount now' => exact absurd rfl (notPlace now' token key amount)
    | settle tenant' key outcome => exact absurd rfl (notSettle tenant' key outcome)
    | find _ _ => exact asks.elim
  | place asks =>
    rw [placeProcedure_eq]
    refine .timed fun now => .place (Iff.trans ?_ keeps.symm)
    exact (keeps_token fun user isLogin => by
      have := (asks now).2.1.symm.trans isLogin.2; simp [ascii] at this).symm

/-- The run without the requests that are not kept, and without the jobs for orders of others. -/
theorem runs_without {kept : ReqId → Bool}
    (one : ∀ {digest : Digest} {user user' : UserName}, issued digest user → issued digest user' →
      user = user')
    {trace : List (TraceItem (app settings provider))} {state : AppState}
    {pending : (app settings provider).Pending}
    (run : (app settings provider).Run trace state pending)
    (keeps : ∀ (requestId : ReqId) (request : Request), .req requestId request ∈ httpEvents trace →
      (kept requestId = true ↔ Keeps settings tenant issued request))
    (issues : ∀ (requestId : ReqId) (user : UserName) (password : Password) (start : Seconds)
      (token : Token) (stateBefore : State),
      Did trace requestId (.login user password start) (.issued token) stateBefore →
      issued (settings.digest token) user) :
    ∃ (trace' : List (TraceItem (app settings provider))) (state' : AppState)
      (pending' : (app settings provider).Pending) (flags : List Bool),
      (app settings provider).Run trace' state' pending' ∧
      httpEvents trace' = onlyKept kept (httpEvents trace) ∧
      Beside settings tenant issued flags state.withoutJobs state'.withoutJobs ∧
      JobsBeside settings provider tenant issued flags state.value.jobs state'.value.jobs ∧
      ∀ requestId : ReqId,
        LeftFor settings tenant issued flags (kept requestId) (pending requestId)
          (pending' requestId) := by
  induction run with
  | start =>
    exact ⟨[], _, _, [], .start, rfl,
      ⟨⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ here => by cases here⟩, rfl, rfl⟩,
      .nil, fun _ => .none⟩
  | @requestArrives trace state pending requestId request run ih =>
    rw [httpEvents_append, httpEvents_http] at keeps ⊢
    obtain ⟨trace', state', pending', flags, run', same, beside, jobs, left⟩ :=
      ih (fun _ _ here => keeps _ _ (List.mem_append_left _ here))
        fun _ _ _ _ _ _ did => issues _ _ _ _ _ _ (did.append _)
    have whose := keeps requestId request (by simp)
    have start := left_procedure (provider := provider) (flags := flags) whose
    rw [onlyKept_append, ← same]
    cases keep : kept requestId with
    | true =>
      refine ⟨_, _, _, flags, run'.requestArrives requestId request, ?_, beside, jobs,
        fun otherId => ?_⟩
      · rw [httpEvents_append, httpEvents_http, onlyKept_kept keep]
      · unfold App.Pending.set
        split
        · next same => subst same; rw [keep] at start ⊢; exact .both start
        · exact left otherId
    | false =>
      refine ⟨_, _, _, flags, run', ?_, beside, jobs, fun otherId => ?_⟩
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
    obtain ⟨trace', state', pending', flags, run', same, beside, jobs, left⟩ :=
      ih (fun _ _ here => keeps _ _ (by rw [httpEvents_append]; exact List.mem_append_left _ here))
        fun _ _ _ _ _ _ did => issues _ _ _ _ _ _ (did.append _)
    have issuesNow (user : UserName) (password : Password) (start : Seconds) (token : Token)
        (isLogin : action = .own (.login user password start)) (isToken : result = .own (.issued token)) :
        issued (settings.digest token) user := by
      subst isLogin isToken
      exact issues requestId user password start token _
        (did_of_mem (List.mem_append_right _ (List.mem_singleton.2 rfl)))
    obtain ⟨step, sameJobs⟩ := step.withoutJobs
    have leftHere := left requestId
    rw [here] at leftHere
    rw [httpEvents_append, httpEvents_action, List.append_nil]
    generalize isLeft' : pending' requestId = left' at leftHere
    generalize isKept : kept requestId = keep at leftHere
    cases leftHere with
    | both leftHere =>
      obtain ⟨flags', _, _, _, _, rfl, step', beside', left', grows⟩ :=
        beside.both one leftHere issuesNow step
      refine ⟨_, _, _, flags', run'.actionHappens isLeft' (step'.withJobs _), ?_, beside',
        sameJobs ▸ jobs.more grows, fun otherId => ?_⟩
      · rw [httpEvents_append, httpEvents_action, List.append_nil, same]
      · unfold App.Pending.set
        split
        · next same => subst same; rw [isKept]; exact .both left'
        · exact (left otherId).more grows
    | first leftHere =>
      obtain ⟨flags', _, beside', left', grows⟩ := beside.first one leftHere issuesNow step
      refine ⟨_, _, _, flags', run', same, beside', sameJobs ▸ jobs.more grows, fun otherId => ?_⟩
      unfold App.Pending.set
      split
      · next same => subst same; rw [isKept, isLeft']; exact .first left'
      · exact (left otherId).more grows
  | @responseLeaves trace state pending requestId response run here ih =>
    rw [httpEvents_append, httpEvents_http] at keeps ⊢
    obtain ⟨trace', state', pending', flags, run', same, beside, jobs, left⟩ :=
      ih (fun _ _ here => keeps _ _ (List.mem_append_left _ here))
        fun _ _ _ _ _ _ did => issues _ _ _ _ _ _ (did.append _)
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
        | timed _ => unfold atTime act at isHere; cases isHere
        | acts _ _ => unfold act at isHere; cases isHere
        | nobody _ => unfold answer act at isHere; cases isHere
        | place _ => unfold placesAt act at isHere; cases isHere
        | job _ => unfold jobProcedure act at isHere; cases isHere
        | ask _ _ => cases isHere
        | await _ _ _ => cases isHere
      subst isResponse
      refine ⟨_, _, _, flags, run'.responseLeaves isLeft', ?_, beside, jobs, fun otherId => ?_⟩
      · rw [httpEvents_append, httpEvents_http, onlyKept_kept isKept]
      · unfold App.Pending.set
        split
        · exact .none
        · exact left otherId
    | first leftHere =>
      refine ⟨_, _, _, flags, run', ?_, beside, jobs, fun otherId => ?_⟩
      · rw [onlyKept_hidden isKept, List.append_nil]
      · unfold App.Pending.set
        split
        · next same => subst same; rw [isLeft']; exact .none
        · exact left otherId
  | @refusedArrives trace state pending requestId why run ih =>
    rw [httpEvents_append, httpEvents_http] at keeps ⊢
    obtain ⟨trace', state', pending', flags, run', same, beside, jobs, left⟩ :=
      ih (fun _ _ here => keeps _ _ (List.mem_append_left _ here))
        fun _ _ _ _ _ _ did => issues _ _ _ _ _ _ (did.append _)
    rw [onlyKept_append, ← same]
    cases keep : kept requestId with
    | true =>
      refine ⟨_, _, _, flags, run'.refusedArrives requestId why, ?_, beside, jobs, left⟩
      rw [httpEvents_append, httpEvents_http, onlyKept_kept keep]
    | false =>
      exact ⟨_, _, _, flags, run', by rw [onlyKept_hidden keep, List.append_nil], beside, jobs,
        left⟩
  | @refusalLeaves trace state pending requestId why run bad ih =>
    rw [httpEvents_append, httpEvents_http] at keeps ⊢
    obtain ⟨trace', state', pending', flags, run', same, beside, jobs, left⟩ :=
      ih (fun _ _ here => keeps _ _ (List.mem_append_left _ here))
        fun _ _ _ _ _ _ did => issues _ _ _ _ _ _ (did.append _)
    rw [onlyKept_append]
    cases keep : kept requestId with
    | true =>
      have bad' : .bad requestId why ∈ httpEvents trace' := by
        rw [same]; exact List.mem_filter.2 ⟨bad, keep⟩
      refine ⟨_, _, _, flags, run'.refusalLeaves bad', ?_, beside, jobs, left⟩
      rw [httpEvents_append, httpEvents_http, onlyKept_kept keep, same]
    | false =>
      exact ⟨_, _, _, flags, run', by rw [onlyKept_hidden keep, List.append_nil, same], beside,
        jobs, left⟩
  | @environmentActs trace stateBefore stateAfter pending run acts ih =>
    rw [httpEvents_append, httpEvents_environment, List.append_nil] at keeps ⊢
    obtain ⟨trace', state', pending', flags, run', same, beside, jobs, left⟩ :=
      ih keeps fun _ _ _ _ _ _ did => issues _ _ _ _ _ _ (did.append _)
    obtain ⟨⟨value', jobs'⟩, calls'⟩ := state'
    rcases JobActs.cases acts with ⟨job, rfl⟩ | ⟨number, action, result, performs⟩
    · rcases jobs.starts job with ⟨jobs, -⟩ | jobs
      · refine ⟨_, _, _, flags, run'.environmentActs (.starts job), ?_, beside, jobs, left⟩
        rw [httpEvents_append, httpEvents_environment, List.append_nil, same]
      · exact ⟨_, _, _, flags, run', same, beside, jobs, left⟩
    have step := JobActs.performs acts performs
    have notLogin (user : UserName) (password : Password) (start : Seconds) (token : Token)
        (isLogin : action = .own (.login user password start))
        (isToken : result = .own (.issued token)) :
        issued (settings.digest token) user := by
      subst isLogin isToken
      obtain ⟨_, _, h | ⟨_, _, _, h, -⟩⟩ :=
        DidBy.by_job (run.environmentActs acts) (number := number) ⟨stateBefore, rfl, _,
          List.mem_append_right _ (List.mem_singleton.2 rfl), _, rfl, performs⟩
        <;> cases h
    obtain ⟨job, results, next, here, isLeft, after⟩ := performs
    rcases jobs.at here isLeft with ⟨number', results', left', here', isLeft', leftHere, again⟩ |
      ⟨left', leftHere, again⟩
    · obtain ⟨flags', _, result', _, _, rfl, step', beside', left', grows⟩ :=
        beside.both one leftHere notLogin step
      refine ⟨_, _, _, flags', run'.environmentActs (.acts here' isLeft' step'), ?_, beside', ?_,
        fun otherId => (left otherId).more grows⟩
      · rw [httpEvents_append, httpEvents_environment, List.append_nil, same]
      · rw [after]
        exact again flags' true _ _ _ _ grows (Procedure.after_snoc _ isLeft)
          (Procedure.after_snoc _ isLeft') left'
    · obtain ⟨flags', _, beside', left', grows⟩ := beside.first one leftHere notLogin step
      refine ⟨_, _, _, flags', run', same, beside', ?_, fun otherId => (left otherId).more grows⟩
      rw [after]
      exact again flags' false _ _ _ grows (Procedure.after_snoc _ isLeft) left'

end run

/-! ## The theorem -/

/-- A tenant cannot tell that there are others. `kept` is true for the requests of users of `tenant`,
and false for those of other users. For a request that is from nobody, neither a login nor with a
token that somebody got, nothing is said. The `kept` requests and the answers to them are also what
clients of the shop may see if there are no other requests, and then `exchanges'`, a part of
`exchanges`, is what goes over the connections to the provider. -/
theorem other_tenants_change_nothing {settings : Settings} {provider : Provider} {history : List Event}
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
  let issued (digest : Digest) (user : UserName) : Prop :=
    ∃ (loginId : ReqId) (password : Password) (start : Seconds) (stateBefore : State)
      (token : Token), settings.digest token = digest ∧
        Did trace loginId (.login user password start) (.issued token) stateBefore
  have one {digest : Digest} {user user' : UserName} (got : issued digest user)
      (got' : issued digest user') : user = user' := by
    obtain ⟨_, _, _, _, _, same, login⟩ := got
    obtain ⟨_, _, _, _, _, same', login'⟩ := got'
    exact (issued_once run (same.trans same'.symm) login login').2.1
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
      obtain ⟨loginId, password, start, stateBefore, did⟩ := got.issued run wf'
      have got : issued (settings.digest (tokenOf request)) user :=
        ⟨loginId, password, start, stateBefore, _, rfl, did⟩
      exact ⟨fun ours => ours user got, fun ofTenant user' got' => one got got' ▸ ofTenant⟩
  · obtain ⟨trace', state', pending', flags, run', same, beside, -, -⟩ :=
      runs_without (kept := kept) (issued := issued) one run keeps
        fun requestId user password start token stateBefore did =>
          ⟨requestId, password, start, stateBefore, token, rfl, did⟩
    refine ⟨pick flags exchanges, pick_sublist _ _, wf_onlyKept wf, trace', state', pending', run',
      ?_, ?_⟩
    · rw [same, wire_onlyKept]
    · rw [show state'.calls = pick flags state.calls from beside.calls]
      exact pick_forall₂ carried flags

end Wandler.Shop
