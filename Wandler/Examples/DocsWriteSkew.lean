/-
Why `share` and `unshare` write the token back (`Wandler/Examples/DocsSnapshot.lean`).

They read the token, to know who asks, and change only the readers. Under snapshot isolation a
logout with the same token can commit between the snapshot and the commit of such a transaction:
the two do not write the same key. The change then happens with a token that is no longer valid.

* `unshareWithoutToken`: `unshareTransaction` without the write of the token. It does not write
  what it reads (`unshareWithoutToken_reads_more`), so `Snapshot.produces_atomic` says nothing
  about it.
* `lateUnshare_under_snapshot`: with it, the server has this history. A user has two valid tokens
  and is the only reader of a document. A request with the first token takes the user off the
  readers. Before it is answered, a logout with the first token is answered, and then a request
  with the second token reads the document.
* `lateUnshare_not_model`: the model does not have it. There the removal needs a valid token, so it
  is before the logout, and the read is after the logout and finds no reader.

So the server with `unshareWithoutToken` is not described by the model, and the write of the token
in `unshareTransaction` is needed. Both theorems are for any procedures that give the three
requests of the history their meaning.
-/
module

public import Wandler.Examples.DocsSnapshot

@[expose] public section

noncomputable section

namespace Wandler.DocsSnapshot

open Perennial Docs

/-- In this file a number is the run of that number of the first node. -/
local instance (n : Nat) : OfNat Run n := ⟨⟨0, n⟩⟩

/-! ## The server without the write of the token -/

/-- `unshareTransaction` without the write of the token. -/
def unshareWithoutToken (token : Token) (doc : DocName) (user : UserName) :
    Transaction DocKey DocValue DocResult :=
  fun snapshot =>
    match readerOf (stateOf snapshot) token doc with
    | some _ =>
      .write
        {[DocKey.readers doc :=
          DocValue.readers (((stateOf snapshot).readersOf doc).filter (· ≠ user))]}
        .done
    | none => .done .denied

/-- It decides to write from the token, which it does not write: with the same readers and the token
revoked, it would be denied. -/
theorem unshareWithoutToken_reads_more (token : Token) (doc : DocName) (user : UserName) :
    ¬ (unshareWithoutToken token doc user).WritesWhatItReads := by
  intro writesWhatItReads
  let readers : GMap DocKey DocValue := {[DocKey.readers doc := DocValue.readers [user]]}
  have isReader (status : TokenStatus) :
      (stateOf (<[DocKey.token token := DocValue.token status]> readers)).readersOf doc =
        [user] := by
    simp [readersOf_stateOf, readers, DocValue.readers?]
  have status (status : TokenStatus) :
      (stateOf (<[DocKey.token token := DocValue.token status]> readers)).tokenStatus token =
        status := by
    simp [tokenStatus_stateOf, DocValue.token?]
  have decided := writesWhatItReads
    (<[DocKey.token token := DocValue.token (.valid user)]> readers)
    (<[DocKey.token token := DocValue.token .revoked]> readers)
    {[DocKey.readers doc := DocValue.readers []]} .done
    (by simp [unshareWithoutToken, readerOf, isReader, status])
    (fun key written => by
      simp only [GMap.mem_iff, GMap.lookup_singleton_iff] at written
      split at written
      · next same => subst same; simp
      · cases written)
  simp [unshareWithoutToken, readerOf, status] at decided

/-- `carryOut`, with `unshareWithoutToken`. -/
def carryOutWithoutToken (settings : DocSettings) (action : DocAction)
    (next : DocResult →
      Procedure (Atomic.Action DocKey DocValue DocResult) (Atomic.Result DocResult Token)) :
    Procedure (Atomic.Action DocKey DocValue DocResult) (Atomic.Result DocResult Token) :=
  match action with
  | .unshare token doc user => Atomic.run (unshareWithoutToken token doc user) .denied next
  | action => carryOut settings action next

/-! ## The history -/

section history
variable (first second : Token) (user : UserName) (doc : DocName) (secret : Bytes)
  (unshareRequest logoutRequest readRequest : Request)

/-- `user` has two valid tokens and is the only reader of `doc`. -/
def twoTokens : GMap DocKey DocValue :=
  <[DocKey.token first := DocValue.token (.valid user)]>
    (<[DocKey.token second := DocValue.token (.valid user)]>
      (<[DocKey.readers doc := DocValue.readers [user]]>
        {[DocKey.content doc := DocValue.content secret]}))

def unshared : Response := { status := 200, body := ascii "Unshared\n" }
def loggedOut : Response := { status := 200, body := ascii "Logged out\n" }

/-- Three requests on three connections. The logout is answered before the request to read
arrives, and the request to take the user off the readers is answered last. -/
def lateUnshare : List Event :=
  [ .req ⟨⟨0, 1⟩, 0⟩ unshareRequest,
    .req ⟨⟨0, 2⟩, 0⟩ logoutRequest,
    .resp ⟨⟨0, 2⟩, 0⟩ loggedOut,
    .req ⟨⟨0, 3⟩, 0⟩ readRequest,
    .resp ⟨⟨0, 3⟩, 0⟩ { status := 200, body := secret },
    .resp ⟨⟨0, 1⟩, 0⟩ unshared ]

end history

/-! ## The server has it -/

section server
variable (settings : DocSettings) {first second : Token} {user : UserName} {doc : DocName}
  {secret : Bytes}

theorem lower_unshareWithoutToken (token : Token) (doc : DocName) (user : UserName) :
    Snapshot.lower 0
        ((unshareProcedure token doc user).carryOut (carryOutWithoutToken settings)) =
      Snapshot.attempt (unshareWithoutToken token doc user)
        (fun
          | some .done => .respond unshared
          | _ => .respond forbidden)
        (.perform .stop fun _ => .respond forbidden) (.respond forbidden) := by
  rw [unshareProcedure, Procedure.carryOut, carryOutWithoutToken, Snapshot.lower_run,
    Snapshot.transact]
  congr 1
  funext outcome
  rcases outcome with _ | _ | _ | _ | _ <;>
    exact Snapshot.lower_respond (Key := DocKey) (Value := DocValue) (Outcome := DocResult) 0 _

theorem lower_logout (token : Token) :
    Snapshot.lower 0 ((logoutProcedure token).carryOut (carryOutWithoutToken settings)) =
      Snapshot.attempt (logoutTransaction token)
        (fun
          | some .done => .respond loggedOut
          | _ => .respond forbidden)
        (.perform .stop fun _ => .respond forbidden) (.respond forbidden) := by
  rw [logoutProcedure, Procedure.carryOut, carryOutWithoutToken, carryOut, Snapshot.lower_run,
    Snapshot.transact]
  · congr 1
    funext outcome
    rcases outcome with _ | _ | _ | _ | _ <;>
      exact Snapshot.lower_respond (Key := DocKey) (Value := DocValue) (Outcome := DocResult) 0 _
  · intro _ _ _ eq
    cases eq

theorem lower_read (token : Token) (doc : DocName) :
    Snapshot.lower 0 ((readProcedure token doc).carryOut (carryOutWithoutToken settings)) =
      Snapshot.attempt (readTransaction token doc)
        (fun
          | some (.content bytes) => .respond { status := 200, body := bytes }
          | _ => .respond forbidden)
        (.perform .stop fun _ => .respond forbidden) (.respond forbidden) := by
  rw [readProcedure, Procedure.carryOut, carryOutWithoutToken, carryOut, Snapshot.lower_run,
    Snapshot.transact]
  · congr 1
    funext outcome
    rcases outcome with _ | _ | _ | _ | _ <;>
      exact Snapshot.lower_respond (Key := DocKey) (Value := DocValue) (Outcome := DocResult) 0 _
  · intro _ _ _ eq
    cases eq

section stores
variable (first second : Token) (user : UserName) (doc : DocName) (secret : Bytes)

/-- At the start, the request with the first token may take the user off the readers. -/
theorem unshare_at_start :
    unshareWithoutToken first doc user (twoTokens first second user doc secret) =
      .write {[DocKey.readers doc := DocValue.readers []]} .done := by
  have status : (stateOf (twoTokens first second user doc secret)).tokenStatus first =
      .valid user := by
    simp [tokenStatus_stateOf, twoTokens, DocValue.token?]
  have readers : (stateOf (twoTokens first second user doc secret)).readersOf doc = [user] := by
    simp [readersOf_stateOf, twoTokens, DocValue.readers?]
  simp [unshareWithoutToken, readerOf, status, readers]

theorem logout_at_start :
    logoutTransaction first (twoTokens first second user doc secret) =
      .write {[DocKey.token first := DocValue.token .revoked]} .done := by
  have status : (stateOf (twoTokens first second user doc secret)).tokenStatus first =
      .valid user := by
    simp [tokenStatus_stateOf, twoTokens, DocValue.token?]
  simp [logoutTransaction, status]

/-- After the logout with the first token, the second token still reads the document. -/
theorem read_after_logout (differ : first ≠ second) :
    readTransaction second doc
        ({[DocKey.token first := DocValue.token .revoked]} ∪
          twoTokens first second user doc secret) =
      .done (.content secret) := by
  have status : (stateOf ({[DocKey.token first := DocValue.token .revoked]} ∪
      twoTokens first second user doc secret)).tokenStatus second = .valid user := by
    simp [tokenStatus_stateOf, twoTokens, DocValue.token?, differ]
  have readers : (stateOf ({[DocKey.token first := DocValue.token .revoked]} ∪
      twoTokens first second user doc secret)).readersOf doc = [user] := by
    simp [readersOf_stateOf, twoTokens, DocValue.readers?]
  have content : (stateOf ({[DocKey.token first := DocValue.token .revoked]} ∪
      twoTokens first second user doc secret)).content doc = secret := by
    simp [content_stateOf, twoTokens, DocValue.content?]
  simp [readTransaction, readerOf, status, readers, content]

end stores

/-- The server with `unshareWithoutToken` has the history: the logout commits between the snapshot
and the commit of the removal, and the two do not write the same key. -/
theorem lateUnshare_under_snapshot (procedureOf : Request → Procedure DocAction DocResult)
    {unshareRequest logoutRequest readRequest : Request} (differ : first ≠ second)
    (unshares : procedureOf unshareRequest = unshareProcedure first doc user)
    (logsOut : procedureOf logoutRequest = logoutProcedure first)
    (reads : procedureOf readRequest = readProcedure second doc) :
    (Snapshot.app (twoTokens first second user doc secret) fun request =>
      Snapshot.lower 0
        ((procedureOf request).carryOut (carryOutWithoutToken settings))).Produces
      (lateUnshare secret unshareRequest logoutRequest readRequest) := by
  let server := Snapshot.app (twoTokens first second user doc secret) fun request =>
    Snapshot.lower 0 ((procedureOf request).carryOut (carryOutWithoutToken settings))
  have doesUnshare : server.procedure unshareRequest = _ :=
    (congrArg (fun procedure =>
      Snapshot.lower 0 (procedure.carryOut (carryOutWithoutToken settings))) unshares).trans
      (lower_unshareWithoutToken settings first doc user)
  have doesLogout : server.procedure logoutRequest = _ :=
    (congrArg (fun procedure =>
      Snapshot.lower 0 (procedure.carryOut (carryOutWithoutToken settings))) logsOut).trans
      (lower_logout settings first)
  have doesRead : server.procedure readRequest = _ :=
    (congrArg (fun procedure =>
      Snapshot.lower 0 (procedure.carryOut (carryOutWithoutToken settings))) reads).trans
      (lower_read settings second doc)
  have r0 : server.Run [] { store := twoTokens first second user doc secret, commits := [] }
    (fun _ => none) := .start
  have r1 := App.Run.requestArrives ⟨⟨0, 1⟩, 0⟩ unshareRequest r0
  have r2 := App.Run.requestArrives ⟨⟨0, 2⟩, 0⟩ logoutRequest r1
  rw [doesUnshare, doesLogout] at r2
  -- both transactions start, with the first token valid
  have r3 := App.Run.actionHappens (A := server) (requestId := ⟨⟨0, 1⟩, 0⟩) (action := .begin) r2
    (by simp [App.Pending.set]; rfl) Snapshot.Step.begin
  have r4 := App.Run.actionHappens (A := server) (requestId := ⟨⟨0, 2⟩, 0⟩) (action := .begin) r3
    (by simp [App.Pending.set]; rfl) Snapshot.Step.begin
  -- the logout commits and is answered
  have r5 := App.Run.actionHappens (A := server) (requestId := ⟨⟨0, 2⟩, 0⟩)
    (action := .commit 0 {[DocKey.token first := DocValue.token .revoked]})
    (result := .committed) r4
    (by simp [App.Pending.set, Snapshot.attemptAfter, logout_at_start]; rfl)
    (Snapshot.Step.commit (by simp [Snapshot.NoConflict]))
  have r6 := App.Run.responseLeaves (requestId := ⟨⟨0, 2⟩, 0⟩) (response := loggedOut) r5
    (by simp [App.Pending.set])
  -- the second token reads the document; its transaction commits no write
  have r7 := App.Run.requestArrives ⟨⟨0, 3⟩, 0⟩ readRequest r6
  rw [doesRead] at r7
  have r8 := App.Run.actionHappens (A := server) (requestId := ⟨⟨0, 3⟩, 0⟩) (action := .begin) r7
    (by simp [App.Pending.set]; rfl) Snapshot.Step.begin
  have r8' := App.Run.actionHappens (A := server) (requestId := ⟨⟨0, 3⟩, 0⟩)
    (action := .commit 1 ∅) (result := .committed) r8
    (by simp [App.Pending.set, Snapshot.attemptAfter, Snapshot.State.commit,
      read_after_logout _ _ _ _ _ differ]; rfl)
    (Snapshot.Step.commit (by
      intro other isLater key written
      simp [GMap.mem_iff] at written))
  have r9 := App.Run.responseLeaves (requestId := ⟨⟨0, 3⟩, 0⟩)
    (response := { status := 200, body := secret }) r8'
    (by simp [App.Pending.set])
  -- the removal commits: the logout wrote the token, and it writes the readers
  have r10 := App.Run.actionHappens (A := server) (requestId := ⟨⟨0, 1⟩, 0⟩)
    (action := .commit 0 {[DocKey.readers doc := DocValue.readers []]})
    (result := .committed) r9
    (by simp [App.Pending.set, Snapshot.attemptAfter, unshare_at_start]; rfl)
    (Snapshot.Step.commit (by
      intro other isLater key written
      simp only [Snapshot.State.commit, List.drop_zero, List.nil_append, List.cons_append,
        List.mem_cons, List.not_mem_nil, or_false] at isLater
      simp only [GMap.mem_iff, GMap.lookup_singleton_iff] at written ⊢
      rcases isLater with rfl | rfl
      · split at written
        · next same => subst same; simp
        · cases written
      · simp))
  have r11 := App.Run.responseLeaves (requestId := ⟨⟨0, 1⟩, 0⟩) (response := unshared) r10
    (by simp [App.Pending.set])
  exact ⟨_, _, _, r11, rfl⟩

end server

/-! ## The model does not have it -/

/-- What the actions of the requests that arrive keep, stays. Requests that do not arrive may have
any procedure. A model that allows no change without a request need not say that such changes keep
it. -/
theorem stable_of_arrived {A : App} (Known : Request → Prop) (allowed : A.Action → Prop)
    (ok : ∀ request : Request, Known request → (A.procedure request).AllActions allowed)
    (Q : A.State → Prop)
    (keep : ∀ (before : A.State) (action : A.Action) (result : A.Result) (after : A.State),
      allowed action → A.step before action result after → Q before → Q after)
    {trace later : List (TraceItem A)}
    (known : ∀ (requestId : ReqId) (request : Request),
      .req requestId request ∈ httpEvents (trace ++ later) → Known request)
    (here : ∀ (state : A.State) (pending : A.Pending), A.Run trace state pending → Q state)
    {state : A.State} {pending : A.Pending} (run : A.Run (trace ++ later) state pending)
    (keepEnvironment : ∀ before after : A.State, A.environment before after →
      Q before → Q after := by exact fun _ _ change => change.elim) :
    Q state := by
  induction later using snocInduction generalizing state pending with
  | nil => rw [List.append_nil] at run; exact here _ _ run
  | snoc later item ih =>
    rw [← List.append_assoc] at run known
    have knownBefore (requestId : ReqId) (request : Request)
        (arrived : .req requestId request ∈ httpEvents (trace ++ later)) : Known request :=
      known requestId request (by rw [httpEvents_append]; exact List.mem_append_left _ arrived)
    obtain ⟨before, _, runBefore, moves⟩ := run.snoc
    have holds := ih knownBefore runBefore
    cases item with
    | http _ => cases moves; exact holds
    | action requestId action result _ =>
      obtain ⟨rfl, step⟩ := moves
      obtain ⟨_, _, _, runAt, left, -⟩ := run.at_action
      obtain ⟨request, arrived, follows⟩ := runAt.pending_follows left
      exact keep _ _ _ _ (follows.allActions (ok request (knownBefore _ _ arrived))).1 step holds
    | environment _ _ => obtain ⟨rfl, rfl, change⟩ := moves; exact keepEnvironment _ _ change holds

section model
variable {settings : DocSettings} {procedureOf : Request → Procedure DocAction DocResult}
  {first second : Token} {user : UserName} {doc : DocName} {secret : Bytes}
  {unshareRequest logoutRequest readRequest : Request}

/-- An action of one of the three requests. -/
def IsTheirs (first second : Token) (user : UserName) (doc : DocName) (action : DocAction) : Prop :=
  action = .unshare first doc user ∨ action = .logout first ∨ action = .read second doc

/-- Their actions leave the readers of `doc`, or take `user` off them. -/
theorem readers_after {before after : DocState} {action : DocAction} {result : DocResult}
    (theirs : IsTheirs first second user doc action)
    (step : DocStep settings before action result after) :
    after.readersOf doc = before.readersOf doc ∨
      after.readersOf doc = (before.readersOf doc).filter (· ≠ user) := by
  rcases theirs with rfl | rfl | rfl <;> cases step
  · exact .inr (by rw [DocState.readersOf_insert, ite_eq_left rfl])
  all_goals exact .inl rfl

/-- The model does not have the history. The removal is an action with a valid token, so it is
before the logout. The read is after the logout, and after the removal nobody may read. -/
theorem lateUnshare_not_model
    (initial : settings.initial = stateOf (twoTokens first second user doc secret))
    (unshares : procedureOf unshareRequest = unshareProcedure first doc user)
    (logsOut : procedureOf logoutRequest = logoutProcedure first)
    (reads : procedureOf readRequest = readProcedure second doc) :
    ¬ (docApp settings procedureOf).Produces
      (lateUnshare secret unshareRequest logoutRequest readRequest) := by
  rintro ⟨trace, state, pending, run, events⟩
  have wf : Wf (httpEvents trace) := by
    rw [events]
    simp [lateUnshare, Wf, WfFrom, Allowed, Arrived, Responded]
  -- the requests that arrive, and what they do
  let Known (request : Request) : Prop :=
    request = unshareRequest ∨ request = logoutRequest ∨ request = readRequest
  have known (requestId : ReqId) (request : Request)
      (arrived : .req requestId request ∈ httpEvents trace) : Known request := by
    rw [events] at arrived
    simp [lateUnshare] at arrived
    rcases arrived with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  have ok (request : Request) (isKnown : Known request) :
      (procedureOf request).AllActions (IsTheirs first second user doc) := by
    rcases isKnown with rfl | rfl | rfl
    · rw [unshares]; exact ⟨.inl rfl, fun result => by cases result <;> trivial⟩
    · rw [logsOut]; exact ⟨.inr (.inl rfl), fun result => by cases result <;> trivial⟩
    · rw [reads]; exact ⟨.inr (.inr rfl), fun result => by cases result <;> trivial⟩
  have explained (requestId : ReqId) (response : Response)
      (sent : .resp requestId response ∈ httpEvents trace) :
      ∃ request : Request, .req requestId request ∈ httpEvents trace ∧
        (procedureOf request).Reaches (Performed trace requestId) response := by
    rcases run.response_explained requestId response sent with ⟨_, isBad, -⟩ | found
    · rw [events] at isBad; simp [lateUnshare] at isBad
    · exact found
  -- the three actions behind the three responses
  obtain ⟨storeU, ranU⟩ :
      ∃ store, .action ⟨⟨0, 1⟩, 0⟩ (.unshare first doc user) .done store ∈ trace := by
    obtain ⟨request, arrived, reaches⟩ := explained ⟨⟨0, 1⟩, 0⟩ unshared
      (by rw [events]; simp [lateUnshare])
    obtain rfl : request = unshareRequest := by
      rw [events] at arrived; simpa [lateUnshare] using arrived
    rw [unshares] at reaches
    obtain ⟨result, performed, last⟩ := reaches_one reaches fun result => by
      cases result <;> exact ⟨_, rfl⟩
    cases result <;> first | exact performed | simp [forbidden, unshared] at last
  obtain ⟨storeL, ranL⟩ : ∃ store, .action ⟨⟨0, 2⟩, 0⟩ (.logout first) .done store ∈ trace := by
    obtain ⟨request, arrived, reaches⟩ := explained ⟨⟨0, 2⟩, 0⟩ loggedOut
      (by rw [events]; simp [lateUnshare])
    obtain rfl : request = logoutRequest := by
      rw [events] at arrived; simpa [lateUnshare] using arrived
    rw [logsOut] at reaches
    obtain ⟨result, performed, last⟩ := reaches_one reaches fun result => by
      cases result <;> exact ⟨_, rfl⟩
    cases result <;> first | exact performed | simp [forbidden, loggedOut] at last
  obtain ⟨bytes, storeR, ranR⟩ :
      ∃ bytes store, .action ⟨⟨0, 3⟩, 0⟩ (.read second doc) (.content bytes) store ∈ trace := by
    obtain ⟨request, arrived, reaches⟩ := explained ⟨⟨0, 3⟩, 0⟩ { status := 200, body := secret }
      (by rw [events]; simp [lateUnshare])
    obtain rfl : request = readRequest := by
      rw [events] at arrived; simpa [lateUnshare] using arrived
    rw [reads] at reaches
    rcases readProcedure_reaches reaches with isForbidden | ⟨bytes, performed, -⟩
    · simp [forbidden] at isForbidden
    · exact ⟨bytes, performed⟩
  clear explained
  -- the logout acts before its response, and the read after its request
  obtain ⟨t1, rest, rfl, -, eventsRest⟩ := httpEvents_split
    (before := [.req ⟨⟨0, 1⟩, 0⟩ unshareRequest, .req ⟨⟨0, 2⟩, 0⟩ logoutRequest])
    (event := .resp ⟨⟨0, 2⟩, 0⟩ loggedOut)
    (after := [.req ⟨⟨0, 3⟩, 0⟩ readRequest, .resp ⟨⟨0, 3⟩, 0⟩ { status := 200, body := secret },
      .resp ⟨⟨0, 1⟩, 0⟩ unshared]) events
  obtain ⟨t2, t3, rfl, -, -⟩ := httpEvents_split (before := [])
    (event := .req ⟨⟨0, 3⟩, 0⟩ readRequest)
    (after := [.resp ⟨⟨0, 3⟩, 0⟩ { status := 200, body := secret },
      .resp ⟨⟨0, 1⟩, 0⟩ unshared]) eventsRest
  have logoutFirst : .action ⟨⟨0, 2⟩, 0⟩ (.logout first) .done storeL ∈ t1 := by
    rcases List.mem_append.1 ranL with found | found
    · exact found
    · rcases List.mem_cons.1 found with found | found
      · cases found
      · exact absurd found (run.no_action_after_response wf _ _ _)
  have assoc : t1 ++ .http (.resp ⟨⟨0, 2⟩, 0⟩ loggedOut) ::
        (t2 ++ .http (.req ⟨⟨0, 3⟩, 0⟩ readRequest) :: t3) =
      (t1 ++ .http (.resp ⟨⟨0, 2⟩, 0⟩ loggedOut) :: t2) ++
        .http (.req ⟨⟨0, 3⟩, 0⟩ readRequest) :: t3 := by
    simp
  have readLast : .action ⟨⟨0, 3⟩, 0⟩ (.read second doc) (.content bytes) storeR ∈ t3 := by
    rw [assoc] at run wf ranR
    rcases List.mem_append.1 ranR with found | found
    · exact absurd found (run.no_action_before_request wf _ _ _)
    · rcases List.mem_cons.1 found with found | found
      · cases found
      · exact found
  obtain ⟨t4, t5, rfl⟩ := List.append_of_mem readLast
  -- what is before the read
  obtain ⟨beforeRead, isBeforeRead⟩ : ∃ beforeRead, beforeRead =
      t1 ++ .http (.resp ⟨⟨0, 2⟩, 0⟩ loggedOut) ::
        (t2 ++ .http (.req ⟨⟨0, 3⟩, 0⟩ readRequest) :: t4) :=
    ⟨_, rfl⟩
  have shape : t1 ++ .http (.resp ⟨⟨0, 2⟩, 0⟩ loggedOut) ::
      (t2 ++ .http (.req ⟨⟨0, 3⟩, 0⟩ readRequest) ::
      (t4 ++ .action ⟨⟨0, 3⟩, 0⟩ (.read second doc) (.content bytes) storeR :: t5)) =
      beforeRead ++ .action ⟨⟨0, 3⟩, 0⟩ (.read second doc) (.content bytes) storeR :: t5 := by
    rw [isBeforeRead]; simp
  have logoutBeforeRead : .action ⟨⟨0, 2⟩, 0⟩ (.logout first) .done storeL ∈ beforeRead := by
    rw [isBeforeRead]; exact List.mem_append_left _ logoutFirst
  rw [shape] at run known ranU
  clear shape isBeforeRead wf ranL ranR logoutFirst readLast assoc eventsRest
  rcases List.mem_append.1 ranU with unshareBefore | unshareAfter
  · -- the removal is before the read: the read finds no reader
    obtain ⟨p1, p2, rfl⟩ := List.append_of_mem unshareBefore
    obtain ⟨_, _, _, runRead, -, stepRead⟩ := run.at_action
    obtain ⟨⟨reader, -, isReader⟩, -⟩ := DocStep.read_content stepRead
    have knownBefore (requestId : ReqId) (request : Request)
        (arrived : .req requestId request ∈ httpEvents
          (p1 ++ .action ⟨⟨0, 1⟩, 0⟩ (.unshare first doc user) .done storeU :: p2)) :
      Known request :=
      known requestId request (by rw [httpEvents_append]; exact List.mem_append_left _ arrived)
    have noReader : storeR.readersOf doc = [] := by
      rw [List.append_cons] at runRead knownBefore
      refine stable_of_arrived Known (IsTheirs first second user doc) ok
        (fun state : DocState => state.readersOf doc = [])
        (fun _ _ _ _ theirs step empty => ?_) knownBefore (fun _ _ runUnshare => ?_) runRead
      · rcases readers_after theirs step with same | removed
        · rw [same, empty]
        · rw [removed, empty]; rfl
      · obtain ⟨_, _, runStart, rfl, stepUnshare⟩ := runUnshare.snoc
        have onlyUser : ∀ reader ∈ storeU.readersOf doc, reader = user := by
          refine stable_of_arrived (trace := []) (later := p1) Known
            (IsTheirs first second user doc) ok
            (fun state : DocState => ∀ reader ∈ state.readersOf doc, reader = user)
            (fun _ _ _ _ theirs step only reader isReader => ?_)
            (fun requestId request arrived => knownBefore requestId request (by
              rw [httpEvents_append, httpEvents_append]
              exact List.mem_append_left _ (List.mem_append_left _ (by simpa using arrived))))
            (fun _ _ runNothing => ?_) (by simpa using runStart)
          · rcases readers_after theirs step with same | removed
            · exact only reader (same ▸ isReader)
            · exact only reader (List.mem_filter.1 (removed ▸ isReader)).1
          · generalize isEmpty : ([] : List (TraceItem (docApp settings procedureOf))) = nothing
              at runNothing
            cases runNothing with
            | start =>
              intro reader isReader
              have atStart : (docApp settings procedureOf).initial = settings.initial := rfl
              rw [atStart, initial] at isReader
              simpa [readersOf_stateOf, twoTokens, DocValue.readers?] using isReader
            | _ => simp at isEmpty
        cases stepUnshare with
        | unshare _ =>
          rw [DocState.readersOf_insert, ite_eq_left rfl]
          exact List.filter_eq_nil_iff.2 fun reader isReader => by simp [onlyUser reader isReader]
    rw [noReader] at isReader
    cases isReader
  · -- the removal is after the read, so after the logout: its token is revoked
    rcases List.mem_cons.1 unshareAfter with same | unshareAfter
    · cases same
    · obtain ⟨p3, p4, rfl⟩ := List.append_of_mem unshareAfter
      obtain ⟨q1, q2, rfl⟩ := List.append_of_mem logoutBeforeRead
      have runUnshare : (docApp settings procedureOf).Run
          (((q1 ++ [.action ⟨⟨0, 2⟩, 0⟩ (.logout first) .done storeL]) ++
            (q2 ++ .action ⟨⟨0, 3⟩, 0⟩ (.read second doc) (.content bytes) storeR :: p3)) ++
            .action ⟨⟨0, 1⟩, 0⟩ (.unshare first doc user) .done storeU :: p4) state pending := by
        simpa using run
      obtain ⟨_, _, _, runBefore, -, stepUnshare⟩ := runUnshare.at_action
      have valid : MayRead storeU first doc := by
        cases stepUnshare with
        | unshare may => exact may
      obtain ⟨owner, isValid, -⟩ := valid
      have revoked : storeU.tokenStatus first = .revoked := by
        refine runBefore.stable (fun state : DocState => state.tokenStatus first = .revoked)
          (fun _ _ _ _ step => DocStep.revoked step) fun _ _ runLogout => ?_
        obtain ⟨_, _, -, -, stepLogout⟩ := runLogout.snoc
        exact DocStep.revokes stepLogout
      rw [revoked] at isValid
      cases isValid

end model

end Wandler.DocsSnapshot
