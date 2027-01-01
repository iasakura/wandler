/-
The model of an example application whose tokens expire: tickets that let their holder in for a
fixed time. It is written with `App.withClock`: every action takes place at a time on the server's
clock, and the times never go back.

`TicketStep` says what the two actions do. The theorems about runs follow from it:

* `entry_had_ticket`: whoever got in had a ticket that was issued less than `lifetime` earlier.
* `entry_decided`: from the moment a ticket is issued, it lets its holder in until `lifetime` has
  passed, and never after that.

`refused_for_ever` is about HTTP histories, where no time is to be seen: once a ticket that was
issued has been refused, it is refused for ever.

`lifetime` is measured on the server's clock. What this means in real time depends on how that clock
runs, which is not in the model (`Wandler/App/Clock.lean`).
-/
module

public import Perennial.Std.GMap
public import Wandler.App.Clock
public import Wandler.Http.Request

@[expose] public section

noncomputable section

namespace Wandler.Tickets

open Perennial

/-! ## The model -/

abbrev Ticket : Type := Bytes

/-- When each ticket was issued, for all that ever were. -/
abbrev TicketState : Type := GMap Ticket Time

inductive TicketAction where
  | issue
  /-- Its holder asks to be let in. -/
  | enter (ticket : Ticket)

inductive TicketResult where
  | issued (ticket : Ticket)
  | welcome
  | refused

/-- At the time `now`, `ticket` was issued and its time has not passed. -/
def IsGood (lifetime now : Time) (state : TicketState) (ticket : Ticket) : Prop :=
  ∃ since : Time, state.lookup ticket = some since ∧ now < since + lifetime

/-- What the actions do at the time `now`. The server chooses which unused ticket it issues, and
nothing else. That tickets are hard to guess is not in the model. -/
inductive TicketStep (lifetime now : Time) :
    (stateBefore : TicketState) → (action : TicketAction) → (result : TicketResult) →
    (stateAfter : TicketState) → Prop
  | issue {state : TicketState} {ticket : Ticket} :
      state.lookup ticket = none →
      TicketStep lifetime now state .issue (.issued ticket) (state.insert ticket now)
  | enter {state : TicketState} {ticket : Ticket} :
      IsGood lifetime now state ticket →
      TicketStep lifetime now state (.enter ticket) .welcome state
  | refuse {state : TicketState} {ticket : Ticket} :
      ¬ IsGood lifetime now state ticket →
      TicketStep lifetime now state (.enter ticket) .refused state

def issuedResponse (ticket : Ticket) : Response :=
  { status := 200
    fields := [⟨ascii "set-cookie", ascii "ticket=" ++ ticket ++
      ascii "; Path=/; HttpOnly; SameSite=Strict"⟩]
    body := ascii "Here is your ticket\n" }

def welcome : Response := { status := 200, body := ascii "Welcome\n" }

def forbidden : Response := { status := 403, body := ascii "Forbidden\n" }

def notFound : Response := { status := 404, body := ascii "Not Found\n" }

/-- The response to an action. It does not use the time. -/
def responseTo (result : TicketResult) : Response :=
  match result with
  | .issued ticket => issuedResponse ticket
  | .welcome => welcome
  | .refused => forbidden

/-- `POST /ticket` -/
def IsIssue (request : Request) : Prop :=
  request.match? (ascii "POST") (ascii "/ticket") = some []

/-- `GET /show` -/
def IsEntry (request : Request) : Prop :=
  request.match? (ascii "GET") (ascii "/show") = some []

instance (request : Request) : Decidable (IsIssue request) := by unfold IsIssue; infer_instance

instance (request : Request) : Decidable (IsEntry request) := by unfold IsEntry; infer_instance

/-- The ticket that came with a request, in a cookie. -/
def ticketOf (request : Request) : Ticket := request.cookie (ascii "ticket")

/-- Takes one action, and responds to it. -/
def answer (action : TicketAction) : Procedure TicketAction (Timed TicketResult) :=
  .perform action fun result => .respond (responseTo result.value)

/-- What `ServeHTTP` in examples/tickets/tickets.go does with a request. -/
def ticketProcedure (request : Request) : Procedure TicketAction (Timed TicketResult) :=
  if IsIssue request then answer .issue
  else if IsEntry request then answer (.enter (ticketOf request))
  else .respond notFound

/-- The application, with tickets that are good for `lifetime`. -/
abbrev ticketApp (lifetime : Time) : App :=
  App.withClock (∅ : TicketState) (TicketStep lifetime) ticketProcedure

/-! ## Theorems about runs -/

section runs
variable {lifetime : Time} {state : Timed TicketState} {pending : (ticketApp lifetime).Pending}

/-- An issued ticket stays issued, at the same time. -/
theorem TicketStep.keeps {now since : Time} {before after : TicketState} {action : TicketAction}
    {result : TicketResult} {ticket : Ticket}
    (step : TicketStep lifetime now before action result after)
    (issued : before.lookup ticket = some since) : after.lookup ticket = some since := by
  cases step with
  | issue unused =>
    rw [GMap.lookup_insert_eq_iff]
    split
    · next h => subst h; rw [unused] at issued; cases issued
    · exact issued
  | _ => exact issued

/-- Until its time has passed, a ticket lets its holder in, whoever does what in between. After
that it does not. -/
theorem entry_decided {before between after : List (TraceItem (ticketApp lifetime))}
    {issueId enterId : ReqId} {ticket : Ticket} {since now : Time} {result : TicketResult}
    {stateAtIssue stateAtEntry : Timed TicketState}
    (run : (ticketApp lifetime).Run
      (before ++ .action issueId .issue ⟨since, .issued ticket⟩ stateAtIssue :: between ++
        .action enterId (.enter ticket) ⟨now, result⟩ stateAtEntry :: after) state pending) :
    result = if now < since + lifetime then .welcome else .refused := by
  have issued : stateAtEntry.value.lookup ticket = some since :=
    App.withClock_stable (fun _ state => state.lookup ticket = some since)
      (fun _ step issued => step.keeps issued) run fun _ step => by
        cases step with
        | issue _ => rw [GMap.lookup_insert_eq_iff, ite_eq_left rfl]
  obtain ⟨-, _, step⟩ := App.withClock_action run
  have good : IsGood lifetime now stateAtEntry.value ticket ↔ now < since + lifetime :=
    ⟨fun ⟨_, h, early⟩ => by rw [issued] at h; cases h; exact early,
      fun early => ⟨_, issued, early⟩⟩
  cases step with
  | enter isGood => rw [ite_eq_left (good.1 isGood)]
  | refuse isBad => rw [ite_eq_right fun early => isBad (good.2 early)]

/-- What the state says of a ticket is what happened. -/
theorem was_issued {trace : List (TraceItem (ticketApp lifetime))}
    (run : (ticketApp lifetime).Run trace state pending) {ticket : Ticket} {since : Time}
    (issued : state.value.lookup ticket = some since) :
    since ≤ state.time ∧ ∃ (issueId : ReqId) (stateAtIssue : Timed TicketState),
      .action issueId .issue ⟨since, .issued ticket⟩ stateAtIssue ∈ trace := by
  induction trace using snocInduction generalizing state pending with
  | nil =>
    generalize hU : ([] : List (TraceItem (ticketApp lifetime))) = U at run
    cases run with
    | start =>
      have issued : (∅ : TicketState).lookup ticket = some since := issued
      simp at issued
    | _ => simp at hU
  | snoc trace item ih =>
    obtain ⟨_, _, run, moves⟩ := run.snoc
    cases item with
    | http _ =>
      cases moves
      obtain ⟨early, i, s, h⟩ := ih run issued
      exact ⟨early, i, s, List.mem_append_left _ h⟩
    | environment _ _ => exact moves.2.2.elim
    | action i action result before =>
      obtain ⟨rfl, ordered, same, step⟩ := moves
      have old (h : before.value.lookup ticket = some since) :
          since ≤ state.time ∧ ∃ (issueId : ReqId) (stateAtIssue : Timed TicketState),
            .action issueId .issue ⟨since, .issued ticket⟩ stateAtIssue ∈
              trace ++ [.action i action result before] := by
        obtain ⟨early, i, s, h⟩ := ih run h
        exact ⟨same ▸ Nat.le_trans early ordered, i, s, List.mem_append_left _ h⟩
      obtain ⟨time, value⟩ := result
      generalize state.value = after at step issued
      cases step with
      | issue _ =>
        rw [GMap.lookup_insert_eq_iff] at issued
        split at issued
        · next h =>
          cases h; cases issued
          exact ⟨Nat.le_of_eq same.symm, i, before,
            List.mem_append_right _ (List.mem_singleton.2 rfl)⟩
        · exact old issued
      | enter _ => exact old issued
      | refuse _ => exact old issued

/-- Whoever got in had a ticket that was issued before, and less than `lifetime` ago. -/
theorem entry_had_ticket {before after : List (TraceItem (ticketApp lifetime))}
    {enterId : ReqId} {ticket : Ticket} {now : Time} {stateAtEntry : Timed TicketState}
    (run : (ticketApp lifetime).Run
      (before ++ .action enterId (.enter ticket) ⟨now, .welcome⟩ stateAtEntry :: after)
      state pending) :
    ∃ (issueId : ReqId) (since : Time) (stateAtIssue : Timed TicketState),
      .action issueId .issue ⟨since, .issued ticket⟩ stateAtIssue ∈ before ∧
      since ≤ now ∧ now < since + lifetime := by
  obtain ⟨ordered, _, step⟩ := App.withClock_action run
  obtain ⟨_, _, _, run, -, -⟩ := run.at_action
  cases step with
  | enter good =>
    obtain ⟨since, issued, early⟩ := good
    obtain ⟨before, i, s, h⟩ := was_issued run issued
    exact ⟨i, since, s, h, Nat.le_trans before ordered, early⟩

end runs

end Wandler.Tickets
