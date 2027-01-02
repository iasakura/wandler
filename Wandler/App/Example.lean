/-
# Examples of what clients see

The theorems about an application have hypotheses such as "a client was told that the transfer is done". An example of a
history in which they hold shows that the theorems are about something, and how to read the definitions. This file has
what such examples share: messages of HTTP as text (`message`), what the server reads in them (`getFrom`, `sendJson`,
`jsonAnswer`), and runs of a model in which each request is answered before the next one arrives (`App.Answers`).

Such an example is about the model. The program has done what the examples of the applications say: the bytes are copied
from a connection to it. But that is no theorem.
-/
module

public import Wandler.App.Wire
public import Wandler.Json.Http
public import Wandler.Proof.Digits

@[expose] public section

namespace Wandler

/-- A message of HTTP/1.1: the lines of its head, and its body. -/
def message (head : List String) (body : String := "") : Bytes :=
  (head.flatMap fun line => ascii line ++ ascii "\r\n") ++ ascii "\r\n" ++ ascii body

/-- The connection of a client. -/
def exampleConn : Conn := ⟨⟨0, 0⟩, 1⟩

/-- The request with this number on the connection. The first has the number 0. -/
def nthRequest (number : Nat) : ReqId := ⟨exampleConn, number⟩

/-- `GET target` -/
def getFrom (host target : String) : Request where
  method := ascii "GET"
  target := ascii target
  fields := [⟨ascii "Host", ascii host⟩]
  body := []

/-- A request with a JSON text as its body, which has `length` bytes. -/
def sendJson (method host target length body : String) : Request where
  method := ascii method
  target := ascii target
  fields := [⟨ascii "Host", ascii host⟩, ⟨ascii "Content-Type", ascii "application/json"⟩,
    ⟨ascii "Content-Length", ascii length⟩]
  body := ascii body

/-- An answer with the status 200 and a JSON text. -/
def jsonAnswer (body : String) : Response where
  status := 200
  fields := [⟨ascii "content-type", ascii "application/json"⟩]
  body := ascii body

theorem int_natural (n : Nat) : Json.int n = .number (Bytes.ofNat n) := by
  simp only [Json.int, Int.natAbs_natCast, ite_eq_right (Int.not_lt.2 (Int.natCast_nonneg n))]

theorem int_literal (n : Nat) : Json.int (no_index (OfNat.ofNat n)) = .number (Bytes.ofNat n) := int_natural n

/-- Shows by computation that two values are the same, where the numbers in the JSON texts are literals. The definitions
are those that the numbers stand in. -/
macro "same_json" "[" defs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [$defs,*, int_natural, int_literal, ofNat_literal]; decide +kernel))

/-- The requests and their answers, from the number `first` on. -/
def inTurn (first : Nat) : List (Request × Response) → List Event
  | [] => []
  | (request, response) :: rest =>
    .req (nthRequest first) request :: .resp (nthRequest first) response :: inTurn (first + 1) rest

/-- `A` may give these answers to these requests, one after the other. They take it from the state `stateBefore` to
`stateAfter`. Each request takes one action. -/
inductive App.Answers (A : App) :
    (stateBefore : A.State) → List (Request × Response) → (stateAfter : A.State) → Prop
  | none {state : A.State} : A.Answers state [] state
  | next {stateBefore stateNext stateAfter : A.State} {request : Request} {action : A.Action}
      {respond : A.Result → Response} {result : A.Result} {rest : List (Request × Response)} :
      A.procedure request = .perform action (fun result => .respond (respond result)) →
      A.step stateBefore action result stateNext →
      A.Answers stateNext rest stateAfter →
      A.Answers stateBefore ((request, respond result) :: rest) stateAfter

theorem App.Answers.run {A : App} {trace : List (TraceItem A)} {stateBefore stateAfter : A.State}
    {exchanges : List (Request × Response)} (answers : A.Answers stateBefore exchanges stateAfter)
    {pending : A.Pending} (run : A.Run trace stateBefore pending) (first : Nat) :
    ∃ (trace' : List (TraceItem A)) (pending' : A.Pending), A.Run trace' stateAfter pending' ∧
      httpEvents trace' = httpEvents trace ++ inTurn first exchanges := by
  induction answers generalizing trace pending first with
  | none => exact ⟨trace, pending, run, by simp [inTurn]⟩
  | @next _ _ _ request action respond result rest does step _ ih =>
    have arrived := run.requestArrives (nthRequest first) request
    rw [does] at arrived
    have acted := arrived.actionHappens (requestId := nthRequest first)
      (by simp only [App.Pending.set, reduceIte]; rfl) step
    have left := acted.responseLeaves (requestId := nthRequest first)
      (by simp only [App.Pending.set, reduceIte]; rfl)
    obtain ⟨trace', pending', run', events⟩ := ih left (first + 1)
    exact ⟨trace', pending', run', by rw [events]; simp [httpEvents, inTurn]⟩

/-- Clients of `A` may see these answers. -/
theorem App.Answers.producesOnWire {A : App} {stateAfter : A.State}
    {exchanges : List (Request × Response)} (answers : A.Answers A.initial exchanges stateAfter) :
    A.ProducesOnWire (wire (inTurn 0 exchanges)) := by
  obtain ⟨trace, pending, run, events⟩ := answers.run .start 0
  exact ⟨_, ⟨trace, _, pending, run, events⟩, rfl⟩

end Wandler
