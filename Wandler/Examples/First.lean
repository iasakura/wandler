/-
The model of cmd/first: a server that tells one of its visitors that they are the first.

Two requests may arrive at the same time, on connections of any version of HTTP, and their responses
may leave in any order. `one_first` says that even so at most one is told that it is the first.
-/
module

public import Wandler.App.Facts

@[expose] public section

noncomputable section

namespace Wandler.First

/-- What a request does: it goes through the door. -/
inductive Action where
  | pass

def firstText : Bytes := ascii "You are the first.\n"

def otherText : Bytes := ascii "Somebody was here before you.\n"

/-- The response to a request that saw whether somebody had passed before. -/
def responseOf (passed : Bool) : Response :=
  { status := 200, body := if passed then otherText else firstText }

/-- The application. Its state says whether somebody has passed, and a request learns whether that
was so before it passed. -/
abbrev firstApp : App where
  State := Bool
  Action := Action
  Result := Bool
  initial := false
  step stateBefore _ result stateAfter := result = stateBefore ∧ stateAfter = true
  procedure _ := .perform .pass fun passed => .respond (responseOf passed)

variable {trace : List (TraceItem firstApp)} {state : Bool} {pending : firstApp.Pending}

/-- After somebody has passed, the state says so. -/
theorem passed_of_performed (run : firstApp.Run trace state pending) {requestId : ReqId}
    {result : Bool} (performed : Performed trace requestId .pass result) : state = true := by
  obtain ⟨before, performed⟩ := performed
  obtain ⟨earlier, later, rfl⟩ := List.append_of_mem performed
  rw [List.append_cons] at run
  exact App.Run.stable (A := firstApp) (fun state : Bool => state = true)
    (fun _ _ _ _ step _ => step.2)
    (fun _ _ run => by obtain ⟨_, _, _, -, step⟩ := run.snoc; exact step.2) run

/-- At most one request passes before all others. -/
theorem one_passes_first (run : firstApp.Run trace state pending) {i j : ReqId}
    (first : Performed trace i .pass false) (first' : Performed trace j .pass false) : i = j := by
  induction trace using snocInduction generalizing state pending with
  | nil => obtain ⟨_, h⟩ := first; cases h
  | snoc trace item ih =>
    obtain ⟨before, _, runBefore, moves⟩ := run.snoc
    -- the last request to pass is not the first if another has passed
    have not_last : ∀ {i j : ReqId} {stateBefore : Bool}, Performed trace i .pass false →
        item = .action j .pass false stateBefore → False := by
      rintro i j stateBefore earlier rfl
      obtain ⟨rfl, seen, -⟩ := moves
      have := passed_of_performed runBefore earlier
      rw [← seen] at this
      cases this
    obtain ⟨seen, h⟩ := first
    obtain ⟨seen', h'⟩ := first'
    rcases List.mem_append.1 h with h | h <;> rcases List.mem_append.1 h' with h' | h'
    · exact ih runBefore ⟨seen, h⟩ ⟨seen', h'⟩
    · exact (not_last ⟨seen, h⟩ (List.mem_singleton.1 h').symm).elim
    · exact (not_last ⟨seen', h'⟩ (List.mem_singleton.1 h).symm).elim
    · cases (List.mem_singleton.1 h).trans (List.mem_singleton.1 h').symm
      rfl

/-- A request that is told that it is the first has passed before all others. -/
theorem performed_of_first (run : firstApp.Run trace state pending) {requestId : ReqId}
    {response : Response} (sent : .resp requestId response ∈ httpEvents trace)
    (isFirst : response.body = firstText) : Performed trace requestId .pass false := by
  have single : firstApp.SingleAction (fun _ => .pass) fun _ passed => responseOf passed :=
    fun _ => rfl
  rcases run.single_action_response single requestId response sent with
    ⟨why, -, rfl⟩ | ⟨_, passed, -, performed, rfl⟩
  · cases why <;> exact absurd isFirst (by decide)
  · cases passed with
    | false => exact performed
    | true => exact absurd isFirst (by decide)

/-- At most one request is told that it is the first. -/
theorem one_first {history : List Event} (produces : firstApp.Produces history) {i j : ReqId}
    {response response' : Response} (sent : .resp i response ∈ history)
    (sent' : .resp j response' ∈ history) (isFirst : response.body = firstText)
    (isFirst' : response'.body = firstText) : i = j := by
  obtain ⟨trace, state, pending, run, rfl⟩ := produces
  exact one_passes_first run (performed_of_first run sent isFirst)
    (performed_of_first run sent' isFirst')

end Wandler.First
