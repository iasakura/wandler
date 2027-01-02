/-
# An example of what clients of examples/starter see

`exampleNetwork` is what one client sent to `cmd/starter`, and what it got back. All hypotheses of the theorem
`kept_values_are_read` (`Wandler/Examples/StarterGuarantees.lean`) hold of this history, but the first one: that it is
the history of an execution of the program is no theorem. In its place, `example_serves` says that the model allows it.
-/
module

public import Wandler.App.Example
public import Wandler.Examples.StarterGuarantees

@[expose] public section

noncomputable section

namespace Wandler.Starter

open Perennial

/-- The client keeps `red` for the name `color`, and then asks for it. -/
def exampleNetwork : List NetEvent :=
  [ .accept exampleConn,
    .recv exampleConn (message
      ["PUT /items/color HTTP/1.1", "Host: starter.test", "Content-Type: application/json", "Content-Length: 16"]
      r#"{"value": "red"}"#),
    .send exampleConn (message
      ["HTTP/1.1 200 ", "Content-Length: 15", "Date: Sat, 02 Jan 2027 02:35:15 GMT", "content-type: application/json"]
      r#"{"value":"red"}"#),
    .recv exampleConn (message ["GET /items/color HTTP/1.1", "Host: starter.test"]),
    .send exampleConn (message
      ["HTTP/1.1 200 ", "Content-Length: 15", "Date: Sat, 02 Jan 2027 02:35:15 GMT", "content-type: application/json"]
      r#"{"value":"red"}"#) ]

def putRed : Request := sendJson "PUT" "starter.test" "/items/color" "16" r#"{"value": "red"}"#
def getColor : Request := getFrom "starter.test" "/items/color"
def saysRed : Response := jsonAnswer r#"{"value":"red"}"#

/-- The same as requests and responses. -/
theorem example_seen : seen exampleNetwork =
    [ .req (nthRequest 0) putRed, .resp (nthRequest 0) saysRed,
      .req (nthRequest 1) getColor, .resp (nthRequest 1) saysRed ] := by
  decide +kernel

theorem putRed_isPut : IsPut putRed (ascii "color") (ascii "red") := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> decide +kernel

theorem getColor_isGet : IsGet getColor (ascii "color") := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel

/-- The model allows this history. -/
theorem example_serves : Wf (seen exampleNetwork) ∧ app.ProducesOnWire (seen exampleNetwork) := by
  have answers : app.Answers [] [(putRed, (Result.kept (ascii "red")).response),
      (getColor, (Result.kept (ascii "red")).response)] _ :=
    .next (procedure_put putRed_isPut) .put
      (.next (procedure_get getColor_isGet) (.get (List.mem_singleton.2 rfl)) .none)
  have same : wire (inTurn 0 [(putRed, (Result.kept (ascii "red")).response),
      (getColor, (Result.kept (ascii "red")).response)]) = seen exampleNetwork := by decide +kernel
  exact ⟨by decide +kernel, same ▸ answers.producesOnWire⟩

/-- The other hypotheses of `kept_values_are_read`. -/
theorem example_kept :
    ToldKept (seen exampleNetwork) (nthRequest 0) (ascii "color") (ascii "red") ∧
      ArrivesAfter (seen exampleNetwork) (nthRequest 1) (nthRequest 0) ∧
      .req (nthRequest 1) getColor ∈ seen exampleNetwork ∧ IsGet getColor (ascii "color") ∧
      .resp (nthRequest 1) saysRed ∈ seen exampleNetwork ∧ saysRed.status ≠ 503 ∧
      NoOtherPut (seen exampleNetwork) (nthRequest 0) (nthRequest 1) (ascii "color") := by
  rw [example_seen]
  refine ⟨⟨putRed, saysRed, by simp, putRed_isPut, by simp, rfl⟩, ⟨[_], [], _, _, _, rfl⟩, by simp,
    getColor_isGet, by simp, by decide, fun otherId other value before isPut => ?_⟩
  have arrived := before.arrived
  simp only [List.mem_cons, Event.req.injEq, reduceCtorEq, List.not_mem_nil, or_false, false_or] at arrived
  rcases arrived with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · exact .inl rfl
  · exact absurd isPut.1 (by decide)

end Wandler.Starter
