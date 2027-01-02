/-
# An example of what clients of examples/counts see

`exampleNetwork` is what two connections to `cmd/counts` carried. The hypotheses of the theorems in
`Wandler/Examples/CountsGuarantees.lean` hold of this history, but the first one: that it is the history of an execution
of the program is no theorem. In its place, `example_serves` says that the model allows it.
-/
module

public import Wandler.App.Example
public import Wandler.Examples.CountsGuarantees
public import Wandler.Http.VersionsUploadsRun

@[expose] public section

noncomputable section

namespace Wandler.Counts

open Perennial
open Perennial.github_com.iasakura.wandler.cmd.counts (limits)

/-- The second connection. -/
def otherConn : Conn := ⟨⟨0, 0⟩, 2⟩

/-- A client puts a file of two lines, in two pieces, and asks for its numbers. On the second connection a client begins
to send a file to a path that the application does not have. It gets an error before the file has arrived. -/
def exampleNetwork : List NetEvent :=
  [ .accept exampleConn,
    .recv exampleConn (message ["PUT /files/poem HTTP/1.1", "Host: counts.test", "Content-Length: 30"]
      "roses are red\nvio"),
    .recv exampleConn (ascii "lets are blue"),
    .send exampleConn (message
      ["HTTP/1.1 200 ", "Content-Length: 22", "Date: Sat, 02 Jan 2027 02:35:17 GMT", "content-type: application/json"]
      r#"{"lines":1,"bytes":30}"#),
    .recv exampleConn (message ["GET /files/poem HTTP/1.1", "Host: counts.test"]),
    .send exampleConn (message
      ["HTTP/1.1 200 ", "Content-Length: 22", "Date: Sat, 02 Jan 2027 02:35:17 GMT", "content-type: application/json"]
      r#"{"lines":1,"bytes":30}"#),
    .accept otherConn,
    .recv otherConn (message ["PUT /files/a/b HTTP/1.1", "Host: counts.test", "Content-Length: 30"] "roses"),
    .send otherConn (message
      ["HTTP/1.1 404 ", "Content-Length: 10", "Date: Sat, 02 Jan 2027 02:38:05 GMT",
        "content-type: text/plain; charset=utf-8", "Connection: close"]
      "Not Found\n") ]

def putPoem : Request where
  method := ascii "PUT"
  target := ascii "/files/poem"
  fields := [⟨ascii "Host", ascii "counts.test"⟩, ⟨ascii "Content-Length", ascii "30"⟩]
  body := ascii "roses are red\nviolets are blue"

def getPoem : Request := getFrom "counts.test" "/files/poem"
def saysNumbers : Response := jsonAnswer r#"{"lines":1,"bytes":30}"#

/-- `seen`, as a program. -/
theorem seen_eq (history : List NetEvent) :
    seen history = wholeOf (streamIn (uploadsAllRun limits history)) := by
  unfold seen; rw [uploadsAllRun_eq]

/-- The same as requests and responses. The request that has not arrived to its end is not there. -/
theorem example_seen : seen exampleNetwork =
    [ .req (nthRequest 0) putPoem, .resp (nthRequest 0) saysNumbers,
      .req (nthRequest 1) getPoem, .resp (nthRequest 1) saysNumbers ] := by
  rw [seen_eq]; decide +kernel

theorem putPoem_isPut : IsPut putPoem (ascii "poem") := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel

theorem getPoem_isGet : IsGet getPoem (ascii "poem") := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel

/-- The file has one line feed and 30 bytes. -/
theorem example_numbers : numbersOf putPoem.body = ⟨1, 30⟩ := by decide +kernel

theorem example_response : (Result.numbers (numbersOf putPoem.body)).response = saysNumbers := by
  rw [example_numbers]; same_json [Result.response, Numbers.toJson]

theorem put_then_get {put get : Request} {name : FileName} {content : Bytes}
    (puts : routedProcedure routes put = act (.put name content))
    (gets : routedProcedure routes get = act (.get name)) :
    app.Answers [] [(put, (Result.numbers (numbersOf content)).response),
      (get, (Result.numbers (numbersOf content)).response)] [(name, content)] :=
  .next puts .put (.next gets (.get List.lookup_cons_self) .none)

/-- The model allows this history. -/
theorem example_serves : Wf (seen exampleNetwork) ∧ app.ProducesOnWire (seen exampleNetwork) := by
  have puts : routedProcedure routes putPoem = act (.put (ascii "poem") putPoem.body) := by
    have isName : IsName (ascii "poem") := by decide +kernel
    have fits : putPoem.body.length ≤ maxFile := by decide +kernel
    rw [procedure_put putPoem_isPut, ite_eq_right (not_not_intro isName), ite_eq_left fits]
  have gets : routedProcedure routes getPoem = act (.get (ascii "poem")) := by
    have fits : getPoem.body.length ≤ maxBody := by decide +kernel
    rw [procedure_get getPoem_isGet, ite_eq_left fits]
  have answers := put_then_get puts gets
  rw [example_response] at answers
  have same : wire (inTurn 0 [(putPoem, saysNumbers), (getPoem, saysNumbers)]) = seen exampleNetwork := by
    rw [example_seen]; decide +kernel
  exact ⟨by rw [example_seen]; decide +kernel, same ▸ answers.producesOnWire⟩

/-- A client was told that its file is counted, and asked for it later, or another client did. -/
theorem example_counted :
    Counted (seen exampleNetwork) (nthRequest 0) putPoem (ascii "poem") ∧
      ArrivesAfter (seen exampleNetwork) (nthRequest 1) (nthRequest 0) ∧
      Answered (seen exampleNetwork) (nthRequest 1) getPoem saysNumbers ∧ IsGet getPoem (ascii "poem") ∧
      saysNumbers.status = 200 := by
  rw [example_seen]
  exact ⟨⟨putPoem_isPut, saysNumbers, ⟨by simp, by simp⟩, rfl⟩, ⟨[_], [], _, _, _, rfl⟩, ⟨by simp, by simp⟩,
    getPoem_isGet, rfl⟩

/-- The answer to the file that has not arrived to its end. -/
theorem example_cut : ∃ left : Seen,
    .early ⟨otherConn, 0⟩ left ∈ uploadsAllOf limits H2.hpack exampleNetwork ∧ left.head.status = 404 := by
  rw [← uploadsAllRun_eq]
  have found : ((uploadsAllRun limits exampleNetwork).findSome? fun
      | .early requestId left => if requestId = ⟨otherConn, 0⟩ ∧ left.head.status = 404 then some left else none
      | _ => none).isSome := by decide +kernel
  obtain ⟨left, found⟩ := Option.isSome_iff_exists.1 found
  obtain ⟨event, mem, isEarly⟩ := List.exists_of_findSome?_eq_some found
  split at isEarly
  · split at isEarly
    · next same => cases isEarly; exact ⟨left, same.1 ▸ mem, same.2⟩
    · cases isEarly
  · cases isEarly

end Wandler.Counts
