/-
What `cmd/upload` answers: how many lines and bytes the body of a request has.
-/
module

public import Wandler.App.Uploads
public import Wandler.Framework.Wire

@[expose] public section

namespace Wandler.Upload

/-- The text about `body`: the number of its bytes that are a line feed, and that of all bytes. -/
def report (body : Bytes) : Bytes :=
  Bytes.ofNat (body.count 0x0a) ++ ascii " lines, " ++ Bytes.ofNat body.length ++ ascii " bytes\n"

def notFound : Response := { status := 404, body := ascii "Not Found\n" }

def notAllowed : Response where
  status := 405
  fields := [⟨ascii "allow", ascii "POST, PUT"⟩]
  body := ascii "Method Not Allowed\n"

/-- The server counts what such a request brings. This depends on the head of the request only. -/
def Counts (r : Request) : Prop :=
  r.target = ascii "/count" ∧ (r.method = ascii "PUT" ∨ r.method = ascii "POST")

/-- A request with a body to count gets the report about all of the body, and must have been read for
it. Any other is refused, and need not have been read. -/
def rules : UploadRules where
  whole r answer := Counts r ∧ answer = { status := 200, body := report r.body }
  early seen answer := ¬ Counts seen ∧ (answer = notFound ∨ answer = notAllowed)

variable {uploads : List UploadEvent}

/-- Each response with the status 200 is the report about the whole body of its request. -/
theorem counted (follows : rules.Follows uploads) {i : ReqId} {response : Response}
    (sent : .resp i response ∈ wholeOf (streamIn uploads)) (ok : response.status = 200) :
    ∃ r : Request, .req i r ∈ wholeOf (streamIn uploads) ∧ Counts r ∧
      response.body = report r.body := by
  rcases follows.whole i response sent with
    ⟨r, answer, arrived, ⟨counts, rfl⟩ | ⟨seen, -, -, right⟩, rfl⟩ | ⟨why, -, rfl⟩
  · refine ⟨r, arrived, counts, ?_⟩
    have notHead : r.method ≠ ascii "HEAD" := by
      rcases counts.2 with h | h <;> rw [h] <;> decide
    simp [Response.onWire, notHead]
  · rcases right with rfl | rfl <;> cases ok
  · cases why <;> cases ok

/-- A request that is not complete gets no report. What it gets is a refusal, and not for a request
that the server counts. -/
theorem early_refused (follows : rules.Follows uploads) {i : ReqId} {left : Seen}
    (sent : .early i left ∈ uploads) :
    (left.head.status = 404 ∨ left.head.status = 405) ∧
      ∃ r : Request, arrivedIn uploads i = some r ∧ ¬ Counts r := by
  obtain ⟨r, answer, arrived, ⟨seen, begins, refused, right⟩, leftOf⟩ := follows.early i left sent
  refine ⟨?_, r, arrived, ?_⟩
  · rw [leftOf.1]
    rcases right with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · rw [← begins.1]; exact refused

end Wandler.Upload
