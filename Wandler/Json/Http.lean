/-
JSON in requests and responses, for the model of an application. The Go functions `json.Body` and
`json.Respond` do the same (`Wandler/Proof/Json/Http.lean`).
-/
module

public import Wandler.Http.MediaType
public import Wandler.Json.EncodeFacts

@[expose] public section

namespace Wandler

/-- The media type of JSON (RFC 8259, 11). It has no parameter for the encoding: "No "charset"
parameter is defined for this registration." -/
def Json.mediaType : Bytes := ascii "application/json"

/-- How deep the arrays and objects of a text that the Go function `json.Parse` accepts may be
nested. -/
def Json.maxDepth : Nat := 128

/-- The value of the body of the request, if the request says that it is JSON and it is. -/
def Request.json (r : Request) : Option Json :=
  if r.hasType Json.mediaType then Json.parse Json.maxDepth r.body else none

/-- The body that `Request.json` reads, by RFC 8259. -/
theorem Request.json_eq_some {r : Request} {json : Json} :
    r.json = some json ↔
      r.hasType Json.mediaType = true ∧ Json.IsText Json.maxDepth r.body json := by
  rw [Request.json, ← Json.parse_eq_some]
  split <;> simp_all

/-- A response whose body is a JSON value. -/
def Response.json (status : Nat) (value : Json) : Response where
  status := status
  fields := [⟨ascii "content-type", Json.mediaType⟩]
  body := value.encode

/-- `{"error": message}` -/
def errorResponse (status : Nat) (message : Bytes) : Response :=
  .json status (.object [(ascii "error", .string message)])

/-- The answer to `GET /health`: whether a load balancer should send requests here. -/
def healthResponse (serving : Bool) : Response :=
  if serving then .json 200 (.object [(ascii "healthy", .bool true)])
  else errorResponse 503 (ascii "try again")

/-- A handler may give it, if the status is one that has a body. -/
theorem Response.json_valid {status : Nat} {value : Json}
    (h : 200 ≤ status ∧ status ≤ 599) (hbody : status ≠ 204 ∧ status ≠ 304) :
    (Response.json status value).Valid := by
  refine ⟨⟨h.1, h.2, fun hnone => ?_⟩, ?_⟩
  · simp [Response.noBody, Response.json, hbody.1, hbody.2] at hnone
  · intro field hfield
    rw [List.mem_singleton.1 hfield]
    decide +kernel

/-- A client that reads the body of the response gets the value, if it allows values that are as
deep. -/
theorem Response.json_read {status depth : Nat} {value : Json} (h : value.WellFormed depth) :
    Json.IsText depth (Response.json status value).body value :=
  Json.parse_eq_some.1 (Json.parse_encode.2 h)

end Wandler
