/-
The model of cmd/guard: a server that shows a document to those whose credentials another HTTP server
accepts.

It is the model of `cmd/gate` (`Wandler/Examples/Gate.lean`) with HTTP between the two servers:
`procedure` asks with a request, by `Procedure.askHttp`, and goes on with a response. Two theorems follow
about every run of the model:

* `shown_only_if_accepted`: whoever got the document sent credentials to which the checker answered with
  the status 200, when it was asked for this request.
* `asks_only_credentials`: the checker is asked nothing but the credentials of requests that arrived, and
  no other server is asked anything.

`Wandler/Examples/GuardServer.lean` has them about the program, where a question and an answer are bytes
that the network carried.
-/
module

public import Wandler.App.AskHttp
public import Wandler.Http.Url

@[expose] public section

namespace Wandler.Guard

open Rfc9112

def shown (content : Bytes) : Response := { status := 200, body := content }

def unauthorized : Response := { status := 401, body := ascii "Unauthorized\n" }

def forbidden : Response := { status := 403, body := ascii "Forbidden\n" }

def badGateway : Response := { status := 502, body := ascii "Bad Gateway\n" }

/-- The request with which the server asks about `credentials`. -/
def question (credentials : Bytes) : Request where
  method := ascii "GET"
  target := ascii "/check"
  fields := [⟨ascii "authorization", credentials⟩]
  body := []

/-- The same request as the checker gets it. -/
def questionAsSent (checker credentials : Bytes) : Request where
  method := ascii "GET"
  target := ascii "/check"
  fields := [⟨ascii "host", checker⟩, ⟨ascii "authorization", credentials⟩,
    ⟨ascii "connection", ascii "close"⟩]
  body := []
  proto := ascii "HTTP/1.1"

theorem question_asSent (checker credentials : Bytes) :
    (question credentials).asSent checker = questionAsSent checker credentials := by
  have noHost : Fields.values (question credentials).fields (ascii "host") = [] := by
    unfold Fields.values question
    simp [show Bytes.toLower (ascii "authorization") ≠ ascii "host" by decide]
  have noLength : (question credentials).saysLength = false := by
    unfold Request.saysLength
    have : ∀ method : Bytes, method = ascii "GET" → method ≠ ascii "POST" ∧ method ≠ ascii "PUT" ∧
        method ≠ ascii "PATCH" := by rintro _ rfl; decide
    simp [question, this _ rfl]
  unfold Request.asSent
  rw [noHost, noLength]
  rfl

/-- The response, given what the checker answered, if it did. -/
def responseTo (content : Bytes) : (answer : Option Response) → Response
  | none => badGateway
  | some answer => if answer.status = 200 then shown content else forbidden

/-- What the server does for a request. The credentials are the value of the header field
`authorization`; there has to be one such field. -/
def procedure (checker content : Bytes) (request : Request) :
    Procedure (CallAction Empty) (CallResult Empty) :=
  match request.header (ascii "authorization") with
  | [credentials] =>
    .askHttp checker (question credentials) fun answer => .respond (responseTo content answer)
  | _ => .respond unauthorized

/-- The application that shows `content` to those whom the HTTP server at the address `checker`
accepts. -/
abbrev guardApp (checker content : Bytes) : App :=
  App.withCalls () (fun _ _ _ _ => False) (procedure checker content)

section runs
variable {checker content : Bytes} {trace : List (TraceItem (guardApp checker content))}
  {state : WithCalls Unit} {pending : (guardApp checker content).Pending}

/-- Whoever got the document sent one `authorization`, and the checker answered the question about it
that was asked for this request, with the status 200. -/
theorem shown_only_if_accepted (run : (guardApp checker content).Run trace state pending)
    {requestId : ReqId} {response : Response} (sent : .resp requestId response ∈ httpEvents trace)
    (isShown : response.status = 200) :
    ∃ (request : Request) (credentials : Bytes) (number : Nat) (received : Bytes)
      (answer : Rfc9112.Response),
      .req requestId request ∈ httpEvents trace ∧
      request.header (ascii "authorization") = [credentials] ∧
      (question credentials).Askable checker ∧
      Performed trace requestId (.start (httpCall checker (question credentials))) (.started number) ∧
      state.calls[number]? = some ⟨httpCall checker (question credentials), .answered received⟩ ∧
      IsAnswer (ascii "GET") received answer ∧ answer.toResponse.status = 200 := by
  rcases run.response_explained requestId response sent with
    ⟨why, -, rfl⟩ | ⟨request, arrived, reaches⟩
  · cases why <;> cases isShown
  refine ⟨request, ?_⟩
  change (procedure checker content request).Reaches _ _ at reaches
  unfold procedure at reaches
  split at reaches
  · next credentials areCredentials =>
    rcases App.Run.askedHttp run reaches with
      ⟨number, received, answer, askable, started, called, isAnswer, rest⟩ | rest
    · refine ⟨credentials, number, received, answer, arrived, areCredentials, askable, started, called,
        isAnswer, ?_⟩
      cases Procedure.Follows.of_respond rest
      by_cases accepted : answer.toResponse.status = 200
      · exact accepted
      · simp [responseTo, accepted, forbidden] at isShown
    · cases Procedure.Follows.of_respond rest
      cases isShown
  · cases Procedure.Follows.of_respond reaches
    cases isShown

/-- Every call asks the checker about the credentials of a request that arrived. -/
theorem asks_only_credentials (run : (guardApp checker content).Run trace state pending)
    {called : Called} (made : called ∈ state.calls) :
    ∃ (requestId : ReqId) (request : Request) (credentials : Bytes),
      .req requestId request ∈ httpEvents trace ∧
      request.header (ascii "authorization") = [credentials] ∧
      called.call = httpCall checker (question credentials) := by
  obtain ⟨requestId, number, before, performed⟩ := App.Run.caller run made
  obtain ⟨request, arrived, credentials, areCredentials, asked⟩ := run.action_allowed
    (allowed := fun request => CallAction.Allowed fun call => ∃ credentials : Bytes,
      request.header (ascii "authorization") = [credentials] ∧
        call = httpCall checker (question credentials))
    (fun request => by
      change (procedure checker content request).AllActions _
      unfold procedure
      split
      · next credentials areCredentials =>
        exact Procedure.askHttp_allowed (fun _ => ⟨credentials, areCredentials, rfl⟩) fun _ => trivial
      · trivial) performed
  exact ⟨requestId, request, credentials, arrived, areCredentials, asked⟩

end runs

end Wandler.Guard
