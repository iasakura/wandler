/-
The model of cmd/gate: a server that shows a document to those whose token another server approves.

It is written with `App.withCalls`. The application has no state and no action of its own, only
calls: `procedure` says for which requests it asks the checker, with which message, and how it
answers. Two theorems follow about every run of the model, from what the calls were:

* `shown_only_if_approved`: whoever got the document sent a token to which the checker said yes,
  when it was asked for this request.
* `asks_only_tokens`: the checker is asked nothing but the tokens of requests that arrived, and no
  other server is asked anything.

`Wandler/Examples/GateServer.lean` has them about the program, where a call is what the network
carried for it.
-/
module

public import Wandler.App.Calls
public import Wandler.Http.Url

@[expose] public section

namespace Wandler.Gate

def shown (content : Bytes) : Response := { status := 200, body := content }

def unauthorized : Response := { status := 401, body := ascii "Unauthorized\n" }

def forbidden : Response := { status := 403, body := ascii "Forbidden\n" }

def badGateway : Response := { status := 502, body := ascii "Bad Gateway\n" }

/-- What the checker is asked about `token`: a line with the token. -/
def question (checker token : Bytes) : Call := ⟨checker, token ++ ascii "\n"⟩

/-- The answer of the checker that lets somebody in. -/
def yes : Bytes := ascii "yes\n"

/-- The response, given what the checker answered, if it did. -/
def responseTo (content : Bytes) : (answer : Option Bytes) → Response
  | none => badGateway
  | some answer => if answer = yes then shown content else forbidden

/-- What the server does for a request. The token is the value of the header field `token`; there has
to be one such field. -/
def procedure (checker content : Bytes) (request : Request) :
    Procedure (CallAction Empty) (CallResult Empty) :=
  match request.header (ascii "token") with
  | [token] => .ask (question checker token) fun answer => .respond (responseTo content answer)
  | _ => .respond unauthorized

/-- The application that shows `content` to those whom the server at the address `checker`
approves. -/
abbrev gateApp (checker content : Bytes) : App :=
  App.withCalls () (fun _ _ _ _ => False) (procedure checker content)

section runs
variable {checker content : Bytes} {trace : List (TraceItem (gateApp checker content))}
  {state : WithCalls Unit} {pending : (gateApp checker content).Pending}

/-- Whoever got the document sent one token, and the checker said yes to the question about it that
was asked for this request. -/
theorem shown_only_if_approved (run : (gateApp checker content).Run trace state pending)
    {requestId : ReqId} {response : Response} (sent : .resp requestId response ∈ httpEvents trace)
    (isShown : response.status = 200) :
    ∃ (request : Request) (token : Bytes) (number : Nat),
      .req requestId request ∈ httpEvents trace ∧ request.header (ascii "token") = [token] ∧
      Performed trace requestId (.start (question checker token)) (.started number) ∧
      state.calls[number]? = some ⟨question checker token, .answered yes⟩ := by
  rcases run.response_explained requestId response sent with
    ⟨why, -, rfl⟩ | ⟨request, arrived, reaches⟩
  · cases why <;> cases isShown
  refine ⟨request, ?_⟩
  change (procedure checker content request).Reaches _ _ at reaches
  unfold procedure at reaches
  split at reaches
  · next token isToken =>
    rcases App.Run.asked run reaches with ⟨number, answer, started, called, rest⟩ | rest
    · refine ⟨token, number, arrived, isToken, started, ?_⟩
      cases Procedure.Follows.of_respond rest
      by_cases isYes : answer = yes
      · exact isYes ▸ called
      · simp [responseTo, isYes, forbidden] at isShown
    · cases Procedure.Follows.of_respond rest
      cases isShown
  · cases Procedure.Follows.of_respond reaches
    cases isShown

/-- Every call asks the checker about the token of a request that arrived. -/
theorem asks_only_tokens (run : (gateApp checker content).Run trace state pending)
    {called : Called} (made : called ∈ state.calls) :
    ∃ (requestId : ReqId) (request : Request) (token : Bytes),
      .req requestId request ∈ httpEvents trace ∧
      request.header (ascii "token") = [token] ∧ called.call = question checker token := by
  obtain ⟨requestId, number, before, performed⟩ := App.Run.caller run made
  obtain ⟨request, arrived, token, isToken, asked⟩ := run.action_allowed
    (allowed := fun request => CallAction.Allowed fun call => ∃ token : Bytes,
      request.header (ascii "token") = [token] ∧ call = question checker token)
    (fun request => by
      change (procedure checker content request).AllActions _
      unfold procedure
      split
      · next token isToken => exact Procedure.ask_allowed ⟨token, isToken, rfl⟩ fun _ => trivial
      · trivial) performed
  exact ⟨requestId, request, token, arrived, isToken, asked⟩

end runs

end Wandler.Gate
