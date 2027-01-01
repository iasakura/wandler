/-
Models of applications that ask other servers over HTTP.

`Procedure.askHttpOnce` is `Procedure.ask` with a `Request` in the place of the message, and a `Response`
in the place of the answer. So what the model of a program says of HTTP is in the two functions that it
uses: `Request.asSent`, for what is sent, and `readAnswer`, for what came back
(`Wandler/Http/Answer.lean`). `Procedure.askHttp` asks so, and may ask a second time. The theorems here say
both with the relations of RFC 9112, so a proof about a model need not look at the bytes.

What the model of an application says with `askHttp`, its program does with the function `Ask` of
`httpclient.go`: `wandler.wp_Ask` in `Wandler/Proof/HttpClient.lean`.
-/
module

public import Wandler.App.Calls
public import Wandler.Http.AnswerAgree

@[expose] public section

namespace Wandler

open Rfc9112

/-- The call that asks the server at `address` with `request`. -/
def httpCall (address : Bytes) (request : Request) : Call :=
  ⟨address, (request.asSent address).bytes⟩

/-- Ask the server at `address` with `request` once, and go on with its response, or with `none` if there
is none. There is none if `request` cannot be sent, and then there is no call. There is also none if what
came back has no response in it.

Like `Procedure.ask`, it may always go on with `none`: there may be no connection, or the program does not
wait longer, or it does not want so long a response. -/
def Procedure.askHttpOnce {Action Result : Type} (address : Bytes) (request : Request)
    (next : (response : Option Response) → Procedure (CallAction Action) (CallResult Result)) :
    Procedure (CallAction Action) (CallResult Result) :=
  if request.Askable address then
    .ask (httpCall address request) fun received =>
      next (received.bind fun received => readAnswer request.method received)
  else next none

/-- The effect of several such requests is meant to be that of one: "Of the request methods defined by this
specification, PUT, DELETE, and safe request methods are idempotent" (RFC 9110, 9.2.2). The safe ones are
GET, HEAD, OPTIONS and TRACE (9.2.1). -/
def Request.Idempotent (request : Request) : Prop :=
  request.method ∈ ["GET", "HEAD", "OPTIONS", "TRACE", "PUT", "DELETE"].map ascii

instance (request : Request) : Decidable request.Idempotent :=
  inferInstanceAs (Decidable (_ ∈ _))

/-- Ask the server at `address` with `request`, and go on with its response, or with `none` if there is
none. If the first time there is none, and the request is idempotent, ask a second time: "Idempotent methods
are distinguished because the request can be repeated automatically if a communication failure occurs before
the client is able to read the server's response" (RFC 9110, 9.2.2). So the other server may get such a
request twice, and any other request once.

Like one call, the second one may always go on with `none`. The program makes it only if the first one was
on a TCP connection that an earlier call had used, and that turned out to be closed. The model does not say
when that is. -/
def Procedure.askHttp {Action Result : Type} (address : Bytes) (request : Request)
    (next : (response : Option Response) → Procedure (CallAction Action) (CallResult Result)) :
    Procedure (CallAction Action) (CallResult Result) :=
  .askHttpOnce address request fun
    | some response => next (some response)
    | none => if request.Idempotent then .askHttpOnce address request next else next none

section facts
variable {State Action Result : Type} {initial : State}
  {step : State → Action → Result → State → Prop}
  {procedure : Request → Procedure (CallAction Action) (CallResult Result)}
  {trace : List (TraceItem (App.withCalls initial step procedure))}
  {state : WithCalls State} {pending : (App.withCalls initial step procedure).Pending}

/-- `App.Run.askedHttp` for one call. -/
theorem App.Run.askedHttpOnce (run : (App.withCalls initial step procedure).Run trace state pending)
    {requestId : ReqId} {address : Bytes} {question : Request}
    {next : Option Response → Procedure (CallAction Action) (CallResult Result)} {response : Response}
    (reaches :
      (Procedure.askHttpOnce address question next).Reaches (Performed trace requestId) response) :
    (∃ (number : Nat) (received : Bytes) (answer : Rfc9112.Response),
      question.Askable address ∧
      Performed trace requestId (.start (httpCall address question)) (.started number) ∧
      state.calls[number]? = some ⟨httpCall address question, .answered received⟩ ∧
      IsAnswer question.method received answer ∧
      (next (some answer.toResponse)).Reaches (Performed trace requestId) response) ∨
    (next none).Reaches (Performed trace requestId) response := by
  unfold Procedure.askHttpOnce at reaches
  split at reaches
  · next askable =>
    rcases run.asked reaches with ⟨number, received, started, called, rest⟩ | rest
    · simp only [Option.bind_some] at rest
      cases read : readAnswer question.method received with
      | none => rw [read] at rest; exact .inr rest
      | some v =>
        obtain ⟨answer, isAnswer, rfl⟩ := (readAnswer_iff askable.method.2.2).1 read
        rw [read] at rest
        exact .inl ⟨number, received, answer, askable, started, called, isAnswer, rest⟩
    · exact .inr rest
  · exact .inr reaches

/-- A request that asked another server over HTTP and has its response: the response is computed from
what that server answered to this question, or there was no answer. If the question was asked twice, the
call `number` is the one with the answer. -/
theorem App.Run.askedHttp (run : (App.withCalls initial step procedure).Run trace state pending)
    {requestId : ReqId} {address : Bytes} {question : Request}
    {next : Option Response → Procedure (CallAction Action) (CallResult Result)} {response : Response}
    (reaches :
      (Procedure.askHttp address question next).Reaches (Performed trace requestId) response) :
    (∃ (number : Nat) (received : Bytes) (answer : Rfc9112.Response),
      question.Askable address ∧
      Performed trace requestId (.start (httpCall address question)) (.started number) ∧
      state.calls[number]? = some ⟨httpCall address question, .answered received⟩ ∧
      IsAnswer question.method received answer ∧
      (next (some answer.toResponse)).Reaches (Performed trace requestId) response) ∨
    (next none).Reaches (Performed trace requestId) response := by
  rcases run.askedHttpOnce reaches with answered | reaches
  · exact .inl answered
  · change (if question.Idempotent then _ else _ : Procedure _ _).Reaches _ _ at reaches
    split at reaches
    · exact run.askedHttpOnce reaches
    · exact .inr reaches

/-- The calls of `Procedure.askHttpOnce` are `allowed` if this one is. -/
theorem Procedure.askHttpOnce_allowed {allowed : Call → Prop} {address : Bytes} {question : Request}
    {next : Option Response → Procedure (CallAction Action) (CallResult Result)}
    (ok : question.Askable address → allowed (httpCall address question))
    (rest : ∀ answer, (next answer).AllActions (CallAction.Allowed allowed)) :
    (Procedure.askHttpOnce address question next).AllActions (CallAction.Allowed allowed) := by
  unfold Procedure.askHttpOnce
  split
  · next askable => exact Procedure.ask_allowed (ok askable) fun _ => rest _
  · exact rest none

/-- The calls of `Procedure.askHttp` are `allowed` if this one is. -/
theorem Procedure.askHttp_allowed {allowed : Call → Prop} {address : Bytes} {question : Request}
    {next : Option Response → Procedure (CallAction Action) (CallResult Result)}
    (ok : question.Askable address → allowed (httpCall address question))
    (rest : ∀ answer, (next answer).AllActions (CallAction.Allowed allowed)) :
    (Procedure.askHttp address question next).AllActions (CallAction.Allowed allowed) := by
  refine Procedure.askHttpOnce_allowed ok fun answer => ?_
  cases answer with
  | some answer => exact rest _
  | none =>
    dsimp only
    split
    · exact Procedure.askHttpOnce_allowed ok rest
    · exact rest none

end facts

/-- What the network carried for a question that has an answer: a whole request of RFC 9112, which is the
question, and then the bytes in which the answer is. -/
theorem Exchange.Carries.http {exchange : Exchange} {address received : Bytes} {question : Request}
    (carries : exchange.Carries ⟨httpCall address question, .answered received⟩)
    (askable : question.Askable address) :
    exchange.address = address ∧ exchange.received = received ∧
      ∃ tree, IsRequest exchange.sent tree ∧ tree.toRequest = question.asSent address := by
  obtain ⟨sent, got⟩ := carries.answer received rfl
  exact ⟨carries.address, got, sent ▸ isRequest_asSent askable⟩

end Wandler
