/-
What an answer of the shop says, when its request is not known.

The theorems in `Wandler/Examples/ShopHistory.lean` are about the answers to a request that is known
to be a `PUT` or a `GET` of an order, or a `GET` of a list. Somebody who only looks at the answers
may ask whether another request could have been told of an order, a login with a wrong password,
say. `answer_tells` says that it could not: an answer that tells of an order is to a `PUT` or a
`GET` of it, or to a `GET` of a list. And an answer to one of these is never like one to another. -/
module

public import Wandler.Examples.ShopHistory

@[expose] public section

noncomputable section

namespace Wandler.Shop

open Perennial

/-- The answer says something of an order. The answer to a `PUT` says that the order waits for the
provider, or how the provider has settled it. The one to a `GET` says what the state and the amount
of the order are. And the one to a `GET` of a list has a line for each order, with its key. -/
def TellsOfOrder (response : Response) : Prop :=
  response.body = ascii "pending\n" ∨ (∃ outcome : Outcome, response.body = outcome.line) ∨
    (∃ order : Order, response.body = order.line) ∨
    ∃ (key : OrderKey) (order : Order), order.listed key ∈ linesOf response

/-- The answer says that an order is `paid`, or that it is `declined`: as the answer to a `PUT`,
which is this word alone, as the one to a `GET`, where the amount follows, or in a line of a list.
-/
def TellsOutcome (outcome : Outcome) (response : Response) : Prop :=
  response.body = outcome.line ∨
    (∃ amount : Amount, response.body = Order.line ⟨amount, .settled outcome⟩) ∨
    ∃ (key : OrderKey) (amount : Amount),
      Order.listed key ⟨amount, .settled outcome⟩ ∈ linesOf response

theorem TellsOutcome.tellsOfOrder {outcome : Outcome} {response : Response}
    (tells : TellsOutcome outcome response) : TellsOfOrder response :=
  .inr (tells.imp (fun same => ⟨_, same⟩) (Or.imp (fun ⟨_, same⟩ => ⟨_, same⟩)
    fun ⟨_, _, here⟩ => ⟨_, _, here⟩))

/-- The answer has no line of a list. -/
def ListsNothing (response : Response) : Prop :=
  ∀ (key : OrderKey) (order : Order), order.listed key ∉ linesOf response

/-- The cases of what an answer says of orders. `before` is what clients have seen before it. -/
inductive AnswerTells (before : List Event) (requestId : ReqId) (response : Response) : Prop
  | nothing : ¬ TellsOfOrder response → AnswerTells before requestId response
  | placed {request : Request} {key : OrderKey} : .req requestId request ∈ before →
      IsPlace request key → response.status ∈ [200, 202, 402] →
      (∀ order : Order, response.body ≠ order.line) → ListsNothing response →
      AnswerTells before requestId response
  | shown {request : Request} {key : OrderKey} (order : Order) : .req requestId request ∈ before →
      IsRead request key → response.status = 200 → response.body = order.line →
      ListsNothing response → AnswerTells before requestId response
  | listed {request : Request} : .req requestId request ∈ before → IsList request →
      response.status = 200 → (∀ outcome : Outcome, response.body ≠ outcome.line) →
      (∀ order : Order, response.body ≠ order.line) → AnswerTells before requestId response

/-- The bodies of the answers that say nothing of an order. -/
def silentBodies : List Bytes :=
  [[], ascii "Bad Request\n", ascii "Forbidden\n", ascii "Not Found\n",
    ascii "Method Not Allowed\n", ascii "Conflict\n", ascii "Content Too Large\n",
    ascii "Request Header Fields Too Large\n", ascii "Service Unavailable\n", ascii "Logged in\n",
    ascii "Logged out\n", ascii "OK\n"]

theorem lists_nothing {response : Response}
    (others : ∀ line ∈ linesOf response, line.head? ≠ some Byte.slash) : ListsNothing response :=
  fun key order here => listed_ne (others _ here) key order rfl

theorem outcome_lists_nothing {response : Response} {outcome : Outcome}
    (same : response.body = outcome.line) : ListsNothing response := by
  refine lists_nothing ?_
  unfold linesOf
  rw [same]
  cases outcome <;> decide

theorem order_lists_nothing {response : Response} {order : Order} (isAmount : IsAmount order.amount)
    (same : response.body = order.line) : ListsNothing response := by
  obtain ⟨amount, orderState⟩ := order
  have oneLine : (10 : Byte) ∉ orderState.text ++ ascii " " ++ amount := by
    simp only [List.mem_append, not_or]
    exact ⟨⟨orderState.text_notMem (by simp), by decide⟩, isAmount.notMem (by decide)⟩
  refine lists_nothing fun line here => ?_
  rw [linesOf_line oneLine same] at here
  rw [List.mem_singleton.1 here]
  rcases orderState with _ | _ | _ <;> simp [OrderState.text, Outcome.text, ascii]

theorem tells_nothing {response : Response} (silent : response.body ∈ silentBodies) :
    ¬ TellsOfOrder response := by
  have starts : response.body.take 2 ∈ silentBodies.map (List.take 2) := List.mem_map_of_mem silent
  rintro (same | ⟨outcome, same⟩ | ⟨⟨amount, orderState⟩, same⟩ | ⟨key, order, here⟩)
  rotate_right
  · refine lists_nothing ?_ key order here
    unfold linesOf
    revert silent
    generalize response.body = body
    revert body
    decide
  all_goals rw [same] at starts
  · revert starts; decide
  · cases outcome <;> revert starts <;> decide
  · rcases orderState with _ | _ | _ <;>
      simp [Order.line, OrderState.text, Outcome.text, silentBodies, ascii] at starts

/-- What the answer to a `PUT` says is not what one to a `GET` says: there the amount follows. -/
theorem line_ne_orderLine (outcome : Outcome) (order : Order) : outcome.line ≠ order.line := by
  obtain ⟨amount, orderState⟩ := order
  intro same
  cases outcome <;> rcases orderState with _ | _ | _ <;> cases same

theorem pending_ne_orderLine (order : Order) : ascii "pending\n" ≠ order.line := by
  obtain ⟨amount, orderState⟩ := order
  intro same
  rcases orderState with _ | _ | _ <;> cases same

/-- What the answer to a `GET` of a list says is not what another one says: it is empty or begins
with a slash. -/
theorem page_ne_word (rows : List (OrderKey × Order)) (now : Seconds) {word : Bytes}
    (nonempty : word ≠ []) (noSlash : word.head? ≠ some Byte.slash) :
    ((Result.page rows).responseAt now).body ≠ word := by
  rintro rfl
  cases rows with
  | nil => exact nonempty rfl
  | cons row rows => exact noSlash rfl

theorem Refused.silent {response : Response} (refused : Refused response) :
    response.body ∈ silentBodies := by
  obtain ⟨refusal, mem, -, same⟩ := refused
  rw [same]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> decide

theorem TakesNoAction.silent {response : Response} (noAction : TakesNoAction response) :
    response.body ∈ silentBodies := by
  rcases noAction with rfl | rfl | isMux
  · decide
  · decide
  · simp only [IsMuxResponse, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at isMux
    rcases isMux with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> decide

section theorems
variable {settings : Settings} {provider : Provider} {history : List Event} {exchanges : List Exchange}

theorem answer_tells (serves : Serves settings provider history exchanges)
    {before after : List Event}
    {requestId : ReqId} {response : Response}
    (sent : history = before ++ .resp requestId response :: after) :
    AnswerTells before requestId response := by
  obtain ⟨wf, trace, state, pending, run, isWire, -⟩ := serves
  have wf' : Wf (httpEvents trace) := (wf_wire _).1 (isWire ▸ wf)
  rw [sent] at isWire wf
  have allowed := ((wf_append _ _).1 wf).2.1
  obtain ⟨past, answer, rest, split, rfl, rfl, -⟩ := wire_split isWire
  have sent' : .resp requestId answer ∈ httpEvents trace := by rw [split]; simp
  have early {request : Request} (arrived : .req requestId request ∈ httpEvents trace) :
      .req requestId request ∈ wire past := by
    rcases allowed.1 with ⟨request', arrived'⟩ | ⟨why, bad⟩
    · have arrived'' := mem_wire_req.1 arrived'
      rwa [req_unique wf' arrived (by rw [split]; exact List.mem_append_left _ arrived'')]
    · refine absurd ?_ (not_bad_of_req wf' arrived why)
      rw [split]; exact List.mem_append_left _ (mem_wire_bad.1 bad)
  -- An answer leaves as it is, or, to a `HEAD`, without its body.
  have bodies : (answer.onWire (methodIn past requestId)).body = [] ∨
      (answer.onWire (methodIn past requestId)).body = answer.body := by
    unfold Response.onWire
    dsimp only
    split <;> simp
  have status : (answer.onWire (methodIn past requestId)).status = answer.status := rfl
  rcases bodies with body | body
  · exact .nothing (tells_nothing (by rw [body]; decide))
  have silent (silent : answer.body ∈ silentBodies) : AnswerTells (wire past) requestId
      (answer.onWire (methodIn past requestId)) := .nothing (tells_nothing (body ▸ silent))
  rcases run.response_explained requestId answer sent' with
    ⟨why, -, rfl⟩ | ⟨request, arrived, reaches⟩
  · exact silent (by cases why <;> decide)
  have cases := procedure_cases provider request
  change (routedProcedure (routes provider) request).Reaches _ _ at reaches
  generalize routedProcedure (routes provider) request = procedure at cases reaches
  cases cases with
  | respond noAction =>
    cases Procedure.Follows.of_respond reaches
    exact silent noAction.silent
  | @place key asks =>
    have isPlace : IsPlace request key := ⟨(asks 0).1, (asks 0).2.1, (asks 0).2.2.1⟩
    cases place_answered run wf' arrived isPlace.1 isPlace.2.1 isPlace.2.2 sent' with
    | refused refused => exact silent refused.silent
    | conflict _ _ => exact silent (by simp [Result.responseAt, Result.response, silentBodies])
    | pending _ =>
      refine .placed (early arrived) isPlace
        (by rw [status]; simp [Result.responseAt, Result.response]) (fun order => ?_)
        (lists_nothing ?_)
      · rw [body]; exact pending_ne_orderLine order
      · unfold linesOf
        rw [body]
        change ∀ line ∈ (Bytes.splitAt 10 (ascii "pending\n")).dropLast, _
        decide
    | @settled _ _ _ outcome _ _ _ | @settles _ _ _ outcome _ _ =>
      refine .placed (early arrived) isPlace
        (by rw [status]; cases outcome <;> simp [Result.responseAt, Result.response])
        (fun order => ?_) (outcome_lists_nothing (outcome := outcome) ?_) <;> rw [body]
      · have differs := line_ne_orderLine outcome order
        cases outcome <;> exact differs
      · cases outcome <;> rfl
  | @once action asks notPlace notSettle =>
    rcases once_answered reaches with rfl | ⟨now, result, stateBefore, did, rfl⟩
    · exact silent (by decide)
    obtain ⟨_, step⟩ := did.step run
    have asks := asks now
    have notPlace := notPlace now
    have notSettle := notSettle now
    generalize action now = action at asks notPlace notSettle did step
    cases step with
    | place _ _ | placeAgain _ _ | placeSettled _ _ | placeConflict _ _ _ =>
      exact absurd rfl (notPlace _ _ _ _)
    | settle _ | settleAgain _ => exact absurd rfl (notSettle _ _ _)
    | find _ | findMissing _ => exact asks.elim
    | @read _ key _ order _ _ here =>
      obtain ⟨method, path, -, isKey⟩ := asks
      have isOrder : IsOrder key order := by
        obtain ⟨past, rest, _, _, _, rfl, runAt, rfl, -⟩ := did.before run
        exact isOrder_of_run runAt here
      refine .shown order (early arrived) ⟨method, path, ?_⟩ status body
        (order_lists_nothing isOrder.2 body)
      rintro rfl
      exact absurd isKey.1 (by decide)
    | list _ _ =>
      obtain ⟨method, path, -⟩ := asks
      refine .listed (early arrived) ⟨method, path⟩ status (fun outcome => ?_) fun order => ?_ <;>
        rw [body]
      · exact page_ne_word _ _ (by cases outcome <;> decide) (by cases outcome <;> decide)
      · obtain ⟨amount, orderState⟩ := order
        rcases orderState with _ | _ | _ <;>
          exact page_ne_word _ _ (by simp [Order.line, ascii])
            (by simp [Order.line, OrderState.text, Outcome.text, ascii])
    | clock | login _ _ | logout _ _ | expired _ _ _ | readMissing _ _ | health | refused _
        | unavailable =>
      exact silent (by simp [Result.responseAt, Result.response, silentBodies])

/-- An answer that tells of an order is to a `PUT` or a `GET` of an order or to a `GET` of a list,
and it is none of the answers that refuse. -/
theorem request_of_telling (serves : Serves settings provider history exchanges)
    {before after : List Event}
    {requestId : ReqId} {response : Response}
    (sent : history = before ++ .resp requestId response :: after)
    (tells : TellsOfOrder response) :
    response.status ∉ [400, 403, 503] ∧ ∃ request : Request,
      .req requestId request ∈ before ∧ AsksForOrders request := by
  cases answer_tells serves sent with
  | nothing silent => exact absurd tells silent
  | @placed request key arrived isPlace status _ _ =>
    refine ⟨fun refused => ?_, request, arrived, .inl ⟨key, .inl isPlace⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at status refused
    omega
  | @shown request key _ arrived isRead status _ _ =>
    exact ⟨by rw [status]; decide, request, arrived, .inl ⟨key, .inr isRead⟩⟩
  | @listed request arrived isList status _ _ =>
    exact ⟨by rw [status]; decide, request, arrived, .inr isList⟩

/-- An answer that says that an order is `paid`, or `declined`, says so of the order of its request,
or of one of those in the list that the request asks for. -/
theorem request_of_outcome (serves : Serves settings provider history exchanges)
    {before after : List Event}
    {requestId : ReqId} {outcome : Outcome} {response : Response}
    (sent : history = before ++ .resp requestId response :: after)
    (tells : TellsOutcome outcome response) :
    ∃ (request : Request) (key : OrderKey) (amount : Amount),
      .req requestId request ∈ before ∧ SaysSettled key amount outcome request response := by
  cases answer_tells serves sent with
  | nothing silent => exact absurd tells.tellsOfOrder silent
  | @placed request key arrived isPlace _ noOrder noList =>
    rcases tells with same | ⟨amount, same⟩ | ⟨_, _, here⟩
    · exact ⟨request, key, request.body, arrived, .inl ⟨isPlace, rfl, same⟩⟩
    · exact absurd same (noOrder _)
    · exact absurd here (noList _ _)
  | @shown request key order arrived isRead _ shows noList =>
    rcases tells with same | ⟨amount, same⟩ | ⟨_, _, here⟩
    · exact absurd (same.symm.trans shows) (line_ne_orderLine outcome order)
    · exact ⟨request, key, amount, arrived, .inr (.inl ⟨isRead, same⟩)⟩
    · exact absurd here (noList _ _)
  | @listed request arrived isList _ noOutcome noOrder =>
    rcases tells with same | ⟨amount, same⟩ | ⟨key, amount, here⟩
    · exact absurd same (noOutcome _)
    · exact absurd same (noOrder _)
    · exact ⟨request, key, amount, arrived, .inr (.inr ⟨isList, here⟩)⟩

end theorems

end Wandler.Shop
