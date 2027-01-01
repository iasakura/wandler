/-
How a client reads the answer to `GET /orders` (`Wandler/Examples/Shop.lean`), and that it reads
what the shop has written.

The answer has a line `/orders/KEY STATE AMOUNT` for each order of the page. The theorems in
`Wandler/Examples/ShopHistory.lean` speak of these lines (`linesOf`), and of the key that a client
cuts out of one to ask for the next page (`keyIn`). The rest of this file is for their proofs. A key
has no spaces and an amount only digits, so there is one way to read a line (`listed_injective`),
and the lines are the orders that the request has read (`linesOf_page`, `list_answered`).
-/
module

public import Wandler.Examples.ShopFacts
public import Wandler.Http.UrlFacts

@[expose] public section

noncomputable section

namespace Wandler.Shop

open Perennial

/-- The lines of an answer, each without the line feed at its end. -/
def linesOf (response : Response) : List Bytes := (Bytes.splitAt 10 response.body).dropLast

/-- The key in a line of a list, `/orders/KEY STATE AMOUNT`: what is between `/orders/` and the
first space. -/
def keyIn (line : Bytes) : OrderKey :=
  (line.drop (ascii "/orders/").length).takeWhile (· ≠ Byte.space)

/-! ## Lines -/

theorem splitAt_line {line : Bytes} (oneLine : (10 : Byte) ∉ line) (rest : Bytes) :
    Bytes.splitAt 10 (line ++ ascii "\n" ++ rest) = line :: Bytes.splitAt 10 rest := by
  rw [List.append_assoc, show ascii "\n" ++ rest = (10 : Byte) :: rest from rfl]
  exact splitAt_append rest oneLine

/-- An answer that is one line has this line. -/
theorem linesOf_line {response : Response} {line : Bytes} (oneLine : (10 : Byte) ∉ line)
    (same : response.body = line ++ ascii "\n") : linesOf response = [line] := by
  unfold linesOf
  rw [same, ← List.append_nil (line ++ _), splitAt_line oneLine]
  rfl

theorem splitAt_lines {lines : List Bytes} (each : ∀ line ∈ lines, (10 : Byte) ∉ line) :
    (Bytes.splitAt 10 (lines.flatMap (· ++ ascii "\n"))).dropLast = lines := by
  induction lines with
  | nil => rfl
  | cons line lines ih =>
    rw [List.flatMap_cons, splitAt_line (each _ List.mem_cons_self),
      List.dropLast_cons_of_ne_nil (splitAt_ne_nil _ _),
      ih fun _ here => each _ (List.mem_cons_of_mem _ here)]

/-! ## The line of an order -/

/-- An order that the shop accepts. -/
def IsOrder (key : OrderKey) (order : Order) : Prop := IsKey key ∧ IsAmount order.amount

theorem IsKey.notMem {key : OrderKey} (isKey : IsKey key) {byte : Byte}
    (other : ¬ (Byte.isAlpha byte ∨ Byte.isDigit byte ∨ byte ∈ ascii "-_")) : byte ∉ key :=
  fun here => other (isKey.2.2 _ here)

theorem IsAmount.notMem {amount : Amount} (isAmount : IsAmount amount) {byte : Byte}
    (other : ¬ Byte.isDigit byte) : byte ∉ amount :=
  fun here => other (isAmount.2.2 _ here)

theorem OrderState.text_injective {orderState orderState' : OrderState}
    (same : orderState.text = orderState'.text) : orderState = orderState' := by
  rcases orderState with _ | _ | _ <;> rcases orderState' with _ | _ | _ <;>
    first | rfl | exact absurd same (by decide)

theorem OrderState.text_notMem (orderState : OrderState) {byte : Byte}
    (other : byte ∈ [(10 : Byte), Byte.space]) : byte ∉ orderState.text := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at other
  rcases other with rfl | rfl <;> rcases orderState with _ | _ | _ <;> decide

theorem listed_oneLine {key : OrderKey} {order : Order} (isOrder : IsOrder key order) :
    (10 : Byte) ∉ order.listed key := by
  simp only [Order.listed, List.mem_append, not_or]
  exact ⟨⟨⟨⟨⟨by decide, isOrder.1.notMem (by decide)⟩, by decide⟩,
    order.state.text_notMem (by simp)⟩, by decide⟩, isOrder.2.notMem (by decide)⟩

theorem listed_eq (key : OrderKey) (order : Order) :
    order.listed key = ascii "/orders/" ++ (key ++ Byte.space ::
      (order.state.text ++ Byte.space :: order.amount)) := by
  simp only [Order.listed, show ascii " " = [Byte.space] from rfl, List.append_assoc,
    List.cons_append, List.nil_append]

theorem keyIn_listed {key : OrderKey} (noSpace : Byte.space ∉ key) (order : Order) :
    keyIn (order.listed key) = key := by
  unfold keyIn
  rw [listed_eq, List.drop_left, List.takeWhile_append_of_pos, List.takeWhile_cons_of_neg]
  · exact List.append_nil key
  · simp
  · intro byte here
    exact decide_eq_true fun same => noSpace (same ▸ here)

/-- There is one way to read the line of an order that the shop accepts. -/
theorem listed_injective {key key' : OrderKey} {order order' : Order} (isOrder : IsOrder key order)
    (same : order'.listed key' = order.listed key) : key' = key ∧ order' = order := by
  have spaces := congrArg (List.count Byte.space) same
  have none {bytes : Bytes} (none : Byte.space ∉ bytes) : List.count Byte.space bytes = 0 :=
    List.count_eq_zero.2 none
  rw [listed_eq, listed_eq] at spaces
  simp only [List.count_append, List.count_cons_self,
    none (order.state.text_notMem (by simp)), none (order'.state.text_notMem (by simp)),
    none (isOrder.1.notMem (by decide)), none (isOrder.2.notMem (by decide))] at spaces
  have noSpace : Byte.space ∉ key' := List.count_eq_zero.1 (by omega)
  have sameKey := congrArg keyIn same
  rw [keyIn_listed noSpace, keyIn_listed (isOrder.1.notMem (by decide))] at sameKey
  subst sameKey
  rw [listed_eq, listed_eq] at same
  have rest := (List.cons.inj (List.append_cancel_left (List.append_cancel_left same))).2
  obtain ⟨sameState, sameAmount⟩ := List.append_inj' rest (by
    have cut := congrArg (fun bytes : Bytes => (bytes.takeWhile (· ≠ Byte.space)).length) rest
    have word (orderState : OrderState) (amount : Amount) :
        (orderState.text ++ Byte.space :: amount).takeWhile (· ≠ Byte.space) = orderState.text := by
      rcases orderState with _ | _ | _ <;> rfl
    simp only [word] at cut
    have all := congrArg List.length rest
    simp only [List.length_append] at all
    omega)
  obtain ⟨amount, orderState⟩ := order
  obtain ⟨amount', orderState'⟩ := order'
  cases OrderState.text_injective sameState
  cases (List.cons.inj sameAmount).2
  exact ⟨rfl, rfl⟩

/-- No line of a list is like the line of another answer. -/
theorem listed_ne {line : Bytes} (other : line.head? ≠ some Byte.slash) (key : OrderKey)
    (order : Order) : order.listed key ≠ line := by
  rintro rfl
  exact other rfl

/-! ## The lines of a page -/

theorem linesOf_page {rows : List (OrderKey × Order)}
    (each : ∀ key order, (key, order) ∈ rows → IsOrder key order) (now : Seconds) :
    linesOf ((Result.page rows).responseAt now) = rows.map fun row => row.2.listed row.1 := by
  unfold linesOf
  rw [show ((Result.page rows).responseAt now).body =
    (rows.map fun row => row.2.listed row.1).flatMap (· ++ ascii "\n") by
      rw [List.flatMap_map]; rfl]
  refine splitAt_lines fun line here => ?_
  obtain ⟨⟨key, order⟩, mem, rfl⟩ := List.mem_map.1 here
  exact listed_oneLine (each _ _ mem)

theorem Refused.listsNothing {response : Response} (refused : Refused response) (key : OrderKey)
    (order : Order) : order.listed key ∉ linesOf response := by
  obtain ⟨refusal, mem, -, same⟩ := refused
  have lines : ∀ line ∈ linesOf response, line.head? ≠ some Byte.slash := by
    unfold linesOf
    rw [same]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide
  exact fun here => listed_ne (lines _ here) key order rfl

section runs
variable {settings : Settings} {provider : Provider}
  {trace : List (TraceItem (app settings provider))}
  {state : AppState} {pending : (app settings provider).Pending}
  {requestId : ReqId} {request : Request} {response : Response}

/-- The shop has only orders that it accepts. -/
theorem isOrder_of_run (run : (app settings provider).Run trace state pending)
    {tenant : TenantName} {key : OrderKey} {order : Order}
    (here : state.value.value.orders !! (tenant, key) = some order) : IsOrder key order := by
  obtain ⟨_, _, _, _, placed, _⟩ := order_from_place (fun _ => rfl) run here
  obtain ⟨_, -, -, -, -, -, -, isKey, isAmount⟩ := placed.asked run
  exact ⟨isKey, isAmount⟩

/-- What the answer to a `GET` of a list says: what the request has read. -/
inductive ListAnswer (settings : Settings) (trace : List (TraceItem (app settings provider)))
    (requestId : ReqId) (request : Request) : Response → Prop
  | refused {response : Response} : Refused response →
      ListAnswer settings trace requestId request response
  | shown {page : Page} {tenant : TenantName} {now : Seconds} {stateBefore : State}
      {rows : List (OrderKey × Order)} : pageOf request = some page →
      Did trace requestId (.list (tokenOf request) page now) (.page rows) stateBefore →
      stateBefore.tenantOf settings (tokenOf request) now = some tenant →
      stateBefore.IsPage tenant page rows →
      (∀ key order, (key, order) ∈ rows → IsOrder key order) →
      ListAnswer settings trace requestId request ((Result.page rows).responseAt now)

theorem list_answered (run : (app settings provider).Run trace state pending)
    (wf : Wf (httpEvents trace)) (arrived : .req requestId request ∈ httpEvents trace)
    (method : request.method = ascii "GET") (path : request.pathSegments = some [ascii "orders"])
    (sent : .resp requestId response ∈ httpEvents trace) :
    ListAnswer settings trace requestId request response := by
  have reaches := answer_explained run wf arrived sent
  rw [procedure_list method path] at reaches
  unfold withToken at reaches
  split at reaches
  · cases Procedure.Follows.of_respond reaches; exact .refused (by decide)
  split at reaches
  · next page isPage =>
    rcases once_answered reaches with failed | ⟨now, result, stateBefore, did, rfl⟩
    · exact .refused (by rw [failed]; decide)
    obtain ⟨_, step⟩ := DidBy.step run did
    cases step with
    | list session here =>
      refine .shown isPage did session here fun key order mem => ?_
      obtain ⟨past, rest, _, _, _, rfl, runAt, rfl, -⟩ := did.before run
      exact isOrder_of_run runAt (here.isHere _ _ mem).1
    | _ => exact .refused (.at (by decide) _)
  · cases Procedure.Follows.of_respond reaches; exact .refused (by decide)

end runs

end Wandler.Shop
