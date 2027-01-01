/-
What clients see of what handlers answer.

A handler gives a response, and the server sends it with two changes. If the handler has not said
the type of the body, the server adds the field `defaultType`. And a handler is called for a `HEAD`
request as for any other, and gives a response with a body, which the server does not send (RFC 9110,
9.3.2). So the history that is read off the bytes on the network, the history on the wire, is not the
history of what the handlers answered: it is that history with what clients get of each response
(`Response.onWire`). `wire` is this function on histories.

`C.onWire` is the contract `C`, which speaks of what handlers answer, as a contract about the
history on the wire. `Serve` keeps `httpInv C.onWire` for handlers that implement `C`
(`Wandler/Spec/Serve.lean`). So an application and its handlers need not know of this: by
`onWire_inv`, the history on the wire is `wire H` for a history `H` that the application accepts.
-/
module

public import Wandler.Framework.Contract
public import Wandler.App.Facts

@[expose] public section

noncomputable section

namespace Wandler

/-! ## The history on the wire -/

/-- The method of the request `i` in `H`. Without such a request, none. -/
def methodIn (H : List Event) (i : ReqId) : Bytes :=
  match H.find? fun e => match e with
      | .req j _ => j = i
      | _ => false with
  | some (.req _ r) => r.method
  | _ => []

/-- An event as clients see it, after the events `past`: a response is what a client gets of it
(`Response.onWire`), which depends on the method of the request that it answers. -/
def wireEvent (past : List Event) : Event → Event
  | .resp i v => .resp i (v.onWire (methodIn past i))
  | e => e

def wireFrom (past : List Event) : List Event → List Event
  | [] => []
  | e :: H => wireEvent past e :: wireFrom (past ++ [e]) H

/-- The history on the wire of `H`, a history of what handlers answered. -/
def wire (H : List Event) : List Event := wireFrom [] H

theorem wireFrom_append (past H H' : List Event) :
    wireFrom past (H ++ H') = wireFrom past H ++ wireFrom (past ++ H) H' := by
  induction H generalizing past with
  | nil => simp [wireFrom]
  | cons e H ih => simp [wireFrom, ih, List.append_assoc]

theorem wire_snoc (H : List Event) (e : Event) : wire (H ++ [e]) = wire H ++ [wireEvent H e] := by
  simp [wire, wireFrom_append, wireFrom]

theorem wire_nil : wire [] = [] := rfl

/-! ### What `wire` keeps -/

/-- The same kind of event, about the same request. -/
def sameKind : Event → Event → Prop
  | .req i r, .req j r' => i = j ∧ r = r'
  | .bad i why, .bad j why' => i = j ∧ why = why'
  | .resp i _, .resp j _ => i = j
  | .junk i, .junk j => i = j
  | _, _ => False

theorem wireEvent_sameKind (past : List Event) (e : Event) : sameKind e (wireEvent past e) := by
  cases e <;> simp [wireEvent, sameKind]

theorem asked_sameKind {e e' : Event} (h : sameKind e e') (c : Conn) : asked c [e] = asked c [e'] := by
  cases e <;> cases e' <;> simp_all [sameKind, asked]

theorem answered_sameKind {e e' : Event} (h : sameKind e e') (c : Conn) :
    answered c [e] = answered c [e'] := by
  cases e <;> cases e' <;> simp_all [sameKind, answered]

theorem broken_sameKind {e e' : Event} (h : sameKind e e') (c : Conn) :
    broken c [e] = broken c [e'] := by
  cases e <;> cases e' <;> simp_all [sameKind, broken]

theorem broken_append (c : Conn) (H H' : List Event) :
    broken c (H ++ H') = (broken c H || broken c H') := List.any_append

theorem wire_counts (H : List Event) (c : Conn) :
    asked c (wire H) = asked c H ∧ answered c (wire H) = answered c H ∧
      broken c (wire H) = broken c H := by
  induction H using snocInduction with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | snoc H e ih =>
    have hk := wireEvent_sameKind H e
    rw [wire_snoc, asked_append, asked_append, answered_append, answered_append, broken_append,
      broken_append, ih.1, ih.2.1, ih.2.2, asked_sameKind hk, answered_sameKind hk,
      broken_sameKind hk]
    exact ⟨rfl, rfl, rfl⟩

theorem mem_wire_req {H : List Event} {i : ReqId} {r : Request} :
    .req i r ∈ wire H ↔ .req i r ∈ H := by
  induction H using snocInduction with
  | nil => exact Iff.rfl
  | snoc H e ih =>
    rw [wire_snoc, List.mem_append, List.mem_append, ih]
    cases e <;> simp [wireEvent]

theorem mem_wire_bad {H : List Event} {i : ReqId} {why : Refusal} :
    .bad i why ∈ wire H ↔ .bad i why ∈ H := by
  induction H using snocInduction with
  | nil => exact Iff.rfl
  | snoc H e ih =>
    rw [wire_snoc, List.mem_append, List.mem_append, ih]
    cases e <;> simp [wireEvent]

theorem arrived_wire {H : List Event} {i : ReqId} : Arrived (wire H) i ↔ Arrived H i := by
  simp only [Arrived, mem_wire_req, mem_wire_bad]

theorem responded_wire {H : List Event} {i : ReqId} : Responded (wire H) i ↔ Responded H i := by
  induction H using snocInduction with
  | nil => exact Iff.rfl
  | snoc H e ih =>
    simp only [Responded, wire_snoc, List.mem_append, List.mem_singleton, exists_or] at ih ⊢
    rw [ih]
    cases e <;> simp [wireEvent]

/-- The history on the wire is well-formed exactly if the history of what handlers answered is. -/
theorem wf_wire (H : List Event) : Wf (wire H) ↔ Wf H := by
  induction H using snocInduction with
  | nil => exact Iff.rfl
  | snoc H e ih =>
    rw [wire_snoc, wf_snoc, wf_snoc, ih]
    cases e <;> simp only [wireEvent, Allowed, arrived_wire, responded_wire]

/-- It is in order exactly if that history is. -/
theorem inOrder_wire (H : List Event) : InOrder (wire H) ↔ InOrder H := by
  induction H using snocInduction with
  | nil => exact Iff.rfl
  | snoc H e ih =>
    rw [wire_snoc, inOrder_snoc, inOrder_snoc, ih]
    cases e <;> simp only [wireEvent, InPlace, (wire_counts H _).1, (wire_counts H _).2.1,
      (wire_counts H _).2.2]

theorem inTurn_wire {H : List Event} {i : ReqId} : InTurn (wire H) i ↔ InTurn H i := by
  unfold InTurn
  rw [(wire_counts H i.conn).2.1]

/-! ### The method of a request -/

/-- The first request called `i`, if there is one. -/
def requestIn (H : List Event) (i : ReqId) : Option Event :=
  H.find? fun e => match e with
    | .req j _ => j = i
    | _ => false

theorem methodIn_eq (H : List Event) (i : ReqId) :
    methodIn H i = match requestIn H i with
      | some (.req _ r) => r.method
      | _ => [] := rfl

theorem requestIn_some {H : List Event} {i : ReqId} {e : Event} (h : requestIn H i = some e) :
    ∃ r, e = .req i r ∧ .req i r ∈ H := by
  have hmem := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  cases e with
  | req j r =>
    simp only [decide_eq_true_eq] at hp
    subst hp
    exact ⟨r, rfl, hmem⟩
  | bad j => simp at hp
  | resp j v => simp at hp
  | junk j => simp at hp

theorem methodIn_req {H : List Event} (wf : Wf H) {i : ReqId} {r : Request} (h : .req i r ∈ H) :
    methodIn H i = r.method := by
  rw [methodIn_eq]
  cases hf : requestIn H i with
  | none =>
    have := List.find?_eq_none.1 hf _ h
    simp at this
  | some e =>
    obtain ⟨r', rfl, hmem⟩ := requestIn_some hf
    simp only
    rw [req_unique wf h hmem]

theorem methodIn_bad {H : List Event} (wf : Wf H) {i : ReqId} {why : Refusal} (h : .bad i why ∈ H) :
    methodIn H i = [] := by
  rw [methodIn_eq]
  cases hf : requestIn H i with
  | none => rfl
  | some e =>
    obtain ⟨r', rfl, hmem⟩ := requestIn_some hf
    exact absurd h (not_bad_of_req wf hmem why)

/-- The response to a request, on the wire. -/
theorem wire_resp {H : List Event} (wf : Wf H) {i : ReqId} {r : Request} (h : .req i r ∈ H)
    (v : Response) : wire (H ++ [.resp i v]) = wire H ++ [.resp i (v.onWire r.method)] := by
  rw [wire_snoc, wireEvent, methodIn_req wf h]

/-- The answer to bytes that are refused, on the wire. -/
theorem wire_refuse {H : List Event} (wf : Wf H) {i : ReqId} {why : Refusal}
    (h : .bad i why ∈ H) :
    wire (H ++ [.resp i (.refusal why)]) = wire H ++ [.resp i (.refusal why)] := by
  rw [wire_snoc, wireEvent, methodIn_bad wf h,
    show (Response.refusal why).onWire [] = .refusal why by cases why <;> decide]

/-! ### From the history on the wire back to what handlers answered -/

theorem wireFrom_eq_cons {past H : List Event} {e : Event} {rest : List Event}
    (h : wireFrom past H = e :: rest) :
    ∃ e' H', H = e' :: H' ∧ wireEvent past e' = e ∧ wireFrom (past ++ [e']) H' = rest := by
  cases H with
  | nil => cases h
  | cons e' H' =>
    simp only [wireFrom, List.cons.injEq] at h
    exact ⟨e', H', rfl, h.1, h.2⟩

theorem wireFrom_eq_append {past H A B : List Event} (h : wireFrom past H = A ++ B) :
    ∃ A' B', H = A' ++ B' ∧ wireFrom past A' = A ∧ wireFrom (past ++ A') B' = B := by
  induction A generalizing past H with
  | nil => exact ⟨[], H, rfl, rfl, by simpa using h⟩
  | cons a A ih =>
    obtain ⟨e', H', rfl, he, hrest⟩ := wireFrom_eq_cons h
    obtain ⟨A', B', rfl, hA, hB⟩ := ih hrest
    exact ⟨e' :: A', B', rfl, by simp [wireFrom, he, hA], by simpa [List.append_assoc] using hB⟩

/-- A request on the wire is the request that arrived. -/
theorem wireEvent_eq_req {past : List Event} {e : Event} {i : ReqId} {r : Request}
    (h : wireEvent past e = .req i r) : e = .req i r := by
  cases e <;> simp_all [wireEvent]

/-- A response on the wire is what a client gets of a response that a handler gave. -/
theorem wireEvent_eq_resp {past : List Event} {e : Event} {i : ReqId} {v : Response}
    (h : wireEvent past e = .resp i v) :
    ∃ v', e = .resp i v' ∧ v'.onWire (methodIn past i) = v := by
  cases e with
  | resp j w =>
    simp only [wireEvent, Event.resp.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨w, rfl, rfl⟩
  | req j r => simp [wireEvent] at h
  | bad j => simp [wireEvent] at h
  | junk j => simp [wireEvent] at h

theorem Response.onWire_status (method : Bytes) (v : Response) :
    (v.onWire method).status = v.status := rfl

/-- A response that has a body on the wire is the response that the handler gave, with the fields
that are sent for it. -/
theorem Response.onWire_of_body {method : Bytes} {v : Response} (h : (v.onWire method).body ≠ []) :
    v.onWire method = { v with fields := v.sentFields } := by
  by_cases hm : method = ascii "HEAD"
  · simp [Response.onWire, hm] at h
  · simp [Response.onWire, hm]

/-- A response in the history on the wire stands, at the same place, for a response that a handler
gave. -/
theorem wire_split {H before after : List Event} {i : ReqId} {v : Response}
    (h : wire H = before ++ .resp i v :: after) :
    ∃ before' v' after', H = before' ++ .resp i v' :: after' ∧ wire before' = before ∧
      v'.onWire (methodIn before' i) = v ∧ wireFrom (before' ++ [.resp i v']) after' = after := by
  obtain ⟨before', rest, rfl, hb, hrest⟩ := wireFrom_eq_append h
  obtain ⟨e', after', rfl, he, hafter⟩ := wireFrom_eq_cons hrest
  obtain ⟨v', rfl, hv⟩ := wireEvent_eq_resp he
  exact ⟨before', v', after', rfl, hb, by simpa using hv, by simpa using hafter⟩

/-! ### Without `HEAD` -/

/-- An event as clients see it, if no request is a `HEAD` request. -/
def typedEvent : Event → Event
  | .resp i v => .resp i { v with fields := v.sentFields }
  | e => e

/-- Without `HEAD` requests, clients see what the handlers answered, with the default type where the
handler has not said one. -/
theorem wire_of_no_head {H : List Event}
    (noHead : ∀ i r, .req i r ∈ H → r.method ≠ ascii "HEAD") : wire H = H.map typedEvent := by
  have method (past : List Event) (sub : ∀ e ∈ past, e ∈ H) (i : ReqId) :
      methodIn past i ≠ ascii "HEAD" := by
    rw [methodIn_eq]
    cases found : requestIn past i with
    | none => simp only; decide
    | some e =>
      obtain ⟨r, rfl, arrived⟩ := requestIn_some found
      exact noHead i r (sub _ arrived)
  have go (past rest : List Event) (sub : ∀ e ∈ past ++ rest, e ∈ H) :
      wireFrom past rest = rest.map typedEvent := by
    induction rest generalizing past with
    | nil => rfl
    | cons e rest ih =>
      have same : wireEvent past e = typedEvent e := by
        cases e with
        | resp i v =>
          rw [wireEvent, Response.onWire_of_ne
            (method past (fun e he => sub e (List.mem_append_left _ he)) i), typedEvent]
        | _ => rfl
      rw [wireFrom, same, ih (past ++ [e]) (by simpa using sub), List.map_cons]
  exact go [] H fun _ h => h

/-! ## The contract on the wire -/

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section contract
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]

/-- The contract `C`, which is about what handlers answer, as a contract about the history on the
wire. A handler still gets `C.pre` and must return `C.post`: `post` here is what the server has
for the response that it sends. -/
def OrderedContract.onWire (C : OrderedContract GF) : OrderedContract GF where
  inv H := iprop(∃ H', C.inv H' ∗ ⌜wire H' = H⌝)
  queued := C.queued
  pre := C.pre
  post i r v := iprop(∃ v', C.post i r v' ∗ ⌜v'.onWire r.method = v⌝)
  on_req H i r wf order := by
    iintro ⟨%H', HC, %e⟩
    subst e
    have snoc : wire (H' ++ [.req i r]) = wire H' ++ [.req i r] := wire_snoc _ _
    rw [← snoc] at wf order ⊢
    imod C.on_req H' i r ((wf_wire _).1 wf) ((inOrder_wire _).1 order) $$ HC with ⟨HC, Hq⟩
    imodintro
    iframe Hq
    iexists H' ++ [.req i r]
    iframe HC
    ipureintro; rfl
  on_turn H i r wf order hm ht := by
    iintro ⟨%H', HC, %e⟩ Hq
    subst e
    imod C.on_turn H' i r ((wf_wire _).1 wf) ((inOrder_wire _).1 order) (mem_wire_req.1 hm)
      (inTurn_wire.1 ht) $$ HC Hq with ⟨HC, Hpre⟩
    imodintro
    iframe Hpre
    iexists H'
    iframe HC
    ipureintro; rfl
  on_resp H i r v wf order hm := by
    iintro ⟨%H', HC, %e⟩ ⟨%v', Hpost, %ev⟩
    subst e ev
    have hm' : .req i r ∈ H' := mem_wire_req.1 hm
    have snoc := wire_resp ((wf_wire _).1 ((wf_snoc _ _).1 wf).1) hm' v'
    rw [← snoc] at wf order ⊢
    imod C.on_resp H' i r v' ((wf_wire _).1 wf) ((inOrder_wire _).1 order) hm' $$ HC Hpost with HC
    imodintro
    iexists H' ++ [.resp i v']
    iframe HC
    ipureintro; rfl
  on_bad H i why wf order := by
    iintro ⟨%H', HC, %e⟩
    subst e
    have snoc : wire (H' ++ [.bad i why]) = wire H' ++ [.bad i why] := wire_snoc _ _
    rw [← snoc] at wf order ⊢
    imod C.on_bad H' i why ((wf_wire _).1 wf) ((inOrder_wire _).1 order) $$ HC with HC
    imodintro
    iexists H' ++ [.bad i why]
    iframe HC
    ipureintro; rfl
  on_refuse H i why wf order hm := by
    iintro ⟨%H', HC, %e⟩
    subst e
    have hm' : .bad i why ∈ H' := mem_wire_bad.1 hm
    have snoc := wire_refuse ((wf_wire _).1 ((wf_snoc _ _).1 wf).1) hm'
    rw [← snoc] at wf order ⊢
    imod C.on_refuse H' i why ((wf_wire _).1 wf) ((inOrder_wire _).1 order) hm' $$ HC with HC
    imodintro
    iexists H' ++ [.resp i (.refusal why)]
    iframe HC
    ipureintro; rfl

/-- What `httpInv C.onWire` holds of the history on the wire: it is `wire H` for a history `H` of
what handlers answered that `C` accepts. -/
theorem onWire_inv (C : OrderedContract GF) (H : List Event) :
    C.onWire.inv H = iprop(∃ H', C.inv H' ∗ ⌜wire H' = H⌝) := rfl

theorem onWire_pre (C : OrderedContract GF) : C.onWire.pre = C.pre := rfl

theorem onWire_queued (C : OrderedContract GF) : C.onWire.queued = C.queued := rfl

/-- What a handler returns for its response is what the server needs for the response that it
sends. -/
theorem onWire_post (C : OrderedContract GF) (i : ReqId) (r : Request) (v : Response) :
    C.post i r v ⊢ C.onWire.post i r (v.onWire r.method) := by
  show C.post i r v ⊢ iprop(∃ v', C.post i r v' ∗ ⌜v'.onWire r.method = v.onWire r.method⌝)
  iintro Hpost
  iexists v
  iframe Hpost
  ipureintro; rfl

/-- A server starts from the empty history. -/
theorem onWire_start (C : OrderedContract GF) : C.inv [] ⊢ C.onWire.inv [] := by
  rw [onWire_inv]
  iintro HC
  iexists []
  iframe HC
  ipureintro; rfl

end contract

end Wandler
