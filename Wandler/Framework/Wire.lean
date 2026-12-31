/-
What clients see of what handlers answer.

A handler is called for a `HEAD` request as for any other, and gives a response with a body. The
server sends that response without its body (RFC 9110, 9.3.2). So the history that is read off the
bytes on the network, the history on the wire, is not the history of what the handlers answered:
it is that history without the bodies of the responses to `HEAD` requests. `wire` is this function
on histories.

`C.onWire` is the contract `C`, which speaks of what handlers answer, as a contract about the
history on the wire. `Serve` keeps `httpInv C.onWire` for handlers that implement `C`
(`Wandler/Spec/Serve.lean`). So an application and its handlers need not know of `HEAD`: by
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
  | .bad i, .bad j => i = j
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

theorem allowed_sameKind {H H' : List Event} {e e' : Event} (h : sameKind e e')
    (hc : ∀ c, asked c H' = asked c H ∧ answered c H' = answered c H ∧ broken c H' = broken c H) :
    Allowed H' e' ↔ Allowed H e := by
  cases e <;> cases e' <;> simp only [sameKind] at h <;> try exact h.elim
  · obtain ⟨rfl, rfl⟩ := h
    simp only [Allowed, (hc _).1, (hc _).2.2]
  · subst h
    simp only [Allowed, (hc _).1, (hc _).2.2]
  · subst h
    simp only [Allowed, (hc _).1, (hc _).2.1]
  · exact Iff.rfl

/-- The history on the wire is well-formed exactly if the history of what handlers answered is. -/
theorem wf_wire (H : List Event) : Wf (wire H) ↔ Wf H := by
  induction H using snocInduction with
  | nil => exact Iff.rfl
  | snoc H e ih =>
    rw [wire_snoc, wf_snoc, wf_snoc, ih,
      allowed_sameKind (wireEvent_sameKind H e) (wire_counts H)]

theorem mem_wire_req {H : List Event} {i : ReqId} {r : Request} :
    .req i r ∈ wire H ↔ .req i r ∈ H := by
  induction H using snocInduction with
  | nil => exact Iff.rfl
  | snoc H e ih =>
    rw [wire_snoc, List.mem_append, List.mem_append, ih]
    cases e <;> simp [wireEvent]

theorem mem_wire_bad {H : List Event} {i : ReqId} : .bad i ∈ wire H ↔ .bad i ∈ H := by
  induction H using snocInduction with
  | nil => exact Iff.rfl
  | snoc H e ih =>
    rw [wire_snoc, List.mem_append, List.mem_append, ih]
    cases e <;> simp [wireEvent]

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

theorem methodIn_bad {H : List Event} (wf : Wf H) {i : ReqId} (h : .bad i ∈ H) :
    methodIn H i = [] := by
  rw [methodIn_eq]
  cases hf : requestIn H i with
  | none => rfl
  | some e =>
    obtain ⟨r', rfl, hmem⟩ := requestIn_some hf
    exact absurd h (not_bad_of_req wf hmem)

/-- The response to a request, on the wire. -/
theorem wire_resp {H : List Event} (wf : Wf H) {i : ReqId} {r : Request} (h : .req i r ∈ H)
    (v : Response) : wire (H ++ [.resp i v]) = wire H ++ [.resp i (v.onWire r.method)] := by
  rw [wire_snoc, wireEvent, methodIn_req wf h]

/-- The answer to bytes that are not a request, on the wire. -/
theorem wire_refuse {H : List Event} (wf : Wf H) {i : ReqId} (h : .bad i ∈ H) (v : Response) :
    wire (H ++ [.resp i v]) = wire H ++ [.resp i v] := by
  rw [wire_snoc, wireEvent, methodIn_bad wf h, Response.onWire_of_ne (by decide)]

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
    (v.onWire method).status = v.status := by
  unfold Response.onWire; split <;> rfl

/-- A response that has a body on the wire is the response that the handler gave. -/
theorem Response.onWire_of_body {method : Bytes} {v : Response} (h : (v.onWire method).body ≠ []) :
    v.onWire method = v := by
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

/-! ## The contract on the wire -/

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section contract
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]

/-- The contract `C`, which is about what handlers answer, as a contract about the history on the
wire. A handler still gets `C.pre` and must return `C.post`: `post` here is what the server has
for the response that it sends. -/
def Contract.onWire (C : Contract GF) : Contract GF where
  inv H := iprop(∃ H', C.inv H' ∗ ⌜wire H' = H⌝)
  queued := C.queued
  pre := C.pre
  post i r v := iprop(∃ v', C.post i r v' ∗ ⌜v'.onWire r.method = v⌝)
  on_req H i r wf := by
    iintro ⟨%H', HC, %e⟩
    subst e
    have wf' : Wf (H' ++ [.req i r]) := (wf_wire _).1 (by rw [wire_snoc]; exact wf)
    imod C.on_req H' i r wf' $$ HC with ⟨HC, Hq⟩
    imodintro
    iframe Hq
    iexists H' ++ [.req i r]
    iframe HC
    ipureintro; exact wire_snoc _ _
  on_turn H i r wf hm ht := by
    iintro ⟨%H', HC, %e⟩ Hq
    subst e
    imod C.on_turn H' i r ((wf_wire _).1 wf) (mem_wire_req.1 hm) (inTurn_wire.1 ht) $$ HC Hq
      with ⟨HC, Hpre⟩
    imodintro
    iframe Hpre
    iexists H'
    iframe HC
    ipureintro; rfl
  on_resp H i r v wf hm := by
    iintro ⟨%H', HC, %e⟩ ⟨%v', Hpost, %ev⟩
    subst e ev
    have wfH : Wf H' := (wf_wire _).1 ((wf_snoc _ _).1 wf).1
    have hm' : .req i r ∈ H' := mem_wire_req.1 hm
    have wf' : Wf (H' ++ [.resp i v']) := (wf_wire _).1 (by rw [wire_resp wfH hm']; exact wf)
    imod C.on_resp H' i r v' wf' hm' $$ HC Hpost with HC
    imodintro
    iexists H' ++ [.resp i v']
    iframe HC
    ipureintro; exact wire_resp wfH hm' v'
  on_bad H i wf := by
    iintro ⟨%H', HC, %e⟩
    subst e
    have wf' : Wf (H' ++ [.bad i]) := (wf_wire _).1 (by rw [wire_snoc]; exact wf)
    imod C.on_bad H' i wf' $$ HC with HC
    imodintro
    iexists H' ++ [.bad i]
    iframe HC
    ipureintro; exact wire_snoc _ _
  on_refuse H i wf hm := by
    iintro ⟨%H', HC, %e⟩
    subst e
    have wfH : Wf H' := (wf_wire _).1 ((wf_snoc _ _).1 wf).1
    have hm' : .bad i ∈ H' := mem_wire_bad.1 hm
    have wf' : Wf (H' ++ [.resp i .badRequest]) :=
      (wf_wire _).1 (by rw [wire_refuse wfH hm']; exact wf)
    imod C.on_refuse H' i wf' hm' $$ HC with HC
    imodintro
    iexists H' ++ [.resp i .badRequest]
    iframe HC
    ipureintro; exact wire_refuse wfH hm' _

/-- What `httpInv C.onWire` holds of the history on the wire: it is `wire H` for a history `H` of
what handlers answered that `C` accepts. -/
theorem onWire_inv (C : Contract GF) (H : List Event) :
    C.onWire.inv H = iprop(∃ H', C.inv H' ∗ ⌜wire H' = H⌝) := rfl

theorem onWire_pre (C : Contract GF) : C.onWire.pre = C.pre := rfl

theorem onWire_queued (C : Contract GF) : C.onWire.queued = C.queued := rfl

/-- What a handler returns for its response is what the server needs for the response that it
sends. -/
theorem onWire_post (C : Contract GF) (i : ReqId) (r : Request) (v : Response) :
    C.post i r v ⊢ C.onWire.post i r (v.onWire r.method) := by
  show C.post i r v ⊢ iprop(∃ v', C.post i r v' ∗ ⌜v'.onWire r.method = v.onWire r.method⌝)
  iintro Hpost
  iexists v
  iframe Hpost
  ipureintro; rfl

/-- A server starts from the empty history. -/
theorem onWire_start (C : Contract GF) : C.inv [] ⊢ C.onWire.inv [] := by
  rw [onWire_inv]
  iintro HC
  iexists []
  iframe HC
  ipureintro; rfl

end contract

end Wandler
