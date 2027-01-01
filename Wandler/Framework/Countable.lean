/-
Requests, responses and events can be the values of ghost state, which needs countable types.
-/
module

public import Perennial.Proof.ProofPrelude
public import Wandler.Http.Stream
public import Wandler.Net.Specs

@[expose] public section

noncomputable section

namespace Wandler

open Perennial

instance reqId_countable : Pos.Countable ReqId :=
  .ofInjective (fun i => Pos.Countable.encode (i.conn, i.seq)) fun i j h => by
    have h := Pos.encode_inj h
    cases i; cases j; cases h; rfl

instance field_countable : Pos.Countable Field :=
  .ofInjective (fun f => Pos.Countable.encode (f.name, f.value)) fun f g h => by
    have h := Pos.encode_inj h
    cases f; cases g; cases h; rfl

instance request_countable : Pos.Countable Request :=
  .ofInjective (fun r => Pos.Countable.encode ((r.method, r.target), (r.fields, (r.body, r.proto))))
    fun r s h => by
      have h := Pos.encode_inj h
      cases r; cases s; cases h; rfl

instance response_countable : Pos.Countable Response :=
  .ofInjective (fun v => Pos.Countable.encode (v.status, (v.fields, v.body))) fun v w h => by
    have h := Pos.encode_inj h
    cases v; cases w; cases h; rfl

instance refusal_countable : Pos.Countable Refusal :=
  .ofInjective (fun why => Pos.Countable.encode why.ctorIdx) fun why why' h => by
    have h := Pos.encode_inj h
    cases why <;> cases why' <;> first | rfl | cases h

/-- An event as its request id and what happened, in types that are known to be countable. -/
def Event.code : Event → ReqId × Option (Refusal ⊕ (Request ⊕ Response))
  | .req i r => (i, some (.inr (.inl r)))
  | .resp i v => (i, some (.inr (.inr v)))
  | .bad i why => (i, some (.inl why))
  | .junk i => (i, none)

instance event_countable : Pos.Countable Event :=
  .ofInjective (fun e => Pos.Countable.encode e.code) fun e e' h => by
    have h := Pos.encode_inj h
    cases e <;> cases e' <;> simp_all [Event.code]

/-- The same for an event of the history with the parts of responses. -/
def StreamEvent.code : StreamEvent → Event ⊕ (ReqId × ((Nat × List Field) ⊕ Bytes))
  | .whole event => .inl event
  | .head i ⟨status, fields⟩ => .inr (i, .inl (status, fields))
  | .data i content => .inr (i, .inr content)

instance streamEvent_countable : Pos.Countable StreamEvent :=
  .ofInjective (fun e => Pos.Countable.encode e.code) fun e e' h => by
    have h := Pos.encode_inj h
    have same {head head' : ResponseHead} (status : head.status = head'.status)
        (fields : head.fields = head'.fields) : head = head' := by
      cases head; cases head'; cases status; cases fields; rfl
    cases e <;> cases e' <;> simp_all [StreamEvent.code]
    exact same h.2.1 h.2.2

end Wandler
