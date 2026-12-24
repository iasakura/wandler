/-
What a handler may know about the requests before its own.

`Contract.ordered` adds to any application a record of the history, and gives each handler the part
of it that `on_turn` allows: every earlier request of the connection has its response. So a
client that sends requests without waiting still has them handled in order, and an application
can rely on it. It is also a check that `on_turn` says what it should.
-/
module

public import Perennial.Ghost.MonoList
public import Wandler.Framework.Contract

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-! ## Events as ghost state -/

def Request.repr' (r : Request) : (Bytes × Bytes) × (List (Bytes × Bytes) × Bytes) :=
  ((r.method, r.target), (r.fields.map fun f => (f.name, f.value), r.body))

theorem Request.repr'_inj {r r' : Request} (h : r.repr' = r'.repr') : r = r' := by
  have hf : Function.Injective fun f : Field => (f.name, f.value) := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl
  cases r; cases r'
  simp only [Request.repr', Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, h, rfl⟩ := h
  rw [(List.map_inj_right fun _ _ h => hf h).1 h]

def Event.repr' : Event → (w64 × Nat) × (Option (Option
    (((Bytes × Bytes) × (List (Bytes × Bytes) × Bytes)) ⊕ (Nat × Bytes))))
  | .req i r => ((i.conn, i.seq), some (some (.inl r.repr')))
  | .resp i v => ((i.conn, i.seq), some (some (.inr (v.status, v.body))))
  | .bad i => ((i.conn, i.seq), some none)
  | .junk i => ((i.conn, i.seq), none)

theorem Event.repr'_inj {e e' : Event} (h : e.repr' = e'.repr') : e = e' := by
  have hid : ∀ {i j : ReqId}, (i.conn, i.seq) = (j.conn, j.seq) → i = j := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  cases e with
  | req i r => cases e' with
    | req j r' =>
      rw [hid h1, Request.repr'_inj (Sum.inl.inj (Option.some.inj (Option.some.inj h2)))]
    | _ => simp [Event.repr'] at h2
  | resp i v => cases e' with
    | resp j v' =>
      have hv := Sum.inr.inj (Option.some.inj (Option.some.inj h2))
      cases v; cases v'; cases hv
      rw [hid h1]
    | _ => simp [Event.repr'] at h2
  | bad i => cases e' with
    | bad j => rw [hid h1]
    | _ => simp [Event.repr'] at h2
  | junk i => cases e' with
    | junk j => rw [hid h1]
    | _ => simp [Event.repr'] at h2

instance event_countable : Pos.Countable Event :=
  .ofInjective (fun e => Pos.Countable.encode e.repr') fun _ _ h =>
    Event.repr'_inj (Pos.encode_inj h)

/-! ## The record -/

section ordered
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]

/-- Every request before `i` on its connection has its response. This stays true, so it is
persistent. -/
def earlierDone (γ : GName) (i : ReqId) : IProp GF :=
  iprop(∃ H : List Event, monoListLbOwn γ H ∗ ⌜∀ k < i.seq, ∃ v, .resp ⟨i.conn, k⟩ v ∈ H⌝)

instance earlierDone_persistent (γ : GName) (i : ReqId) :
    Persistent (earlierDone (GF := GF) γ i) := by
  unfold earlierDone; infer_instance

/-- `C`, with a handler that also knows `earlierDone`. -/
def Contract.ordered (C : Contract GF) (γ : GName) : Contract GF where
  inv H := iprop(monoListAuthOwn γ 1 H ∗ C.inv H)
  queued := C.queued
  pre i r := iprop(earlierDone γ i ∗ C.pre i r)
  post := C.post
  on_req H i r wf := by
    iintro ⟨Hl, HC⟩
    imod C.on_req H i r wf $$ HC with ⟨HC, Hq⟩
    imod monoListAuthOwn_update_app [.req i r] $$ Hl with ⟨Hl, -⟩
    imodintro
    iframe Hl HC Hq
  on_turn H i r wf hr ht := by
    iintro ⟨Hl, HC⟩ Hq
    ihave #Hlb := monoListLbOwn_get γ 1 H $$ Hl
    imod C.on_turn H i r wf hr ht $$ HC Hq with ⟨HC, Hpre⟩
    imodintro
    iframe Hl HC Hpre
    unfold earlierDone
    iexists H
    iframe Hlb
    ipureintro; exact ((inTurn_iff wf i).1 ht).1
  on_resp H i r v wf hr := by
    iintro ⟨Hl, HC⟩ Hpost
    imod C.on_resp H i r v wf hr $$ HC Hpost with HC
    imod monoListAuthOwn_update_app [.resp i v] $$ Hl with ⟨Hl, -⟩
    imodintro
    iframe Hl HC
  on_bad H i wf := by
    iintro ⟨Hl, HC⟩
    imod C.on_bad H i wf $$ HC with HC
    imod monoListAuthOwn_update_app [.bad i] $$ Hl with ⟨Hl, -⟩
    imodintro
    iframe Hl HC
  on_refuse H i wf hb := by
    iintro ⟨Hl, HC⟩
    imod C.on_refuse H i wf hb $$ HC with HC
    imod monoListAuthOwn_update_app [.resp i .badRequest] $$ Hl with ⟨Hl, -⟩
    imodintro
    iframe Hl HC

end ordered

end Wandler
