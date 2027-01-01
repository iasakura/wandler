/-
What a handler may know about the requests before its own, on a server that speaks only HTTP/1.1.

`OrderedContract.withEarlierDone` adds to any application a record of the history, and gives each
handler the part of it that `on_turn` allows: every earlier request of the connection has its
response. So a client that sends requests without waiting still has them handled in order, and an
application can rely on it. It is also a check that `on_turn` says what it should.
-/
module

public import Perennial.Ghost.MonoList
public import Wandler.Framework.Contract
public import Wandler.Framework.Countable

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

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
def OrderedContract.withEarlierDone (C : OrderedContract GF) (γ : GName) : OrderedContract GF where
  inv H := iprop(monoListAuthOwn γ 1 H ∗ C.inv H)
  queued := C.queued
  pre i r := iprop(earlierDone γ i ∗ C.pre i r)
  post := C.post
  on_req H i r wf order := by
    iintro ⟨Hl, HC⟩
    imod C.on_req H i r wf order $$ HC with ⟨HC, Hq⟩
    imod monoListAuthOwn_update_app [.req i r] $$ Hl with ⟨Hl, -⟩
    imodintro
    iframe Hl HC Hq
  on_turn H i r wf order hr ht := by
    iintro ⟨Hl, HC⟩ Hq
    ihave #Hlb := monoListLbOwn_get γ 1 H $$ Hl
    imod C.on_turn H i r wf order hr ht $$ HC Hq with ⟨HC, Hpre⟩
    imodintro
    iframe Hl HC Hpre
    unfold earlierDone
    iexists H
    iframe Hlb
    ipureintro; exact ((inTurn_iff wf order i).1 ht).1
  on_resp H i r v wf order hr := by
    iintro ⟨Hl, HC⟩ Hpost
    imod C.on_resp H i r v wf order hr $$ HC Hpost with HC
    imod monoListAuthOwn_update_app [.resp i v] $$ Hl with ⟨Hl, -⟩
    imodintro
    iframe Hl HC
  on_bad H i why wf order := by
    iintro ⟨Hl, HC⟩
    imod C.on_bad H i why wf order $$ HC with HC
    imod monoListAuthOwn_update_app [.bad i why] $$ Hl with ⟨Hl, -⟩
    imodintro
    iframe Hl HC
  on_refuse H i why wf order hb := by
    iintro ⟨Hl, HC⟩
    imod C.on_refuse H i why wf order hb $$ HC with HC
    imod monoListAuthOwn_update_app [.resp i (.refusal why)] $$ Hl with ⟨Hl, -⟩
    imodintro
    iframe Hl HC

end ordered

end Wandler
