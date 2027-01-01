/-
The contract between the framework and an application on top of it: what each promises, and
what each gets.

An application picks a `Contract`: what it keeps true of the HTTP history (`inv`), what a
handler is given with a request (`pre`), and what it owes with a response (`post`). The
framework never looks inside. It promises to

* call the handler at most once for each request, with `pre`;
* send the response only after the handler has returned, with `post`;
* keep the history well-formed (`Wf`).

This much does not depend on the version of HTTP. A server that speaks only HTTP/1.1 also promises
to call the handler for the requests of a connection one after the other, in their order: each call
waits until the response to the request before it has left (`InTurn`). An application that relies
on this picks an `OrderedContract`. Every `Contract` is one (`Contract.toOrdered`).

A handler may also send its response in parts, before it has returned. An application that wants
this picks a `StreamContract`, which is about the history with the parts of responses (`streamOf`,
`Wandler/Http/Stream.lean`): it says what the handler needs to have to send a part. An
`OrderedContract` is a `StreamContract` whose handlers give the whole response at once
(`OrderedContract.toStream`).

So nothing about the application's state, or about linearizability, is said here. Those are
choices of `inv`: if `inv H` implies that `H` is linearizable, every history of the server is.

The theorem that `Serve` keeps these promises is stated in `Wandler/Spec/Serve.lean`.
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.Ghost.GhostMap
public import Wandler.Http.InOrder
public import Wandler.Http.Parts
public import Wandler.Net.Specs
public import Wandler.Code.github_com.iasakura.wandler
public import Wandler.GeneratedProof.github_com.iasakura.wandler

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-- The namespace of the framework's invariant. The updates of a `Contract` may open any other. -/
def httpN : Namespace := nroot.@"wandler.http"

section contract
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]

/-- The contract of an application with the framework, all that either sees of the other. It holds
for every version of HTTP: the updates learn that the history is well-formed, and nothing about the
order of the requests of a connection.

A request goes through two updates: `on_req` when its last byte is received, and `on_resp` when the
last byte of the response is sent, after the handler has returned. -/
structure Contract (GF : BundledGFunctors) [hG : HeapGS .hasLC GF] where
  /-- What the application keeps true of the history: its own invariant, which the framework
  holds inside its own. -/
  inv : List Event → IProp GF
  /-- What the handler is given with the request `i`. The only way to it is `on_req`. It is not
  persistent in general: a handler that was called twice for one request would need it twice. -/
  pre : ReqId → Request → IProp GF
  /-- What the handler must return with the response to `i`. -/
  post : ReqId → Request → Response → IProp GF
  /-- A request arrives. -/
  on_req : ∀ H i r, Wf (H ++ [.req i r]) →
    ⊢ inv H ={⊤ ∖ ↑httpN}=∗ inv (H ++ [.req i r]) ∗ pre i r
  /-- The handler's response leaves. -/
  on_resp : ∀ H i r v, Wf (H ++ [.resp i v]) → .req i r ∈ H →
    ⊢ inv H -∗ post i r v ={⊤ ∖ ↑httpN}=∗ inv (H ++ [.resp i v])
  /-- Bytes that the framework refuses arrive. The handler does not see them. -/
  on_bad : ∀ H i why, Wf (H ++ [.bad i why]) → ⊢ inv H ={⊤ ∖ ↑httpN}=∗ inv (H ++ [.bad i why])
  /-- The framework's own answer to them leaves. -/
  on_refuse : ∀ H i why, Wf (H ++ [.resp i (.refusal why)]) → .bad i why ∈ H →
    ⊢ inv H ={⊤ ∖ ↑httpN}=∗ inv (H ++ [.resp i (.refusal why)])

/-- A contract that may rely on the order of HTTP/1.1. Every update also learns that the history is
in order (`InOrder`), and there is a third update for a request between the other two: `on_turn`
when it is the oldest request of its connection without a response, just before the handler is
called. A client may send requests without waiting for the responses, so much can happen between
`on_req` and `on_turn`. The history does not change at `on_turn`, because the client cannot see
it. -/
structure OrderedContract (GF : BundledGFunctors) [hG : HeapGS .hasLC GF] where
  /-- What the application keeps true of the history: its own invariant, which the framework
  holds inside `httpInv`. -/
  inv : List Event → IProp GF
  /-- What the framework keeps for the request `i` from its arrival until its turn. It is not
  persistent in general: a handler that was called twice for one request would need it twice. -/
  queued : ReqId → Request → IProp GF
  /-- What the handler is given with the request `i`. The only way to it is `on_turn`. -/
  pre : ReqId → Request → IProp GF
  /-- What the handler must return with the response to `i`. -/
  post : ReqId → Request → Response → IProp GF
  /-- A request arrives. -/
  on_req : ∀ H i r, Wf (H ++ [.req i r]) → InOrder (H ++ [.req i r]) →
    ⊢ inv H ={⊤ ∖ ↑httpN}=∗ inv (H ++ [.req i r]) ∗ queued i r
  /-- Its turn comes: by `inTurn_iff`, `H` has a response to every earlier request of the
  connection, and none to this one. The handler is called next. -/
  on_turn : ∀ H i r, Wf H → InOrder H → .req i r ∈ H → InTurn H i →
    ⊢ inv H -∗ queued i r ={⊤ ∖ ↑httpN}=∗ inv H ∗ pre i r
  /-- The handler's response leaves. -/
  on_resp : ∀ H i r v, Wf (H ++ [.resp i v]) → InOrder (H ++ [.resp i v]) → .req i r ∈ H →
    ⊢ inv H -∗ post i r v ={⊤ ∖ ↑httpN}=∗ inv (H ++ [.resp i v])
  /-- Bytes that the framework refuses arrive. The handler does not see them. -/
  on_bad : ∀ H i why, Wf (H ++ [.bad i why]) → InOrder (H ++ [.bad i why]) →
    ⊢ inv H ={⊤ ∖ ↑httpN}=∗ inv (H ++ [.bad i why])
  /-- The framework's own answer to them leaves. -/
  on_refuse : ∀ H i why, Wf (H ++ [.resp i (.refusal why)]) →
    InOrder (H ++ [.resp i (.refusal why)]) → .bad i why ∈ H →
    ⊢ inv H ={⊤ ∖ ↑httpN}=∗ inv (H ++ [.resp i (.refusal why)])

/-- A contract for every version of HTTP is one for HTTP/1.1, which does not use the order. What
the handler is given is kept from the arrival of the request until its turn. -/
def Contract.toOrdered (C : Contract GF) : OrderedContract GF where
  inv := C.inv
  queued := C.pre
  pre := C.pre
  post := C.post
  on_req H i r wf _ := C.on_req H i r wf
  on_turn H i r _ _ _ _ := by
    iintro HC Hq
    imodintro
    iframe HC Hq
  on_resp H i r v wf _ hr := C.on_resp H i r v wf hr
  on_bad H i why wf _ := C.on_bad H i why wf
  on_refuse H i why wf _ hb := C.on_refuse H i why wf hb

/-- A contract for handlers that may send a response in parts. It is an `OrderedContract` about the
history with parts: `inv` is given `stream`, the history with the parts of responses that have left,
and `wholeOf stream` is the history of whole messages.

While the handler runs, it has given a beginning of its response: the head, and the first bytes of
the content. `progress i r response ended` is what it has for that. With it the parts leave, each
with an `on_part`, and the handler keeps it, to go on with the response. At the end it gives
`progress` with `ended`, which takes the place of `post`. -/
structure StreamContract (GF : BundledGFunctors) [hG : HeapGS .hasLC GF] where
  /-- What the application keeps true of the history with parts. -/
  inv : List StreamEvent → IProp GF
  queued : ReqId → Request → IProp GF
  pre : ReqId → Request → IProp GF
  /-- What the handler must have to send `response`, the response to `i` as far as the handler has
  given it. If `ended`, this is the whole response. -/
  progress : ReqId → Request → (response : Response) → (ended : Bool) → IProp GF
  /-- A request arrives. -/
  on_req : ∀ stream i r, Wf (wholeOf stream ++ [.req i r]) →
    InOrder (wholeOf stream ++ [.req i r]) →
    ⊢ inv stream ={⊤ ∖ ↑httpN}=∗ inv (stream ++ [.whole (.req i r)]) ∗ queued i r
  /-- Its turn comes, and the handler is called next. -/
  on_turn : ∀ stream i r, Wf (wholeOf stream) → InOrder (wholeOf stream) →
    .req i r ∈ wholeOf stream → InTurn (wholeOf stream) i →
    ⊢ inv stream -∗ queued i r ={⊤ ∖ ↑httpN}=∗ inv stream ∗ pre i r
  /-- A part leaves of the response that the handler has given so far. The response is not complete,
  but it could be: no earlier request of the connection waits for one. -/
  on_part : ∀ stream i r response ended part, Wf (wholeOf stream ++ [.resp i response]) →
    InOrder (wholeOf stream ++ [.resp i response]) → .req i r ∈ wholeOf stream →
    NextPart stream i response part →
    ⊢ inv stream -∗ progress i r response ended ={⊤ ∖ ↑httpN}=∗
      inv (stream ++ [part]) ∗ progress i r response ended
  /-- All parts have left, and the response is complete. -/
  on_resp : ∀ stream i r response, Wf (wholeOf stream ++ [.resp i response]) →
    InOrder (wholeOf stream ++ [.resp i response]) → .req i r ∈ wholeOf stream →
    AllLeft stream i response →
    ⊢ inv stream -∗ progress i r response true ={⊤ ∖ ↑httpN}=∗
      inv (stream ++ [.whole (.resp i response)])
  /-- Bytes that the framework refuses arrive. The handler does not see them. -/
  on_bad : ∀ stream i why, Wf (wholeOf stream ++ [.bad i why]) →
    InOrder (wholeOf stream ++ [.bad i why]) →
    ⊢ inv stream ={⊤ ∖ ↑httpN}=∗ inv (stream ++ [.whole (.bad i why)])
  /-- A part leaves of the framework's own answer to them. -/
  on_refuse_part : ∀ stream i why part, Wf (wholeOf stream ++ [.resp i (.refusal why)]) →
    InOrder (wholeOf stream ++ [.resp i (.refusal why)]) → .bad i why ∈ wholeOf stream →
    NextPart stream i (.refusal why) part →
    ⊢ inv stream ={⊤ ∖ ↑httpN}=∗ inv (stream ++ [part])
  /-- This answer is complete. -/
  on_refuse : ∀ stream i why, Wf (wholeOf stream ++ [.resp i (.refusal why)]) →
    InOrder (wholeOf stream ++ [.resp i (.refusal why)]) → .bad i why ∈ wholeOf stream →
    AllLeft stream i (.refusal why) →
    ⊢ inv stream ={⊤ ∖ ↑httpN}=∗ inv (stream ++ [.whole (.resp i (.refusal why))])

/-- `C.inv H` can hold: no `fact` that can be had from it is false. So `H` has every property
that `C.inv` gives to a history, although the history of the server may never be `H`. -/
def OrderedContract.Possible (C : OrderedContract GF) (H : List Event) : Prop :=
  ∀ fact : Prop, (⊢ C.inv H ={⊤ ∖ ↑httpN, ∅}=∗ ⌜fact⌝) → fact

/-- Whoever can take the invariant to the history `H` knows that `C.inv H` can hold. Nothing is
given up to know it. -/
theorem OrderedContract.possible_of_update (C : OrderedContract GF) {H : List Event} {P : IProp GF}
    (update : ⊢ P ={⊤ ∖ ↑httpN}=∗ C.inv H) :
    ⊢ P ={⊤ ∖ ↑httpN}=∗ P ∗ ⌜C.Possible H⌝ := by
  by_cases possible : C.Possible H
  · iintro HP
    imodintro
    iframe HP
    ipureintro; exact possible
  · -- a false fact would follow
    unfold OrderedContract.Possible at possible
    obtain ⟨fact, possible⟩ := Classical.not_forall.1 possible
    obtain ⟨follows, false⟩ := Classical.not_imp.1 possible
    iintro HP
    imod update $$ HP with HC
    imod follows $$ HC with %fact
    exact absurd fact false

theorem wholeOf_snoc_whole (stream : List StreamEvent) (event : Event) :
    wholeOf (stream ++ [.whole event]) = wholeOf stream ++ [event] := by
  simp [wholeOf]

/-- A contract for handlers that give the whole response when they return. They do not send parts,
but the network cuts a response into parts. About these it says: whatever has left of a response is
the beginning of one that the application would have accepted at that moment
(`PartsFit C.Possible`). -/
def OrderedContract.toStream (C : OrderedContract GF) : StreamContract GF where
  inv stream := iprop(C.inv (wholeOf stream) ∗ ⌜PartsFit C.Possible stream⌝)
  queued := C.queued
  pre := C.pre
  progress i r response ended := iprop(⌜ended = true⌝ ∗ C.post i r response)
  on_req stream i r wf order := by
    iintro ⟨HC, %fits⟩
    imod C.on_req _ i r wf order $$ HC with ⟨HC, Hq⟩
    imodintro
    rw [wholeOf_snoc_whole]
    iframe HC Hq
    ipureintro; exact (partsFit_snoc _ _).2 ⟨fits, trivial⟩
  on_turn stream i r wf order arrived turn := by
    iintro ⟨HC, %fits⟩ Hq
    imod C.on_turn _ i r wf order arrived turn $$ HC Hq with ⟨HC, Hpre⟩
    imodintro
    iframe HC Hpre
    ipureintro; exact fits
  on_part stream i r response ended part wf order arrived next := by
    iintro ⟨HC, %fits⟩ ⟨%whole, Hpost⟩
    have update : ⊢ iprop(C.inv (wholeOf stream) ∗ C.post i r response) ={⊤ ∖ ↑httpN}=∗
        C.inv (wholeOf stream ++ [.resp i response]) := by
      iintro ⟨HC, Hpost⟩
      iapply C.on_resp _ i r response wf order arrived $$ HC Hpost
    imod C.possible_of_update update $$ [HC Hpost] with ⟨⟨HC, Hpost⟩, %possible⟩
    · iframe HC Hpost
    imodintro
    rw [next.wholeOf_snoc]
    iframe HC Hpost
    ipureintro; exact ⟨(partsFit_snoc _ _).2 ⟨fits, next.fits possible⟩, whole⟩
  on_resp stream i r response wf order arrived _ := by
    iintro ⟨HC, %fits⟩ ⟨-, Hpost⟩
    imod C.on_resp _ i r response wf order arrived $$ HC Hpost with HC
    imodintro
    rw [wholeOf_snoc_whole]
    iframe HC
    ipureintro; exact (partsFit_snoc _ _).2 ⟨fits, trivial⟩
  on_bad stream i why wf order := by
    iintro ⟨HC, %fits⟩
    imod C.on_bad _ i why wf order $$ HC with HC
    imodintro
    rw [wholeOf_snoc_whole]
    iframe HC
    ipureintro; exact (partsFit_snoc _ _).2 ⟨fits, trivial⟩
  on_refuse_part stream i why part wf order arrived next := by
    iintro ⟨HC, %fits⟩
    imod C.possible_of_update (C.on_refuse _ i why wf order arrived) $$ HC with ⟨HC, %possible⟩
    imodintro
    rw [next.wholeOf_snoc]
    iframe HC
    ipureintro; exact (partsFit_snoc _ _).2 ⟨fits, next.fits possible⟩
  on_refuse stream i why wf order arrived _ := by
    iintro ⟨HC, %fits⟩
    imod C.on_refuse _ i why wf order arrived $$ HC with HC
    imodintro
    rw [wholeOf_snoc_whole]
    iframe HC
    ipureintro; exact (partsFit_snoc _ _).2 ⟨fits, trivial⟩

theorem OrderedContract.toStream_inv (C : OrderedContract GF) (stream : List StreamEvent) :
    C.toStream.inv stream = iprop(C.inv (wholeOf stream) ∗ ⌜PartsFit C.Possible stream⌝) := rfl

theorem OrderedContract.toStream_progress (C : OrderedContract GF) (i : ReqId) (r : Request)
    (response : Response) (ended : Bool) :
    C.toStream.progress i r response ended = iprop(⌜ended = true⌝ ∗ C.post i r response) := rfl

theorem Contract.toOrdered_inv (C : Contract GF) : C.toOrdered.inv = C.inv := rfl

theorem Contract.toOrdered_pre (C : Contract GF) : C.toOrdered.pre = C.pre := rfl

theorem Contract.toOrdered_post (C : Contract GF) : C.toOrdered.post = C.post := rfl

/-- `M` has the bytes received and sent on every connection of `h`. -/
def Tracks (M : GMap Conn (Bytes × Bytes)) (h : List NetEvent) : Prop :=
  ∀ c, (Fresh h c ∧ M.lookup c = none) ∨
    (¬ Fresh h c ∧ M.lookup c = some (received c h, sent c h))

/-- The bytes received on `c` are `rs`, those sent are `ss`, and only the owner of this can
change either. The goroutine that serves `c` owns it. -/
def ownConn (γ : GName) (c : Conn) (rs ss : Bytes) : IProp GF := c ↪[γ] (rs, ss)

/-- What the invariant holds: the history is well-formed, the application accepts it, and
every connection has an owner. The history is that of a server with the limits `limits`. -/
def httpState (limits : Limits) (γ : GName) (C : StreamContract GF) : IProp GF :=
  iprop(∃ (h : List NetEvent) (M : GMap Conn (Bytes × Bytes)),
    tcpHist h ∗ ghostMapAuth γ 1 M ∗ ⌜Tracks M h⌝ ∗ ⌜Wf (httpOf limits h)⌝ ∗
      C.inv (streamOf limits h))

def httpInvAt (limits : Limits) (γ : GName) (C : StreamContract GF) : IProp GF :=
  inv httpN (httpState limits γ C)

/-- The framework's invariant, for a server with the limits `limits` whose handlers may send
responses in parts. -/
def streamInv (limits : Limits) (C : StreamContract GF) : IProp GF :=
  iprop(∃ γ, httpInvAt limits γ C)

/-- The framework's invariant, for handlers that give the whole response when they return. -/
def httpInv (limits : Limits) (C : OrderedContract GF) : IProp GF := streamInv limits C.toStream

instance httpInvAt_persistent (limits : Limits) (γ : GName) (C : StreamContract GF) :
    Persistent (httpInvAt limits γ C) := by
  unfold httpInvAt; infer_instance

instance streamInv_persistent (limits : Limits) (C : StreamContract GF) :
    Persistent (streamInv limits C) := by
  unfold streamInv; infer_instance

instance httpInv_persistent (limits : Limits) (C : OrderedContract GF) :
    Persistent (httpInv limits C) := by
  unfold httpInv; infer_instance

/-- A server starts from the empty history. -/
theorem streamInv_alloc (limits : Limits) (C : StreamContract GF) :
    ⊢ tcpHist (GF := GF) [] -∗ C.inv [] ={⊤}=∗ streamInv limits C := by
  iintro Hh HC
  imod ghost_map_alloc_empty (GF := GF) (K := Conn) (V := Bytes × Bytes) with ⟨%γ, HM⟩
  unfold streamInv
  iexists γ
  unfold httpInvAt httpState
  iapply inv_alloc
  inext
  iexists [], ∅
  iframe Hh HM
  isplitr
  · ipureintro
    exact fun c => .inl ⟨by simp [Fresh], rfl⟩
  isplitr
  · ipureintro; exact wf_nil
  · rw [show streamOf limits [] = [] from rfl]
    iexact HC

/-- A server starts from the empty history. -/
theorem httpInv_alloc (limits : Limits) (C : OrderedContract GF) :
    ⊢ tcpHist (GF := GF) [] -∗ C.inv [] ={⊤}=∗ httpInv limits C := by
  iintro Hh HC
  unfold httpInv
  iapply streamInv_alloc limits C.toStream $$ Hh
  rw [OrderedContract.toStream_inv, show wholeOf [] = [] from rfl]
  iframe HC
  ipureintro; exact partsFit_nil

/-- What the invariant is for. `tcpHalf (extGlobalGS tcpExt) h` on the left is the network's own
record: at any moment of any run, the history `h` is well-formed and has every property `Good`
that can be had from the application's `inv`, with the invariants of the application open if need
be. `Good` is about the history with the parts of responses. This is the form that an adequacy
theorem uses. -/
theorem streamInv_good (limits : Limits) (C : StreamContract GF) (Good : List StreamEvent → Prop)
    (E : CoPset) (h : List NetEvent) :
    ⊢ streamInv limits C -∗
      (▷ C.inv (streamOf limits h) ={⊤ ∖ ↑httpN, E}=∗ ⌜Good (streamOf limits h)⌝) -∗
      tcpHalf (extGlobalGS tcpExt) h ={⊤, E}=∗
        ⌜Wf (httpOf limits h) ∧ Good (streamOf limits h)⌝ := by
  unfold streamInv httpInvAt httpState
  iintro ⟨%γ, #Hinv⟩ Hgood Hnet
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h', %M, >Hh, -, -, >%Hwf, HC⟩, -⟩
  icases tcpHalf_agree _ _ _ $$ Hnet Hh with %Heq
  subst Heq
  imod Hgood $$ HC with %Hgood
  imodintro
  ipureintro
  exact ⟨Hwf, Hgood⟩

/-- `streamInv_good`, for handlers that give the whole response when they return. `Good` is about
the history of whole messages, and can be had from `C.inv`. And the parts of responses are right
(`PartsFit`): each belongs to a response with which the history had every property that can be had
from `C.inv`. -/
theorem httpInv_good_parts (limits : Limits) (C : OrderedContract GF) (Good : List Event → Prop)
    (E : CoPset) (h : List NetEvent) :
    ⊢ httpInv limits C -∗
      (▷ C.inv (httpOf limits h) ={⊤ ∖ ↑httpN, E}=∗ ⌜Good (httpOf limits h)⌝) -∗
      tcpHalf (extGlobalGS tcpExt) h ={⊤, E}=∗
        ⌜(Wf (httpOf limits h) ∧ Good (httpOf limits h)) ∧
          PartsFit C.Possible (streamOf limits h)⌝ := by
  unfold httpInv
  iintro #Hinv Hgood Hnet
  imod streamInv_good limits C.toStream
    (fun stream => Good (wholeOf stream) ∧ PartsFit C.Possible stream) E h
    $$ Hinv [Hgood] Hnet with %both
  · rw [OrderedContract.toStream_inv, wholeOf_streamOf]
    iintro ⟨HC, >%fits⟩
    imod Hgood $$ HC with %Hgood
    imodintro
    ipureintro; exact ⟨Hgood, fits⟩
  imodintro
  ipureintro
  rw [wholeOf_streamOf] at both
  exact ⟨⟨both.1, both.2.1⟩, both.2.2⟩

/-- `httpInv_good_parts`, for the history of whole messages. -/
theorem httpInv_good (limits : Limits) (C : OrderedContract GF) (Good : List Event → Prop)
    (E : CoPset) (h : List NetEvent) :
    ⊢ httpInv limits C -∗
      (▷ C.inv (httpOf limits h) ={⊤ ∖ ↑httpN, E}=∗ ⌜Good (httpOf limits h)⌝) -∗
      tcpHalf (extGlobalGS tcpExt) h ={⊤, E}=∗ ⌜Wf (httpOf limits h) ∧ Good (httpOf limits h)⌝ := by
  iintro #Hinv Hgood Hnet
  imod httpInv_good_parts limits C Good E h $$ Hinv Hgood Hnet with %both
  imodintro
  ipureintro; exact both.1

/-- When `inv` alone implies the property. -/
theorem httpInv_good_of_inv (limits : Limits) (C : OrderedContract GF) (Good : List Event → Prop)
    (hgood : ∀ H, C.inv H ⊢ ⌜Good H⌝) (h : List NetEvent) :
    ⊢ httpInv limits C -∗ tcpHalf (extGlobalGS tcpExt) h ={⊤, ⊤ ∖ ↑httpN}=∗
      ⌜Wf (httpOf limits h) ∧ Good (httpOf limits h)⌝ := by
  iintro #Hinv Hnet
  iapply httpInv_good limits C Good _ h $$ Hinv [] Hnet
  iintro HC
  ihave Hgood : iprop(▷ ⌜Good (httpOf limits h)⌝) $$ [HC]
  · inext
    iapply hgood $$ HC
  imod Hgood with %Hgood
  imodintro
  ipureintro; exact Hgood

end contract

/-! ## Handlers -/

section handler
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

open github_com.iasakura (wandler.Field wandler.Request wandler.ResponseWriter)

def Field.toGo (f : Field) : wandler.Field := wandler.Field.mk f.name f.value

/-- `p` points to the request `r`. The address of the client is not in `r`, which is a function of
the bytes received. It may be any string. -/
def ownRequest (p : Loc) (r : Request) : IProp GF :=
  iprop(∃ (fields : GoSlice) (addr : GoString),
    p ↦ wandler.Request.mk r.method r.target fields r.body r.proto addr ∗
    fields ↦* r.fields.map Field.toGo)

/-- The writer at `p` has the body `bs`. It is in two parts: the string of the first `Write`, and the
bytes of the others. -/
def ownBody (p : Loc) (bs : Bytes) : IProp GF :=
  iprop(∃ (first : GoString) (body : GoSlice) (more : Bytes),
    "HfirstAt" ∷ structFieldRef wandler.ResponseWriter go!"first" p ↦ first ∗
    "HbodyAt" ∷ structFieldRef wandler.ResponseWriter go!"body" p ↦ body ∗
    "Hmore" ∷ body ↦* more ∗
    "HbodyCap" ∷ ownSliceCap w8 body (DFrac.own 1) ∗
    "%Hparts" ∷ ⌜bs = first ++ more⌝)

/-- `p` points to a writer that holds the response `v`. `flushed` says whether the handler has
called `Flush`: then it may add bytes to the body, but not fields. The writer has more fields, which
say where `Flush` sends to and whether something has left. They are the server's. -/
def ownWriterAfter (flushed : Bool) (p : Loc) (v : Response) : IProp GF :=
  iprop(∃ fields : GoSlice,
    "Hstatus" ∷ structFieldRef wandler.ResponseWriter go!"status" p ↦ W64 v.status ∗
    "HfieldsAt" ∷ structFieldRef wandler.ResponseWriter go!"fields" p ↦ fields ∗
    "Hbody" ∷ ownBody p v.body ∗
    "Hflushed" ∷ structFieldRef wandler.ResponseWriter go!"flushed" p ↦ flushed ∗
    "Hfields" ∷ fields ↦* v.fields.map Field.toGo ∗
    "HfieldsCap" ∷ ownSliceCap wandler.Field fields (DFrac.own 1))

/-- `p` points to a writer that holds the response `v`. The owner may add fields and bytes to it. -/
def ownWriter (p : Loc) (v : Response) : IProp GF := ownWriterAfter false p v

/-- What a writer holds when the handler is called. -/
def Response.initial : Response := { status := 200, body := [] }

/-- `h.ServeHTTP` answers any request: given `pre` with the request, it returns `post` with the
response. For the handlers of a contract `C` these are `C.pre` and `C.post`. The handler gets the
request for good. Other handlers run at the same time, so what they share must come from invariants
or locks. -/
def isHandler (pre : ReqId → Request → IProp GF) (post : ReqId → Request → Response → IProp GF)
    (h : GoInterfaceOk) : IProp GF :=
  iprop(□ ∀ (w : Loc) (p : Loc) (i : ReqId) (r : Request),
    {{ ownRequest p r ∗ ownWriter w .initial ∗ pre i r }}
      (App (App (Val #(methods h.ty go!"ServeHTTP" h.v)) (Val #w)) (Val #p))
    {{ (v : Response), RET #(); ownWriter w v ∗ ⌜v.Valid⌝ ∗ post i r v }})

instance isHandler_persistent (pre : ReqId → Request → IProp GF)
    (post : ReqId → Request → Response → IProp GF) (h : GoInterfaceOk) :
    Persistent (isHandler pre post h) := by
  unfold isHandler; infer_instance

/-! ### Handlers that send their response in parts -/

/-- `w` is the writer of a response that may be sent in parts, and the handler has given `response`
so far. `flushed` says whether it has called `Flush`. If it has, the server may have taken the first
bytes of the body, and the writer holds the rest. What the server needs to go on is `taken`, which
the server chooses: it depends on the status, the fields and the bytes that `Flush` has taken. -/
def ownStreamWriter (taken : Option Response → IProp GF) (flushed : Bool) (w : Loc)
    (response : Response) : IProp GF :=
  iprop(∃ before rest : Bytes, ⌜response.body = before ++ rest⌝ ∗
    ownWriterAfter flushed w { response with body := rest } ∗
    (if flushed then taken (some { response with body := before })
      else iprop(⌜before = []⌝ ∗ taken none)))

/-- What `w.Flush()` does for the handler of the request `i`. The handler shows that it may give the
response that it has written so far, `response`, and can go on with it. If the client is gone,
`Flush` returns false, and the handler gets `lost`, which the server chooses. It is enough to
return. -/
def canFlush (progress : ReqId → Request → Response → Bool → IProp GF) (i : ReqId) (r : Request)
    (taken : Option Response → IProp GF) (lost : IProp GF) (w : Loc) : IProp GF :=
  iprop(□ ∀ (response : Response) (flushed ended : Bool),
    {{ ownStreamWriter taken flushed w response ∗ ⌜response.Valid⌝ ∗
        progress i r response ended }}
      (App (Val (w @!! go.GoType.PointerType wandler.ResponseWriter.ty @!! go!"Flush")) (Val #()))
    {{ (ok : Bool), RET #ok;
        if ok then ownStreamWriter taken true w response ∗ progress i r response ended else lost }})

/-- `isHandler`, for handlers that may call `Flush`. `progress i r response ended` is what the
handler must have to give `response` to the request `i`, as far as it is known. If `ended`, this is
the whole response. When `h.ServeHTTP` returns, it has given the whole response, or the client is
gone. Each call gets a share of `R`, which stands for something that the handlers use, and gives it
back. -/
def isStreamHandler (R : Qp → IProp GF) (pre : ReqId → Request → IProp GF)
    (progress : ReqId → Request → Response → Bool → IProp GF) (h : GoInterfaceOk) : IProp GF :=
  iprop(□ ∀ (w : Loc) (p : Loc) (i : ReqId) (r : Request) (q : Qp)
      (taken : Option Response → IProp GF) (lost : IProp GF),
    {{ ownRequest p r ∗ ownStreamWriter taken false w .initial ∗
        canFlush progress i r taken lost w ∗ pre i r ∗ R q }}
      (App (App (Val #(methods h.ty go!"ServeHTTP" h.v)) (Val #w)) (Val #p))
    {{ RET #();
        ((∃ (response : Response) (flushed : Bool), ownStreamWriter taken flushed w response ∗
            ⌜response.Valid⌝ ∗ progress i r response true) ∨ lost) ∗ R q }})

instance canFlush_persistent (progress : ReqId → Request → Response → Bool → IProp GF) (i : ReqId)
    (r : Request) (taken : Option Response → IProp GF) (lost : IProp GF) (w : Loc) :
    Persistent (canFlush progress i r taken lost w) := by
  unfold canFlush; infer_instance

instance isStreamHandler_persistent (R : Qp → IProp GF) (pre : ReqId → Request → IProp GF)
    (progress : ReqId → Request → Response → Bool → IProp GF) (h : GoInterfaceOk) :
    Persistent (isStreamHandler R pre progress h) := by
  unfold isStreamHandler; infer_instance

end handler

end Wandler
