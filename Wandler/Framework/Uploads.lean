/-
The contract and the invariant of a server that reads bodies while they arrive.

`StreamContract` (`Wandler/Framework/Contract.lean`) is for handlers that are called when the whole
request has arrived. `UploadContract` is for handlers that are called when its head has. It is about
the history with arriving requests (`uploadsOf`, `Wandler/Http/Uploads.lean`). For a request that
the handler reads to its end, it says what `StreamContract` says: the handler gets `pre` with the
end of the body, and owes `progress`. What is new is for a handler that answers before that: it owes
`early`.

`uploadInv` is the framework's invariant, and `uploadInv_good` is what it is for.
-/
module

public import Wandler.Framework.Contract
public import Wandler.Http.UploadsSteps

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section contract
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]

/-- A contract for handlers that read the body of a request while it arrives. `inv` is given
`uploads`, the history with arriving requests, and `streamIn uploads` is the history with the parts
of the responses to complete requests. The fields before `early` are those of `StreamContract`, for
requests that are complete. -/
structure UploadContract (GF : BundledGFunctors) [hG : HeapGS .hasLC GF] where
  /-- What the application keeps true of the history. -/
  inv : List UploadEvent → IProp GF
  queued : ReqId → Request → IProp GF
  /-- What the handler is given when it has read the whole body of the request. -/
  pre : ReqId → Request → IProp GF
  /-- What the handler must have to send `response`, as far as it has given it, if it has read the
  whole body. If `ended`, this is the whole response. -/
  progress : ReqId → Request → (response : Response) → (ended : Bool) → IProp GF
  /-- What the handler must have to give `response` if it has not read the whole body. `seen` is
  the request as far as the handler has read it. The handler gives the whole response. -/
  early : ReqId → (seen : Request) → (response : Response) → IProp GF
  /-- A request is complete. -/
  on_req : ∀ uploads i r, Wf (wholeOf (streamIn uploads) ++ [.req i r]) →
    InOrder (wholeOf (streamIn uploads) ++ [.req i r]) →
    ⊢ inv uploads ={⊤ ∖ ↑httpN}=∗ inv (uploads ++ [.stream (.whole (.req i r))]) ∗ queued i r
  /-- The handler has read all of it. -/
  on_turn : ∀ uploads i r, Wf (wholeOf (streamIn uploads)) →
    InOrder (wholeOf (streamIn uploads)) → .req i r ∈ wholeOf (streamIn uploads) →
    InTurn (wholeOf (streamIn uploads)) i →
    ⊢ inv uploads -∗ queued i r ={⊤ ∖ ↑httpN}=∗ inv uploads ∗ pre i r
  /-- A part of the response leaves. -/
  on_part : ∀ uploads i r response ended part,
    Wf (wholeOf (streamIn uploads) ++ [.resp i response]) →
    InOrder (wholeOf (streamIn uploads) ++ [.resp i response]) →
    .req i r ∈ wholeOf (streamIn uploads) → NextPart (streamIn uploads) i response part →
    ⊢ inv uploads -∗ progress i r response ended ={⊤ ∖ ↑httpN}=∗
      inv (uploads ++ [.stream part]) ∗ progress i r response ended
  /-- The response is complete. -/
  on_resp : ∀ uploads i r response, Wf (wholeOf (streamIn uploads) ++ [.resp i response]) →
    InOrder (wholeOf (streamIn uploads) ++ [.resp i response]) →
    .req i r ∈ wholeOf (streamIn uploads) → AllLeft (streamIn uploads) i response →
    ⊢ inv uploads -∗ progress i r response true ={⊤ ∖ ↑httpN}=∗
      inv (uploads ++ [.stream (.whole (.resp i response))])
  /-- Bytes that the framework refuses arrive, also in the body of a request that the handler is
  reading. -/
  on_bad : ∀ uploads i why, Wf (wholeOf (streamIn uploads) ++ [.bad i why]) →
    InOrder (wholeOf (streamIn uploads) ++ [.bad i why]) →
    ⊢ inv uploads ={⊤ ∖ ↑httpN}=∗ inv (uploads ++ [.stream (.whole (.bad i why))])
  /-- A part leaves of the framework's own answer to them. -/
  on_refuse_part : ∀ uploads i why part,
    Wf (wholeOf (streamIn uploads) ++ [.resp i (.refusal why)]) →
    InOrder (wholeOf (streamIn uploads) ++ [.resp i (.refusal why)]) →
    .bad i why ∈ wholeOf (streamIn uploads) → NextPart (streamIn uploads) i (.refusal why) part →
    ⊢ inv uploads ={⊤ ∖ ↑httpN}=∗ inv (uploads ++ [.stream part])
  /-- This answer is complete. -/
  on_refuse : ∀ uploads i why, Wf (wholeOf (streamIn uploads) ++ [.resp i (.refusal why)]) →
    InOrder (wholeOf (streamIn uploads) ++ [.resp i (.refusal why)]) →
    .bad i why ∈ wholeOf (streamIn uploads) → AllLeft (streamIn uploads) i (.refusal why) →
    ⊢ inv uploads ={⊤ ∖ ↑httpN}=∗ inv (uploads ++ [.stream (.whole (.resp i (.refusal why)))])
  /-- Bytes of the request `i` arrive, and it is not complete. `r` is what has arrived so far: what
  had arrived before is the beginning of it. -/
  on_arriving : ∀ uploads i r, ¬ Arrived (wholeOf (streamIn uploads)) i →
    (∀ before, arrivedIn uploads i = some before → before.Begins r) →
    ⊢ inv uploads ={⊤ ∖ ↑httpN}=∗ inv (uploads ++ [.arriving i r])
  /-- A part of an early answer leaves. `r` is what has arrived of the request, and the handler has
  read `seen`, the beginning of it. `left` is what has left of the answer so far. -/
  on_early : ∀ uploads i seen r response left, ¬ Arrived (wholeOf (streamIn uploads)) i →
    arrivedIn uploads i = some r → seen.Begins r → left.LeftOf response →
    ⊢ inv uploads -∗ early i seen response ={⊤ ∖ ↑httpN}=∗
      inv (uploads ++ [.early i left]) ∗ (⌜left.ended = true⌝ ∨ early i seen response)
  /-- The handler has answered before it had read all of the request, but all of it had arrived. Then
  the answer is the response to a complete request. -/
  on_decided : ∀ uploads i seen r response, Wf (wholeOf (streamIn uploads)) →
    InOrder (wholeOf (streamIn uploads)) → .req i r ∈ wholeOf (streamIn uploads) →
    InTurn (wholeOf (streamIn uploads)) i → seen.Begins r →
    ⊢ inv uploads -∗ queued i r -∗ early i seen response ={⊤ ∖ ↑httpN}=∗
      inv uploads ∗ progress i r response true

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx in
theorem streamIn_more (uploads : List UploadEvent) (new : List StreamEvent) :
    streamIn (uploads ++ new.map .stream) = streamIn uploads ++ new := by
  rw [streamIn_append, streamIn_stream]

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx in
theorem stream_next (uploads : List UploadEvent) (new : List StreamEvent) (event : StreamEvent) :
    uploads ++ (new ++ [event]).map .stream = uploads ++ new.map .stream ++ [.stream event] := by
  rw [List.map_append, List.map_singleton, List.append_assoc]

/-- What `C` says of complete requests, when the history is `uploads`. Its invariant is that of `C`
after more events that are not about arriving requests. -/
def UploadContract.after (C : UploadContract GF) (uploads : List UploadEvent) :
    StreamContract GF where
  inv stream := iprop(∃ new, ⌜stream = streamIn uploads ++ new⌝ ∗
    C.inv (uploads ++ new.map .stream))
  queued := C.queued
  pre := C.pre
  progress := C.progress
  on_req stream i r wf order := by
    iintro ⟨%new, %same, HC⟩
    subst same
    rw [← streamIn_more] at wf order
    imod C.on_req _ i r wf order $$ HC with ⟨HC, Hq⟩
    imodintro
    iframe Hq
    iexists new ++ [.whole (.req i r)]
    rw [stream_next]
    iframe HC
    ipureintro; rw [List.append_assoc]
  on_turn stream i r wf order arrived turn := by
    iintro ⟨%new, %same, HC⟩ Hq
    subst same
    rw [← streamIn_more] at wf order arrived turn
    imod C.on_turn _ i r wf order arrived turn $$ HC Hq with ⟨HC, Hpre⟩
    imodintro
    iframe Hpre
    iexists new
    iframe HC
    ipureintro; rfl
  on_part stream i r response ended part wf order arrived next := by
    iintro ⟨%new, %same, HC⟩ HP
    subst same
    rw [← streamIn_more] at wf order arrived next
    imod C.on_part _ i r response ended part wf order arrived next $$ HC HP with ⟨HC, HP⟩
    imodintro
    iframe HP
    iexists new ++ [part]
    rw [stream_next]
    iframe HC
    ipureintro; rw [List.append_assoc]
  on_resp stream i r response wf order arrived left := by
    iintro ⟨%new, %same, HC⟩ HP
    subst same
    rw [← streamIn_more] at wf order arrived left
    imod C.on_resp _ i r response wf order arrived left $$ HC HP with HC
    imodintro
    iexists new ++ [.whole (.resp i response)]
    rw [stream_next]
    iframe HC
    ipureintro; rw [List.append_assoc]
  on_bad stream i why wf order := by
    iintro ⟨%new, %same, HC⟩
    subst same
    rw [← streamIn_more] at wf order
    imod C.on_bad _ i why wf order $$ HC with HC
    imodintro
    iexists new ++ [.whole (.bad i why)]
    rw [stream_next]
    iframe HC
    ipureintro; rw [List.append_assoc]
  on_refuse_part stream i why part wf order arrived next := by
    iintro ⟨%new, %same, HC⟩
    subst same
    rw [← streamIn_more] at wf order arrived next
    imod C.on_refuse_part _ i why part wf order arrived next $$ HC with HC
    imodintro
    iexists new ++ [part]
    rw [stream_next]
    iframe HC
    ipureintro; rw [List.append_assoc]
  on_refuse stream i why wf order arrived left := by
    iintro ⟨%new, %same, HC⟩
    subst same
    rw [← streamIn_more] at wf order arrived left
    imod C.on_refuse _ i why wf order arrived left $$ HC with HC
    imodintro
    iexists new ++ [.whole (.resp i (.refusal why))]
    rw [stream_next]
    iframe HC
    ipureintro; rw [List.append_assoc]

/-- What `C` says of complete requests. The code that answers these is proved for it. -/
def UploadContract.toStream (C : UploadContract GF) : StreamContract GF := C.after []

/-- What the invariant holds: the application accepts the history, which is well-formed without the
early answers (`Settled`), and every connection has an owner. -/
def uploadState (limits : Limits) (γ : GName) (C : UploadContract GF) : IProp GF :=
  iprop(∃ (h h₀ : List NetEvent) (M : GMap Conn (Bytes × Bytes)),
    tcpHist h ∗ ghostMapAuth γ 1 M ∗ ⌜Tracks M h⌝ ∗ ⌜Settled limits h h₀⌝ ∗
      C.inv (uploadsOf limits h))

def uploadInvAt (limits : Limits) (γ : GName) (C : UploadContract GF) : IProp GF :=
  inv httpN (uploadState limits γ C)

/-- The framework's invariant, for a server with the limits `limits` that reads bodies while they
arrive. -/
def uploadInv (limits : Limits) (C : UploadContract GF) : IProp GF :=
  iprop(∃ γ, uploadInvAt limits γ C)

instance uploadInvAt_persistent (limits : Limits) (γ : GName) (C : UploadContract GF) :
    Persistent (uploadInvAt limits γ C) := by
  unfold uploadInvAt; infer_instance

instance uploadInv_persistent (limits : Limits) (C : UploadContract GF) :
    Persistent (uploadInv limits C) := by
  unfold uploadInv; infer_instance

/-- A server starts from the empty history. -/
theorem uploadInv_alloc (limits : Limits) (C : UploadContract GF) :
    ⊢ tcpHist (GF := GF) [] -∗ C.inv [] ={⊤}=∗ uploadInv limits C := by
  iintro Hh HC
  imod ghost_map_alloc_empty (GF := GF) (K := Conn) (V := Bytes × Bytes) with ⟨%γ, HM⟩
  unfold uploadInv
  iexists γ
  unfold uploadInvAt uploadState
  iapply inv_alloc
  inext
  iexists [], [], ∅
  iframe Hh HM
  rw [show uploadsOf limits [] = [] from rfl]
  iframe HC
  ipureintro
  exact ⟨fun c => .inl ⟨by simp [Fresh], rfl⟩, settled_nil⟩

/-- What the invariant is for, as in `streamInv_good`: at any moment of any run, the history `h` of
the network has every property `Good` that can be had from the application's `inv`. And the history
of the complete requests is well-formed, and in the order of HTTP/1.1. -/
theorem uploadInv_good (limits : Limits) (C : UploadContract GF) (Good : List UploadEvent → Prop)
    (E : CoPset) (h : List NetEvent) :
    ⊢ uploadInv limits C -∗
      (▷ C.inv (uploadsOf limits h) ={⊤ ∖ ↑httpN, E}=∗ ⌜Good (uploadsOf limits h)⌝) -∗
      tcpHalf (extGlobalGS tcpExt) h ={⊤, E}=∗
        ⌜Wf (wholeOf (streamIn (uploadsOf limits h))) ∧
          InOrder (wholeOf (streamIn (uploadsOf limits h))) ∧ Good (uploadsOf limits h)⌝ := by
  unfold uploadInv uploadInvAt uploadState
  iintro ⟨%γ, #Hinv⟩ Hgood Hnet
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h', %h₀, %M, >Hh, -, -, >%settled, HC⟩, -⟩
  icases tcpHalf_agree _ _ _ $$ Hnet Hh with %Heq
  subst Heq
  imod Hgood $$ HC with %Hgood
  imodintro
  ipureintro
  rw [settled.stream, wholeOf_streamOf]
  exact ⟨settled.wf, inOrder_httpOf limits h₀, Hgood⟩

end contract

end Wandler
