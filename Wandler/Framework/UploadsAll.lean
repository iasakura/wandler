/-
The contract and the invariant of a server of HTTP/1.1 and HTTP/2 whose handlers read the body of a
request while it arrives.

`UploadContract` (`Wandler/Framework/Uploads.lean`) is for a server of HTTP/1.1. Its rules may use
the order of the requests on a connection. HTTP/2 has no such order, so the rules of
`UploadAllContract` do not. Every handler that is proved for an `UploadContract` can be used:
`UploadAllContract.toUpload`.
-/
module

public import Wandler.Framework.All
public import Wandler.Framework.Uploads
public import Wandler.Framework.Countable
public import Wandler.Http.VersionsUploadsKnown

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section contract
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]

/-- A contract for handlers that read the body of a request while it arrives, for every version of
HTTP: the fields of `UploadContract`, without the order of HTTP/1.1. -/
structure UploadAllContract (GF : BundledGFunctors) [hG : HeapGS .hasLC GF] where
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
    ⊢ inv uploads ={⊤ ∖ ↑httpN}=∗ inv (uploads ++ [.stream (.whole (.req i r))]) ∗ queued i r
  /-- The handler has read all of it. -/
  on_turn : ∀ uploads i r, Wf (wholeOf (streamIn uploads)) →
    .req i r ∈ wholeOf (streamIn uploads) →
    ⊢ inv uploads -∗ queued i r ={⊤ ∖ ↑httpN}=∗ inv uploads ∗ pre i r
  /-- A part of the response leaves. -/
  on_part : ∀ uploads i r response ended part,
    Wf (wholeOf (streamIn uploads) ++ [.resp i response]) →
    .req i r ∈ wholeOf (streamIn uploads) → NextPart (streamIn uploads) i response part →
    ⊢ inv uploads -∗ progress i r response ended ={⊤ ∖ ↑httpN}=∗
      inv (uploads ++ [.stream part]) ∗ progress i r response ended
  /-- The response is complete. -/
  on_resp : ∀ uploads i r response, Wf (wholeOf (streamIn uploads) ++ [.resp i response]) →
    .req i r ∈ wholeOf (streamIn uploads) → AllLeft (streamIn uploads) i response →
    ⊢ inv uploads -∗ progress i r response true ={⊤ ∖ ↑httpN}=∗
      inv (uploads ++ [.stream (.whole (.resp i response))])
  /-- Octets that the framework refuses arrive, also in the body of a request that the handler is
  reading. -/
  on_bad : ∀ uploads i why, Wf (wholeOf (streamIn uploads) ++ [.bad i why]) →
    ⊢ inv uploads ={⊤ ∖ ↑httpN}=∗ inv (uploads ++ [.stream (.whole (.bad i why))])
  /-- A part leaves of the framework's own answer to them. -/
  on_refuse_part : ∀ uploads i why part,
    Wf (wholeOf (streamIn uploads) ++ [.resp i (.refusal why)]) →
    .bad i why ∈ wholeOf (streamIn uploads) → NextPart (streamIn uploads) i (.refusal why) part →
    ⊢ inv uploads ={⊤ ∖ ↑httpN}=∗ inv (uploads ++ [.stream part])
  /-- This answer is complete. -/
  on_refuse : ∀ uploads i why, Wf (wholeOf (streamIn uploads) ++ [.resp i (.refusal why)]) →
    .bad i why ∈ wholeOf (streamIn uploads) → AllLeft (streamIn uploads) i (.refusal why) →
    ⊢ inv uploads ={⊤ ∖ ↑httpN}=∗ inv (uploads ++ [.stream (.whole (.resp i (.refusal why)))])
  /-- Octets of the request `i` arrive, and it is not complete. `r` is what has arrived so far: what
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
    .req i r ∈ wholeOf (streamIn uploads) → seen.Begins r →
    ⊢ inv uploads -∗ queued i r -∗ early i seen response ={⊤ ∖ ↑httpN}=∗
      inv uploads ∗ progress i r response true

/-- The same contract for a server of HTTP/1.1. Handlers are proved for this one. -/
def UploadAllContract.toUpload (C : UploadAllContract GF) : UploadContract GF where
  inv := C.inv
  queued := C.queued
  pre := C.pre
  progress := C.progress
  early := C.early
  on_req uploads i r wf _ := C.on_req uploads i r wf
  on_turn uploads i r wf _ arrived _ := C.on_turn uploads i r wf arrived
  on_part uploads i r response ended part wf _ arrived next :=
    C.on_part uploads i r response ended part wf arrived next
  on_resp uploads i r response wf _ arrived left := C.on_resp uploads i r response wf arrived left
  on_bad uploads i why wf _ := C.on_bad uploads i why wf
  on_refuse_part uploads i why part wf _ arrived next :=
    C.on_refuse_part uploads i why part wf arrived next
  on_refuse uploads i why wf _ arrived left := C.on_refuse uploads i why wf arrived left
  on_arriving := C.on_arriving
  on_early := C.on_early
  on_decided uploads i seen r response wf _ arrived _ begins :=
    C.on_decided uploads i seen r response wf arrived begins

/-! ## The invariant -/

/-- The names of the ghost maps of a server: `conns` says what each connection has received and sent, and
`requests` has the requests that are complete. -/
structure UploadNames where
  conns : GName
  requests : GName

/-- The request `i` is complete, and it is `r`. This stays true. -/
def isComplete (γ : UploadNames) (i : ReqId) (r : Request) : IProp GF :=
  ghostMapElem γ.requests i .discard r

instance isComplete_persistent (γ : UploadNames) (i : ReqId) (r : Request) :
    Persistent (isComplete (GF := GF) γ i r) := by unfold isComplete; infer_instance

/-- The complete requests of the history `uploads` that have an owner. -/
def ownComplete (γ : UploadNames) (uploads : List UploadEvent) : IProp GF :=
  iprop(∃ complete : GMap ReqId Request, ghostMapAuth γ.requests 1 complete ∗
    ⌜∀ i r, complete.lookup i = some r → .req i r ∈ wholeOf (streamIn uploads)⌝)

instance ownComplete_timeless (γ : UploadNames) (uploads : List UploadEvent) :
    Timeless (ownComplete (GF := GF) γ uploads) := by unfold ownComplete; infer_instance

/-- What the invariant holds: the application accepts the history with arriving requests, in which
the responses to complete requests are right, and every connection has an owner. The history is that
of a server with the limits `limits` whose connections speak HTTP/1.1 or HTTP/2 with the header
compression `hpack`. -/
def uploadStateAll (limits : Limits) (hpack : H2.Compression) (γ : UploadNames)
    (C : UploadAllContract GF) : IProp GF :=
  iprop(∃ (h : List NetEvent) (M : GMap Conn (List NetEvent)),
    tcpHist h ∗ ghostMapAuth γ.conns 1 M ∗ ⌜TracksAll M h⌝ ∗
      ownComplete γ (uploadsAllOf limits hpack h) ∗
      ⌜Wf (wholeOf (streamIn (uploadsAllOf limits hpack h)))⌝ ∗
      C.inv (uploadsAllOf limits hpack h))

def uploadInvAllAt (limits : Limits) (hpack : H2.Compression) (γ : UploadNames)
    (C : UploadAllContract GF) : IProp GF :=
  inv httpN (uploadStateAll limits hpack γ C)

/-- The framework's invariant, for a server with the limits `limits` that reads bodies while they
arrive, and whose connections speak HTTP/1.1 or HTTP/2 with HPACK. -/
def uploadInvAll (limits : Limits) (C : UploadAllContract GF) : IProp GF :=
  iprop(∃ γ, uploadInvAllAt limits H2.hpack γ C)

instance uploadInvAllAt_persistent (limits : Limits) (hpack : H2.Compression) (γ : UploadNames)
    (C : UploadAllContract GF) : Persistent (uploadInvAllAt limits hpack γ C) := by
  unfold uploadInvAllAt; infer_instance

instance uploadInvAll_persistent (limits : Limits) (C : UploadAllContract GF) :
    Persistent (uploadInvAll limits C) := by
  unfold uploadInvAll; infer_instance

/-- A server starts from the empty history. -/
theorem uploadInvAll_alloc (limits : Limits) (C : UploadAllContract GF) :
    ⊢ tcpHist (GF := GF) [] -∗ C.inv [] ={⊤}=∗ uploadInvAll limits C := by
  iintro Hh HC
  imod ghost_map_alloc_empty (GF := GF) (K := Conn) (V := List NetEvent) with ⟨%conns, HM⟩
  imod ghost_map_alloc_empty (GF := GF) (K := ReqId) (V := Request) with ⟨%requests, Hcomplete⟩
  unfold uploadInvAll
  iexists ⟨conns, requests⟩
  unfold uploadInvAllAt uploadStateAll
  iapply inv_alloc
  inext
  iexists [], ∅
  iframe Hh HM
  rw [show uploadsAllOf limits H2.hpack [] = [] from rfl]
  iframe HC
  unfold ownComplete
  isplitr
  · ipureintro; exact fun c => .inl ⟨by simp [Fresh], rfl⟩
  isplitl
  · iexists ∅
    iframe Hcomplete
    ipureintro; exact fun _ _ found => by cases found
  ipureintro
  exact trivial

/-- What the invariant is for: `uploadInv_good`, for a server of both versions. At any moment of any
run, the history `h` of the network has every property `Good` that can be had from the application's
`inv`. And the history of the complete requests is well-formed. -/
theorem uploadInvAll_good (limits : Limits) (C : UploadAllContract GF)
    (Good : List UploadEvent → Prop) (E : CoPset) (h : List NetEvent) :
    ⊢ uploadInvAll limits C -∗
      (▷ C.inv (uploadsAllOf limits H2.hpack h) ={⊤ ∖ ↑httpN, E}=∗
        ⌜Good (uploadsAllOf limits H2.hpack h)⌝) -∗
      tcpHalf (extGlobalGS tcpExt) h ={⊤, E}=∗
        ⌜Wf (wholeOf (streamIn (uploadsAllOf limits H2.hpack h))) ∧
          Good (uploadsAllOf limits H2.hpack h)⌝ := by
  unfold uploadInvAll uploadInvAllAt uploadStateAll
  iintro ⟨%γ, #Hinv⟩ Hgood Hnet
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h', %M, >Hh, -, -, -, >%Hwf, HC⟩, -⟩
  icases tcpHalf_agree _ _ _ $$ Hnet Hh with %Heq
  subst Heq
  imod Hgood $$ HC with %Hgood
  imodintro
  ipureintro
  exact ⟨Hwf, Hgood⟩

end contract

end Wandler
