/-
What a server owns of a connection of HTTP/2 whose handlers read bodies while they arrive.

A request whose handler is called before its body has arrived is not in the history then. So the proofs
of the connection use a stand-in for it (`H2.standIn`), and the contract `uploadParts`: what the handler
must have to answer a stand-in is what it must have to answer the request.

Each body that arrives at a handler has an entry (`UploadEntry`) with ghost state:

* `whole` says whether all of it has arrived. The owner of the connection has one half, and the lock of
  the connection the other.
* `arrived` is what has arrived of it. It only grows, and it has the same two halves.
* `got` is what the handler has read. The lock has one half, and the handler the other.
* `right` is what the handler gives for what the application has queued for the request (`isWhole`).

`ownUploadConn` is what the goroutine that serves the connection owns.
-/
module

public import Wandler.Framework.StepsUploadsH2
public import Wandler.Framework.Countable
public import Perennial.Ghost.MonoList
public import Perennial.Ghost.GhostVar

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-! ## The entry of a body -/

/-- A number for a location. Different locations have different numbers. -/
def locTag (at' : Loc) : Nat :=
  if at'.addr < 0 then 2 * (-at'.addr).toNat + 1 else 2 * at'.addr.toNat

theorem locTag_inj {at' other : Loc} (same : locTag at' = locTag other) : at' = other := by
  obtain ⟨addr⟩ := at'
  obtain ⟨its⟩ := other
  unfold locTag at same
  dsimp only at same
  congr 1
  split at same <;> split at same <;> omega

structure UploadEntry where
  /-- The stream of the request. -/
  stream : Nat
  /-- The request, when the handler was called, and its header section. -/
  request : Request
  fields : List Field
  whole : GName
  arrived : GName
  got : GName
  right : GName

instance uploadEntry_countable : Pos.Countable UploadEntry :=
  .ofInjective (fun e => Pos.Countable.encode
      ((e.stream, (e.request, e.fields)), ((e.whole, e.arrived), (e.got, e.right)))) fun e e' h => by
    have h := Pos.encode_inj h
    cases e; cases e'; cases h; rfl

/-- The request with the body `body`. -/
def UploadEntry.far (e : UploadEntry) (body : Bytes) : Request := { e.request with body }

/-- What stands for the request, if its body is at `at'`. -/
def UploadEntry.standIn (e : UploadEntry) (at' : Loc) : Request :=
  H2.standIn e.stream e.request.method (locTag at')

def uploadN : Namespace := nroot.@"wandler.upload"

section own
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable (limits : Limits) (hpack : H2.Compression) (C : UploadAllContract GF) (γ : UploadNames)
-- The ghost map of the bodies of one connection, by where the server keeps them.
variable (bodies : GName)

/-- The server keeps the body of the entry `e` at `at'`. -/
def isUploadBody (at' : Loc) (e : UploadEntry) : IProp GF := ghostMapElem bodies at' .discard e

instance isUploadBody_persistent (at' : Loc) (e : UploadEntry) :
    Persistent (isUploadBody (GF := GF) bodies at' e) := by unfold isUploadBody; infer_instance

omit [HasExt tcpExt] in
theorem isUploadBody_agree (at' : Loc) (e e' : UploadEntry) :
    ⊢ isUploadBody (GF := GF) bodies at' e -∗ isUploadBody bodies at' e' -∗ ⌜e = e'⌝ :=
  ghostMapElem_agree _ _ _ _ _ _

/-- All of the body of the entry `e` has arrived. The list of `whole` is empty before, and has one element
after that. -/
def isEnded (e : UploadEntry) : IProp GF := monoListLbOwn e.whole [()]

instance isEnded_persistent (e : UploadEntry) : Persistent (isEnded (GF := GF) e) := by
  unfold isEnded; infer_instance

/-- The whole body of the entry `e` has arrived, and it is `body`. Whoever has `right` can take what the
application has queued for the request. Then a half of `right` is here instead. -/
def isWhole (c : Conn) (e : UploadEntry) (body : Bytes) : IProp GF :=
  iprop(isComplete γ ⟨c, e.stream⟩ (e.far body) ∗ isEnded e ∗
    inv uploadN iprop(C.queued ⟨c, e.stream⟩ (e.far body) ∨ ghostVar e.right (1 : Qp).half ()))

instance isWhole_persistent (c : Conn) (e : UploadEntry) (body : Bytes) :
    Persistent (isWhole C γ c e body) := by unfold isWhole; infer_instance

/-- The handler takes what the application has queued for its request. It keeps a half of `right`, so that
nobody can take that again. -/
theorem isWhole_take (c : Conn) (e : UploadEntry) (body : Bytes) :
    ⊢ isWhole C γ c e body -∗ ghostVar e.right 1 () -∗ £ 1 ={⊤}=∗
      C.queued ⟨c, e.stream⟩ (e.far body) ∗ ghostVar e.right (1 : Qp).half () := by
  unfold isWhole
  iintro ⟨-, -, #Hinv⟩ Hright Hlc
  have halves := (ghostVar_fractional (GF := GF) e.right ()).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at halves
  icases halves.1 $$ Hright with ⟨Hright, Hkept⟩
  imod inv_acc (E := ⊤) (N := uploadN) (fun _ _ => CoPset.mem_full) $$ Hinv with ⟨H, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc H with H
  icases H with (Hq | Hright')
  · imod Hclose $$ [Hright] with -
    · inext; iright; iexact Hright
    imodintro
    iframe
  · ihave Hright := halves.2 $$ [$Hright $Hkept]
    icases ghostVar_valid_2 $$ Hright Hright' with %H
    have : (1 + 1 / 2 : Rat) ≤ 1 := H.1
    grind

/-! ## The contract of the connection -/

/-- What the handler of a stand-in must have to give `response`. Either it has read the whole body `got`,
or it gives an early answer after it had read `got`. Then the response is complete. -/
def answersUpload (i : ReqId) (r : Request) (response : Response) (ended : Bool) : IProp GF :=
  iprop(∃ at' e got, ⌜r = e.standIn at' ∧ i.seq = e.stream⌝ ∗ isUploadBody bodies at' e ∗
    ((isComplete γ i (e.far got) ∗ isEnded e ∗ C.progress i (e.far got) response ended) ∨
      (⌜ended = true⌝ ∗ ghostVar e.right 1 () ∗ monoListLbOwn e.arrived got ∗
        C.early i (e.far got) response)))

/-- The contract `C` for the requests of a connection of HTTP/2, and for their stand-ins. Its `inv` is not
used: the steps of the connection are those of `C`. -/
def uploadParts : PartsContract GF where
  inv _ := iprop(False)
  pre i r := iprop(⌜¬ r.IsStandIn⌝ ∗ C.queued i r ∗ isComplete γ i r)
  progress i r response ended := iprop((⌜¬ r.IsStandIn⌝ ∗ C.progress i r response ended) ∨
    answersUpload C γ bodies i r response ended)
  on_req _ _ _ _ := by iintro H; icases H with %H; exact H.elim
  on_part _ _ _ _ _ _ _ _ _ := by iintro H; icases H with %H; exact H.elim
  on_resp _ _ _ _ _ _ _ := by iintro H; icases H with %H; exact H.elim
  on_bad _ _ _ _ := by iintro H; icases H with %H; exact H.elim
  on_refuse_part _ _ _ _ _ _ _ := by iintro H; icases H with %H; exact H.elim
  on_refuse _ _ _ _ _ _ := by iintro H; icases H with %H; exact H.elim

/-! ## What the goroutine of the connection owns -/

/-- One half of the ghost state that says how far the body of the entry `e` has arrived. -/
def uploadHalf (e : UploadEntry) (whole : Bool) (arrived : Bytes) : IProp GF :=
  iprop(monoListAuthOwn e.whole (1 : Qp).half (if whole then [()] else []) ∗
    monoListAuthOwn e.arrived (1 : Qp).half arrived)

/-- The owner's part of the ghost state of a body. -/
def ownUploadBody (c : Conn) (stream : Nat) (body : H2.UploadBody) : IProp GF :=
  iprop(∃ at' e, ⌜body.tag = locTag at' ∧ e.stream = stream ∧ e.request = body.request ∧
      e.fields = body.fields ∧ ¬ body.request.IsStandIn⌝ ∗
    isUploadBody bodies at' e ∗
    uploadHalf e body.whole body.arrived ∗
    (⌜body.whole = false⌝ ∨ isWhole C γ c e body.arrived))

/-- The goroutine that serves the connection `c` of HTTP/2 owns it. The server has read what the client
has sent up to `seen`, where the requests that handlers have got before their bodies had arrived count as
complete, and `octets` have arrived after that. It may answer the messages `heard`. -/
def ownUploadConn (c : Conn) (seen : H2.Reading hpack.Table) (octets : Bytes)
    (heard : List (Nat × Except Refusal Request)) : IProp GF :=
  iprop(∃ (uploading : H2.Uploading hpack.Table) (uploads : List UploadEvent)
      (before : H2.Reading hpack.Table) (handed : Nat → Option Bytes) (kept : GMap Nat H2.UploadBody),
    ownUploads2 limits hpack γ c uploading uploads ∗
    ⌜uploading.Behind limits hpack handed before seen octets ∧
      uploading.Hears limits hpack c handed uploads before octets (fun stream => kept.lookup stream)
        heard⌝ ∗
    ([∗list] _k ↦ message ∈ before.waiting limits hpack octets,
      C.brings γ (.stream (.whole (H2.arrivedEvent c message)))) ∗
    [∗map] stream ↦ body ∈ kept, ownUploadBody C γ bodies c stream body)

end own

end Wandler
