/-
The owner of a connection of HTTP/2 whose handlers read bodies while they arrive, for the Go code
(`h2upload.go`).

* `ownBody`: the `h2Body` of an entry, and the shares of its ghost state that the lock of the connection
  protects.
* `ownBodies`: all of them. It is what `mu` protects beside the connection (`Http2Conn.held`).
* `isBodyOf`: what is known of the field `body` of an `h2Job`.
* `Http2Conn.ofUploads`: the steps of `Wandler/Framework/StepsUploadsConn.lean` as an `Http2Conn`, so that
  what is proved of `h2conn.go` for each `Http2Conn` holds here.
-/
module

public import Wandler.Framework.StepsUploadsBodies
public import Wandler.Http.H2.UploadsLength
public import Wandler.Proof.TcpH2
public import Perennial.Golang.Theory.Unsafe

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]
variable (limits : Limits) (C : UploadAllContract GF) (γ : UploadNames) (bodies : GName) (c : Conn)

namespace github_com.iasakura.wandler

/-- What an `h2Body` says of the body of the entry `e`: `arrived` has arrived, and the handler has taken `got`
out of it. `whole` says that all of it has arrived. -/
structure BodyIs (e : UploadEntry) (v : h2Body) (whole : Bool) (arrived got content : Bytes) : Prop where
  opens : H2.Opens limits e.fields e.request v.sized' (uint.nat v.length')
  total : v.state' ≠ W64 1 → uint.nat v.total' = arrived.length
  fits : arrived.length ≤ limits.body
  state : v.state' = W64 0 ∨ v.state' = W64 1 ∨ v.state' = W64 2
  arriving : v.state' = W64 0 → whole = false
  complete : v.state' = W64 2 → whole = true
  /-- Until the handler is cut off, it gets all that has arrived. -/
  taken : v.state' ≠ W64 1 → arrived = got ++ content
  cut : v.state' = W64 1 → content = []
  prefix' : got <+: arrived

/-- The `h2Body` at `at'` has the body of the entry `e`. If the server has taken the request back, the
handler has nothing of the body any more, and `ownBody` has both shares of it. -/
def ownBody (at' : Loc) (e : UploadEntry) : IProp GF :=
  iprop(∃ (v : h2Body) (whole : Bool) (arrived got content : Bytes),
    "Hbody" ∷ at' ↦ v ∗
    "Hcontent" ∷ v.content' ↦* content ∗
    "Hcap" ∷ ownSliceCap w8 v.content' (DFrac.own 1) ∗
    "Hhalf" ∷ uploadHalf e whole arrived ∗
    "Hgot" ∷ ghostVar e.got (1 : Qp).half got ∗
    "#Hwhole" ∷ (⌜v.state' ≠ W64 2⌝ ∨ isWhole C γ c e arrived) ∗
    "Htaken" ∷ (⌜v.state' ≠ W64 1⌝ ∨ uploadHalf e whole arrived) ∗
    "%Hright" ∷ ⌜BodyIs limits e v whole arrived got content⌝)

/-- A body of which more is to arrive. -/
theorem ownBody_arriving {at' : Loc} {e : UploadEntry} {v : h2Body} {arrived got content : Bytes}
    (right : BodyIs limits e v false arrived got content) (isOpen : v.state' = W64 0) :
    at' ↦ v ∗ v.content' ↦* content ∗ ownSliceCap w8 v.content' (DFrac.own 1) ∗
        uploadHalf e false arrived ∗ ghostVar e.got (1 : Qp).half got ⊢
      ownBody limits C γ c at' e := by
  iintro ⟨Hbody, Hcontent, Hcap, Hhalf, Hgot⟩
  unfold ownBody
  iexists v, false, arrived, got, content
  iframe
  isplitr
  · ileft; ipureintro; rw [isOpen]; decide
  isplitr
  · ileft; ipureintro; rw [isOpen]; decide
  · ipureintro; exact right

/-- A body that the server has taken back from the handler. -/
theorem ownBody_taken {at' : Loc} {e : UploadEntry} {v : h2Body} {arrived got content : Bytes}
    (right : BodyIs limits e v false arrived got content) (total : w64) :
    at' ↦ { v with state' := W64 1, content' := slice.nil, total' := total } ∗
        uploadHalf e false arrived ∗ uploadHalf e false arrived ∗ ghostVar e.got (1 : Qp).half got ⊢
      ownBody limits C γ c at' e := by
  iintro ⟨Hbody, Hhalf, Hhalf', Hgot⟩
  unfold ownBody
  iexists _, false, arrived, got, []
  iframe Hbody Hhalf Hgot
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSliceCap_nil
  isplitr
  · ileft; ipureintro; exact show W64 1 ≠ W64 2 by decide
  isplitl
  · iright; iexact Hhalf'
  · ipureintro
    exact
      { right with
        total := fun is => absurd rfl is
        state := .inr (.inl rfl)
        arriving := fun is => absurd (show W64 1 = W64 0 from is) (by decide)
        complete := fun is => absurd (show W64 1 = W64 2 from is) (by decide)
        taken := fun is => absurd rfl is
        cut := fun _ => rfl }

/-- A body that has arrived. -/
theorem ownBody_whole {at' : Loc} {e : UploadEntry} {v : h2Body} {arrived got content : Bytes}
    (right : BodyIs limits e v true arrived got content) (isOver : v.state' = W64 2) :
    at' ↦ v ∗ v.content' ↦* content ∗ ownSliceCap w8 v.content' (DFrac.own 1) ∗
        uploadHalf e true arrived ∗ ghostVar e.got (1 : Qp).half got ∗ isWhole C γ c e arrived ⊢
      ownBody limits C γ c at' e := by
  iintro ⟨Hbody, Hcontent, Hcap, Hhalf, Hgot, #Hwhole⟩
  unfold ownBody
  iexists v, true, arrived, got, content
  iframe
  isplitr
  · iright; iexact Hwhole
  isplitr
  · ileft; ipureintro; rw [isOver]; decide
  · ipureintro; exact right

/-- The bodies of the connection, by where they are. -/
def ownBodies : IProp GF :=
  iprop(∃ kept : GMap Loc UploadEntry, ghostMapAuth bodies 1 kept ∗
    [∗map] at' ↦ e ∈ kept, ownBody limits C γ c at' e)

/-- The handler for the request `request` reads the body at `at'`, or none if the request is whole. -/
def isBodyOf (request : Wandler.Request) (at' : Loc) : IProp GF :=
  iprop(⌜at' = null ∧ ¬ request.IsStandIn⌝ ∨
    ∃ e : UploadEntry, ⌜at' ≠ null ∧ request = e.standIn at'⌝ ∗ isUploadBody bodies at' e)

instance isBodyOf_persistent (request : Wandler.Request) (at' : Loc) :
    Persistent (isBodyOf (GF := GF) bodies request at') := by unfold isBodyOf; infer_instance

/-- The handler of the request `request` may send parts of its response: it has read the whole body. -/
def maySendParts (request : Wandler.Request) : IProp GF :=
  iprop(⌜¬ request.IsStandIn⌝ ∨
    ∃ (at' : Loc) (e : UploadEntry), ⌜request = e.standIn at'⌝ ∗ isUploadBody bodies at' e ∗ isEnded e)

instance maySendParts_persistent (request : Wandler.Request) :
    Persistent (maySendParts (GF := GF) bodies request) := by unfold maySendParts; infer_instance

theorem ownBodies_start : ghostMapAuth bodies 1 (∅ : GMap Loc UploadEntry) ⊢
    ownBodies limits C γ bodies c := by
  unfold ownBodies
  iintro H
  iexists ∅
  iframe H
  iapply BigSepM.bigSepM_empty.2
  iempintro

/-- The body of a handler, to look at and to change. -/
theorem ownBodies_open (at' : Loc) (e : UploadEntry) :
    ⊢ ownBodies limits C γ bodies c -∗ isUploadBody bodies at' e -∗
      ownBody limits C γ c at' e ∗ (ownBody limits C γ c at' e -∗ ownBodies limits C γ bodies c) := by
  unfold ownBodies isUploadBody
  iintro ⟨%kept, Hauth, Hkept⟩ #Hentry
  icases Perennial.ghost_map_lookup $$ Hauth Hentry with %found
  icases BigSepM.bigSepM_lookup_acc found $$ Hkept with ⟨Hbody, Hkept⟩
  iframe Hbody
  iintro Hbody
  iexists kept
  iframe Hauth
  iapply Hkept $$ Hbody

theorem ownBody_apart (at' : Loc) (e : UploadEntry) (v : h2Body) :
    ⊢ (at' ↦ v : IProp GF) -∗ ownBody limits C γ c at' e -∗ False := by
  unfold ownBody
  iintro Hnew H
  iNamed H
  iStructNamed Hnew
  irename total => Hnew
  iStructNamed Hbody
  iapply typedPointsto_own_false (GF := GF) (V := w64) (n := 8) (by decide)
    (structFieldRef h2Body go!"total" at') _ _ (DFrac.own 1)
  isplitl [Hnew]
  · iexact Hnew
  · iexact total

omit [GooseSemantics] [HasExt tcpExt] go_gctx sem package_sem in
/-- The handler for a stand-in reads the body that the stand-in names. -/
theorem isBodyOf_standIn (e : UploadEntry) (loc at' : Loc) :
    ⊢ isBodyOf (GF := GF) bodies (e.standIn loc) at' -∗
      ⌜at' ≠ null ∧ at' = loc⌝ ∗ ∃ e' : UploadEntry, ⌜e.standIn loc = e'.standIn at'⌝ ∗
        isUploadBody bodies at' e' := by
  unfold isBodyOf
  iintro (%none | ⟨%e', %is, #Hentry⟩)
  · exact absurd (H2.standIn_isStandIn _ _ _) none.2
  · obtain ⟨notNull, same⟩ := is
    obtain ⟨-, -, tag⟩ := H2.standIn_inj same
    isplitr
    · ipureintro; exact ⟨notNull, (locTag_inj tag).symm⟩
    · iexists e'
      iframe Hentry
      ipureintro; exact same

/-- The owner of the connection `c`, for a server whose handlers read bodies. -/
def Http2Conn.ofUploads (hpack : H2.Compression) (unique : hpack.Unique) :
    Http2Conn limits hpack (uploadParts C γ bodies) where
  inv := uploadInvAllAt limits hpack γ C
  own := ownUploadConn limits hpack C γ bodies
  persistent := by unfold uploadInvAllAt; infer_instance
  Clear := H2.Clear
  clearServer maySend clear := clear.withServer maySend
  held := ownBodies limits C γ bodies c
  body := isBodyOf bodies
  bodyPersistent := inferInstance
  parts _ := maySendParts bodies
  partsPersistent := inferInstance
  whole i request := by
    show iprop(⌜¬ request.IsStandIn⌝ ∗ C.queued i request ∗ isComplete γ i request) ⊢
      iprop((⌜¬ request.IsStandIn⌝ ∗ C.queued i request ∗ isComplete γ i request) ∗
        isBodyOf bodies request null ∗ maySendParts bodies request)
    unfold isBodyOf maySendParts
    iintro ⟨%isReal, Hq, Hi⟩
    iframe Hq Hi
    isplitr
    · ipureintro; exact isReal
    isplitr
    · ileft; ipureintro; exact ⟨rfl, isReal⟩
    · ileft; ipureintro; exact isReal
  read := wp_uploadConnRead limits hpack C γ bodies unique
  write := wp_uploadConnWrite limits hpack C γ bodies unique
  step := uploadConn_step limits hpack C γ bodies

end github_com.iasakura.wandler

end proof

end Perennial
