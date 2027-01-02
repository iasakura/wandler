/-
A connection of HTTP/2 whose handlers read bodies while they arrive: `serveHTTP2` with `uploads`.

`wp_serveHTTP2_uploads` puts together `wp_serveHTTP2_with` (`Wandler/Proof/H2Conn.lean`), what `receive`
does (`isReceive_uploads`), and the two kinds of handlers
  (`isHandleArriving_uploads`, `isHandle_uploads`).
-/
module

public import Wandler.Proof.H2Upload.Frames
public import Wandler.Proof.H2Upload.Handler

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
variable (config : Config) (C : UploadAllContract GF) (γ : UploadNames) (bodies : GName) (c : w64)

namespace github_com.iasakura.wandler

/-- `serveHTTP2` for an `UploadHandler`, on a connection on which the preface of the client has
  arrived, and
after it `octets`, and on which nothing was sent. No handler has a body yet. -/
theorem wp_serveHTTP2_uploads (R : Qp → IProp GF) [Fractional R] (γs : ServerNames) (s conn : Loc)
    (q : Qp) (h : GoInterfaceOk) (a : Loc) (octets : Bytes) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        uploadInvAllAt config.words H2.hpack γ C ∗ isUploadHandler R C.toUpload h ∗
        structFieldRef wholeUploads go!"h" a ↦□ interface.ok h ∗
        isLog config.Log' ∗ isServer γs R s ∗ ownStarted γs conn c q ∗ R q ∗
        ownUploadConn config.words H2.hpack C γ bodies (tcpConn GF c) (H2.Reading.start H2.hpack)
          octets [] ∗ ghostMapAuth bodies 1 (∅ : GMap Loc UploadEntry) }}
      (App (App (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"serveHTTP2"))
        (Val #conn)) (Val #(interface.ok ⟨go.GoType.PointerType wholeUploads.ty, #a⟩)))
          (Val #(interface.ok h))) (Val #config)) (Val #(octets : GoString)))
    {{ RET #(); ownStarted γs conn c q ∗ R q }} := by
  iintro %Φ ⟨#Hpkg, #Hinv, #Hhandler, #Ha, #Hlog, #Hserver, Hstarted, HR, Hc, Hbodies⟩ HΦ
  ihave Hheld : ((uploadsConn config C γ bodies c).held : IProp GF) $$ [Hbodies]
  · rw [show (uploadsConn config C γ bodies c).held =
      ownBodies config.words C γ bodies (tcpConn GF c) from rfl]
    iapply ownBodies_start config.words C γ bodies (tcpConn GF c) $$ Hbodies
  ihave #Hinv' : ((uploadsConn config C γ bodies c).inv : IProp GF) $$ []
  · rw [show (uploadsConn config C γ bodies c).inv = uploadInvAllAt config.words H2.hpack γ C from rfl]
    iexact Hinv
  ihave Hc' :
    ((uploadsConn config C γ bodies c).own (tcpConn GF c) (H2.Reading.start H2.hpack) octets [] :
      IProp GF) $$ [Hc]
  · rw [show (uploadsConn config C γ bodies c).own (tcpConn GF c) (H2.Reading.start H2.hpack) octets
      [] =
      ownUploadConn config.words H2.hpack C γ bodies (tcpConn GF c) (H2.Reading.start H2.hpack)
        octets []
        from rfl]
    iexact Hc
  iapply wp_serveHTTP2_with config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R γs s
    conn q ⟨go.GoType.PointerType wholeUploads.ty, #a⟩ (interface.ok h) octets
    $$ [$Hpkg $Hinv' $Hlog $Hserver $Hstarted $HR $Hc' $Hheld] HΦ
  iintro !> %names %mu %l %p %reader %jobs %ended %maxBlock %notNull #Hlink #Huploads
  iapply isReceive_uploads (names := names) config C γ bodies c R q h
    ⟨go.GoType.PointerType wholeUploads.ty, #a⟩ mu l s
    conn p reader jobs ended maxBlock maxBlock
  iframe Hinv' Hlink Huploads
  isplit
  · iapply isHandle_uploads (names := names) config C γ bodies c R q γs h mu l s conn p reader jobs
      ended a maxBlock notNull
    iframe #
  · iapply isHandleArriving_uploads (names := names) config C γ bodies c R q γs h mu l s conn p
      reader jobs ended maxBlock
      notNull
    iframe #

end github_com.iasakura.wandler

end proof

end Perennial
