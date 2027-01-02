/-
`ServeAllUploads` meets its specification (`Wandler/Spec/UploadsAll.lean`).

It is as the proof of `ServeAll` (`Wandler/Proof/ServeAll.lean`): `readVersion` reads until the bytes
  of the
client say the version. Then `serveUploadRequests` goes on, as for `ServeUploads`
(`Wandler/Proof/Uploads.lean`), or `serveHTTP2` does (`Wandler/Proof/H2Upload/Server.lean`).
-/
module

public import Wandler.Proof.H2Upload.Server
public import Wandler.Proof.ServeAll
public import Wandler.Proof.Uploads
public import Wandler.Proof.UploadTcpAll
public import Wandler.Spec.UploadsAll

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

namespace github_com.iasakura.wandler

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

/-! ## A connection whose client chooses the version -/

/-- What the server knows of a connection when `first` has arrived, which may say the version:
`ownFirst`, for handlers that read bodies while they arrive. -/
def ownFirstUpload (C : UploadAllContract GF) (config : Config) (γ : UploadNames) (bodies : GName)
    (c : w64) (first : Bytes) : IProp GF :=
  match Wandler.versionOf first with
  | .undecided => iprop(∃ own : List NetEvent, ownOctets γ.conns (tcpConn GF c) own ∗
      ⌜received (tcpConn GF c) own = first ∧ (∀ e ∈ own, e.carries (tcpConn GF c) = true) ∧
        ∀ data, .send (tcpConn GF c) data ∉ own⌝)
  | .http1 => iprop(ownUpload1 config.words γ (tcpConn GF c) first [] ∗
      pending config.words C.toUpload.toStream (tcpConn GF c) first 0)
  | .http2 => ownUploadConn config.words H2.hpack C γ bodies (tcpConn GF c)
      (H2.Reading.start H2.hpack) (first.drop H2.clientPreface.length) []

/-- More of `ownFirstUpload` arrives. -/
theorem wp_Read_firstUpload (C : UploadAllContract GF) (config : Config) (γ : UploadNames)
    (bodies : GName) (c : w64) (first : Bytes) (Hversion : Wandler.versionOf first = .undecided) :
    {{ uploadInvAllAt config.words H2.hpack γ C ∗ ownFirstUpload C config γ bodies c first }}
      (App (App (Val (@! tcp.Read)) (Val #c)) (Val #(W64 16384)))
    {{ (d : GoString) (ok : Bool), RET (PairV #d #ok);
        if ok then ownFirstUpload C config γ bodies c (first ++ d) else True }} := by
  iintro %Φ ⟨#Hinv, Hfirst⟩ HΦ
  iunfold ownFirstUpload at Hfirst
  rw [Hversion]
  dsimp only
  icases Hfirst with ⟨%own, Hc, %known⟩
  obtain ⟨isFirst, single, silent⟩ := known
  subst isFirst
  iapply wp_uploadAll_Read config.words H2.hpack C γ H2.hpack_unique c _ own single silent Hversion
    $$ [$Hinv $Hc]
  iintro !> %d %ok Hread
  iapply HΦ
  cases ok with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  | true =>
  simp only [↓reduceIte]
  unfold ownFirstUpload
  cases version : Wandler.versionOf (received (tcpConn GF c) own ++ d) with
  | undecided =>
    dsimp only
    icases Hread with ⟨Hc, -⟩
    iexists own ++ [.recv (tcpConn GF c) d]
    iframe Hc
    ipureintro
    refine ⟨by simp [received_append, received], fun e mem => ?_, fun data mem => ?_⟩
    · rcases List.mem_append.1 mem with old | new
      · exact single e old
      · rw [List.mem_singleton.1 new]; simp [NetEvent.carries]
    · rcases List.mem_append.1 mem with old | new
      · exact silent data old
      · cases List.mem_singleton.1 new
  | http1 =>
    dsimp only
    unfold pending
    iapply upload1_start config.words H2.hpack C γ (tcpConn GF c) own d single silent Hversion version
      $$ Hread
  | http2 =>
    dsimp only
    iapply uploadConn_start config.words H2.hpack C γ bodies H2.hpack_unique (tcpConn GF c) own d single
      silent Hversion version $$ Hread

/-- `serveAnyUploadConn` serves a connection on which nothing has arrived, and closes it. -/
theorem wp_serveAnyUploadConn (R : Qp → IProp GF) [Fractional R] (C : UploadAllContract GF)
    (config : Config) (γ : UploadNames) (γs : ServerNames) (s conn : Loc) (c : w64) (q : Qp)
    (h : GoInterfaceOk) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        uploadInvAllAt config.words H2.hpack γ C ∗ isUploadHandler R C.toUpload h ∗
        isLog config.Log' ∗ isServer γs R s ∗ ownStarted γs conn c q ∗ R q ∗
        ownOctets γ.conns (tcpConn GF c) [] }}
      (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"serveAnyUploadConn"))
        (Val #conn)) (Val #(interface.ok h))) (Val #config))
    {{ RET #(); (True : IProp GF) }} := by
  wp_start as ⟨#Hinv, #Hhandler, #Hlog, #Hserver, Hstarted, HR, Hc⟩
  unfold http1 http2
  ihave #Hnumber : isConn conn c $$ [Hstarted]
  · unfold ownStarted; icases Hstarted with ⟨#H, -⟩; iexact H
  unfold isConn
  -- The bodies of the connection, if its client speaks HTTP/2.
  iapply fupd_wp
  imod ghost_map_alloc_empty (GF := GF) (K := Loc) (V := UploadEntry) with ⟨%bodies, Hbodies⟩
  imodintro
  wp_apply wp_with_defer as %defer defer
  ihave Hc : (ownFirstUpload C config γ bodies c [] : IProp GF) $$ [Hc]
  · unfold ownFirstUpload
    rw [show Wandler.versionOf [] = .undecided by decide]
    dsimp only
    iexists []
    iframe Hc
    ipureintro
    exact ⟨rfl, by simp, by simp⟩
  wp_apply wp_readVersion R γs s conn c q config _ _ (wp_Read_firstUpload C config γ bodies c)
    $$ [$Hinv $Hserver $Hstarted $Hc] as %first ⟨Hstarted, Hc⟩
  have close := wp_uploadAll_Close config.words H2.hpack C γ c
  cases Hversion : Wandler.versionOf first with
  | undecided =>
    rw [decide_false_of (show versionWord .undecided ≠ W64 1 by decide)]
    wp_auto
    wp_apply wp_server_finish γs R _ s conn c q close $$ [$Hinv $Hserver $Hstarted $HR]
    iapply HΦ; itrivial
  | http1 =>
    rw [ite_eq_right (by decide), decide_true_of (show versionWord .http1 = W64 1 from rfl)]
    iunfold ownFirstUpload at Hc
    rw [Hversion]
    dsimp only
    icases Hc with ⟨Hc, Hpending⟩
    wp_auto
    wp_apply wp_newReader_head as %p Hreader
    wp_apply wp_requestReader_add_head config $$ Hreader as Hreader
    rw [List.nil_append]
    have serves := wp_serveUploadRequests R C.toUpload config
      (Http1Uploads.ofAll config.words H2.hpack C γ H2.hpack_unique) γs s conn c q h p first
    rw [show (Http1Uploads.ofAll config.words H2.hpack C γ H2.hpack_unique).inv =
        uploadInvAllAt config.words H2.hpack γ C from rfl,
      show (Http1Uploads.ofAll config.words H2.hpack C γ H2.hpack_unique).own c first [] =
        ownUpload1 config.words γ (tcpConn GF c) first [] from rfl] at serves
    wp_apply serves $$ [$Hinv $Hhandler $Hlog $Hserver $Hstarted $HR $Hc $Hreader $Hpending]
      as ⟨Hstarted, HR⟩
    wp_apply wp_server_finish γs R _ s conn c q close $$ [$Hinv $Hserver $Hstarted $HR]
    iapply HΦ; itrivial
  | http2 =>
    rw [ite_eq_right (by decide), decide_false_of (show versionWord .http2 ≠ W64 1 by decide)]
    iunfold ownFirstUpload at Hc
    rw [Hversion]
    dsimp only
    wp_auto
    wp_alloc a as Ha
    iStructNamed Ha
    ipersist h
    wp_auto
    wp_apply wp_string_len as %Hlen
    have size : H2.clientPreface.length = 24 := by decide
    have long := (versionOf_http2 Hversion).length_le
    have all : List.take (sint.nat (W64 (first.length : Int)) - 24) (List.drop 24 first) =
        first.drop H2.clientPreface.length := by
      rw [size, List.take_of_length_le (by rw [List.length_drop]; word)]
    rw [ite_eq_left (by refine ⟨?_, ?_, ?_⟩ <;> word), all]
    wp_auto
    wp_apply wp_serveHTTP2_uploads config C γ bodies c R γs s conn q h a
      (first.drop H2.clientPreface.length)
      $$ [$Hinv $Hhandler $Hlog $Hserver $Hstarted $HR $Hc $Hbodies $h] as ⟨Hstarted, HR⟩
    wp_apply wp_server_finish γs R _ s conn c q close $$ [$Hinv $Hserver $Hstarted $HR]
    iapply HΦ; itrivial

/-! ## The server -/

/-- `ServeAllUploads` keeps the contract, whatever the application, and returns when no handler runs. -/
theorem wp_ServeAllUploads : ServeAllUploads.spec (GF := GF) := by
  intro R _ C l h config
  wp_start as ⟨#Hh, #Hlog, #Hinv, HR⟩
  unfold uploadInvAll
  icases Hinv with ⟨%γ, #Hinv⟩
  rw [← words_full]
  wp_auto
  wp_apply wp_withDefaults
  wp_apply wp_newServer R $$ [$HR] as %s %γs ⟨#Hserver, Hserving⟩
  ihave HI : ("Hserving" ∷ ownServing γs : IProp GF) $$ [Hserving]
  · iexact Hserving
  wp_for HI
  wp_apply wp_uploadAll_Accept config.full.words H2.hpack C γ l _ $$ Hinv as %c %ok Hc
  cases ok with
  | false =>
    wp_auto
    wp_for_post
    wp_apply wp_server_stop γs R s $$ [$Hserver $Hserving] as HR
    iapply HΦ $$ HR
  | true =>
    simp only [↓reduceIte]
    wp_auto
    wp_apply wp_server_start γs R s c $$ [$Hserver $Hserving] as %conn %q ⟨Hserving, Hstarted, HR⟩
    wp_apply wp_fork $$ [Hc Hstarted HR]
    · have serves := wp_serveAnyUploadConn R C config.full γ γs s conn c q h
      rw [show config.full.Log' = config.Log' from rfl] at serves
      wp_apply serves $$ [$Hinv $Hh $Hlog $Hserver $Hstarted $HR $Hc]
      ipureintro; simp
    wp_for_post
    iframe

end github_com.iasakura.wandler

end proof

end Perennial
