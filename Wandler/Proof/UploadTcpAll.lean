/-
The functions of package tcp for a server whose connections speak HTTP/1.1 or HTTP/2, and whose handlers
read bodies while they arrive: what they do with `uploadInvAllAt`. `Wandler/Proof/TcpAll.lean` is the
  same for
`httpInvAllAt`.

They are for a connection of any version. `Wandler/Proof/UploadConn.lean` has those for a connection of
HTTP/1.1, and `Wandler/Proof/H2Upload/Conn.lean` those for a connection of HTTP/2.
-/
module

public import Wandler.Framework.StepsUploadsStart
public import Wandler.Proof.Conn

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
variable (limits : Limits) (hpack : H2.Compression) (C : UploadAllContract GF) (γ : UploadNames)

namespace github_com.iasakura.wandler

theorem wp_uploadAll_Accept (l max : w64) :
    {{ uploadInvAllAt limits hpack γ C }} (App (App (Val (@! tcp.Accept)) (Val #l)) (Val #max))
    {{ (c : w64) (ok : Bool), RET (PairV #c #ok);
        if ok then ownOctets γ.conns (tcpConn GF c) [] else True }} := by
  wp_start as #Hinv
  iapply wp_tcpAccept
  rw [Std.LawfulSet.diff_empty]
  inext
  imod uploadAll_accept limits hpack C γ $$ Hinv with ⟨%h, Hh, Hdone⟩
  imodintro
  iexists h
  iframe Hh
  iintro %c %ok ⟨-, Hh⟩
  cases ok with
  | false =>
    rw [ite_eq_right (by decide)]
    icases Hh with ⟨%zero, Hh⟩
    subst zero
    icases Hdone with ⟨Hdone, -⟩
    imod Hdone $$ Hh with -
    iintro !> -
    iapply HΦ $$ %(W64 0) %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  | true =>
    rw [ite_eq_left rfl]
    icases Hh with ⟨%fresh, Hh⟩
    icases Hdone with ⟨-, Hdone⟩
    imod Hdone $$ %(tcpConn GF c) %fresh Hh with Hc
    iintro !> -
    iapply HΦ $$ %c %true
    simp only [↓reduceIte]
    iexact Hc

/-- Reading from a connection on which the server has sent nothing, and whose version is not known. -/
theorem wp_uploadAll_Read (unique : hpack.Unique) (c max : w64) (own : List NetEvent)
    (single : ∀ e ∈ own, e.carries (tcpConn GF c) = true)
    (silent : ∀ data, .send (tcpConn GF c) data ∉ own)
    (undecided : Wandler.versionOf (received (tcpConn GF c) own) = .undecided) :
    {{ uploadInvAllAt limits hpack γ C ∗ ownOctets γ.conns (tcpConn GF c) own }}
      (App (App (Val (@! tcp.Read)) (Val #c)) (Val #max))
    {{ (d : GoString) (ok : Bool), RET (PairV #d #ok);
        if ok then ownOctets γ.conns (tcpConn GF c) (own ++ [.recv (tcpConn GF c) d]) ∗
          [∗list] _k ↦ e ∈ versionUploadsAt limits hpack own (.recv (tcpConn GF c) d), C.brings γ e
        else ownOctets γ.conns (tcpConn GF c) own }} := by
  wp_start as ⟨#Hinv, Hc⟩
  iapply wp_tcpRead
  rw [Std.LawfulSet.diff_empty]
  inext
  imod uploads_undecided limits hpack C γ unique (tcpConn GF c) own single silent undecided $$ Hinv Hc
    with ⟨%h, Hh, Hdone⟩
  imodintro
  iexists h
  iframe Hh
  iintro %d %ok ⟨Hlc, Hh⟩
  cases ok with
  | false =>
    rw [ite_eq_right (by decide)]
    icases Hh with ⟨%nothing, Hh⟩
    subst nothing
    icases Hdone with ⟨Hdone, -⟩
    imod Hdone $$ Hh with Hc
    iintro !> -
    iapply HΦ $$ %(go!"") %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hc
  | true =>
    rw [ite_eq_left rfl]
    icases Hh with ⟨-, Hh⟩
    icases Hdone with ⟨-, Hdone⟩
    imod Hdone $$ %d Hlc Hh with ⟨Hc, Hgiven⟩
    iintro !> -
    iapply HΦ $$ %d %true
    simp only [↓reduceIte]
    iframe

theorem wp_uploadAll_Close (c : w64) :
    {{ uploadInvAllAt limits hpack γ C }} (App (Val (@! tcp.Close)) (Val #c))
    {{ RET #(); (True : IProp GF) }} := by
  wp_start as #Hinv
  iapply wp_tcpClose
  rw [Std.LawfulSet.diff_empty]
  inext
  imod uploadAll_close limits hpack C γ (tcpConn GF c) $$ Hinv with ⟨%h, Hh, Hdone⟩
  imodintro
  iexists h
  iframe Hh
  iintro ⟨-, Hh⟩
  imod Hdone $$ Hh with -
  iintro !> -
  iapply HΦ
  itrivial

end github_com.iasakura.wandler

end proof

end Perennial
