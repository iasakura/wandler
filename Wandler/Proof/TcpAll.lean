/-
The functions of package tcp for a server whose connections speak HTTP/1.1 or HTTP/2: what they do
with `httpInvAll`. `Wandler/Proof/Tcp.lean` is the same for `httpInv`.

`wp_Accept_all`, `wp_Read_all` and `wp_Close_all` are for a connection of any version. The others are
for a connection of HTTP/1.1, and `Http1Conn.ofAll` puts them together for `serveRequests`.
-/
module

public import Wandler.Framework.StepsAll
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
variable (limits : Limits) (hpack : H2.Compression) (C : PartsContract GF) (γ : GName)

namespace github_com.iasakura.wandler

/-! ## A connection of any version -/

theorem wp_Accept_all (l max : w64) :
    {{ httpInvAllAt limits hpack γ C }} (App (App (Val (@! tcp.Accept)) (Val #l)) (Val #max))
    {{ (c : w64) (ok : Bool), RET (PairV #c #ok);
        if ok then ownOctets γ (tcpConn GF c) [] else True }} := by
  wp_start as #Hinv
  iapply wp_allAccept limits hpack C γ l Φ $$ Hinv
  isplit
  · iapply HΦ $$ %(W64 0) %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  · iintro %c Hc
    iapply HΦ $$ %c %true
    simp only [↓reduceIte]
    iexact Hc

/-- The caller gets what the arrivals bring. Before the version is known, they are none. -/
theorem wp_Read_all (c max : w64) (own : List NetEvent) :
    {{ httpInvAllAt limits hpack γ C ∗ ownOctets γ (tcpConn GF c) own }}
      (App (App (Val (@! tcp.Read)) (Val #c)) (Val #max))
    {{ (d : GoString) (ok : Bool), RET (PairV #d #ok);
        if ok then ownOctets γ (tcpConn GF c) (own ++ [.recv (tcpConn GF c) d]) ∗
          [∗list] _k ↦ e ∈ versionEventsAt limits hpack own (.recv (tcpConn GF c) d), C.arrival e
        else ownOctets γ (tcpConn GF c) own }} := by
  wp_start as ⟨#Hinv, Hc⟩
  iapply wp_allRead limits hpack C γ c max own Φ $$ Hinv Hc
  isplit
  · iintro Hc
    iapply HΦ $$ %(go!"") %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hc
  · iintro %d Hc Hgiven
    iapply HΦ $$ %d %true
    simp only [↓reduceIte]
    iframe

theorem wp_Close_all (c : w64) :
    {{ httpInvAllAt limits hpack γ C }} (App (Val (@! tcp.Close)) (Val #c))
    {{ RET #(); (True : IProp GF) }} := by
  wp_start as #Hinv
  iapply wp_allClose limits hpack C γ c Φ $$ Hinv
  iapply HΦ
  itrivial

/-! ## A connection of HTTP/1.1 -/

/-- The operation `Read` of the model. -/
theorem wp_readOp_all1 (c max : w64) (rs ss : Bytes) (Φ : val → IProp GF) :
    ⊢ httpInvAllAt limits hpack γ C -∗ ownHttp1 γ (tcpConn GF c) rs ss -∗
      (∀ (d : GoString) (ok : Bool),
        (if ok then ownHttp1 γ (tcpConn GF c) (rs ++ d) ss ∗
            [∗list] k ↦ m ∈ newRequests limits rs d,
              C.toStream.given ⟨tcpConn GF c, (requests limits rs).length + k⟩ m
          else ownHttp1 γ (tcpConn GF c) rs ss) -∗ Φ (PairV #d #ok)) -∗
      WP (ExternalOp tcpExt.name "Read" (Val (PairV #c #max))) {{ Φ }} := by
  iintro #Hinv Hc HΦ
  iapply wp_all1Read limits hpack C γ c max rs ss Φ $$ Hinv Hc
  isplit
  · iintro Hc
    iapply HΦ $$ %(go!"") %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hc
  · iintro %d Hc Hgiven
    iapply HΦ $$ %d %true
    simp only [↓reduceIte]
    iframe

/-- The operation `Write` of the model. -/
theorem wp_writeOp_all1 (c : w64) (rs buf ss a d b : Bytes) (n : Nat) (told : Bool)
    (m : Except Refusal Wandler.Request) (v : Response) (ended : Bool)
    (last : b = [] → ended = true)
    (hss : Sent limits rs buf ss n told) (hr : Renders (questionOf m) v (a ++ d ++ b))
    (hm : (requests limits rs)[n]? = some m) (hbuf : (requests limits buf)[0]? = some m)
    (Φ : val → IProp GF) :
    ⊢ httpInvAllAt limits hpack γ C -∗ ownHttp1 γ (tcpConn GF c) rs (ss ++ a) -∗
      C.toStream.owed ⟨tcpConn GF c, n⟩ v ended m -∗
      (∀ ok : Bool,
        (if ok then ownHttp1 γ (tcpConn GF c) rs (ss ++ a ++ d) ∗
            (⌜b = []⌝ ∨ C.toStream.owed ⟨tcpConn GF c, n⟩ v ended m)
          else True) -∗ Φ #ok) -∗
      WP (ExternalOp tcpExt.name "Write" (Val (PairV #c #(d : GoString)))) {{ Φ }} := by
  iintro #Hinv Hc Howed HΦ
  iapply wp_all1Send limits hpack C γ c rs buf ss a d b n told m v ended last
    hss hr hm hbuf Φ
    $$ Hinv Hc Howed
  isplit
  · iintro Hc Howed
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iframe Hc Howed
  · iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial

theorem wp_Write_continue_all1 (c : w64) (rs buf ss : Bytes) (n : Nat)
    (hss : Sent limits rs buf ss n false)
    (expects : Wandler.expectsContinue limits buf = true) :
    {{ httpInvAllAt limits hpack γ C ∗ ownHttp1 γ (tcpConn GF c) rs ss }}
      (App (App (Val (@! tcp.Write)) (Val #c)) (Val #(Wandler.continueResponse : GoString)))
    {{ (ok : Bool), RET #ok;
        if ok then ownHttp1 γ (tcpConn GF c) rs (ss ++ Wandler.continueResponse) else True }} := by
  wp_start as ⟨#Hinv, Hc⟩
  iapply wp_all1Continue limits hpack C γ c rs buf ss n hss expects Φ $$ Hinv Hc
  isplit
  · iintro Hc
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iexact Hc
  · iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial

/-- A server that keeps `httpInvAllAt limits hpack γ C` serves connections of HTTP/1.1. It gives the
handler the same at the turn of a request as at its arrival. -/
def Http1Conn.ofAll : Http1Conn limits C.toStream where
  inv := httpInvAllAt limits hpack γ C
  own c rs ss := ownHttp1 γ (tcpConn GF c) rs ss
  persistent := inferInstance
  read := wp_readOp_all1 limits hpack C γ
  write c rs buf ss a d b n told m v ended last hss hr hm hbuf :=
    wp_writeOp_all1 limits hpack C γ c rs buf ss a d b n told m v ended last hss hr hm hbuf
  writeContinue c rs buf ss n hss expects :=
    wp_Write_continue_all1 limits hpack C γ c rs buf ss n hss expects
  close := wp_Close_all limits hpack C γ
  turn c rs buf ss n told r _ _ := by
    iintro - Hc Hpre -
    imodintro
    isplitl [Hc]
    · iexact Hc
    · iapply (show C.toStream.queued ⟨tcpConn GF c, n⟩ r ⊢
        C.toStream.pre ⟨tcpConn GF c, n⟩ r from .rfl) $$ Hpre

theorem Http1Conn.ofAll_inv :
    (Http1Conn.ofAll limits hpack C γ).inv = httpInvAllAt limits hpack γ C := rfl

theorem Http1Conn.ofAll_own (c : w64) (rs ss : Bytes) :
    (Http1Conn.ofAll limits hpack C γ).own c rs ss = ownHttp1 γ (tcpConn GF c) rs ss := rfl

end github_com.iasakura.wandler

end proof

end Perennial
