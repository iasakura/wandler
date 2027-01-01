/-
The functions of package tcp, as the proofs of the server use them: what they do with the framework's
invariant.
-/
module

public import Wandler.Framework.Steps
public import Wandler.Http.Loop
public import Wandler.Proof.Base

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

theorem wp_Listen (addr : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! tcp.Listen)) (Val #addr))
    {{ (l : w64) (ok : Bool), RET (PairV #l #ok); True }} := by
  wp_start
  iapply wp_tcpListen
  iintro %l %ok
  iapply HΦ
  itrivial

theorem wp_ListenTLS (addr certificateFile keyFile : GoString) :
    {{ (True : IProp GF) }}
      (App (App (App (Val (@! tcp.ListenTLS)) (Val #addr)) (Val #certificateFile)) (Val #keyFile))
    {{ (l : w64) (ok : Bool), RET (PairV #l #ok); True }} := by
  wp_start
  iapply wp_tcpListen
  iintro %l %ok
  iapply HΦ
  itrivial

theorem wp_CloseListener (l : w64) :
    {{ (True : IProp GF) }} (App (Val (@! tcp.CloseListener)) (Val #l)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ
  itrivial

theorem wp_Accept (limits : Limits) (C : StreamContract GF) (γ : GName) (l max : w64) :
    {{ httpInvAt limits γ C }} (App (App (Val (@! tcp.Accept)) (Val #l)) (Val #max))
    {{ (c : w64) (ok : Bool), RET (PairV #c #ok);
        if ok then ownConn γ (tcpConn GF c) [] [] else True }} := by
  wp_start as #Hinv
  iapply wp_httpAccept limits C γ l Φ $$ Hinv
  isplit
  · iapply HΦ $$ %(W64 0) %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  · iintro %c Hc
    iapply HΦ $$ %c %true
    simp only [↓reduceIte]
    iexact Hc

/-- The operation `Read` of the model, which `tcp.Read` and `tcp.ReadFull` are. -/
theorem wp_readOp (limits : Limits) (C : StreamContract GF) (γ : GName) (c max : w64)
    (rs ss : Bytes) (Φ : val → IProp GF) :
    ⊢ httpInvAt limits γ C -∗ ownConn γ (tcpConn GF c) rs ss -∗
      (∀ (d : GoString) (ok : Bool),
        (if ok then ownConn γ (tcpConn GF c) (rs ++ d) ss ∗
            [∗list] k ↦ m ∈ newRequests limits rs d,
              C.given ⟨tcpConn GF c, (requests limits rs).length + k⟩ m
          else ownConn γ (tcpConn GF c) rs ss) -∗ Φ (PairV #d #ok)) -∗
      WP (ExternalOp tcpExt.name "Read" (Val (PairV #c #max))) {{ Φ }} := by
  iintro #Hinv Hc HΦ
  iapply wp_httpRead limits C γ c max rs ss Φ $$ Hinv Hc
  isplit
  · iintro Hc
    iapply HΦ $$ %(go!"") %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hc
  · iintro %d - Hc Hgiven
    iapply HΦ $$ %d %true
    simp only [↓reduceIte]
    iframe

/-- A deadline takes nothing and gives nothing: `Read` may fail with it or without. -/
theorem wp_SetReadDeadline (c seconds : w64) :
    {{ (True : IProp GF) }} (App (App (Val (@! tcp.SetReadDeadline)) (Val #c)) (Val #seconds))
    {{ RET #(); True }} := by
  wp_start
  iapply HΦ
  itrivial

/-- Waiting takes nothing and gives nothing: `Read` may wait after it or not. -/
theorem wp_Wait (c max : w64) :
    {{ (True : IProp GF) }} (App (App (Val (@! tcp.Wait)) (Val #c)) (Val #max))
    {{ RET #(); True }} := by
  wp_start
  iapply HΦ
  itrivial

theorem wp_SetIdleTimeout (c seconds : w64) :
    {{ (True : IProp GF) }} (App (App (Val (@! tcp.SetIdleTimeout)) (Val #c)) (Val #seconds))
    {{ RET #(); True }} := by
  wp_start
  iapply HΦ
  itrivial

/-- `d` is a piece of the bytes `a ++ d ++ b` of a response, and the whole of it if `a` and `b` are
empty. What is owed for the response is taken with the last piece. This is the operation `Write` of
the model, which `tcp.Write` and `tcp.WriteParts` are. -/
theorem wp_writeOp (limits : Limits) (C : StreamContract GF) (γ : GName) (c : w64)
    (rs buf ss a d b : Bytes) (n : Nat) (told : Bool) (m : Except Refusal Wandler.Request)
    (v : Response) (ended : Bool) (last : b = [] → ended = true)
    (hss : Sent limits rs buf ss n told) (hr : Renders (questionOf m) v (a ++ d ++ b))
    (hm : (requests limits rs)[n]? = some m) (hbuf : (requests limits buf)[0]? = some m)
    (Φ : val → IProp GF) :
    ⊢ httpInvAt limits γ C -∗ ownConn γ (tcpConn GF c) rs (ss ++ a) -∗
      C.owed ⟨tcpConn GF c, n⟩ v ended m -∗
      (∀ ok : Bool,
        (if ok then ownConn γ (tcpConn GF c) rs (ss ++ a ++ d) ∗
            (⌜b = []⌝ ∨ C.owed ⟨tcpConn GF c, n⟩ v ended m)
          else True) -∗ Φ #ok) -∗
      WP (ExternalOp tcpExt.name "Write" (Val (PairV #c #(d : GoString)))) {{ Φ }} := by
  iintro #Hinv Hc Howed HΦ
  iapply wp_httpSend limits C γ c rs buf ss a d b n told m v ended last hss hr hm hbuf Φ
    $$ Hinv Hc Howed
  isplit
  · iintro Hc Howed
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iframe Hc Howed
  · iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial

theorem wp_Write_continue (limits : Limits) (C : StreamContract GF) (γ : GName) (c : w64)
    (rs buf ss : Bytes) (n : Nat) (hss : Sent limits rs buf ss n false)
    (expects : Wandler.expectsContinue limits buf = true) :
    {{ httpInvAt limits γ C ∗ ownConn γ (tcpConn GF c) rs ss }}
      (App (App (Val (@! tcp.Write)) (Val #c)) (Val #(Wandler.continueResponse : GoString)))
    {{ (ok : Bool), RET #ok;
        if ok then ownConn γ (tcpConn GF c) rs (ss ++ Wandler.continueResponse) else True }} := by
  wp_start as ⟨#Hinv, Hc⟩
  iapply wp_httpContinue limits C γ c rs buf ss n hss expects Φ $$ Hinv Hc
  isplit
  · iintro Hc
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iexact Hc
  · iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial

theorem wp_RemoteAddr (c : w64) :
    {{ (True : IProp GF) }} (App (Val (@! tcp.RemoteAddr)) (Val #c))
    {{ (addr : GoString), RET #addr; True }} := by
  wp_start
  iapply wp_tcpRemoteAddr
  iintro %addr
  iapply HΦ
  itrivial

theorem wp_Close (limits : Limits) (C : StreamContract GF) (γ : GName) (c : w64) :
    {{ httpInvAt limits γ C }} (App (Val (@! tcp.Close)) (Val #c))
    {{ RET #(); (True : IProp GF) }} := by
  wp_start as #Hinv
  iapply wp_httpClose limits C γ c Φ $$ Hinv
  iapply HΦ
  itrivial

end github_com.iasakura.wandler

end proof

end Perennial
