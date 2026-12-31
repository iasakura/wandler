/-
`Serve` meets its specification (`Wandler/Spec/Serve.lean`).

`serveConn` owns its connection. At the start of each round of its loop, the buffer holds what
follows the requests that it has answered (`Left`), the bytes sent end where a response ends
(`Settled`), and for each request in the buffer it has what the contract gives (`pending`).
-/
module

public import Wandler.Http.Loop
public import Wandler.Framework.Steps
public import Wandler.Proof.Render
public import Wandler.Spec.Serve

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

/-! ## The functions of package tcp -/

theorem wp_Listen (addr : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! tcp.Listen)) (Val #addr))
    {{ (l : w64) (ok : Bool), RET (PairV #l #ok); True }} := by
  wp_start
  iapply wp_tcpListen
  iintro %l %ok
  iapply HΦ
  itrivial

theorem wp_Accept (C : Contract GF) (γ : GName) (l : w64) :
    {{ httpInvAt γ C }} (App (Val (@! tcp.Accept)) (Val #l))
    {{ (c : w64), RET #c; ownConn γ c [] [] }} := by
  wp_start as #Hinv
  iapply wp_httpAccept C γ l Φ $$ Hinv
  iintro %c Hc
  iapply HΦ $$ Hc

theorem wp_Read (C : Contract GF) (γ : GName) (c max : w64) (rs ss : Bytes) :
    {{ httpInvAt γ C ∗ ownConn γ c rs ss }}
      (App (App (Val (@! tcp.Read)) (Val #c)) (Val #max))
    {{ (d : GoString) (ok : Bool), RET (PairV #d #ok);
        if ok then ownConn γ c (rs ++ d) ss ∗
          [∗list] k ↦ m ∈ newRequests rs d, C.given ⟨c, (requests rs).length + k⟩ m
        else ownConn γ c rs ss }} := by
  wp_start as ⟨#Hinv, Hc⟩
  iapply wp_httpRead C γ c max rs ss Φ $$ Hinv Hc
  isplit
  · iintro Hc
    iapply HΦ $$ %(go!"") %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hc
  · iintro %d - Hc Hgiven
    iapply HΦ $$ %d %true
    simp only [↓reduceIte]
    iframe

theorem wp_Write (C : Contract GF) (γ : GName) (c : w64) (rs ss : Bytes) (n : Nat)
    (m : Option Wandler.Request) (v : Response) (closing : Bool) (hv : v.Valid) (hss : Settled ss)
    (hn : (messages Wandler.parseResponse parseResponse_stable.lt ss).length = n)
    (hm : (requests rs)[n]? = some m) :
    {{ httpInvAt γ C ∗ ownConn γ c rs ss ∗ C.owed ⟨c, n⟩ v m }}
      (App (App (Val (@! tcp.Write)) (Val #c)) (Val #(v.render closing : GoString)))
    {{ (ok : Bool), RET #ok;
        if ok then ownConn γ c rs (ss ++ v.render closing) else True }} := by
  wp_start as ⟨#Hinv, Hc, Howed⟩
  iapply wp_httpRespond C γ c rs ss n m v closing hv hss hn hm Φ $$ Hinv Hc Howed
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

theorem wp_Close (C : Contract GF) (γ : GName) (c : w64) :
    {{ httpInvAt γ C }} (App (Val (@! tcp.Close)) (Val #c)) {{ RET #(); (True : IProp GF) }} := by
  wp_start as #Hinv
  iapply wp_httpClose C γ c Φ $$ Hinv
  iapply HΦ
  itrivial

/-! ## Serving a connection -/

/-- What the contract gives for the messages of `buf`, the first of which is number `n`. -/
def pending (C : Contract GF) (c : Conn) (buf : Bytes) (n : Nat) : IProp GF :=
  iprop([∗list] k ↦ m ∈ requests buf, C.given ⟨c, n + k⟩ m)

omit [HasExt tcpExt] sem package_sem in
theorem pending_more (C : Contract GF) (c : Conn) {buf : Bytes} (n : Nat)
    (h : Wandler.parseRequest buf = .more) : ⊢ pending C c buf n := by
  rw [pending, show requests buf = [] from messages_more parseRequest_stable h]
  iapply BigSepL.bigSepL_nil.2
  itrivial

omit [HasExt tcpExt] sem package_sem in
theorem pending_done (C : Contract GF) (c : Conn) {buf rest : Bytes} {r : Wandler.Request} (n : Nat)
    (h : Wandler.parseRequest buf = .done r rest) :
    pending C c buf n ⊢ C.queued ⟨c, n⟩ r ∗ pending C c rest (n + 1) := by
  rw [pending, show requests buf = some r :: requests rest from messages_done parseRequest_stable h]
  iintro H
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hr, Hrest⟩
  isplitl [Hr]
  · rw [Nat.add_zero, Contract.given]; iexact Hr
  · unfold pending
    iapply BigSepL.bigSepL_mono (fun {k m} _ => by
      rw [show n + 1 + k = n + (k + 1) by omega]) $$ Hrest

omit [HasExt tcpExt] in
/-- A handler for `C` does not panic, so `callHandler` returns true, and never calls `logPanic`. -/
theorem wp_callHandler (C : Contract GF) (h : GoInterfaceOk) (w p : Loc) (i : ReqId)
    (r : Wandler.Request) :
    {{ isHandler C h ∗ ownRequest p r ∗ ownWriter w .initial ∗ C.pre i r }}
      (App (App (App (Val (@! callHandler)) (Val #(interface.ok h))) (Val #w)) (Val #p))
    {{ (v : Response), RET #true; ownWriter w v ∗ ⌜v.Valid⌝ ∗ C.post i r v }} := by
  wp_start as ⟨#Hh, Hr, Hw, Hpre⟩
  unfold isHandler
  wp_auto
  wp_apply wp_with_defer_recover as %defer %pnc defer pnc
  wp_apply Hh $$ [$Hr $Hw $Hpre] as %v Hv
  wp_apply wp_recoverPanic $$ [$pnc] as pnc
  iapply HΦ $$ Hv

theorem wp_serveConn (C : Contract GF) (γ : GName) (c : w64) (h : GoInterfaceOk) :
    {{ httpInvAt γ C ∗ isHandler C h ∗ ownConn γ c [] [] }}
      (App (App (Val (@! serveConn)) (Val #c)) (Val #(interface.ok h)))
    {{ RET #(); (True : IProp GF) }} := by
  wp_start as ⟨#Hinv, #Hhandler, Hc⟩
  unfold needMore refused
  wp_auto
  wp_apply wp_RemoteAddr as %addr -
  ihave HI : (∃ (buf rs ss : GoString) (n : Nat),
      "buf" ∷ buf_ptr ↦ buf ∗
      "Hc" ∷ ownConn γ c rs ss ∗ "Hpending" ∷ pending C c buf n ∗
      "%Hleft" ∷ ⌜Left rs buf n⌝ ∗ "%Hss" ∷ ⌜Settled ss⌝ ∗
      "%Hn" ∷ ⌜(messages Wandler.parseResponse parseResponse_stable.lt ss).length = n⌝ : IProp GF)
      $$ [buf Hc]
  · iexists [], [], [], 0
    iframe
    isplitl []
    · iapply pending_more; decide
    ipureintro
    exact ⟨left_nil, settled_nil, by
      rw [messages_more parseResponse_stable (bs := []) (by decide)]; rfl⟩
  wp_for HI
  have Hnext := Hleft.next?
  wp_apply wp_parseRequest as %verdict %p %rest Hparsed
  cases Hparse : Wandler.parseRequest buf with
  | more =>
    icases Hparsed with %Hverdict
    subst Hverdict
    wp_auto
    unfold readSize
    wp_apply wp_Read C γ c (W64 16384) rs ss $$ [$Hinv $Hc] as %d %ok Hread
    cases ok with
    | false =>
      wp_auto
      wp_for_post
      wp_apply wp_Close C γ c $$ Hinv
      iapply HΦ; itrivial
    | true =>
      simp only [↓reduceIte]
      icases Hread with ⟨Hc, Hgiven⟩
      wp_auto
      wp_for_post
      iframe
      obtain ⟨Hlen, Hnew⟩ := Hleft.newRequests Hparse d
      iexists buf ++ d, rs ++ d, ss, n
      rw [Hnew, Hlen]
      unfold pending
      iframe
      ipureintro; exact ⟨Hleft.recv d, Hss, Hn⟩
  | bad =>
    icases Hparsed with %Hverdict
    subst Hverdict
    wp_auto
    ihave Hnil : (slice.nil ↦* Response.badRequest.fields.map Wandler.Field.toGo : IProp GF) $$ []
    · rw [show Response.badRequest.fields.map Wandler.Field.toGo = [] from rfl]; iapply ownSlice_nil
    wp_apply wp_string_to_bytes as %body ⟨Hbody, -⟩
    rw [show (go!"Bad Request\n" : GoString) = Response.badRequest.body by decide,
      show W64 400 = W64 (Response.badRequest.status : Int) from rfl]
    wp_apply wp_renderResponse Response.badRequest slice.nil body _ _ true (by decide)
      $$ [$Hnil $Hbody] as -
    wp_apply wp_Write C γ c rs ss n none .badRequest true (by decide) Hss Hn
      (by rw [Hnext, show requests buf = [none] from messages_bad parseRequest_stable Hparse]; rfl)
      $$ [$Hinv $Hc] as %ok -
    · unfold Contract.owed; ipureintro; rfl
    wp_for_post
    wp_apply wp_Close C γ c $$ Hinv
    iapply HΦ; itrivial
  | done r rest' =>
    icases Hparsed with ⟨%Hverdict, Hr⟩
    obtain ⟨rfl, rfl⟩ := Hverdict
    have Hmsg : (requests rs)[n]? = some (some r) := by
      rw [Hnext, show requests buf = some r :: requests rest from
        messages_done parseRequest_stable Hparse]; rfl
    wp_auto_lc 1
    wp_apply wp_wantsClose $$ [$Hr] as Hr
    unfold ownRequest
    icases Hr with ⟨%reqFields, %-, Hr, HreqFields⟩
    wp_auto
    icases pending_done C c n Hparse $$ Hpending with ⟨Hqueued, Hpending⟩
    imod http_turn C γ c rs ss n r Hn Hmsg $$ Hinv Hc Hqueued Hlc1 with ⟨Hc, Hpre⟩
    ihave Hw : (ownWriter «$r0_ptr» .initial : IProp GF) $$ [«$r0»]
    · unfold ownWriter Response.initial
      iexists slice.nil, slice.nil
      iframe
      rw [List.map_nil]
      isplitl []
      · iapply ownSlice_nil
      isplitl []
      · iapply ownSliceCap_nil
      isplitl []
      · iapply ownSlice_nil
      · iapply ownSliceCap_nil
    wp_apply wp_callHandler C h _ _ ⟨c, n⟩ r $$ [$Hhandler Hr HreqFields $Hw $Hpre] as %v ⟨Hw, %Hvalid, Hpost⟩
    · unfold ownRequest
      iexists reqFields, addr
      iframe
    unfold ownWriter
    icases Hw with ⟨%fields, %body, Hw, Hfields, -, Hbody, -⟩
    have Hstatus : v.status < 2 ^ 64 := by have := Hvalid.1.2.1; omega
    wp_auto
    wp_apply wp_renderResponse v fields body _ _ r.wantsClose Hstatus $$ [$Hfields $Hbody] as -
    wp_apply wp_Write C γ c rs ss n (some r) v r.wantsClose Hvalid Hss Hn Hmsg
      $$ [$Hinv $Hc Hpost] as %ok Hc
    · unfold Contract.owed; iexact Hpost
    cases ok with
    | false =>
      wp_auto
      wp_for_post
      wp_apply wp_Close C γ c $$ Hinv
      iapply HΦ; itrivial
    | true =>
    simp only [↓reduceIte]
    cases r.wantsClose with
    | true =>
      wp_auto
      wp_for_post
      wp_apply wp_Close C γ c $$ Hinv
      iapply HΦ; itrivial
    | false =>
    wp_auto
    wp_for_post
    iframe
    iexists rest, rs, ss ++ v.render false, n + 1
    iframe
    ipureintro
    refine ⟨Hleft.done Hparse, Hss.render Hvalid false, ?_⟩
    have := messages_render Hvalid false []
    rw [List.append_nil, messages_more parseResponse_stable (bs := []) (by decide)] at this
    rw [Hss, this, List.length_append, Hn]; rfl

/-- `Serve` keeps the contract, whatever the application. -/
theorem wp_Serve : Serve.spec (GF := GF) := by
  intro C l h
  wp_start as ⟨#Hh, #Hinv⟩
  unfold httpInv
  icases Hinv with ⟨%γ, #Hinv⟩
  wp_auto
  ihave HI : (iprop(True) : IProp GF) $$ []
  · itrivial
  wp_for HI
  wp_apply wp_Accept C γ l $$ Hinv as %c Hc
  wp_apply wp_fork $$ [Hc]
  · wp_apply wp_serveConn C γ c h $$ [$Hinv $Hh $Hc]
    ipureintro; simp
  wp_for_post
  iframe

end github_com.iasakura.wandler

end proof

end Perennial
