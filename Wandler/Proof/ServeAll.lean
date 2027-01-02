/-
`ServeAll` meets its specification (`Wandler/Spec/ServeAll.lean`).

`serveAnyConn` reads until the bytes of the client say which version of HTTP it speaks. Until then
the history says nothing about the connection. The bytes that decide for HTTP/1.1 bring all the
requests among those received, and `serveRequests` goes on, as it does for `Serve`
(`Wandler/Proof/Serve.lean`). Those that decide for HTTP/2 bring what the frames among them
complete, and `serveHTTP2` goes on (`Wandler/Proof/H2Conn.lean`).
-/
module

public import Wandler.Proof.H2Conn
public import Wandler.Proof.Serve
public import Wandler.Proof.TcpAll
public import Wandler.Spec.ServeAll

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

/-! ## The version -/

/-- The constant of `versions.go` for a version. -/
def versionWord : Wandler.Version → w64
  | .undecided => W64 0
  | .http1 => W64 1
  | .http2 => W64 2

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx hG sem package_sem in
theorem versionOf_short {received start rest : Bytes} (split : H2.clientPreface = start ++ rest)
    (size : received.length = start.length) (short : received.length < H2.clientPreface.length) :
    Wandler.versionOf received = if received = start then .undecided else .http1 := by
  unfold Wandler.versionOf
  rw [ite_eq_right (fun whole => by have := whole.length_le; omega)]
  have same : received <+: H2.clientPreface ↔ received = start := by
    rw [split, List.prefix_iff_eq_take, size, List.take_left]
  by_cases h : received = start
  · rw [ite_eq_left (same.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun part => h (same.1 part)), ite_eq_right h]

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx hG sem package_sem in
theorem versionOf_long {received : Bytes} (long : H2.clientPreface.length ≤ received.length) :
    Wandler.versionOf received =
      if received.take H2.clientPreface.length = H2.clientPreface then .http2 else .http1 := by
  unfold Wandler.versionOf
  have same : H2.clientPreface <+: received ↔
      received.take H2.clientPreface.length = H2.clientPreface := by
    rw [List.prefix_iff_eq_take, eq_comm]
  by_cases h : received.take H2.clientPreface.length = H2.clientPreface
  · rw [ite_eq_left (same.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun whole => h (same.1 whole)), ite_eq_right h, ite_eq_right]
    intro part
    have all := part.eq_of_length_le long
    exact h (by rw [all, List.take_length])

omit [HasExt tcpExt] in
theorem wp_versionOf (received : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! versionOf)) (Val #received))
    {{ RET #(versionWord (Wandler.versionOf received)); (True : IProp GF) }} := by
  wp_start as -
  unfold clientPreface undecided http1 http2
  wp_auto
  wp_apply wp_string_len as %Hlen
  have whole : (go!"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n" : GoString) = H2.clientPreface := by decide
  have size : H2.clientPreface.length = 24 := by decide
  rw [whole]
  by_cases short : received.length < 24
  · rw [decide_true_of (by word)]
    wp_auto
    obtain ⟨start, rest, split, same⟩ : ∃ start rest : GoString,
        H2.clientPreface = start ++ rest ∧ received.length = start.length :=
      ⟨H2.clientPreface.take received.length, H2.clientPreface.drop received.length, by simp,
        by rw [List.length_take]; omega⟩
    rw [versionOf_short split same (by omega), split,
      slice_to (by rw [← split, size]; decide) same]
    wp_auto
    by_cases part : received = start
    · rw [decide_true_of part, ite_eq_left part,
        show versionWord .undecided = W64 0 from rfl]
      wp_auto
      iapply HΦ; itrivial
    · rw [decide_false_of part, ite_eq_right part,
        show versionWord .http1 = W64 1 from rfl]
      wp_auto
      iapply HΦ; itrivial
  · rw [decide_false_of (by word)]
    wp_auto
    rw [ite_eq_left (by refine ⟨?_, ?_, ?_⟩ <;> word),
      show List.take (24 - 0) (List.drop 0 received) = received.take H2.clientPreface.length by
        rw [size]; rfl,
      versionOf_long (by omega)]
    wp_auto
    by_cases starts : received.take H2.clientPreface.length = H2.clientPreface
    · rw [decide_true_of starts, ite_eq_left starts,
        show versionWord .http2 = W64 2 from rfl]
      wp_auto
      iapply HΦ; itrivial
    · rw [decide_false_of starts, ite_eq_right starts,
        show versionWord .http1 = W64 1 from rfl]
      wp_auto
      iapply HΦ; itrivial

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx hG sem package_sem in
/-- A client that speaks HTTP/2 has sent the preface. -/
theorem versionOf_http2 {received : Bytes} (isHttp2 : Wandler.versionOf received = .http2) :
    H2.clientPreface <+: received := by
  unfold Wandler.versionOf at isHttp2
  split at isHttp2
  · assumption
  · split at isHttp2 <;> cases isHttp2

/-! ## A connection whose client chooses the version -/

/-- `readVersion` reads until what has arrived says the version. `own first` is what the server knows of the
connection when `first` has arrived. If the client does not say the version, nothing is left. -/
theorem wp_readVersion (R : Qp → IProp GF) (γs : ServerNames) (s conn : Loc) (c : w64) (q : Qp)
    (config : Config) (inv : IProp GF) [Persistent inv] (own : Bytes → IProp GF)
    (reads : ∀ first, Wandler.versionOf first = .undecided →
      {{ inv ∗ own first }} (App (App (Val (@! tcp.Read)) (Val #c)) (Val #(W64 16384)))
      {{ (d : GoString) (ok : Bool), RET (PairV #d #ok);
          if ok then own (first ++ d) else True }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        inv ∗ isServer γs R s ∗ ownStarted γs conn c q ∗ own [] }}
      (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"readVersion"))
        (Val #conn)) (Val #config))
    {{ (first : GoString), RET (PairV #(versionWord (Wandler.versionOf first)) #first);
        ownStarted γs conn c q ∗
        if Wandler.versionOf first = .undecided then True else own first }} := by
  wp_start as ⟨#Hinv, #Hserver, Hstarted, Hc⟩
  unfold undecided
  ihave #Hnumber : isConn conn c $$ [Hstarted]
  · unfold ownStarted; icases Hstarted with ⟨#H, -⟩; iexact H
  unfold isConn
  wp_auto
  wp_apply wp_SetReadDeadline
  ihave HI : (∃ first : GoString,
      "received" ∷ received_ptr ↦ first ∗
      "version" ∷ version_ptr ↦ versionWord (Wandler.versionOf first) ∗
      "Hstarted" ∷ ownStarted γs conn c q ∗ "Hc" ∷ own first : IProp GF)
      $$ [received version Hstarted Hc]
  · iexists []
    iframe
  wp_for HI
  by_cases isUndecided : Wandler.versionOf first = .undecided
  · rw [isUndecided, decide_true_of (show versionWord .undecided = W64 0 from rfl),
      ite_eq_left rfl]
    wp_auto
    wp_apply wp_server_read γs R _ _ s conn c q _ (reads first isUndecided)
      $$ [$Hinv $Hserver $Hstarted $Hc] as %d %ok ⟨Hstarted, Hread⟩
    cases ok with
    | false =>
      wp_auto
      wp_for_post
      have same : (W64 0 : w64) = versionWord (Wandler.versionOf first) := by rw [isUndecided]; rfl
      rw [show versionWord .undecided = versionWord (Wandler.versionOf first) by rw [isUndecided]]
      iapply HΦ
      iframe Hstarted
      rw [ite_eq_left isUndecided]
      itrivial
    | true =>
      simp only [↓reduceIte]
      wp_auto
      wp_apply wp_versionOf
      wp_for_post
      iframe
      iexists first ++ d
      iframe
  · rw [decide_false_of (show versionWord (Wandler.versionOf first) ≠ W64 0 by
      cases version : Wandler.versionOf first with
      | undecided => exact absurd version isUndecided
      | http1 => decide
      | http2 => decide), ite_eq_right (by simp), ite_eq_right (by simp)]
    wp_auto
    iapply HΦ
    iframe Hstarted
    rw [ite_eq_right isUndecided]
    iexact Hc

/-- What the server knows of a connection when `first` has arrived, which may say the version. -/
def ownFirst (C : PartsContract GF) (config : Config) (γ : GName) (c : w64) (first : Bytes) :
    IProp GF :=
  iprop(∃ own : List NetEvent,
    "Hpending" ∷ (⌜Wandler.versionOf first = .http1⌝ -∗
      pending config.words C.toStream (tcpConn GF c) first 0) ∗
    "Hc" ∷ (if Wandler.versionOf first = .http2 then
      ownHttp2 config.words H2.hpack C γ (tcpConn GF c) (H2.Reading.start H2.hpack)
        (first.drop H2.clientPreface.length) []
      else ownOctets γ (tcpConn GF c) own) ∗
    "%Hfirst" ∷ ⌜received (tcpConn GF c) own = first⌝ ∗
    "%Hsingle" ∷ ⌜∀ e ∈ own, e.carries (tcpConn GF c) = true⌝ ∗
    "%Hsilent" ∷ ⌜∀ data, .send (tcpConn GF c) data ∉ own⌝)

/-- More of `ownFirst` arrives. -/
theorem wp_Read_first (C : PartsContract GF) (config : Config) (γ : GName) (c : w64) (first : Bytes)
    (Hversion : Wandler.versionOf first = .undecided) :
    {{ httpInvAllAt config.words H2.hpack γ C ∗ ownFirst C config γ c first }}
      (App (App (Val (@! tcp.Read)) (Val #c)) (Val #(W64 16384)))
    {{ (d : GoString) (ok : Bool), RET (PairV #d #ok);
        if ok then ownFirst C config γ c (first ++ d) else True }} := by
  iintro %Φ ⟨#Hinv, Hfirst⟩ HΦ
  iunfold ownFirst at Hfirst
  iNamed Hfirst
  rw [Hversion, ite_eq_right (show Wandler.Version.undecided ≠ .http2 by decide)]
  iapply wp_Read_all config.words H2.hpack C γ c _ own $$ [$Hinv $Hc]
  iintro !> %d %ok Hread
  iapply HΦ
  cases ok with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  | true =>
  simp only [↓reduceIte]
  icases Hread with ⟨Hc, Harrived⟩
  unfold ownFirst
  iexists own ++ [.recv (tcpConn GF c) d]
  ihave Hafter : ((⌜Wandler.versionOf (first ++ d) = .http1⌝ -∗
        pending config.words C.toStream (tcpConn GF c) (first ++ d) 0) ∗
      (if Wandler.versionOf (first ++ d) = .http2 then
        ownHttp2 config.words H2.hpack C γ (tcpConn GF c) (H2.Reading.start H2.hpack)
          ((first ++ d).drop H2.clientPreface.length) []
      else ownOctets γ (tcpConn GF c) (own ++ [.recv (tcpConn GF c) d])) : IProp GF)
      $$ [Hc Harrived]
  · by_cases isHttp2 : Wandler.versionOf (first ++ d) = .http2
    · rw [ite_eq_left isHttp2]
      isplitl []
      · iintro %decided
        exact absurd (decided.symm.trans isHttp2) (by decide)
      · rw [← Hfirst] at isHttp2 Hversion ⊢
        iapply http2_start config.words H2.hpack C γ (tcpConn GF c) own d Hsingle Hsilent
          Hversion isHttp2
        iframe
    · rw [ite_eq_right isHttp2]
      iframe Hc
      iintro %decided
      rw [versionEventsAt_decided_http1 Hsingle Hsilent (by rw [Hfirst]; exact Hversion)
        (by rw [Hfirst]; exact decided), Hfirst]
      have shift : inEvent (tcpConn GF c) = fun k m => inEvent (tcpConn GF c) (0 + k) m := by
        funext k m; rw [Nat.zero_add]
      rw [shift, pending]
      iapply arrivals_given C (tcpConn GF c) _ 0 $$ Harrived
  icases Hafter with ⟨Hpending, Hc⟩
  iframe
  ipureintro
  refine ⟨by simp [received_append, received, Hfirst], fun e mem => ?_, fun data mem => ?_⟩
  · rcases List.mem_append.1 mem with old | new
    · exact Hsingle e old
    · rw [List.mem_singleton.1 new]; simp [NetEvent.carries]
  · rcases List.mem_append.1 mem with old | new
    · exact Hsilent data old
    · cases List.mem_singleton.1 new

/-- `serveAnyConn` serves a connection on which nothing has arrived, and closes it. -/
theorem wp_serveAnyConn (R : Qp → IProp GF) [Fractional R] (C : PartsContract GF) (config : Config)
    (γ : GName)
    (γs : ServerNames) (s conn : Loc) (c : w64) (q : Qp) (h : GoInterfaceOk) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        httpInvAllAt config.words H2.hpack γ C ∗ isStreamHandler R C.pre C.toStream.mayGive h ∗
        isLog config.Log' ∗ isServer γs R s ∗ ownStarted γs conn c q ∗ R q ∗
        ownOctets γ (tcpConn GF c) [] }}
      (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"serveAnyConn"))
        (Val #conn)) (Val #(interface.ok h))) (Val #config))
    {{ RET #(); (True : IProp GF) }} := by
  wp_start as ⟨#Hinv, #Hhandler, #Hlog, #Hserver, Hstarted, HR, Hc⟩
  unfold http1 http2
  ihave #Hnumber : isConn conn c $$ [Hstarted]
  · unfold ownStarted; icases Hstarted with ⟨#H, -⟩; iexact H
  unfold isConn
  wp_apply wp_with_defer as %defer defer
  ihave Hc : (ownFirst C config γ c [] : IProp GF) $$ [Hc]
  · unfold ownFirst
    iexists []
    rw [ite_eq_right (show Wandler.versionOf [] ≠ .http2 by decide)]
    iframe
    isplitl []
    · iintro %decided
      exact absurd decided (by decide)
    ipureintro
    exact ⟨rfl, by simp, by simp⟩
  wp_apply wp_readVersion R γs s conn c q config _ _ (wp_Read_first C config γ c)
    $$ [$Hinv $Hserver $Hstarted $Hc] as %first ⟨Hstarted, Hc⟩
  cases Hversion : Wandler.versionOf first with
  | undecided =>
    rw [decide_false_of (show versionWord .undecided ≠ W64 1 by decide)]
    wp_auto
    wp_apply wp_server_finish γs R _ s conn c q (wp_Close_all config.words H2.hpack C γ c)
      $$ [$Hinv $Hserver $Hstarted $HR]
    iapply HΦ; itrivial
  | http1 =>
    rw [ite_eq_right (by decide), decide_true_of (show versionWord .http1 = W64 1 from rfl)]
    iunfold ownFirst at Hc
    iNamed Hc
    rw [Hversion, ite_eq_right (show Wandler.Version.http1 ≠ .http2 by decide)]
    ihave Hpending := Hpending $$ %rfl
    wp_auto
    wp_apply wp_newReader as %p Hreader
    wp_apply wp_requestReader_add config $$ Hreader as Hreader
    have serves := wp_serveRequests R C.toStream config
      (Http1Conn.ofAll config.words H2.hpack C γ) γs s conn c q h p ([] ++ first)
    rw [Http1Conn.ofAll_inv, Http1Conn.ofAll_own, List.nil_append,
      show C.toStream.pre = C.pre from rfl] at serves
    rw [List.nil_append]
    wp_apply serves $$ [$Hinv $Hhandler $Hlog $Hserver $Hstarted $HR $Hreader $Hpending Hc]
      as ⟨Hstarted, HR⟩
    · unfold ownHttp1
      iexists own
      iframe Hc
      ipureintro
      exact ⟨Hfirst, sent_of_no_send Hsilent, Hversion⟩
    wp_apply wp_server_finish γs R _ s conn c q (wp_Close_all config.words H2.hpack C γ c)
      $$ [$Hinv $Hserver $Hstarted $HR]
    iapply HΦ; itrivial
  | http2 =>
    rw [ite_eq_right (by decide), decide_false_of (show versionWord .http2 ≠ W64 1 by decide)]
    iunfold ownFirst at Hc
    iNamed Hc
    rw [Hversion, ite_eq_left (rfl : Wandler.Version.http2 = .http2)]
    wp_auto
    wp_apply wp_string_len as %Hlen
    have size : H2.clientPreface.length = 24 := by decide
    have long := (versionOf_http2 Hversion).length_le
    have all : List.take (sint.nat (W64 (first.length : Int)) - 24) (List.drop 24 first) =
        first.drop H2.clientPreface.length := by
      rw [size, List.take_of_length_le (by rw [List.length_drop]; word)]
    rw [ite_eq_left (by refine ⟨?_, ?_, ?_⟩ <;> word), all]
    wp_auto
    have serves := wp_serveHTTP2 config C
      (Http2Conn.ofAll config.words H2.hpack C H2.hpack_unique γ) c (fun _ _ _ => trivial) R γs s conn
      q h
    rw [Http2Conn.ofAll_inv, Http2Conn.ofAll_own, Http2Conn.ofAll_held] at serves
    wp_apply serves
      $$ [$Hinv $Hhandler $Hlog $Hserver $Hstarted $HR $Hc] as ⟨Hstarted, HR⟩
    wp_apply wp_server_finish γs R _ s conn c q (wp_Close_all config.words H2.hpack C γ c)
      $$ [$Hinv $Hserver $Hstarted $HR]
    iapply HΦ; itrivial

/-! ## The server -/

/-- `ServeAll` keeps the contract, whatever the application, for handlers that may call `Flush`. -/
theorem wp_ServeAll_stream : ServeAll.stream_spec (GF := GF) := by
  intro R _ C l h config
  wp_start as ⟨#Hh, #Hlog, #Hinv, HR⟩
  unfold streamInvAll
  icases Hinv with ⟨%γ, #Hinv⟩
  rw [← words_full]
  wp_auto
  wp_apply wp_withDefaults
  wp_apply wp_newServer R $$ [$HR] as %s %γs ⟨#Hserver, Hserving⟩
  ihave HI : ("Hserving" ∷ ownServing γs : IProp GF) $$ [Hserving]
  · iexact Hserving
  wp_for HI
  wp_apply wp_Accept_all config.full.words H2.hpack C γ l _ $$ Hinv as %c %ok Hc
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
    · have serves := wp_serveAnyConn R C config.full γ γs s conn c q h
      rw [show config.full.Log' = config.Log' from rfl] at serves
      wp_apply serves $$ [$Hinv $Hh $Hlog $Hserver $Hstarted $HR $Hc]
      ipureintro; simp
    wp_for_post
    iframe

/-- `ServeAll` keeps the contract, whatever the application, and returns when no handler runs. -/
theorem wp_ServeAll_returns : ServeAll.returns_spec (GF := GF) := by
  intro R _ C l h config
  iintro %Φ ⟨#Hpkg, #Hh, #Hlog, #Hinv, HR⟩ HΦ
  unfold httpInvAll
  iapply wp_ServeAll_stream R C.onWire.toParts l h config $$ [HR] HΦ
  have streams : isHandlerUsing R C.pre C.post h ⊢
      isStreamHandler R C.onWire.toParts.pre C.onWire.toParts.toStream.mayGive h :=
    OrderedContract.isStreamHandler R C.toOrdered h
  ihave #Hh' := streams $$ Hh
  iframe HR
  iframe #

/-- `ServeAll` keeps the contract, whatever the application. -/
theorem wp_ServeAll : ServeAll.spec (GF := GF) := by
  intro C l h config
  iintro %Φ ⟨#Hpkg, #Hh, #Hlog, #Hinv⟩ HΦ
  iapply wp_ServeAll_returns (fun _ => iprop(True)) C l h config $$ [] HΦ
  ihave #Hh' := isHandler_using C.pre C.post h $$ Hh
  iframe #

end github_com.iasakura.wandler

end proof

end Perennial
