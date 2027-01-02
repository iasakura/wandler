/-
The functions of package tcp on a connection of a server that reads bodies while they arrive: what
they do with `uploadInvAt`.

To requests that are complete such a server answers as any other. `Http1Conn.ofUpload` says so: it
gives the invariant to all that is proved for an `Http1Conn`. `wp_WriteParts_early` is for a request
that is not complete. `Http1Uploads` is what the proofs need of both, so that they are also about a
server on whose other connections the clients speak HTTP/2 (`ServeAllUploads`).
-/
module

public import Wandler.Framework.StepsUploads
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

namespace github_com.iasakura.wandler

variable (limits : Limits) (C : UploadContract GF) (γ : GName)

theorem wp_upload_Accept (l max : w64) :
    {{ uploadInvAt limits γ C }} (App (App (Val (@! tcp.Accept)) (Val #l)) (Val #max))
    {{ (c : w64) (ok : Bool), RET (PairV #c #ok);
        if ok then ownUpload limits γ (tcpConn GF c) [] [] else True }} := by
  wp_start as #Hinv
  iapply wp_tcpAccept
  rw [Std.LawfulSet.diff_empty]
  inext
  imod upload_accept limits C γ $$ Hinv with ⟨%h, Hh, Hdone⟩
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

omit package_sem in
theorem wp_upload_readOp (c max : w64) (rs ss : Bytes) (Φ : val → IProp GF) :
    ⊢ uploadInvAt limits γ C -∗ ownUpload limits γ (tcpConn GF c) rs ss -∗
      (∀ (d : GoString) (ok : Bool),
        (if ok then ownUpload limits γ (tcpConn GF c) (rs ++ d) ss ∗
            [∗list] k ↦ m ∈ newRequests limits rs d,
              C.toStream.given ⟨tcpConn GF c, (requests limits rs).length + k⟩ m
          else ownUpload limits γ (tcpConn GF c) rs ss) -∗ Φ (PairV #d #ok)) -∗
      WP (ExternalOp tcpExt.name "Read" (Val (PairV #c #max))) {{ Φ }} := by
  iintro #Hinv Hc HΦ
  iapply wp_tcpRead
  rw [Std.LawfulSet.diff_empty]
  inext
  imod upload_recv limits C γ (tcpConn GF c) rs ss $$ Hinv Hc with ⟨%h, Hh, Hdone⟩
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
    icases Hh with ⟨%got, Hh⟩
    icases Hdone with ⟨-, Hdone⟩
    imod Hdone $$ %d Hlc Hh with ⟨Hc, Hgiven⟩
    iintro !> -
    iapply HΦ $$ %d %true
    simp only [↓reduceIte]
    iframe

omit package_sem in
theorem wp_upload_writeOp (c : w64) (rs buf ss a d b : Bytes) (n : Nat) (told : Bool)
    (m : Except Refusal Wandler.Request) (v : Response) (ended : Bool)
    (last : b = [] → ended = true) (hss : Sent limits rs buf ss n told)
    (hr : Renders (questionOf m) v (a ++ d ++ b))
    (hm : (requests limits rs)[n]? = some m) (hbuf : (requests limits buf)[0]? = some m)
    (Φ : val → IProp GF) :
    ⊢ uploadInvAt limits γ C -∗ ownUpload limits γ (tcpConn GF c) rs (ss ++ a) -∗
      C.toStream.owed ⟨tcpConn GF c, n⟩ v ended m -∗
      (∀ ok : Bool,
        (if ok then ownUpload limits γ (tcpConn GF c) rs (ss ++ a ++ d) ∗
            (⌜b = []⌝ ∨ C.toStream.owed ⟨tcpConn GF c, n⟩ v ended m)
          else True) -∗ Φ #ok) -∗
      WP (ExternalOp tcpExt.name "Write" (Val (PairV #c #(d : GoString)))) {{ Φ }} := by
  iintro #Hinv Hc HP HΦ
  iapply wp_tcpWrite c d (fun rest => iprop(∃ before, ⌜d = before ++ rest⌝ ∗
    ownUpload limits γ (tcpConn GF c) rs (ss ++ (a ++ before)) ∗
      (⌜rest ++ b = []⌝ ∨ C.toStream.owed ⟨tcpConn GF c, n⟩ v ended m))) Φ
    $$ [] [Hc HP] [HΦ]
  · iintro !> %d₁ %d₂ %Hd ⟨%before, %Hbefore, Hc, HP⟩ Hlc
    icases HP with (%Hnil | HP)
    · exact absurd (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 Hnil).1).1 Hd
    imod upload_send limits C γ (tcpConn GF c) rs buf ss (a ++ before) d₁ (d₂ ++ b) n told m v ended
      (fun none => last (List.append_eq_nil_iff.1 none).2) hss
      (by rw [Hbefore] at hr; simpa using hr) Hd hm hbuf $$ Hinv Hc HP Hlc with ⟨%h, Hh, Hdone⟩
    imodintro
    iexists h
    iframe Hh
    iintro - Hh
    imod Hdone $$ Hh with ⟨Hc, HP⟩
    imodintro
    iexists before ++ d₁
    rw [show ss ++ (a ++ (before ++ d₁)) = ss ++ (a ++ before) ++ d₁ by simp]
    iframe Hc HP
    ipureintro; simpa using Hbefore
  · iexists []
    rw [List.append_nil]
    iframe Hc
    isplitr
    · ipureintro; rfl
    · iright; iexact HP
  · isplit
    · iintro ⟨%before, %Hbefore, Hc, HP⟩
      rw [List.append_nil] at Hbefore
      subst Hbefore
      rw [List.nil_append, ← List.append_assoc]
      iapply HΦ $$ %true
      simp only [↓reduceIte]
      iframe Hc HP
    · iintro %rest -
      iapply HΦ $$ %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial

theorem wp_upload_Write_continue (c : w64) (rs buf ss : Bytes) (n : Nat)
    (hss : Sent limits rs buf ss n false) (expects : Wandler.expectsContinue limits buf = true) :
    {{ uploadInvAt limits γ C ∗ ownUpload limits γ (tcpConn GF c) rs ss }}
      (App (App (Val (@! tcp.Write)) (Val #c)) (Val #(Wandler.continueResponse : GoString)))
    {{ (ok : Bool), RET #ok;
        if ok then ownUpload limits γ (tcpConn GF c) rs (ss ++ Wandler.continueResponse)
          else True }} := by
  wp_start as ⟨#Hinv, Hc⟩
  iapply wp_tcpWrite c Wandler.continueResponse (fun rest => iprop(∃ a,
    ⌜Wandler.continueResponse = a ++ rest⌝ ∗
    ownUpload limits γ (tcpConn GF c) rs (ss ++ a))) Φ $$ [] [Hc] [HΦ]
  · iintro !> %d₁ %d₂ - ⟨%a, %Ha, Hc⟩ -
    imod upload_continue limits C γ (tcpConn GF c) rs buf ss a d₁ d₂ n hss expects
      (by rw [List.append_assoc, ← Ha]) $$ Hinv Hc with ⟨%h, Hh, Hdone⟩
    imodintro
    iexists h
    iframe Hh
    iintro - Hh
    imod Hdone $$ Hh with Hc
    imodintro
    iexists a ++ d₁
    rw [← List.append_assoc]
    iframe Hc
    ipureintro; simpa using Ha
  · iexists []
    rw [List.append_nil]
    iframe Hc
    ipureintro; rfl
  · isplit
    · iintro ⟨%a, %Ha, Hc⟩
      rw [List.append_nil] at Ha
      rw [Ha]
      iapply HΦ $$ %true
      simp only [↓reduceIte]
      iexact Hc
    · iintro %rest -
      iapply HΦ $$ %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial

theorem wp_upload_Close (c : w64) :
    {{ uploadInvAt limits γ C }} (App (Val (@! tcp.Close)) (Val #c))
    {{ RET #(); (True : IProp GF) }} := by
  wp_start as #Hinv
  iapply wp_tcpClose
  rw [Std.LawfulSet.diff_empty]
  inext
  imod upload_close limits C γ (tcpConn GF c) $$ Hinv with ⟨%h, Hh, Hdone⟩
  imodintro
  iexists h
  iframe Hh
  iintro ⟨-, Hh⟩
  imod Hdone $$ Hh with -
  iintro !> -
  iapply HΦ
  itrivial

/-- A server that keeps `uploadInvAt limits γ C` answers complete requests as any other server of
HTTP/1.1, for the contract `C.toStream`. -/
def Http1Conn.ofUpload : Http1Conn limits C.toStream where
  inv := uploadInvAt limits γ C
  own c rs ss := ownUpload limits γ (tcpConn GF c) rs ss
  persistent := inferInstance
  read := wp_upload_readOp limits C γ
  write c rs buf ss a d b n told m v ended last hss hr hm hbuf :=
    wp_upload_writeOp limits C γ c rs buf ss a d b n told m v ended last hss hr hm hbuf
  writeContinue c rs buf ss n hss expects :=
    wp_upload_Write_continue limits C γ c rs buf ss n hss expects
  close := wp_upload_Close limits C γ
  turn c rs buf ss n told r hss hm :=
    upload_turn limits C γ (tcpConn GF c) rs buf ss n told r hss hm

theorem Http1Conn.ofUpload_inv : (Http1Conn.ofUpload limits C γ).inv = uploadInvAt limits γ C := rfl

theorem Http1Conn.ofUpload_own (c : w64) (rs ss : Bytes) :
    (Http1Conn.ofUpload limits C γ).own c rs ss = ownUpload limits γ (tcpConn GF c) rs ss := rfl

/-- `head ++ body ++ tail` is the whole response `v` to the request that is arriving. `n` complete
requests have arrived before it and were answered, and `r` is what has arrived of it. The handler
has read `seen` of it. After this response the connection can only be closed. -/
theorem wp_WriteParts_early (c : w64) (rs buf ss : Bytes) (head body tail : GoString) (n : Nat)
    (told : Bool) (r seen : Wandler.Request) (v : Response)
    (hsent : SentForUploads limits rs buf ss n told) (after : afterMessages limits rs = buf)
    (count : (requests limits rs).length = n) (found : arriving limits buf = some r)
    (begins : seen.Begins r) (hr : Renders (questionOf (.ok r)) v (head ++ body ++ tail)) :
    {{ uploadInvAt limits γ C ∗ ownUpload limits γ (tcpConn GF c) rs ss ∗
        C.early ⟨tcpConn GF c, n⟩ seen v }}
      (App (App (App (App (Val (@! tcp.WriteParts)) (Val #c)) (Val #head)) (Val #body)) (Val #tail))
    {{ (ok : Bool), RET #ok; True }} := by
  wp_start as ⟨#Hinv, Hc, HP⟩
  generalize hd : head ++ body ++ tail = d at hr
  ihave Hc := ownUpload_early $$ Hc
  iapply wp_tcpWrite c d (fun rest => iprop(∃ before, ⌜d = before ++ rest⌝ ∗
    ownEarly limits γ (tcpConn GF c) rs (ss ++ before) ∗
      (⌜rest = []⌝ ∨ C.early ⟨tcpConn GF c, n⟩ seen v))) Φ $$ [] [Hc HP] [HΦ]
  · iintro !> %d₁ %d₂ %Hd ⟨%before, %Hbefore, Hc, HP⟩ Hlc
    icases HP with (%Hnil | HP)
    · exact absurd (List.append_eq_nil_iff.1 Hnil).1 Hd
    imod upload_early limits C γ (tcpConn GF c) rs buf ss before d₁ d₂ n told r seen v hsent after
      count found begins (by rw [Hbefore] at hr; simpa using hr) Hd $$ Hinv Hc HP Hlc
      with ⟨%h, Hh, Hdone⟩
    imodintro
    iexists h
    iframe Hh
    iintro - Hh
    imod Hdone $$ Hh with ⟨Hc, HP⟩
    imodintro
    iexists before ++ d₁
    rw [← List.append_assoc]
    iframe Hc HP
    ipureintro; simpa using Hbefore
  · iexists []
    rw [List.append_nil]
    iframe Hc
    isplitr
    · ipureintro; rfl
    · iright; iexact HP
  · isplit
    · iintro -
      iapply HΦ; itrivial
    · iintro %rest -
      iapply HΦ; itrivial

/-- What a server that reads bodies while they arrive needs of a connection of HTTP/1.1: what every
server needs, and what it may do when it has answered before the request was complete. -/
structure Http1Uploads (limits : Limits) (C : UploadContract GF) extends
    Http1Conn limits C.toStream where
  /-- `wp_WriteParts_early` -/
  early : ∀ (c : w64) (rs buf ss : Bytes) (head body tail : GoString) (n : Nat)
      (told : Bool) (r seen : Wandler.Request) (v : Response),
    SentForUploads limits rs buf ss n told → afterMessages limits rs = buf →
    (requests limits rs).length = n → arriving limits buf = some r →
    seen.Begins r → Renders (questionOf (.ok r)) v (head ++ body ++ tail) →
    {{ inv ∗ own c rs ss ∗ C.early ⟨tcpConn GF c, n⟩ seen v }}
      (App (App (App (App (Val (@! tcp.WriteParts)) (Val #c)) (Val #head)) (Val #body)) (Val #tail))
    {{ (ok : Bool), RET #ok; True }}
  /-- `upload_decided`: the request is complete, and the response was decided before. -/
  decided : ∀ (c : w64) (rs buf ss : Bytes) (n : Nat) (told : Bool) (r seen : Wandler.Request)
      (response : Response),
    Sent limits rs buf ss n told → (requests limits rs)[n]? = some (.ok r) → seen.Begins r →
    ⊢ inv -∗ own c rs ss -∗ C.queued ⟨tcpConn GF c, n⟩ r -∗
      C.early ⟨tcpConn GF c, n⟩ seen response -∗ £ 1 ={⊤}=∗
        own c rs ss ∗ C.progress ⟨tcpConn GF c, n⟩ r response true

/-- For `ServeUploads`. -/
def Http1Uploads.ofUpload : Http1Uploads limits C where
  toHttp1Conn := Http1Conn.ofUpload limits C γ
  early := wp_WriteParts_early limits C γ
  decided c := upload_decided limits C γ (tcpConn GF c)

theorem Http1Uploads.ofUpload_inv :
    (Http1Uploads.ofUpload limits C γ).inv = uploadInvAt limits γ C := rfl

theorem Http1Uploads.ofUpload_own (c : w64) (rs ss : Bytes) :
    (Http1Uploads.ofUpload limits C γ).own c rs ss = ownUpload limits γ (tcpConn GF c) rs ss := rfl

end github_com.iasakura.wandler

end proof

end Perennial
