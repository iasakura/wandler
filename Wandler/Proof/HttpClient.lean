/-
`Ask` of `httpclient.go` does what `Procedure.askHttp` says (`Wandler/App/AskHttp.lean`).

`wp_Ask` is the rule for programs that ask another server over HTTP: with `remaining` of an `askHttp`
step, `Ask` returns a response with which the model goes on, or none, with which it may always go on. So
a proof about a program mentions neither the connection nor the bytes.
-/
module

public import Wandler.App.AskHttp
public import Wandler.Proof.Config
public import Wandler.Proof.HttpBody
public import Wandler.Proof.Keep

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt dialExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

namespace github_com.iasakura.wandler

/-! ## The request -/

omit [HasExt tcpExt] [HasExt dialExt] in
theorem wp_isAskable (address : GoString) (p : Loc) (r : Wandler.Request) :
    {{ (ownRequest p r : IProp GF) }}
      (App (App (Val (@! isAskable)) (Val #address)) (Val #p))
    {{ RET #(decide (r.Askable address)); ownRequest p r }} := by
  wp_start as Hr
  unfold ownRequest
  icases Hr with ⟨%s, %addr, Hp, Hs⟩
  generalize Hb : decide (r.Askable address) = b
  have refuse (h : ¬ r.Askable address) : false = b := by rw [← Hb]; exact (decide_eq_false h).symm
  wp_auto
  wp_apply wp_isToken
  cases Htoken : (decide (r.method ≠ []) && r.method.all Byte.isToken) with
  | false =>
    obtain rfl := refuse fun h => by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not] at Htoken
      rcases Htoken with h' | h'
      · exact h' h.method.1
      · exact absurd (h'.symm.trans h.method.2.1) (by decide)
    wp_auto
    iapply HΦ
    iexists s, addr
    iframe
  | true =>
  rw [Bool.and_eq_true, decide_eq_true_iff] at Htoken
  wp_auto
  by_cases Hconnect : r.method = go!"CONNECT"
  · obtain rfl := refuse fun h => h.method.2.2 (Hconnect.trans (by decide))
    erw [decide_true_of Hconnect]
    wp_auto
    iapply HΦ
    iexists s, addr
    iframe
  erw [decide_false_of Hconnect]
  wp_auto
  wp_apply wp_isOriginForm
  wp_join (v := #(!decide (Wandler.isOriginForm r.target = true ∨
      (r.method = ascii "OPTIONS" ∧ r.target = ascii "*")))) at (if: _ then _ else #false) with [Hp r]
  · cases Horigin : Wandler.isOriginForm r.target with
    | true =>
      wp_auto
      iframe; ipureintro; rfl
    | false =>
      wp_auto
      by_cases Hoptions : r.method = go!"OPTIONS"
      · erw [decide_true_of Hoptions]
        wp_auto
        by_cases Hstar : r.target = go!"*"
        · erw [decide_true_of Hstar]
          iframe; ipureintro
          rw [decide_true_of (.inr ⟨Hoptions.trans (by decide), Hstar.trans (by decide)⟩)]
        · erw [decide_false_of Hstar]
          iframe; ipureintro
          rw [decide_false_of fun h => h.elim nofun fun h => Hstar (h.2.trans (by decide))]
      · erw [decide_false_of Hoptions]
        wp_auto
        iframe; ipureintro
        rw [decide_false_of (P := false = true ∨ _) fun h => h.elim nofun fun h => Hoptions (h.1.trans (by decide))]
        rfl
  by_cases Htarget : Wandler.isOriginForm r.target = true ∨
    (r.method = ascii "OPTIONS" ∧ r.target = ascii "*")
  case neg =>
    obtain rfl := refuse fun h => Htarget h.target
    rw [decide_false_of Htarget]
    wp_auto
    iapply HΦ
    iexists s, addr
    iframe
  rw [decide_true_of Htarget]
  wp_auto
  wp_apply wp_lookup s r.fields go!"host" (DFrac.own 1) $$ [$Hs] as ⟨Hs, %Hfew⟩
  have Hcount := values_length r.fields go!"host"
  have Hname : ascii "host" = go!"host" := by decide
  wp_join iprop("host" ∷ host_ptr ↦ r.hostAt address ∗ "address" ∷ address_ptr ↦ address)
    with [host address] as ⟨host, address⟩
  · rw [Request.hostAt, Hname]
    cases Hhosts : Fields.values r.fields go!"host" with
    | nil => iframe
    | cons host hosts =>
      exfalso
      rw [Hhosts, List.length_cons] at Hif Hcount
      have : W64 ((hosts.length + 1 : Nat) : Int) = W64 0 := by simpa using Hif
      word
  · rw [Request.hostAt, Hname]
    cases Hhosts : Fields.values r.fields go!"host" with
    | nil => exfalso; rw [Hhosts] at Hif; exact Hif rfl
    | cons host hosts => iframe
  by_cases Hhosts : (Fields.values r.fields go!"host").length ≤ 1
  case neg =>
    obtain rfl := refuse fun h => Hhosts (by rw [← Hname]; exact h.host.1)
    rw [decide_true_of (P := uint.Z (W64 1) <
      uint.Z (W64 ((Fields.values r.fields go!"host").length : Int))) (by word)]
    wp_auto
    iapply HΦ
    iexists s, addr
    iframe
  rw [decide_false_of (P := uint.Z (W64 1) <
      uint.Z (W64 ((Fields.values r.fields go!"host").length : Int))) (by word)]
  wp_auto
  wp_apply wp_isHostPort
  cases Hhost : Wandler.isHostPort (r.hostAt address) with
  | false =>
    obtain rfl := refuse fun h => absurd (Hhost.symm.trans h.host.2) (by decide)
    wp_auto
    iapply HΦ
    iexists s, addr
    iframe
  | true =>
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : r.fields.length = sint.nat s.len := by
    simp only [List.length_map] at Hlen; exact Hlen.1
  clear Hlen
  ihave HI : (∃ (before after : List Wandler.Field) (f : Field),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "f" ∷ f_ptr ↦ f ∗
      "%Hsplit" ∷ ⌜r.fields = before ++ after⌝ ∗
      "%Hgood" ∷ ⌜∀ field ∈ before, field.Addable⌝ : IProp GF) $$ [i f]
  · iexists [], r.fields, _
    iframe
    ipureintro; exact ⟨rfl, nofun⟩
  wp_for HI
  cases after with
  | nil =>
    rw [List.append_nil] at Hsplit
    rw [decide_eq_false (p := sint.Z (W64 (before.length : Int)) < sint.Z s.len)
      (by rw [← Hsplit]; word)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    obtain rfl : true = b := by
      rw [← Hb]
      refine (decide_eq_true ?_).symm
      exact ⟨⟨Htoken.1, Htoken.2, fun h => Hconnect (h.trans (by decide))⟩, Htarget,
        by rw [Hsplit]; exact Hgood, by rw [Hname]; exact Hhosts, Hhost⟩
    iapply HΦ
    iexists s, addr
    iframe
  | cons field after =>
    have Hlt : before.length + after.length + 1 = r.fields.length := by rw [Hsplit]; simp; omega
    have Hi : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by word
    rw [decide_eq_true (p := sint.Z (W64 (before.length : Int)) < sint.Z s.len) (by word)]
    simp only [↓reduceIte]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index s _ _ (DFrac.own 1) field.toGo (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hi, Hsplit]; simp
    wp_apply wp_isAddable
    by_cases Haddable : field.Addable
    · rw [decide_true_of Haddable]
      wp_auto
      wp_for_post
      iframe
      iexists before ++ [field], after, field.toGo
      rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
        simp only [List.length_append, List.length_singleton]; word]
      iframe
      ipureintro
      refine ⟨by rw [Hsplit]; simp, fun f hf => ?_⟩
      rcases List.mem_append.1 hf with h | h
      · exact Hgood f h
      · rw [List.mem_singleton.1 h]; exact Haddable
    · obtain rfl := refuse fun h => Haddable (h.fields field (by rw [Hsplit]; simp))
      rw [decide_false_of Haddable]
      wp_auto
      wp_for_post
      iapply HΦ
      iexists s, addr
      iframe

omit [HasExt tcpExt] [HasExt dialExt] in
theorem wp_renderRequest (address : GoString) (p : Loc) (r : Wandler.Request) :
    {{ (ownRequest p r : IProp GF) }}
      (App (App (Val (@! renderRequest)) (Val #address)) (Val #p))
    {{ RET #((r.asSent address).bytes); ownRequest p r }} := by
  wp_start as Hr
  unfold ownRequest
  icases Hr with ⟨%s, %addr, Hp, Hs⟩
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : r.fields.length = sint.nat s.len ∧ r.fields.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  wp_auto
  wp_apply wp_string_to_bytes as %head₀ ⟨Hhead, Hcap⟩
  wp_apply wp_lookup s r.fields go!"host" (DFrac.own 1) $$ [$Hs] as ⟨Hs, -⟩
  have Hcount := values_length r.fields go!"host"
  have Hname : ascii "host" = go!"host" := by decide
  generalize Hstart : r.method ++ go!" " ++ r.target ++ go!" HTTP/1.1" = start
  generalize Hfirst : start ++ (if Fields.values r.fields (ascii "host") = [] then
    crlf ++ (Wandler.Field.mk (ascii "host") address).render else []) = first
  wp_join iprop(∃ h : GoSlice, "head" ∷ head_ptr ↦ h ∗ "Hhead" ∷ h ↦* first ∗
      "Hcap" ∷ ownSliceCap w8 h (DFrac.own 1) ∗ "address" ∷ address_ptr ↦ address)
    with [head Hhead Hcap address] as Hh
  · have Hnone : Fields.values r.fields (ascii "host") = [] := by
      rw [Hname]
      cases h : Fields.values r.fields go!"host" with
      | nil => rfl
      | cons host hosts =>
        exfalso
        rw [h, List.length_cons] at Hif Hcount
        have : W64 ((hosts.length + 1 : Nat) : Int) = W64 0 := by simpa using Hif
        word
    rw [ite_eq_left Hnone] at Hfirst
    wp_apply wp_string_to_bytes as %line ⟨Hline, -⟩
    wp_apply wp_slice_append $$ [$Hhead $Hcap $Hline] as %h' ⟨Hhead, Hcap, -⟩
    isplitr
    · ipureintro; rfl
    iexists h'
    rw [← Hfirst, show crlf ++ (Wandler.Field.mk (ascii "host") address).render =
      go!"\r\nhost: " ++ address by
        show crlf ++ (ascii "host" ++ ascii ": " ++ address) = _
        rw [← List.append_assoc, show crlf ++ (ascii "host" ++ ascii ": ") = go!"\r\nhost: " by decide]]
    iframe
  · have Hsome : ¬ Fields.values r.fields (ascii "host") = [] := by
      rw [Hname]; intro h; rw [h] at Hif; exact Hif rfl
    rw [ite_eq_right Hsome, List.append_nil] at Hfirst
    rw [← Hfirst]
    iexists head₀
    iframe
  icases Hh with ⟨%head₁, head, Hhead, Hcap, address⟩
  ihave HI : (∃ (before after : List Wandler.Field) (f : Field) (h : GoSlice),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "f" ∷ f_ptr ↦ f ∗ "head" ∷ head_ptr ↦ h ∗
      "Hhead" ∷ h ↦* (first ++ before.flatMap (crlf ++ ·.render)) ∗
      "Hcap" ∷ ownSliceCap w8 h (DFrac.own 1) ∗
      "%Hsplit" ∷ ⌜r.fields = before ++ after⌝ : IProp GF) $$ [i f head Hhead Hcap]
  · iexists [], r.fields, _, _
    rw [List.flatMap_nil, List.append_nil]
    iframe
    ipureintro; rfl
  wp_for HI
  cases after with
  | nil =>
    rw [List.append_nil] at Hsplit
    rw [decide_eq_false (p := sint.Z (W64 (before.length : Int)) < sint.Z s.len)
      (by rw [← Hsplit]; word)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_join (v := #r.saysLength) at (if: _ then #true else _) with [Hp r]
    · have Hpost : ascii "POST" = go!"POST" := by decide
      have Hput : ascii "PUT" = go!"PUT" := by decide
      have Hpatch : ascii "PATCH" = go!"PATCH" := by decide
      generalize Hr : r.saysLength = says
      unfold Request.saysLength at Hr
      rw [Hpost, Hput, Hpatch] at Hr
      by_cases Hbody : r.body = []
      · erw [decide_true_of Hbody]
        wp_auto
        by_cases H1 : r.method = go!"POST"
        · erw [decide_true_of H1]
          wp_auto
          iframe; ipureintro; simp [← Hr, H1]
        erw [decide_false_of H1]
        wp_auto
        by_cases H2 : r.method = go!"PUT"
        · erw [decide_true_of H2]
          wp_auto
          iframe; ipureintro; simp [← Hr, H2]
        erw [decide_false_of H2]
        wp_auto
        iframe; ipureintro
        rw [← Hr]
        simp [Hbody, H1, H2]
      · erw [decide_false_of Hbody]
        wp_auto
        iframe; ipureintro; simp [← Hr, Hbody]
    generalize Hsecond : first ++ before.flatMap (crlf ++ ·.render) ++ (if r.saysLength then
      crlf ++ (Wandler.Field.mk (ascii "content-length") (Bytes.ofNat r.body.length)).render else []) =
        second
    generalize Hsays : r.saysLength = says at Hsecond
    wp_join iprop(∃ h : GoSlice, "head" ∷ head_ptr ↦ h ∗ "Hhead" ∷ h ↦* second ∗
        "Hp" ∷ p ↦ Request.mk r.method r.target s r.body r.proto addr ∗ "r" ∷ r_ptr ↦ p)
      with [head Hhead Hcap Hp r] as Hh
    · rw [ite_eq_right (by decide), List.append_nil] at Hsecond
      rw [← Hsecond]
      iexists h
      iframe
    · rw [ite_eq_left rfl] at Hsecond
      wp_apply wp_string_len as %Hl
      wp_apply wp_decimal
      wp_apply wp_string_to_bytes as %line ⟨Hline, -⟩
      wp_apply wp_slice_append $$ [$Hhead $Hcap $Hline] as %h' ⟨Hhead, Hcap, -⟩
      isplitr
      · ipureintro; rfl
      iexists h'
      rw [← Hsecond, show crlf ++ (Wandler.Field.mk (ascii "content-length")
          (Bytes.ofNat r.body.length)).render =
        go!"\r\ncontent-length: " ++ Bytes.ofNat (uint.nat (W64 (r.body.length : Int))) by
          rw [show uint.nat (W64 (r.body.length : Int)) = r.body.length by word]
          show crlf ++ (ascii "content-length" ++ ascii ": " ++ _) = _
          rw [← List.append_assoc, show crlf ++ (ascii "content-length" ++ ascii ": ") =
            go!"\r\ncontent-length: " by decide]]
      iframe
    icases Hh with ⟨%head₂, head, Hhead, Hp, r⟩
    wp_auto
    wp_apply wp_bytes_to_string head₂ second _ $$ [$Hhead] as Hhead
    rw [show second ++ go!"\r\n\r\n" ++ r.body = (r.asSent address).bytes by
      rw [← Hsecond, ← Hsays, ← Hfirst, ← Hstart, ← Hsplit, show go!"\r\n\r\n" = crlf2 by decide,
        show go!" HTTP/1.1" = ascii " " ++ ascii "HTTP/1.1" by decide,
        show go!" " = ascii " " by decide]
      unfold Request.bytes Request.asSent
      by_cases h1 : Fields.values r.fields (ascii "host") = [] <;> cases h2 : r.saysLength <;>
        simp [h1, List.append_assoc]]
    iapply HΦ
    iexists s, addr
    iframe
  | cons field after =>
    have Hlt : before.length + after.length + 1 = r.fields.length := by rw [Hsplit]; simp; omega
    have Hi : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by word
    rw [decide_eq_true (p := sint.Z (W64 (before.length : Int)) < sint.Z s.len) (by word)]
    simp only [↓reduceIte]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index s _ _ (DFrac.own 1) field.toGo (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hi, Hsplit]; simp
    wp_apply wp_string_to_bytes as %line ⟨Hline, -⟩
    wp_apply wp_slice_append $$ [$Hhead $Hcap $Hline] as %h' ⟨Hhead, Hcap, -⟩
    wp_for_post
    iframe
    iexists before ++ [field], after, field.toGo, h'
    rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
        simp only [List.length_append, List.length_singleton]; word,
      show first ++ (before ++ [field]).flatMap (crlf ++ ·.render) =
        first ++ before.flatMap (crlf ++ ·.render) ++
          (go!"\r\n" ++ field.name ++ go!": " ++ field.value) by
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          Field.render, List.append_assoc]
        rfl]
    iframe
    ipureintro; rw [Hsplit]; simp

omit [HasExt tcpExt] [HasExt dialExt] in
theorem wp_AskConfig_withDefaults (config : AskConfig) :
    {{ (True : IProp GF) }}
      (App (Val (config @!! AskConfig.ty @!! go!"withDefaults")) (Val #()))
    {{ (chosen : AskConfig), RET #chosen; True }} := by
  wp_start
  wp_auto
  wp_apply wp_orDefault
  wp_apply wp_orDefault
  wp_apply wp_orDefault
  wp_apply wp_orDefault
  iapply HΦ
  itrivial

/-! ## The call -/

section call
variable {State Action Result : Type} [Pos.Countable State] [Pos.Countable Result] {initial : State}
  {step : State → Action → Result → State → Prop}
  {procedure : Wandler.Request → Procedure (CallAction Action) (CallResult Result)}
variable (names : CallNames) (Left : Procedure (CallAction Action) (CallResult Result) → IProp GF)

/-- `connect` is `Dial` in the model, inside TLS or not. -/
theorem wp_connect (call : Call) (tls : Bool)
    (next : Option Bytes → Procedure (CallAction Action) (CallResult Result)) :
    {{ mayAsk State names Left ∗
        Left (.ask call next) }}
      (App (App (Val (@! connect)) (Val #(call.address : GoString))) (Val #tls))
    {{ (c : w64) (ok : Bool), RET (PairV #c #ok);
        if ok then ∃ number : Nat, onCall names c call number [] [] ∗
          Left (.await number next)
        else Left (next none) }} := by
  wp_start as ⟨#Hasks, Hleft⟩
  wp_auto
  cases tls
  · wp_auto
    wp_apply tcp.wp_DialAs (State := State) names Left call next $$ [$Hasks $Hleft] as %c %ok Hleft
    iapply HΦ $$ Hleft
  · wp_auto
    wp_apply tcp.wp_DialTLSAs (State := State) names Left call next $$ [$Hasks $Hleft] as %c %ok Hleft
    iapply HΦ $$ Hleft

/-- What is left to do after `askOn` is what the model does with the bytes that came back, in which the
response was read, or what it does without an answer. That the connection was `lost` is no step of the
model. -/
theorem wp_askOn (c : w64) (address : Bytes) (question : Wandler.Request)
    (askable : question.Askable address) (config : AskConfig) (number : Nat)
    (next : Option Bytes → Procedure (CallAction Action) (CallResult Result)) :
    {{ mayAsk State names Left ∗
        onCall names c ⟨address, (question.asSent address).bytes⟩ number [] [] ∗
        Left (.await number next) }}
      (App (App (App (App (Val (@! askOn)) (Val #c)) (Val #((question.asSent address).bytes : GoString)))
        (Val #(question.method : GoString))) (Val #config))
    {{ (answer : Loc) (ok lost : Bool), RET (PairV (PairV #answer #ok) #lost); ⌜lost = true → ok = false⌝ ∗
        if ok then ∃ (received : Bytes) (response : Response),
          ⌜Wandler.readAnswer question.method received = some response⌝ ∗ ownAnswer answer response ∗
          Left (next (some received))
        else Left (next none) }} := by
  wp_start as ⟨#Hasks, Hcall, Hleft⟩
  ihave #Hcalls := mayAsk_calls names Left $$ Hasks
  wp_auto
  wp_apply tcp.wp_LimitDialed c
  wp_apply tcp.wp_WriteDialed names c (question.asSent address).bytes
    ⟨address, (question.asSent address).bytes⟩ number
    [] [] (by exact List.prefix_refl _) $$ [$Hcalls $Hcall] as %ok ⟨%sent, %whole, Hcall⟩
  cases ok with
  | false =>
    wp_auto
    wp_apply tcp.wp_LostDialed c as %lost -
    imod mayAsk_fail names Left _ next c number _ _ $$ Hasks Hcall Hleft with Hleft
    wp_apply tcp.wp_CloseDialed names c $$ [$Hcalls]
    iapply HΦ $$ %_ %false %lost
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe
    ipureintro; simp
  | true =>
  rw [show sent = (question.asSent address).bytes from whole rfl]
  wp_auto
  wp_apply wp_answerReader_readAnswer names c ⟨address, (question.asSent address).bytes⟩ number _
    question.method config
    askable.method.2.2 $$ [$Hcalls Hcall «$r0»] as %answer %open_ %ok ⟨%received, Hcall, %Hopen, Hanswer⟩
  · unfold ownAnswerReader
    iexists slice.nil, W64 0
    iframe
    isplitl
    · iapply ownSlice_nil
    · iapply ownSliceCap_empty _ rfl (by decide)
  cases open_ with
  | true =>
    obtain ⟨rfl, leavesOpen⟩ := Hopen rfl
    wp_auto
    simp only [↓reduceIte]
    icases Hanswer with ⟨%response, Hanswer⟩
    rw [show (⟨address, (question.asSent address).bytes⟩ : Call) = httpCall address question from rfl]
    wp_apply tcp.wp_KeepDialed (State := State) names Left c address question number received next leavesOpen
      $$ [$Hasks $Hcall $Hleft] as Hleft
    iapply HΦ $$ %answer %true %false
    simp only [↓reduceIte]
    isplitr
    · ipureintro; simp
    iexists received, response
    iframe
  | false =>
  wp_auto
  cases ok with
  | false =>
    wp_auto
    wp_apply tcp.wp_LostDialed c as %lost -
    imod mayAsk_fail names Left _ next c number _ _ $$ Hasks Hcall Hleft with Hleft
    wp_apply tcp.wp_CloseDialed names c $$ [$Hcalls]
    iapply HΦ $$ %answer %false %lost
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe
    ipureintro; simp
  | true =>
    wp_auto
    simp only [↓reduceIte]
    icases Hanswer with ⟨%response, Hanswer⟩
    imod mayAsk_answer names Left ⟨address, (question.asSent address).bytes⟩ next c number _
      $$ Hasks Hcall Hleft with Hleft
    wp_apply tcp.wp_CloseDialed names c $$ [$Hcalls]
    iapply HΦ $$ %answer %true %false
    simp only [↓reduceIte]
    isplitr
    · ipureintro; simp
    iexists received, response
    iframe

/-- `askNew` is a whole call. -/
theorem wp_askNew (address : Bytes) (question : Wandler.Request)
    (askable : question.Askable address) (config : AskConfig)
    (next : Option Bytes → Procedure (CallAction Action) (CallResult Result)) :
    {{ mayAsk State names Left ∗
        Left (.ask ⟨address, (question.asSent address).bytes⟩ next) }}
      (App (App (App (App (Val (@! askNew)) (Val #(address : GoString)))
        (Val #((question.asSent address).bytes : GoString))) (Val #(question.method : GoString)))
        (Val #config))
    {{ (answer : Loc) (ok : Bool), RET (PairV #answer #ok);
        if ok then ∃ (received : Bytes) (response : Response),
          ⌜Wandler.readAnswer question.method received = some response⌝ ∗ ownAnswer answer response ∗
          Left (next (some received))
        else Left (next none) }} := by
  wp_start as ⟨#Hasks, Hleft⟩
  wp_auto
  wp_apply wp_connect (State := State) names Left ⟨address, (question.asSent address).bytes⟩ config.TLS' next
    $$ [$Hasks $Hleft] as %c %ok Hleft
  cases ok with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hleft
  | true =>
  simp only [↓reduceIte]
  icases Hleft with ⟨%number, Hcall, Hleft⟩
  wp_auto
  wp_apply wp_askOn (State := State) names Left c address question askable config number next
    $$ [$Hasks $Hcall $Hleft] as %answer %ok %lost ⟨-, Hanswer⟩
  iapply HΦ $$ %answer %ok Hanswer

omit [HasExt tcpExt] [HasExt dialExt] in
theorem wp_isIdempotent (question : Wandler.Request) :
    {{ (True : IProp GF) }} (App (Val (@! isIdempotent)) (Val #(question.method : GoString)))
    {{ RET #(decide question.Idempotent); True }} := by
  wp_start
  have names : question.Idempotent ↔ question.method = go!"GET" ∨ question.method = go!"HEAD" ∨
      question.method = go!"OPTIONS" ∨ question.method = go!"TRACE" ∨ question.method = go!"PUT" ∨
      question.method = go!"DELETE" := by
    unfold Wandler.Request.Idempotent
    rw [show ["GET", "HEAD", "OPTIONS", "TRACE", "PUT", "DELETE"].map ascii =
      [go!"GET", go!"HEAD", go!"OPTIONS", go!"TRACE", go!"PUT", go!"DELETE"] by decide]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
  wp_auto
  by_cases H1 : question.method = go!"GET"
  · erw [decide_true_of H1]
    wp_auto
    rw [decide_true_of (names.2 (.inl H1))]
    iapply HΦ; itrivial
  erw [decide_false_of H1]
  wp_auto
  by_cases H2 : question.method = go!"HEAD"
  · erw [decide_true_of H2]
    wp_auto
    rw [decide_true_of (names.2 (.inr (.inl H2)))]
    iapply HΦ; itrivial
  erw [decide_false_of H2]
  wp_auto
  by_cases H3 : question.method = go!"OPTIONS"
  · erw [decide_true_of H3]
    wp_auto
    rw [decide_true_of (names.2 (.inr (.inr (.inl H3))))]
    iapply HΦ; itrivial
  erw [decide_false_of H3]
  wp_auto
  by_cases H4 : question.method = go!"TRACE"
  · erw [decide_true_of H4]
    wp_auto
    rw [decide_true_of (names.2 (.inr (.inr (.inr (.inl H4)))))]
    iapply HΦ; itrivial
  erw [decide_false_of H4]
  wp_auto
  by_cases H5 : question.method = go!"PUT"
  · erw [decide_true_of H5]
    wp_auto
    rw [decide_true_of (names.2 (.inr (.inr (.inr (.inr (.inl H5))))))]
    iapply HΦ; itrivial
  erw [decide_false_of H5]
  wp_auto
  rw [show decide question.Idempotent = decide (question.method = go!"DELETE") from decide_eq_decide.2
    ⟨fun h => ((((names.1 h).resolve_left H1).resolve_left H2).resolve_left H3).resolve_left H4
        |>.resolve_left H5,
      fun h => names.2 (.inr (.inr (.inr (.inr (.inr h)))))⟩]
  iapply HΦ; itrivial

/-- **The rule for `Ask`**, for whoever may ask (`mayAsk`, `Wandler/Dial/Asker.lean`): a handler calls `Ask`
for its request (`App.mayAsk_request`), and a goroutine that runs a job for that (`App.mayAsk_job`). It is
one step of a procedure: what is left to do after it is what the model does with the response, or what it
does without one. This is so for every `config`, also whether it says `TLS` or not, and whether the
connection is a new one or not. The field `Proto` of `*p` can have any value `proto`, also `""`. -/
theorem wp_AskAs (address : GoString) (p : Loc) (question : Wandler.Request)
    (proto : GoString) (config : AskConfig)
    (next : Option Response → Procedure (CallAction Action) (CallResult Result)) :
    {{ mayAsk State names Left ∗
        ownRequest p { question with proto } ∗
        Left (.askHttp address question next) }}
      (App (App (App (Val (@! Ask)) (Val #address)) (Val #p)) (Val #config))
    {{ (answer : Loc) (ok : Bool), RET (PairV #answer #ok);
        ownRequest p { question with proto } ∗
        if ok then ∃ response : Response, ownAnswer answer response ∗
          Left (next (some response))
        else Left (next none) }} := by
  wp_start as ⟨#Hasks, Hr, Hleft⟩
  wp_auto
  wp_apply wp_isAskable address p { question with proto } $$ [$Hr] as Hr
  rw [show decide (Request.Askable address { question with proto }) =
      decide (question.Askable address) from decide_eq_decide.2
        ⟨fun ⟨method, target, fields, host⟩ => ⟨method, target, fields, host⟩,
          fun ⟨method, target, fields, host⟩ => ⟨method, target, fields, host⟩⟩]
  by_cases askable : question.Askable address
  case neg =>
    have refused : Procedure.askHttp address question next = next none := by
      unfold Procedure.askHttp Procedure.askHttpOnce
      simp only [ite_eq_right askable, ite_self]
    rw [decide_false_of askable, refused]
    wp_auto
    iapply HΦ $$ %_ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe
  -- what the model does after the first call, and after the second one
  obtain ⟨afterFirst, first, answered, unanswered⟩ :
      ∃ afterFirst : Option Bytes → Procedure (CallAction Action) (CallResult Result),
        Procedure.askHttp address question next = .ask ⟨address, (question.asSent address).bytes⟩ afterFirst ∧
        (∀ received response, Wandler.readAnswer question.method received = some response →
          afterFirst (some received) = next (some response)) ∧
        afterFirst none = if question.Idempotent then .askHttpOnce address question next else next none :=
    ⟨_, ite_eq_left askable, fun _ _ h => by simp only [Option.bind_some, h], rfl⟩
  obtain ⟨afterSecond, second, answered', unanswered'⟩ :
      ∃ afterSecond : Option Bytes → Procedure (CallAction Action) (CallResult Result),
        Procedure.askHttpOnce address question next =
          .ask ⟨address, (question.asSent address).bytes⟩ afterSecond ∧
        (∀ received response, Wandler.readAnswer question.method received = some response →
          afterSecond (some received) = next (some response)) ∧ afterSecond none = next none :=
    ⟨_, ite_eq_left askable, fun _ _ h => by simp only [Option.bind_some, h], rfl⟩
  -- without an answer to the first call, the program need not ask again
  have noSecond : ⊢ mayAsk State names Left -∗ Left (afterFirst none) ={⊤}=∗ Left (next none) := by
    iintro #Hasks Hleft
    rw [unanswered]
    by_cases again : question.Idempotent
    · rw [ite_eq_left again, second, ← unanswered']
      iapply mayAsk_skip names Left _ afterSecond $$ Hasks Hleft
    · rw [ite_eq_right again]
      imodintro
      iexact Hleft
  rw [decide_true_of askable, first]
  iapply wp_fupd
  wp_auto
  wp_apply wp_renderRequest address p { question with proto } $$ [$Hr] as Hr
  rw [show Request.asSent address { question with proto } = question.asSent address from rfl]
  wp_apply wp_AskConfig_withDefaults as %chosen -
  wp_apply tcp.wp_DialKept (State := State) names Left ⟨address, (question.asSent address).bytes⟩
    config.TLS' afterFirst
    $$ [$Hasks $Hleft] as %c %ok Hleft
  unfold ownRequest
  icases Hr with ⟨%s, %addr, Hr, Hs⟩
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply wp_askNew (State := State) names Left address question askable chosen afterFirst
      $$ [$Hasks $Hleft] as %answer %ok Hanswer
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      imod noSecond $$ Hasks Hanswer with Hleft
      imodintro
      iapply HΦ $$ %answer %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      iframe Hleft
      iexists s, addr
      iframe
    | true =>
      simp only [↓reduceIte]
      icases Hanswer with ⟨%received, %response, %Hread, Hanswer, Hleft⟩
      imodintro
      iapply HΦ $$ %answer %true
      simp only [↓reduceIte]
      rw [answered _ _ Hread]
      isplitl [Hr Hs]
      · iexists s, addr
        iframe
      iexists response
      iframe
  | true =>
  simp only [↓reduceIte]
  icases Hleft with ⟨%number, Hcall, Hleft⟩
  wp_auto
  wp_apply wp_askOn (State := State) names Left c address question askable chosen number afterFirst
    $$ [$Hasks $Hcall $Hleft] as %answer %ok %lost ⟨%Hlost, Hanswer⟩
  cases ok with
  | true =>
    obtain rfl : lost = false := by cases lost <;> simp_all
    wp_auto
    simp only [↓reduceIte]
    icases Hanswer with ⟨%received, %response, %Hread, Hanswer, Hleft⟩
    imodintro
    iapply HΦ $$ %answer %true
    simp only [↓reduceIte]
    rw [answered _ _ Hread]
    isplitl [Hr Hs]
    · iexists s, addr
      iframe
    iexists response
    iframe
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases again : lost = true ∧ question.Idempotent
  · obtain ⟨rfl, idempotent⟩ := again
    wp_auto
    wp_apply wp_isIdempotent question
    rw [decide_true_of idempotent, unanswered, ite_eq_left idempotent, second]
    wp_auto
    wp_apply wp_askNew (State := State) names Left address question askable chosen afterSecond
      $$ [$Hasks $Hanswer] as %answer %ok Hanswer
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      imodintro
      iapply HΦ $$ %answer %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [unanswered']
      iframe Hanswer
      iexists s, addr
      iframe
    | true =>
      simp only [↓reduceIte]
      icases Hanswer with ⟨%received, %response, %Hread, Hanswer, Hleft⟩
      imodintro
      iapply HΦ $$ %answer %true
      simp only [↓reduceIte]
      rw [answered' _ _ Hread]
      isplitl [Hr Hs]
      · iexists s, addr
        iframe
      iexists response
      iframe
  · wp_join (v := #false) at (if: _ then _ else #false) with [Hr r]
    · cases lost with
      | false =>
        wp_auto
        iframe; ipureintro; rfl
      | true =>
        wp_auto
        wp_apply wp_isIdempotent question
        iframe; ipureintro
        rw [decide_false_of fun h => again ⟨rfl, h⟩]
    imod noSecond $$ Hasks Hanswer with Hleft
    imodintro
    iapply HΦ $$ %answer %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe Hleft
    iexists s, addr
    iframe

/-- The rule for `Ask` in a handler, which is `wp_AskAs` for its request. -/
theorem wp_Ask (requestId : ReqId) (address : GoString) (p : Loc) (question : Wandler.Request)
    (proto : GoString) (config : AskConfig)
    (next : Option Response → Procedure (CallAction Action) (CallResult Result)) :
    {{ callsInv (GF := GF) State names ∗
        (App.withCalls initial step procedure).isApp names.app ∗
        ownRequest p { question with proto } ∗
        (App.withCalls initial step procedure).remaining names.app requestId
          (.askHttp address question next) }}
      (App (App (App (Val (@! Ask)) (Val #address)) (Val #p)) (Val #config))
    {{ (answer : Loc) (ok : Bool), RET (PairV #answer #ok);
        ownRequest p { question with proto } ∗
        if ok then ∃ response : Response, ownAnswer answer response ∗
          (App.withCalls initial step procedure).remaining names.app requestId (next (some response))
        else (App.withCalls initial step procedure).remaining names.app requestId (next none) }} := by
  iintro %Φ ⟨#Hcalls, #Happ, Hr, Hleft⟩ HΦ
  ihave #Hasks := App.mayAsk_request (step := step) names requestId $$ Hcalls Happ
  iapply wp_AskAs (State := State) names _ address p question proto config next $$ [$Hasks $Hr $Hleft]
  iexact HΦ

end call

/-! ## The answer -/

omit [HasExt tcpExt] [HasExt dialExt] in
theorem wp_Answer_Header (p : Loc) (v : Response) (name : GoString) :
    {{ (ownAnswer p v : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType Answer.ty @!! go!"Header")) (Val #name))
    {{ RET (PairV #((Fields.values v.fields (Bytes.toLower name)).headD [])
          #(W64 ((Fields.values v.fields (Bytes.toLower name)).length : Int)));
        ownAnswer p v ∗ ⌜(Fields.values v.fields (Bytes.toLower name)).length < 2 ^ 63⌝ }} := by
  wp_start as Hv
  unfold ownAnswer
  icases Hv with ⟨%fields, Hv, Hfields, %small⟩
  wp_auto
  wp_apply wp_lowerCase
  wp_apply wp_lookup $$ [$Hfields] as ⟨Hfields, %Hlen⟩
  iapply HΦ
  isplitl
  · iexists fields
    iframe
    ipureintro; exact small
  · ipureintro
    exact Nat.lt_of_le_of_lt (values_length v.fields (Bytes.toLower name)) Hlen

end github_com.iasakura.wandler

end proof

end Perennial
