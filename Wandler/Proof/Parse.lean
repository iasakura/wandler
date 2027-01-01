/-
The Go parser computes the Lean one (`Wandler/Http/Message.lean`), in the form of
`Wandler/Http/Cut.lean`.
-/
module

public import Wandler.Http.Cut
public import Wandler.Framework.Contract
public import Wandler.Proof.Chunked

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

namespace github_com.iasakura.wandler

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

/-! ## Cutting -/

theorem wp_cutLine (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! cutLine)) (Val #s))
    {{ (line rest : GoString) (more ok : Bool),
        RET (PairV (PairV (PairV #line #rest) #more) #ok);
        ⌜Wandler.cutLine s =
          if ok then some (line, if more then some rest else none) else none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_string_len as %Hl
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hs" ∷ ⌜s = pre ++ post⌝ ∗
      "%Hcut" ∷ ⌜Wandler.cutLine s =
        (Wandler.cutLine post).map fun (line, rest) => (pre ++ line, rest)⌝ :
      IProp GF) $$ [i]
  · iexists [], s
    iframe i
    ipureintro; simp
  wp_for HI
  subst Hs
  cases post with
  | nil =>
    rw [loop_off (not_index_lt pre)]
    wp_auto
    iapply HΦ
    ipureintro
    rw [Hcut]; simp [Wandler.cutLine]
  | cons b post =>
    rw [loop_on (index_lt Hl)]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_if_destruct
    · cases post with
      | nil =>
        rw [next_index _ (W8 13), decide_false_of (by simp)]
        wp_auto
        wp_for_post
        iapply HΦ
        ipureintro
        rw [Hcut]; rfl
      | cons b' post =>
        have Hlen : pre.length + post.length + 2 < 2 ^ 63 := by simp at Hl; omega
        rw [decide_true_of (by
          simp only [List.length_append, List.length_cons]; clear Hcut; word)]
        wp_auto
        rw [byte_at_word (k := pre.length + 1) (b := b') (by clear Hcut Hl; word) (by simp)]
        wp_auto
        wp_if_destruct
        · rw [slice_to Hl]
          wp_auto
          wp_apply wp_string_len as %-
          rw [slice_from_word (r := post) (k := pre.length + 2) Hl (by clear Hcut Hl; word)
            (by simp) (by simp [List.drop_append])]
          wp_auto
          wp_for_post
          iapply HΦ
          ipureintro
          rw [Hcut]; simp [Wandler.cutLine]
        · wp_for_post
          iapply HΦ
          ipureintro
          rw [Hcut, Wandler.cutLine, ite_eq_left (show W8 13 = 13 from rfl),
            ite_eq_right (show ¬ b' = 10 from Hif)]
          rfl
    · have h13 : ¬ b = 13 := Hif
      rw [byte_at Hl]
      wp_auto
      wp_if_destruct
      · wp_for_post
        iapply HΦ
        ipureintro
        rw [Hcut]; cases post <;> simp [Wandler.cutLine]
      · have h10 : ¬ b = 10 := ‹¬ b = W8 10›
        wp_for_post
        iframe
        iexists pre ++ [b], post
        rw [next_index]
        iframe
        ipureintro
        refine ⟨by simp, ?_⟩
        rw [Hcut]
        cases post with
        | nil =>
          simp only [Wandler.cutLine, h13, h10, or_self, ↓reduceIte]
          simp
        | cons b' post =>
          rw [Wandler.cutLine, ite_eq_right h13, ite_eq_right h10, Option.map_map]
          congr 1; funext x; simp

theorem wp_headEnd (buf : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! headEnd)) (Val #buf))
    {{ (i : Nat) (found : Bool), RET (PairV #(W64 (i : Int)) #found);
        ⌜buf.length < 2 ^ 63 ∧ if found then
          ∃ head rest, splitHead buf = some (head, rest) ∧ i = head.length ∧
            buf = head ++ (crlf2 ++ rest)
          else splitHead buf = none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_string_len as %Hl
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hs" ∷ ⌜buf = pre ++ post⌝ ∗
      "%Hsplit" ∷ ⌜splitHead buf =
        (splitHead post).map fun (head, rest) => (pre ++ head, rest)⌝ : IProp GF) $$ [i]
  · iexists [], buf
    iframe i
    ipureintro; simp
  wp_for HI
  subst Hs
  by_cases h4 : 4 ≤ post.length
  · obtain ⟨b₀, b₁, b₂, b₃, post, rfl⟩ : ∃ b₀ b₁ b₂ b₃ rest, post = b₀ :: b₁ :: b₂ :: b₃ :: rest := by
      match post, h4 with
      | b₀ :: b₁ :: b₂ :: b₃ :: rest, _ => exact ⟨b₀, b₁, b₂, b₃, rest, rfl⟩
    have Hlen : pre.length + post.length + 4 < 2 ^ 63 := by simp at Hl; omega
    rw [loop_on (by simp only [List.length_append, List.length_cons]; clear Hsplit Hl; word)]
    wp_auto
    wp_join (v := #(decide ([b₀, b₁, b₂, b₃] = crlf2))) at (if: _ then _ else #false) with [buf i]
    · generalize Hv : decide ([b₀, b₁, b₂, b₃] = crlf2) = v
      simp only [crlf2, List.cons.injEq, and_true] at Hv
      clear Hsplit
      rw [byte_at Hl]
      wp_auto
      by_cases h₀ : b₀ = W8 13
      case neg =>
        rw [decide_false_of h₀]; wp_auto
        iframe; ipureintro; rw [← Hv]; exact congrArg _ (by simp_all)
      rw [decide_true_of h₀]; wp_auto
      rw [byte_at_word (k := pre.length + 1) (b := b₁) (by clear Hl; word) (by simp)]; wp_auto
      by_cases h₁ : b₁ = W8 10
      case neg =>
        rw [decide_false_of h₁]; wp_auto
        iframe; ipureintro; rw [← Hv]; exact congrArg _ (by simp_all)
      rw [decide_true_of h₁]; wp_auto
      rw [byte_at_word (k := pre.length + 2) (b := b₂) (by clear Hl; word) (by simp)]; wp_auto
      by_cases h₂ : b₂ = W8 13
      case neg =>
        rw [decide_false_of h₂]; wp_auto
        iframe; ipureintro; rw [← Hv]; exact congrArg _ (by simp_all)
      rw [decide_true_of h₂]; wp_auto
      rw [byte_at_word (k := pre.length + 3) (b := b₃) (by clear Hl; word) (by simp)]; wp_auto
      iframe; ipureintro; rw [← Hv]; exact congrArg _ (by simp_all)
    by_cases hc : [b₀, b₁, b₂, b₃] = crlf2
    · rw [decide_true_of hc]
      wp_auto
      wp_for_post
      iapply HΦ
      ipureintro
      obtain ⟨rfl, rfl, rfl, rfl⟩ : b₀ = 13 ∧ b₁ = 10 ∧ b₂ = 13 ∧ b₃ = 10 := by
        simpa [crlf2] using hc
      refine ⟨Hl, ?_⟩
      simp only [↓reduceIte]
      exact ⟨pre, post, by rw [Hsplit]; simp [splitHead, crlf2], rfl, rfl⟩
    · rw [decide_false_of hc]
      wp_auto
      wp_for_post
      iframe
      iexists pre ++ [b₀], b₁ :: b₂ :: b₃ :: post
      rw [next_index]
      iframe
      ipureintro
      refine ⟨by simp, ?_⟩
      rw [Hsplit, splitHead, ite_eq_right (by simpa using hc), Option.map_map]
      congr 1; funext x; simp
  · rw [loop_off (by simp only [List.length_append] at Hl ⊢; clear Hsplit; word)]
    wp_auto
    iapply HΦ
    ipureintro
    refine ⟨Hl, ?_⟩
    have hnone : splitHead post = none := by
      cases h : splitHead post with
      | none => rfl
      | some x => have := splitHead_length h; omega
    rw [Hsplit, hnone]; simp


/-! ## Lines -/

theorem wp_parseRequestLine (line : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! parseRequestLine)) (Val #line))
    {{ (method target proto : GoString) (ok : Bool),
        RET (PairV (PairV (PairV #method #target) #proto) #ok);
        ⌜readRequestLine line = if ok then some (method, target, proto) else none⌝ }} := by
  wp_start
  generalize Hr : readRequestLine line = r
  rw [readRequestLine] at Hr
  wp_auto
  wp_apply wp_cutByte as %method %rest %ok %Hcut
  rw [show Wandler.cutByte 32 line = _ from Hcut] at Hr
  cases ok with
  | false => wp_auto; iapply HΦ; ipureintro; exact Hr.symm
  | true =>
  simp only [↓reduceIte] at Hr
  wp_auto
  wp_apply wp_isToken
  cases Htoken : decide (method ≠ []) && method.all Byte.isToken with
  | false => wp_auto; iapply HΦ; ipureintro; grind
  | true =>
  wp_auto
  by_cases Hconnect : method = go!"CONNECT"
  · rw [decide_true_of Hconnect]
    have Hconnect : method = ascii "CONNECT" := Hconnect
    wp_auto; iapply HΦ; ipureintro; grind
  rw [decide_false_of Hconnect]
  have Hconnect : ¬ method = ascii "CONNECT" := Hconnect
  wp_auto
  wp_apply wp_cutByte as %target %version %ok %Hcut'
  rw [show Wandler.cutByte 32 rest = _ from Hcut'] at Hr
  cases ok with
  | false => wp_auto; iapply HΦ; ipureintro; exact Hr.symm
  | true =>
  simp only [↓reduceIte] at Hr
  wp_auto
  wp_apply wp_isTarget
  cases Htarget : Wandler.isTarget method target with
  | false => wp_auto; iapply HΦ; ipureintro; grind
  | true =>
  wp_auto
  by_cases Hversion : version = go!"HTTP/1.1"
  · rw [decide_true_of Hversion]
    have Hversion : version = ascii "HTTP/1.1" := Hversion
    wp_auto
    iapply HΦ; ipureintro; grind
  rw [decide_false_of Hversion]
  have Hversion : ¬ version = ascii "HTTP/1.1" := Hversion
  wp_auto
  by_cases Hold : version = go!"HTTP/1.0"
  · rw [decide_true_of Hold]
    have Hold : version = ascii "HTTP/1.0" := Hold
    wp_auto
    iapply HΦ; ipureintro; grind
  rw [decide_false_of Hold]
  have Hold : ¬ version = ascii "HTTP/1.0" := Hold
  wp_auto
  iapply HΦ; ipureintro; grind

theorem wp_parseField (line : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! parseField)) (Val #line))
    {{ (f : Field) (ok : Bool), RET (PairV #f #ok);
        ⌜if ok then ∃ field, readField line = some field ∧ f = field.toGo
          else readField line = none⌝ }} := by
  wp_start
  generalize Hr : readField line = r
  rw [readField_eq] at Hr
  wp_auto
  wp_apply wp_cutByte as %name %value %ok %Hcut
  rw [show Wandler.cutByte 58 line = _ from Hcut] at Hr
  cases ok with
  | false => wp_auto; iapply HΦ; ipureintro; exact Hr.symm
  | true =>
  simp only [↓reduceIte] at Hr
  wp_auto
  wp_apply wp_isToken
  cases Htoken : decide (name ≠ []) && name.all Byte.isToken with
  | false => wp_auto; iapply HΦ; ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]; grind
  | true =>
  wp_auto
  wp_apply wp_trim
  wp_apply wp_isFieldValue
  cases Hvalue : (Bytes.trim value).all Byte.isFieldValue with
  | false => wp_auto; iapply HΦ; ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]; grind
  | true =>
  wp_auto
  iapply HΦ; ipureintro
  simp only [↓reduceIte]
  exact ⟨⟨name, Bytes.trim value⟩, by grind, rfl⟩

/-! ## Fields -/

theorem wp_lookup (s : GoSlice) (fields : List Wandler.Field) (name : GoString) (dq : DFrac) :
    {{ (s ↦*{dq} fields.map Wandler.Field.toGo : IProp GF) }}
      (App (App (Val (@! lookup')) (Val #s)) (Val #name))
    {{ RET (PairV #((Fields.values fields name).headD [])
          #(W64 ((Fields.values fields name).length : Int)));
        s ↦*{dq} fields.map Wandler.Field.toGo ∗ ⌜fields.length < 2 ^ 63⌝ }} := by
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : fields.length = sint.nat s.len ∧ fields.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  ihave HI : (∃ (before after : List Wandler.Field) (f : Field),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "f" ∷ f_ptr ↦ f ∗
      "value" ∷ value_ptr ↦ (Fields.values before name).headD [] ∗
      "count" ∷ count_ptr ↦ W64 ((Fields.values before name).length : Int) ∗
      "%Hsplit" ∷ ⌜fields = before ++ after⌝ : IProp GF) $$ [i f value count]
  · iexists [], fields, _
    iframe
    ipureintro; rfl
  wp_for HI
  subst Hsplit
  cases after with
  | nil =>
    rw [List.append_nil] at *
    rw [loop_off (by word)]
    wp_auto
    iapply HΦ
    iframe Hs
    ipureintro; exact Hlen'.2
  | cons field after =>
    rw [loop_on (by simp only [List.length_append, List.length_cons] at Hlen'; word)]
    wp_auto
    have Hlt : before.length + after.length + 1 < 2 ^ 63 := by simp at Hlen'; omega
    have Hi : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by clear Hlen'; word
    rw [ite_eq_left (by simp only [List.length_append, List.length_cons] at Hlen'; word)]
    wp_apply wp_load_slice_index s _ _ dq field.toGo (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hi]; simp
    wp_apply wp_equalLower
    have Hvalues := values_append before [field] name
    rw [values_single] at Hvalues
    have Hcount := values_length before name
    by_cases Hname : Bytes.toLower field.name = name
    · rw [decide_true_of Hname]
      rw [ite_eq_left Hname] at Hvalues
      wp_auto
      wp_join iprop("value" ∷ value_ptr ↦ (Fields.values (before ++ [field]) name).headD [] ∗
          "count" ∷ count_ptr ↦ W64 ((Fields.values before name).length : Int) ∗
          "f" ∷ f_ptr ↦ field.toGo) with [value count f] as ⟨value, count, f⟩
      · rw [Hvalues]
        cases h : Fields.values before name with
        | nil => iframe
        | cons value values => exfalso; rw [h] at Hif Hcount; simp at Hif Hcount; word
      · rw [Hvalues]
        cases h : Fields.values before name with
        | nil => exfalso; rw [h] at Hif; exact Hif rfl
        | cons value values => iframe
      wp_for_post
      iframe
      iexists before ++ [field], after, field.toGo
      rw [show W64 ((Fields.values before name).length : Int) + W64 1 =
          W64 ((Fields.values (before ++ [field]) name).length : Int) by
            rw [Hvalues, List.length_append]; simp only [List.length_singleton]; word,
        show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
            simp only [List.length_append, List.length_singleton]; word]
      iframe
      ipureintro; simp
    · rw [decide_false_of Hname]
      rw [ite_eq_right Hname, List.append_nil] at Hvalues
      wp_auto
      wp_for_post
      iframe
      iexists before ++ [field], after, field.toGo
      rw [Hvalues, show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
        simp only [List.length_append, List.length_singleton]; word]
      iframe
      ipureintro; simp

theorem wp_bodyLength (s : GoSlice) (fields : List Wandler.Field) (dq : DFrac) :
    {{ (s ↦*{dq} fields.map Wandler.Field.toGo : IProp GF) }}
      (App (Val (@! bodyLength)) (Val #s))
    {{ (n : Nat) (chunked ok : Bool), RET (PairV (PairV #(W64 (n : Int)) #chunked) #ok);
        s ↦*{dq} fields.map Wandler.Field.toGo ∗
        ⌜shortBodyKind fields =
          if ok then some (if chunked then .chunked else .length n) else none⌝ }} := by
  wp_start as Hs
  rw [shortBodyKind_eq, show ascii "transfer-encoding" = go!"transfer-encoding" by decide,
    show ascii "content-length" = go!"content-length" by decide,
    show ascii "chunked" = go!"chunked" by decide]
  wp_auto
  wp_apply wp_lookup s fields go!"transfer-encoding" dq $$ [$Hs] as ⟨Hs, %Hfields⟩
  wp_apply wp_lookup s fields go!"content-length" dq $$ [$Hs] as ⟨Hs, -⟩
  have Hencodings := values_length fields go!"transfer-encoding"
  have Hlengths := values_length fields go!"content-length"
  generalize Hte : Fields.values fields go!"transfer-encoding" = encodings at *
  generalize Hcl : Fields.values fields go!"content-length" = lengths at *
  cases encodings with
  | cons encoding encodings =>
    rw [decide_false_of (by simp only [List.length_cons] at Hencodings ⊢; word)]
    wp_auto
    cases encodings with
    | cons _ _ =>
      rw [decide_false_of (by simp only [List.length_cons] at Hencodings ⊢; word)]
      wp_auto
      iapply HΦ $$ %(0 : Nat)
      iframe Hs; ipureintro; simp
    | nil =>
      rw [decide_true_of (by rfl)]
      wp_auto
      wp_apply wp_equalLower
      rw [List.headD_cons]
      by_cases Hchunked : Bytes.toLower encoding = go!"chunked"
      · rw [decide_true_of Hchunked]
        wp_auto
        cases lengths with
        | nil =>
          rw [decide_true_of (by rfl)]
          wp_auto
          iapply HΦ $$ %(0 : Nat)
          iframe Hs; ipureintro; simp [Hchunked]
        | cons _ _ =>
          rw [decide_false_of (by simp only [List.length_cons] at Hlengths ⊢; word)]
          wp_auto
          iapply HΦ $$ %(0 : Nat)
          iframe Hs; ipureintro; simp
      · rw [decide_false_of Hchunked]
        wp_auto
        iapply HΦ $$ %(0 : Nat)
        iframe Hs; ipureintro; simp [Hchunked]
  | nil =>
  rw [decide_true_of (show W64 (([] : List Bytes).length : Int) = W64 0 from rfl)]
  wp_auto
  ihave HΦ : (∀ (n : Nat) (ok : Bool), s ↦*{dq} fields.map Wandler.Field.toGo ∗
      ⌜shortBodyLength fields = if ok then some n else none⌝ -∗
      Φ (PairV (PairV #(W64 (n : Int)) #false) #ok) : IProp GF) $$ [HΦ]
  · iintro %n %ok ⟨Hs, %H⟩
    iapply HΦ $$ %n
    iframe Hs
    ipureintro
    rw [ite_eq_right (by simp), H]
    cases ok <;> rfl
  rw [shortBodyLength_eq, show ascii "transfer-encoding" = go!"transfer-encoding" by decide,
    show ascii "content-length" = go!"content-length" by decide, Hte, Hcl]
  match lengths, Hlengths with
  | [], _ =>
    rw [decide_true_of (show W64 (([] : List Bytes).length : Int) = W64 0 from rfl)]
    wp_auto
    iapply HΦ $$ %(0 : Nat)
    iframe Hs; ipureintro; rfl
  | value :: value' :: values, Hlengths =>
    rw [decide_false_of (by simp only [List.length_cons] at Hlengths ⊢; word)]
    wp_auto
    rw [decide_false_of (by simp only [List.length_cons] at Hlengths ⊢; word)]
    wp_auto
    iapply HΦ $$ %(0 : Nat)
    iframe Hs; ipureintro; rfl
  | [value], _ =>
  rw [decide_false_of (by simp only [List.length_cons, List.length_nil]; word)]
  wp_auto
  rw [decide_true_of (by simp only [List.length_cons, List.length_nil]; rfl)]
  wp_auto
  simp only [List.headD_cons]
  by_cases Hempty : value = []
  · erw [decide_true_of Hempty]
    wp_auto
    iapply HΦ $$ %(0 : Nat)
    iframe Hs; ipureintro; simp [Hempty]
  erw [decide_false_of Hempty]
  wp_auto
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "n" ∷ n_ptr ↦ W64 (digitsFrom 0 pre : Int) ∗
      "%Hsplit" ∷ ⌜(value : GoString) = pre ++ post⌝ ∗
      "%Hpre" ∷ ⌜pre.all Byte.isDigit ∧ digitsFrom 0 pre ≤ Wandler.maxBody⌝ :
      IProp GF) $$ [i n]
  · iexists [], value
    iframe
    ipureintro; simp [digitsFrom]
  wp_for HI
  subst Hsplit
  wp_apply wp_string_len as %Hl
  cases post with
  | nil =>
    rw [loop_end]
    wp_auto
    iapply HΦ
    iframe Hs
    ipureintro
    simp only [List.append_nil] at *
    simp [Hempty, Hpre]
  | cons b post =>
    rw [loop_body Hl]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_join (v := #(!Byte.isDigit b)) at (if: _ then #true else _) with [value i]
    · unfold Byte.isDigit
      wp_if_destruct
      · iframe; ipureintro
        exact congrArg _ (by rw [Bool.eq_iff_iff]; simp; word)
      · rw [byte_at Hl]
        wp_auto
        iframe; ipureintro
        exact congrArg _ (by rw [Bool.eq_iff_iff]; simp; word)
    cases Hdigit : Byte.isDigit b with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ $$ %(0 : Nat)
      iframe Hs; ipureintro; simp [Hdigit]
    | true =>
      wp_auto
      rw [byte_at Hl]
      wp_auto
      have Hnext : digitsFrom 0 (pre ++ [b]) = 10 * digitsFrom 0 pre + (b.toNat - 48) := by
        simp [digitsFrom]
      have Hword : W64 (digitsFrom 0 pre : Int) * W64 10 + W64 (uint.Z (b - W8 48)) =
          W64 (digitsFrom 0 (pre ++ [b]) : Int) := by
        have hb : 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by simpa [Byte.isDigit] using Hdigit
        have hsub : uint.Z (b - W8 48) = ((b.toNat - 48 : Nat) : Int) := by word
        rw [hsub, Hnext]
        have := Hpre.2
        unfold Wandler.maxBody at this
        clear hsub Hnext Hl Hpre
        word
      rw [Hword]
      have Hsmall : digitsFrom 0 (pre ++ [b]) < 2 ^ 63 := by
        have hb := b.isLt
        have := Hpre.2
        unfold Wandler.maxBody at this
        omega
      by_cases Hmax : Wandler.maxBody < digitsFrom 0 (pre ++ [b])
      · rw [decide_true_of (by unfold Wandler.maxBody at Hmax; clear Hnext Hword; word)]
        wp_auto
        wp_for_post
        iapply HΦ $$ %(0 : Nat)
        iframe Hs; ipureintro
        have Hmore : digitsFrom 0 (pre ++ [b]) ≤ digitsFrom 0 (pre ++ b :: post) := by
          rw [show pre ++ b :: post = pre ++ [b] ++ post by simp,
            show digitsFrom 0 (pre ++ [b] ++ post) =
              digitsFrom (digitsFrom 0 (pre ++ [b])) post from List.foldl_append]
          exact le_digitsFrom _ _
        rw [ite_eq_right (by simp), ite_eq_right (fun h => by omega)]
        rfl
      · rw [decide_false_of (by unfold Wandler.maxBody at Hmax; clear Hnext Hword; word)]
        wp_auto
        wp_for_post
        iframe
        iexists pre ++ [b], post
        rw [next_index]
        iframe
        ipureintro
        exact ⟨by simp, by simp_all, by omega⟩

end github_com.iasakura.wandler

end proof

/-! ## Requests -/

section request
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

namespace github_com.iasakura.wandler

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

theorem wp_wantsClose (p : Loc) (r : Wandler.Request) :
    {{ (ownRequest p r : IProp GF) }} (App (Val (@! wantsClose)) (Val #p))
    {{ RET #r.wantsClose; ownRequest p r }} := by
  wp_start as Hr
  unfold ownRequest
  icases Hr with ⟨%s, Hp, Hs⟩
  rw [wantsClose_eq, show ascii "HTTP/1.0" = go!"HTTP/1.0" by decide]
  wp_auto
  by_cases Hold : r.proto = go!"HTTP/1.0"
  · rw [decide_true_of Hold]
    wp_auto
    iapply HΦ
    iexists s
    iframe
  rw [decide_false_of Hold]
  simp only [Bool.false_or]
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : r.fields.length = sint.nat s.len ∧ r.fields.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  ihave HI : (∃ (before after : List Wandler.Field) (f : Field),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "f" ∷ f_ptr ↦ f ∗
      "%Hsplit" ∷ ⌜r.fields = before ++ after⌝ ∗
      "%Hbefore" ∷ ⌜before.any Wandler.Field.wantsClose = false⌝ : IProp GF) $$ [i f]
  · iexists [], r.fields, _
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  wp_for HI
  cases after with
  | nil =>
    rw [List.append_nil] at Hsplit
    rw [loop_off (by rw [← Hsplit]; word)]
    wp_auto
    rw [Hsplit, Hbefore]
    iapply HΦ
    iexists s
    iframe
  | cons field after =>
    have Hlt : before.length + after.length + 1 = r.fields.length := by simp [Hsplit]; omega
    rw [loop_on (by word)]
    wp_auto
    have Hi : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by word
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index s _ _ _ field.toGo (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hi, Hsplit]; simp
    wp_apply wp_equalLower
    wp_join (v := #field.wantsClose) at (if: _ then _ else #false) with [f]
    · rw [Wandler.Field.wantsClose, show ascii "connection" = go!"connection" by decide,
        show ascii "close" = go!"close" by decide]
      by_cases Hname : Bytes.toLower field.name = go!"connection"
      · erw [decide_true_of Hname]
        wp_auto
        wp_apply wp_equalLower
        iframe
        ipureintro; simp
      · erw [decide_false_of Hname]
        wp_auto
        iframe
        ipureintro; simp
    cases Hclose : field.wantsClose with
    | true =>
      wp_auto
      wp_for_post
      rw [show r.fields.any Wandler.Field.wantsClose = true by simp [Hsplit, Hclose]]
      iapply HΦ
      iexists s
      iframe
    | false =>
      wp_auto
      wp_for_post
      iframe
      iexists before ++ [field], after, field.toGo
      rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
        simp only [List.length_append, List.length_singleton]; word]
      iframe
      ipureintro
      exact ⟨by simp [Hsplit], by simp [Hbefore, Hclose]⟩

theorem wp_parseHead (head : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! parseHead)) (Val #head))
    {{ (p : Loc) (n : Nat) (chunked ok : Bool),
        RET (PairV (PairV (PairV #p #(W64 (n : Int))) #chunked) #ok);
        if ok then ∃ r, ⌜readRequestHead head = some (r, if chunked then .chunked else .length n) ∧
            (chunked = false → n ≤ Wandler.maxBody)⌝ ∗ ownRequest p r
        else ⌜readRequestHead head = none⌝ }} := by
  wp_start
  rw [readRequestHead_eq]
  wp_auto
  wp_apply wp_cutLine as %line %rest %more %ok %Hcut
  rw [Hcut]
  cases ok with
  | false =>
    wp_auto; iapply HΦ $$ %_ %(0 : Nat) %false %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipureintro; trivial
  | true =>
  wp_auto
  wp_apply wp_parseRequestLine as %method %target %proto %ok %Hline
  simp only [↓reduceIte, Hline]
  cases ok with
  | false =>
    wp_auto; iapply HΦ $$ %_ %(0 : Nat) %false %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipureintro; trivial
  | true =>
  wp_auto
  simp only [↓reduceIte]
  ihave Hnil : (slice.nil ↦* ([] : List Wandler.Field).map Wandler.Field.toGo : IProp GF) $$ []
  · rw [List.map_nil]; iapply ownSlice_nil
  ihave Hcap : (ownSliceCap Field slice.nil (DFrac.own 1) : IProp GF) $$ []
  · iapply ownSliceCap_empty _ rfl (by decide)
  ihave HI : (∃ (done : List Wandler.Field) (s : GoSlice) (line' rest' : GoString) (more' : Bool),
      "line" ∷ line_ptr ↦ line' ∗ "rest" ∷ rest_ptr ↦ rest' ∗ "more" ∷ more_ptr ↦ more' ∗
      "ok" ∷ ok_ptr ↦ true ∗ "fields" ∷ fields_ptr ↦ s ∗
      "Hs" ∷ s ↦* done.map Wandler.Field.toGo ∗ "Hcap" ∷ ownSliceCap Field s (DFrac.own 1) ∗
      "%Hread" ∷ ⌜readFields [] (if more = true then some rest else none) =
        readFields done (if more' = true then some rest' else none)⌝ : IProp GF)
      $$ [line rest more ok fields Hnil Hcap]
  · iexists [], slice.nil, line, rest, more
    iframe
    ipureintro; rfl
  wp_for HI
  rw [Hread]
  cases more' with
  | false =>
    rw [loop_false]
    simp only [Bool.false_eq_true, ↓reduceIte, readFields, Option.bind_some]
    wp_auto
    clear Hread Hcut Hline
    rw [requestWith_eq, show ascii "host" = go!"host" by decide,
      show ascii "HTTP/1.1" = go!"HTTP/1.1" by decide]
    wp_apply wp_bodyLength s done $$ [$Hs] as %n %chunked %ok ⟨Hs, %Hkind⟩
    rw [Hkind]
    cases ok with
    | false =>
      wp_auto; iapply HΦ $$ %_ %(0 : Nat) %false %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      ipureintro; trivial
    | true =>
    simp only [↓reduceIte]
    wp_auto
    wp_join (v := #(chunked && !decide (proto = go!"HTTP/1.1"))) at (if: _ then _ else #false)
      with [chunked proto]
    · cases chunked with
      | false => wp_auto; iframe; ipureintro; rfl
      | true => wp_auto; iframe; ipureintro; rfl
    cases Hv : (chunked && !decide (proto = go!"HTTP/1.1")) with
    | true =>
      wp_auto; iapply HΦ $$ %_ %(0 : Nat) %false %false
      have Hc : chunked = true ∧ ¬ proto = go!"HTTP/1.1" := by simpa using Hv
      simp only [Hc.1, Hc.2, Bool.false_eq_true, ↓reduceIte, not_false_eq_true, and_self]
      ipureintro; trivial
    | false =>
    wp_auto
    have Hpass : ¬ ((if chunked = true then BodyKind.chunked else BodyKind.length n) =
        BodyKind.chunked ∧ ¬ proto = go!"HTTP/1.1") := by
      rintro ⟨h1, h2⟩
      cases chunked
      · simp at h1
      · simp [h2] at Hv
    rw [ite_eq_right Hpass]
    wp_apply wp_lookup s done go!"host" $$ [$Hs] as ⟨Hs, %Hdone⟩
    have Hhosts := values_length done go!"host"
    generalize Fields.values done go!"host" = hosts at *
    have Hok : hostOk proto hosts = (decide (hosts.length ≤ 1) &&
        Wandler.isHostPort (hosts.headD []) &&
        decide (hosts.length = 0 → proto = go!"HTTP/1.0")) := rfl
    by_cases Hmany : 1 < hosts.length
    · rw [decide_true_of (by word)]
      wp_auto; iapply HΦ $$ %_ %(0 : Nat) %false %false
      rw [Hok, show decide (hosts.length ≤ 1) = false from _root_.decide_eq_false (by omega)]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      ipureintro; trivial
    rw [decide_false_of (by word)]
    wp_auto
    wp_apply wp_isHostPort
    cases Hhost : Wandler.isHostPort (hosts.headD []) with
    | false =>
      wp_auto; iapply HΦ $$ %_ %(0 : Nat) %false %false
      rw [Hok, Hhost]
      simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      ipureintro; trivial
    | true =>
    wp_auto
    have Hle : decide (hosts.length ≤ 1) = true := _root_.decide_eq_true (by omega)
    by_cases Hzero : hosts.length = 0
    · rw [decide_true_of (by rw [Hzero]; rfl)]
      wp_auto
      by_cases Hold : proto = go!"HTTP/1.0"
      · rw [decide_true_of Hold]
        wp_auto
        iapply HΦ $$ %_ %n %chunked %true
        rw [Hok, Hhost, Hle, show decide (hosts.length = 0 → proto = go!"HTTP/1.0") = true from
          _root_.decide_eq_true (fun _ => Hold)]
        simp only [↓reduceIte, Bool.and_self]
        iexists _
        isplitr
        · ipureintro; exact ⟨rfl, fun h => shortBodyKind_le (by rw [Hkind, h]; rfl)⟩
        · unfold ownRequest
          iexists s
          iframe
      · rw [decide_false_of Hold]
        wp_auto; iapply HΦ $$ %_ %(0 : Nat) %false %false
        rw [Hok, show decide (hosts.length = 0 → proto = go!"HTTP/1.0") = false from
          _root_.decide_eq_false (fun h => Hold (h Hzero))]
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        ipureintro; trivial
    · rw [decide_false_of (by word)]
      wp_auto
      iapply HΦ $$ %_ %n %chunked %true
      rw [Hok, Hhost, Hle, show decide (hosts.length = 0 → proto = go!"HTTP/1.0") = true from
        _root_.decide_eq_true (fun h => absurd h Hzero)]
      simp only [↓reduceIte, Bool.and_self]
      iexists _
      isplitr
      · ipureintro; exact ⟨rfl, fun h => shortBodyKind_le (by rw [Hkind, h]; rfl)⟩
      · unfold ownRequest
        iexists s
        iframe
  | true =>
    rw [loop_true]
    simp only [↓reduceIte, readFields_some]
    wp_auto
    wp_apply wp_cutLine as %line %rest %more %ok %Hcut
    rw [Hcut]
    cases ok with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ $$ %_ %(0 : Nat) %false %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      ipureintro; trivial
    | true =>
    wp_auto
    wp_apply wp_parseField as %field %ok %Hfield
    simp only [↓reduceIte]
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at Hfield
      rw [Hfield]
      wp_auto
      wp_for_post
      iapply HΦ $$ %_ %(0 : Nat) %false %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      ipureintro; trivial
    | true =>
    simp only [↓reduceIte] at Hfield
    obtain ⟨field, Hfield, rfl⟩ := Hfield
    rw [Hfield]
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %s1 ⟨Hs1, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hs1] as %s' ⟨Hs, Hcap, -⟩
    wp_for_post
    iframe
    iexists done ++ [field], s', line, rest, more
    rw [List.map_append]
    iframe
    ipureintro; rfl

/-- `parseRequest` gives the verdict of the Lean one, and the request with the bytes after it if
there is one. -/
theorem wp_parseRequest (buf : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! parseRequest)) (Val #buf))
    {{ (verdict : w64) (p : Loc) (rest : GoString), RET (PairV (PairV #verdict #p) #rest);
        match Wandler.parseRequest buf with
        | .more => ⌜verdict = W64 0⌝
        | .bad => ⌜verdict = W64 1⌝
        | .done r rest' => ⌜verdict = W64 2 ∧ rest = rest'⌝ ∗ ownRequest p r }} := by
  wp_start
  generalize Hparse : Wandler.parseRequest buf = result
  rw [Wandler.parseRequest, parse] at Hparse
  simp only [Option.any_some, decide_eq_true_eq] at Hparse
  unfold refused needMore complete
  wp_auto
  wp_apply wp_headEnd as %i %found ⟨%Hl, %Hfound⟩
  cases found with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at Hfound
    rw [Hfound] at Hparse
    wp_auto
    wp_apply wp_string_len as -
    by_cases Hlong : Wandler.maxHead ≤ List.length buf
    · rw [ite_eq_left Hlong] at Hparse
      rw [decide_true_of (by unfold Wandler.maxHead at Hlong; word)]
      wp_auto
      iapply HΦ
      subst Hparse
      ipureintro; rfl
    · rw [ite_eq_right Hlong] at Hparse
      rw [decide_false_of (by unfold Wandler.maxHead at Hlong; word)]
      wp_auto
      iapply HΦ
      subst Hparse
      ipureintro; rfl
  | true =>
  simp only [↓reduceIte] at Hfound
  obtain ⟨head, rest, Hsplit, rfl, rfl⟩ := Hfound
  rw [Hsplit] at Hparse
  have Hl' := Hl
  simp only [List.length_append, show crlf2.length = 4 from rfl] at Hl'
  wp_auto
  by_cases Hlong : Wandler.maxHead < List.length head + 4
  · simp only [ite_eq_left Hlong] at Hparse
    rw [decide_true_of (by unfold Wandler.maxHead at Hlong; word)]
    wp_auto
    iapply HΦ
    subst Hparse
    ipureintro; rfl
  simp only [ite_eq_right Hlong] at Hparse
  rw [decide_false_of (by unfold Wandler.maxHead at Hlong; word)]
  wp_auto
  rw [slice_to Hl]
  wp_apply wp_parseHead as %p %n %chunked %ok Hr
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hr with %Hread
    rw [Hread] at Hparse
    wp_auto
    iapply HΦ
    subst Hparse
    ipureintro; rfl
  | true =>
  simp only [↓reduceIte]
  icases Hr with ⟨%r, ⟨%Hread, %Hn⟩, Hr⟩
  rw [Hread] at Hparse
  wp_auto
  wp_apply wp_string_len as -
  rw [slice_from_word (k := List.length head + 4) (r := rest) Hl (by clear Hl; word)
    (by simp only [List.length_append, show crlf2.length = 4 from rfl]; omega)
    (by rw [← List.append_assoc]; exact List.drop_left' (by simp [crlf2]))]
  wp_auto
  cases chunked with
  | true =>
    simp only [↓reduceIte, readBody] at Hparse
    wp_auto
    wp_apply wp_readChunked as %verdict %body %after %Hchunks
    cases Hc : Wandler.readChunks [] rest with
    | more =>
      rw [Hc] at Hchunks Hparse
      obtain rfl : verdict = W64 0 := Hchunks
      wp_auto
      iapply HΦ
      subst Hparse
      ipureintro; rfl
    | bad =>
      rw [Hc] at Hchunks Hparse
      obtain rfl : verdict = W64 1 := Hchunks
      wp_auto
      iapply HΦ
      subst Hparse
      ipureintro; rfl
    | done body' after' =>
      rw [Hc] at Hchunks Hparse
      obtain ⟨rfl, rfl, rfl⟩ := Hchunks
      dsimp only at Hparse
      subst Hparse
      wp_auto
      unfold ownRequest
      icases Hr with ⟨%s, Hp, Hs⟩
      wp_auto
      iapply HΦ
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      · iexists s
        iframe
  | false =>
  have Hn := Hn rfl
  unfold Wandler.maxBody at Hn
  simp only [Bool.false_eq_true, ↓reduceIte, readBody, readLength] at Hparse
  wp_auto
  wp_apply wp_string_len as %Hrest
  by_cases Henough : n ≤ List.length rest
  · simp only [ite_eq_left Henough] at Hparse
    subst Hparse
    rw [decide_false_of (by clear Hl; word)]
    wp_auto
    unfold ownRequest
    icases Hr with ⟨%s, Hp, Hs⟩
    generalize Hbody : rest.take n = body
    generalize Hafter : rest.drop n = after
    obtain rfl : body ++ after = rest := by rw [← Hbody, ← Hafter, List.take_append_drop]
    have Hbodylen : n = List.length body := by rw [← Hbody, List.length_take]; omega
    rw [slice_to Hrest Hbodylen]
    wp_auto
    wp_apply wp_string_len as -
    rw [slice_from Hrest Hbodylen]
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    · iexists s
      iframe
  · simp only [ite_eq_right Henough] at Hparse
    subst Hparse
    rw [decide_true_of (by clear Hl; word)]
    wp_auto
    iapply HΦ
    ipureintro; rfl

end github_com.iasakura.wandler

end request

end Perennial
