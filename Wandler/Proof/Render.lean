/-
The Go functions that print a response compute the Lean ones (`Wandler/Http/Message.lean`).
-/
module

public import Wandler.Http.Chunks
public import Wandler.Proof.Parse

@[expose] public section

noncomputable section

namespace Wandler

/-- The digits of a number, from its last digit. -/
theorem ofNat_step (n : Nat) (h : 10 ≤ n) :
    Bytes.ofNat n = Bytes.ofNat (n / 10) ++ Bytes.ofNat (n % 10) := by
  rw [Bytes.ofNat, Bytes.ofNat, Bytes.ofNat, ← List.map_append,
    Nat.toDigits_append_toDigits (by decide) (by omega) (by omega), Nat.div_add_mod]

/-- The digit `k`, as the Go code finds it. -/
theorem digit_eq (k : Nat) (h : k < 10) :
    ((ascii "0123456789").drop k).take 1 = Bytes.ofNat k := by
  rw [Bytes.ofNat, Nat.toDigits_of_lt_base h]
  match k with
  | 0 => rw [Nat.digitChar_eq_zero.2 rfl]; rfl
  | 1 => rw [Nat.digitChar_eq_one.2 rfl]; rfl
  | 2 => rw [Nat.digitChar_eq_two.2 rfl]; rfl
  | 3 => rw [Nat.digitChar_eq_three.2 rfl]; rfl
  | 4 => rw [Nat.digitChar_eq_four.2 rfl]; rfl
  | 5 => rw [Nat.digitChar_eq_five.2 rfl]; rfl
  | 6 => rw [Nat.digitChar_eq_six.2 rfl]; rfl
  | 7 => rw [Nat.digitChar_eq_seven.2 rfl]; rfl
  | 8 => rw [Nat.digitChar_eq_eight.2 rfl]; rfl
  | 9 => rw [Nat.digitChar_eq_nine.2 rfl]; rfl

theorem count_zero {values : List Bytes} (few : values.length < 2 ^ 63) :
    decide (BitVec.ofInt 64 (values.length : Int) = BitVec.ofInt 64 0) = decide (values = []) := by
  rw [decide_eq_decide, ← List.length_eq_zero_iff]
  constructor <;> intro h
  · have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofInt] at this
    omega
  · rw [h]; rfl

/-- The line of `Date` in a response at the time `now`, after the line before it. -/
def dateLine (now : Nat) : Bytes :=
  if now < endOfDates then ascii "\r\nDate: " ++ httpDate now else []

/-- The head of `v` up to the empty line, as the Go function `renderHead` computes it. `delimiter`
is the line that says where the body ends, after the line before it. -/
def Response.headLines (now : Nat) (closing : Bool) (delimiter : Bytes) (v : Response) : Bytes :=
  ascii "HTTP/1.1 " ++ Bytes.ofNat v.status ++ ascii " " ++ delimiter ++ dateLine now ++
    v.sentFields.flatMap (crlf ++ ·.render) ++
    if closing then ascii "\r\nConnection: close" else []

theorem Response.render_eq (now : Nat) (closing headOnly : Bool) (v : Response) :
    v.render now closing headOnly =
      v.headLines now closing
        (if v.hasLength headOnly then ascii "\r\nContent-Length: " ++ Bytes.ofNat v.body.length
          else []) ++
      ascii "\r\n\r\n" ++ (if v.noBody || headOnly then [] else v.body) := rfl

theorem Response.renderChunkedHead_eq (now : Nat) (closing : Bool) (v : Response) :
    v.renderChunkedHead now closing =
      v.headLines now closing (ascii "\r\nTransfer-Encoding: chunked") ++ ascii "\r\n\r\n" := by
  unfold Response.renderChunkedHead Response.headLines Wandler.renderHead dateLine statusLine
  split <;> cases closing <;>
    simp [chunkedField, closeField, dateField, Field.render, List.flatMap_append] <;> rfl

end Wandler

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

omit [GooseSemantics] [GooseInterp] in
/-- The slice `digits[k : k+1]` of `decimal`. -/
theorem digit_slice {k : w64} {e : Expr} (h : uint.nat k < 10) :
    (if 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z (k + W64 1) ∧
        sint.Z (k + W64 1) ≤ ((go!"0123456789" : GoString).length : Int) then
      Val #(((go!"0123456789" : GoString).drop (sint.nat k)).take
        (sint.nat (k + W64 1) - sint.nat k))
      else e) = Val #(Bytes.ofNat (uint.nat k)) := by
  have hl : ((go!"0123456789" : GoString).length : Int) = 10 := rfl
  rw [ite_eq_left (by rw [hl]; word), show sint.nat (k + W64 1) - sint.nat k = 1 by word,
    show sint.nat k = uint.nat k by word, ← digit_eq _ h]
  rfl

theorem wp_decimal (n : w64) :
    {{ (True : IProp GF) }} (App (Val (@! decimal)) (Val #n))
    {{ RET #(Bytes.ofNat (uint.nat n)); (True : IProp GF) }} := by
  generalize hm : uint.nat n = m
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
  wp_start
  wp_auto
  by_cases hn : m < 10
  · rw [decide_true_of (by word)]
    wp_auto
    rw [digit_slice (by omega), hm]
    wp_auto
    iapply HΦ
    ipureintro; trivial
  · rw [decide_false_of (by word)]
    wp_auto
    wp_apply ih (m / 10) (by omega) (n / W64 10) (by word)
    rw [digit_slice (by word), show uint.nat (n % W64 10) = m % 10 by word]
    wp_auto
    rw [← ofNat_step m (by omega)]
    iapply HΦ
    ipureintro; trivial

theorem wp_isReserved (name : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isReserved)) (Val #name))
    {{ RET #(reservedNames.contains (Bytes.toLower name)); (True : IProp GF) }} := by
  wp_start
  generalize Hr : reservedNames.contains (Bytes.toLower name) = r
  rw [reservedNames, show ascii "connection" = go!"connection" by decide,
    show ascii "date" = go!"date" by decide,
    show ascii "content-length" = go!"content-length" by decide,
    show ascii "transfer-encoding" = go!"transfer-encoding" by decide] at Hr
  wp_auto
  wp_apply wp_equalLower
  by_cases h1 : Bytes.toLower name = go!"content-length"
  · erw [decide_true_of h1]
    wp_auto
    obtain rfl : true = r := by rw [← Hr, h1]; decide
    iapply HΦ
    ipureintro; trivial
  erw [decide_false_of h1]
  wp_auto
  wp_apply wp_equalLower
  by_cases h2 : Bytes.toLower name = go!"transfer-encoding"
  · erw [decide_true_of h2]
    wp_auto
    obtain rfl : true = r := by rw [← Hr, h2]; decide
    iapply HΦ
    ipureintro; trivial
  erw [decide_false_of h2]
  wp_auto
  wp_apply wp_equalLower
  by_cases h3 : Bytes.toLower name = go!"connection"
  · erw [decide_true_of h3]
    wp_auto
    obtain rfl : true = r := by rw [← Hr, h3]; decide
    iapply HΦ
    ipureintro; trivial
  erw [decide_false_of h3]
  wp_auto
  wp_apply wp_equalLower
  rw [show r = decide (Bytes.toLower name = go!"date") by rw [← Hr]; simp [h1, h2, h3]]
  iapply HΦ
  ipureintro; trivial

theorem wp_isOfConnection (name : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isOfConnection)) (Val #name))
    {{ RET #(connectionNames.contains (Bytes.toLower name)); (True : IProp GF) }} := by
  wp_start
  generalize Hr : connectionNames.contains (Bytes.toLower name) = r
  rw [connectionNames, show ascii "te" = go!"te" by decide,
    show ascii "upgrade" = go!"upgrade" by decide,
    show ascii "keep-alive" = go!"keep-alive" by decide,
    show ascii "proxy-connection" = go!"proxy-connection" by decide] at Hr
  wp_auto
  wp_apply wp_equalLower
  by_cases h1 : Bytes.toLower name = go!"keep-alive"
  · erw [decide_true_of h1]
    wp_auto
    obtain rfl : true = r := by rw [← Hr, h1]; decide
    iapply HΦ
    ipureintro; trivial
  erw [decide_false_of h1]
  wp_auto
  wp_apply wp_equalLower
  by_cases h2 : Bytes.toLower name = go!"proxy-connection"
  · erw [decide_true_of h2]
    wp_auto
    obtain rfl : true = r := by rw [← Hr, h2]; decide
    iapply HΦ
    ipureintro; trivial
  erw [decide_false_of h2]
  wp_auto
  wp_apply wp_equalLower
  by_cases h3 : Bytes.toLower name = go!"te"
  · erw [decide_true_of h3]
    wp_auto
    obtain rfl : true = r := by rw [← Hr, h3]; decide
    iapply HΦ
    ipureintro; trivial
  erw [decide_false_of h3]
  wp_auto
  wp_apply wp_equalLower
  rw [show r = decide (Bytes.toLower name = go!"upgrade") by rw [← Hr]; simp [h1, h2, h3]]
  iapply HΦ
  ipureintro; trivial

theorem wp_isAddable (field : Wandler.Field) :
    {{ (True : IProp GF) }} (App (Val (@! isAddable)) (Val #field.toGo))
    {{ RET #(decide field.Addable); (True : IProp GF) }} := by
  wp_start
  wp_auto
  wp_apply wp_isToken
  wp_join (v := #(!decide (field.name = []) && field.name.all Byte.isToken && !field.isReserved &&
      !field.isOfConnection)) at (if: _ then GoUnOp GoNot go.bool _ else #false) with [f]
  · cases (!decide (field.name = []) && field.name.all Byte.isToken) with
    | false => wp_auto; iframe; ipureintro; rfl
    | true =>
      wp_auto
      wp_apply wp_isReserved
      cases Hres : reservedNames.contains (Bytes.toLower field.name) with
      | true =>
        wp_auto; iframe; ipureintro
        rw [Wandler.Field.isReserved, Hres]; rfl
      | false =>
        wp_auto
        wp_apply wp_isOfConnection
        iframe
        ipureintro
        rw [Wandler.Field.isReserved, Hres]; rfl
  have Hadd : decide field.Addable = ((!decide (field.name = []) && field.name.all Byte.isToken &&
      !field.isReserved && !field.isOfConnection) && field.value.all Byte.isFieldValue &&
      decide (Bytes.trim field.value = field.value)) := by
    rw [Bool.eq_iff_iff]
    simp only [Wandler.Field.Addable, Wandler.Field.WellFormed, decide_eq_true_eq, Bool.and_eq_true,
      Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, ne_eq]
    grind
  rw [Hadd]
  cases (!decide (field.name = []) && field.name.all Byte.isToken && !field.isReserved &&
    !field.isOfConnection) with
  | false =>
    simp only [Bool.false_and]
    wp_auto; iapply HΦ; ipureintro; trivial
  | true =>
  wp_auto
  wp_apply wp_isFieldValue
  cases field.value.all Byte.isFieldValue with
  | false =>
    simp only [Bool.false_and, Bool.true_and]
    wp_auto; iapply HΦ; ipureintro; trivial
  | true =>
  wp_auto
  wp_apply wp_trim
  simp only [Bool.true_and]
  iapply HΦ; ipureintro; trivial

theorem wp_noBody (status : w64) :
    {{ (True : IProp GF) }} (App (Val (@! noBody)) (Val #status))
    {{ RET #(Bool.or (decide (status = W64 204)) (decide (status = W64 304))); (True : IProp GF) }} := by
  wp_start
  wp_auto
  wp_if_destruct
  · iapply HΦ; itrivial
  · iapply HΦ; itrivial


omit [GooseSemantics] [GooseInterp] in
theorem noBody_eq (v : Response) (hv : v.status < 2 ^ 64) :
    Bool.or (decide (W64 (v.status : Int) = W64 204)) (decide (W64 (v.status : Int) = W64 304)) =
      v.noBody := by
  rw [Response.noBody, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor <;> rintro (h | h) <;> first | (left; word) | (right; word)

theorem wp_renderHead (now : Nat) (v : Response) (fields : GoSlice) (dqf : DFrac)
    (delimiter : GoString) (closing : Bool) (hv : v.status < 2 ^ 64) :
    {{ (fields ↦*{dqf} v.fields.map Wandler.Field.toGo : IProp GF) }}
      (App (App (App (App (App (Val (@! renderHead)) (Val #(W64 (v.status : Int))))
        (Val #fields)) (Val #delimiter)) (Val #closing)) (Val #(Wandler.dateLine now)))
    {{ RET #(v.headLines now closing delimiter);
        fields ↦*{dqf} v.fields.map Wandler.Field.toGo }} := by
  wp_start as Hs
  have Hno := noBody_eq v hv
  wp_auto
  wp_apply wp_decimal
  rw [show uint.nat (W64 (v.status : Int)) = v.status by word]
  wp_apply wp_string_to_bytes as %head₀ ⟨Hhead, Hcap⟩
  generalize Hb : v.noBody = nb at Hno
  generalize Hdated : go!"HTTP/1.1 " ++ Bytes.ofNat v.status ++ go!" " ++ delimiter ++
    Wandler.dateLine now = dated
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : v.fields.length = sint.nat fields.len ∧ v.fields.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  ihave HI : (∃ (before after : List Wandler.Field) (f : Field) (h : GoSlice),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "f" ∷ f_ptr ↦ f ∗ "head" ∷ head_ptr ↦ h ∗
      "Hhead" ∷ h ↦* (dated ++ before.flatMap (crlf ++ ·.render)) ∗
      "Hcap" ∷ ownSliceCap w8 h (DFrac.own 1) ∗
      "%Hsplit" ∷ ⌜v.fields = before ++ after⌝ : IProp GF) $$ [i f head Hhead Hcap]
  · iexists [], v.fields, _, _
    rw [List.flatMap_nil, List.append_nil]
    iframe
    ipureintro; rfl
  wp_for HI
  cases after with
  | nil =>
    rw [List.append_nil] at Hsplit
    rw [loop_off (by rw [← Hsplit]; word)]
    wp_auto
    wp_apply wp_lookup fields v.fields go!"content-type" $$ Hs as Hs
    wp_apply wp_noBody
    rw [Hno]
    have Hsent : v.sentFields.flatMap (crlf ++ ·.render) = before.flatMap (crlf ++ ·.render) ++
        if !nb && decide (Fields.values v.fields (ascii "content-type") = []) then
          ascii "\r\ncontent-type: text/plain; charset=utf-8" else [] := by
      rw [← Hsplit, Response.sentFields, Hb]
      have Htype : ascii "\r\ncontent-type: text/plain; charset=utf-8" =
          crlf ++ Wandler.defaultType.render := by
        decide
      cases nb <;> by_cases h : Fields.values v.fields (ascii "content-type") = [] <;>
        simp [h, Htype]
    icases Hs with ⟨Hs, %Hfew⟩
    have Hnone : decide (W64 ((Fields.values v.fields go!"content-type").length : Int) = W64 0) =
        decide (Fields.values v.fields (ascii "content-type") = []) :=
      count_zero (Nat.lt_of_le_of_lt (values_length _ _) Hfew)
    wp_join (v := #(!nb && decide (Fields.values v.fields (ascii "content-type") = []))) at
      (if: _ then _ else #false) with [types]
    · rw [← Hnone]
      cases nb with
      | true => wp_auto; iframe; ipureintro; rfl
      | false => wp_auto; iframe; ipureintro; rfl
    generalize (!nb && decide (Fields.values v.fields (ascii "content-type") = [])) = add at Hsent
    wp_join iprop(∃ h : GoSlice, "head" ∷ head_ptr ↦ h ∗
        "Hhead" ∷ h ↦* (dated ++ v.sentFields.flatMap (crlf ++ ·.render)) ∗
        "Hcap" ∷ ownSliceCap w8 h (DFrac.own 1)) with [head Hhead Hcap] as Hh
    · rw [ite_eq_right (by decide), List.append_nil] at Hsent
      rw [Hsent]
      iexists h
      iframe
    · rw [ite_eq_left rfl] at Hsent
      wp_apply wp_string_to_bytes as %line ⟨Hline, -⟩
      wp_apply wp_slice_append $$ [$Hhead $Hcap $Hline] as %h' ⟨Hhead, Hcap, -⟩
      isplitr
      · ipureintro; rfl
      iexists h'
      rw [Hsent, ← List.append_assoc]
      iframe
    icases Hh with ⟨%head₃, head, Hhead, Hcap⟩
    wp_join iprop(∃ h : GoSlice, "head" ∷ head_ptr ↦ h ∗
        "Hhead" ∷ h ↦* (dated ++ v.sentFields.flatMap (crlf ++ ·.render) ++
          if closing then ascii "\r\nConnection: close" else [])) with [head Hhead Hcap] as Hh
    · iexists head₃
      rw [List.append_nil]; iframe
    · wp_apply wp_string_to_bytes as %last ⟨Hlast, -⟩
      wp_apply wp_slice_append $$ [$Hhead $Hcap $Hlast] as %h' ⟨Hhead, -, -⟩
      isplitr
      · ipureintro; rfl
      iexists h'
      iframe
    icases Hh with ⟨%h', head, Hhead⟩
    wp_auto
    wp_apply wp_bytes_to_string $$ Hhead as -
    rw [Response.headLines, show ascii "HTTP/1.1 " = go!"HTTP/1.1 " by decide,
      show ascii " " = go!" " by decide, Hdated]
    iapply HΦ $$ Hs
  | cons field after =>
    have Hlt : before.length + after.length + 1 = v.fields.length := by simp [Hsplit]; omega
    rw [loop_on (by word)]
    wp_auto
    have Hi : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by word
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index fields _ _ _ field.toGo (by omega) $$ [Hs] as Hs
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
      show dated ++ (before ++ [field]).flatMap (crlf ++ ·.render) =
        dated ++ before.flatMap (crlf ++ ·.render) ++ (go!"\r\n" ++ field.name ++ go!": " ++
          field.value) by
        simp only [List.flatMap_append, List.flatMap_singleton, Wandler.Field.render,
          List.append_assoc]; rfl]
    iframe
    ipureintro; simp [Hsplit]

/-- `renderResponse` returns the bytes of the response `v` in two parts, `head` and `body`. -/
theorem wp_renderResponse (now : Nat) (v : Response) (fields : GoSlice) (dqf : DFrac)
    (closing headOnly : Bool) (hv : v.status < 2 ^ 64) :
    {{ (fields ↦*{dqf} v.fields.map Wandler.Field.toGo : IProp GF) }}
      (App (App (App (App (App (App (Val (@! renderResponse)) (Val #(W64 (v.status : Int))))
        (Val #fields)) (Val #(v.body : GoString))) (Val #closing)) (Val #headOnly))
        (Val #(Wandler.dateLine now)))
    {{ (head body : GoString), RET (PairV #head #body);
        ⌜head ++ body = v.render now closing headOnly⌝ ∗
        fields ↦*{dqf} v.fields.map Wandler.Field.toGo }} := by
  wp_start as Hs
  have Hno := noBody_eq v hv
  have Hend : ascii "\r\n\r\n" = go!"\r\n\r\n" := by decide
  have Hsize : ascii "\r\nContent-Length: " = go!"\r\nContent-Length: " := by decide
  wp_auto
  wp_apply wp_noBody
  rw [Hno]
  rw [Response.render_eq]
  cases Hb : v.noBody with
  | true =>
    wp_auto
    wp_apply wp_renderHead now v fields dqf (go!"") closing hv $$ Hs as Hs
    iapply HΦ $$ %_ %_
    iframe Hs
    ipureintro
    rw [Hend, ite_eq_right (show ¬ v.hasLength headOnly = true by simp [Response.hasLength, Hb]),
      Bool.true_or, ite_eq_left rfl]
  | false =>
    cases headOnly with
    | true =>
      wp_auto
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hlen
      by_cases Hempty : v.body = []
      · rw [decide_eq_true (show W64 (v.body.length : Int) = W64 0 by rw [Hempty]; rfl)]
        wp_auto
        wp_apply wp_renderHead now v fields dqf (go!"") closing hv $$ Hs as Hs
        iapply HΦ $$ %_ %_
        iframe Hs
        ipureintro
        rw [Hend, ite_eq_right (show ¬ v.hasLength true = true by simp [Response.hasLength, Hempty]),
          Bool.or_true, ite_eq_left rfl]
      · rw [decide_eq_false (show ¬ W64 (v.body.length : Int) = W64 0 by
          intro h; exact Hempty (List.length_eq_zero_iff.1 (by word)))]
        wp_auto
        wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as -
        wp_apply wp_decimal
        rw [show uint.nat (W64 (v.body.length : Int)) = v.body.length by word]
        wp_apply wp_renderHead now v fields dqf _ closing hv $$ Hs as Hs
        iapply HΦ $$ %_ %_
        iframe Hs
        ipureintro
        rw [Hend, Hsize,
          ite_eq_left (show v.hasLength true = true by simp [Response.hasLength, Hb, Hempty]),
          Bool.or_true, ite_eq_left rfl]
    | false =>
      wp_auto
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hlen
      wp_apply wp_decimal
      rw [show uint.nat (W64 (v.body.length : Int)) = v.body.length by word]
      wp_apply wp_renderHead now v fields dqf _ closing hv $$ Hs as Hs
      iapply HΦ $$ %_ %_
      iframe Hs
      ipureintro
      rw [Hend, Hsize, ite_eq_left (show v.hasLength false = true by simp [Response.hasLength, Hb]),
        Bool.false_or, ite_eq_right (by decide)]

omit [GooseSemantics] [GooseInterp] in
/-- The slice `digits[k : k+1]` of `hexDigits`. -/
theorem hexDigit_slice {k : w64} {e : Expr} (h : uint.nat k < 16) :
    (if 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z (k + W64 1) ∧
        sint.Z (k + W64 1) ≤ ((go!"0123456789abcdef" : GoString).length : Int) then
      Val #(((go!"0123456789abcdef" : GoString).drop (sint.nat k)).take
        (sint.nat (k + W64 1) - sint.nat k))
      else e) = Val #(Bytes.ofHex (uint.nat k)) := by
  have hl : ((go!"0123456789abcdef" : GoString).length : Int) = 16 := rfl
  rw [ite_eq_left (by rw [hl]; word), show sint.nat (k + W64 1) - sint.nat k = 1 by word,
    show sint.nat k = uint.nat k by word, Bytes.ofHex_digit _ h]
  rfl

theorem wp_hexDigits (n : w64) :
    {{ (True : IProp GF) }} (App (Val (@! hexDigits)) (Val #n))
    {{ RET #(Bytes.ofHex (uint.nat n)); (True : IProp GF) }} := by
  generalize hm : uint.nat n = m
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
  wp_start
  wp_auto
  by_cases hn : m < 16
  · rw [decide_true_of (by word)]
    wp_auto
    rw [hexDigit_slice (by omega), hm]
    wp_auto
    iapply HΦ
    ipureintro; trivial
  · rw [decide_false_of (by word)]
    wp_auto
    wp_apply ih (m / 16) (by omega) (n / W64 16) (by word)
    rw [hexDigit_slice (by word), show uint.nat (n % W64 16) = m % 16 by word]
    wp_auto
    rw [← Bytes.ofHex_step m (by omega)]
    iapply HΦ
    ipureintro; trivial

end github_com.iasakura.wandler

end proof

end Perennial
