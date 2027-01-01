/-
The Go functions that read targets, queries and forms compute the Lean ones (`Wandler/Http/Url.lean`).
-/
module

public import Wandler.Http.Url
public import Wandler.Proof.Parse

@[expose] public section

noncomputable section

namespace Wandler

/-! ## Decoding from the left -/

/-- What `percentDecode(encoded, plusIsSpace)` of the Go code returns. -/
def decodeText (plusIsSpace : Bool) (encoded : Bytes) : Option Bytes :=
  if plusIsSpace then decodeFormText encoded else percentDecode encoded

theorem decodeText_nil (plusIsSpace : Bool) : decodeText plusIsSpace [] = some [] := by
  cases plusIsSpace <;> rfl

theorem percentDecode_literal {b : Byte} (h : b ≠ Byte.percent) (rest : Bytes) :
    percentDecode (b :: rest) = (percentDecode rest).map (b :: ·) := by
  rw [percentDecode.eq_def]; simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]

theorem decodeText_literal {plusIsSpace : Bool} {b : Byte} (h : b ≠ Byte.percent) (rest : Bytes) :
    decodeText plusIsSpace (b :: rest) = (decodeText plusIsSpace rest).map
      ((if plusIsSpace = true ∧ b = Byte.plus then Byte.space else b) :: ·) := by
  cases plusIsSpace with
  | false => simp only [decodeText, Bool.false_eq_true, false_and, ↓reduceIte, percentDecode_literal h]
  | true =>
    simp only [decodeText, true_and, ↓reduceIte, decodeFormText, List.map_cons]
    rw [percentDecode_literal]
    split
    · decide
    · exact h

theorem decodeText_escape {plusIsSpace : Bool} (high low : Byte) (rest : Bytes) :
    decodeText plusIsSpace (Byte.percent :: high :: low :: rest) =
      match Byte.hexDigit? high, Byte.hexDigit? low with
      | some high, some low =>
        (decodeText plusIsSpace rest).map (BitVec.ofNat 8 (16 * high + low) :: ·)
      | _, _ => none := by
  cases plusIsSpace with
  | false => simp only [decodeText, Bool.false_eq_true, ↓reduceIte]; rw [percentDecode.eq_def]; rfl
  | true =>
    have digit (b : Byte) :
        Byte.hexDigit? (if b = Byte.plus then Byte.space else b) = Byte.hexDigit? b := by
      split
      · next h => subst h; decide
      · rfl
    simp only [decodeText, ↓reduceIte, decodeFormText, List.map_cons]
    rw [ite_eq_right (by decide), percentDecode.eq_def]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, digit]
    rfl

theorem decodeText_short {plusIsSpace : Bool} {rest : Bytes} (h : rest.length < 2) :
    decodeText plusIsSpace (Byte.percent :: rest) = none := by
  match rest, h with
  | [], _ => cases plusIsSpace <;> decide
  | [b], _ =>
    cases plusIsSpace <;>
      simp only [decodeText, Bool.false_eq_true, ↓reduceIte, decodeFormText, List.map_cons, List.map_nil]
    · rw [percentDecode.eq_def]; rfl
    · rw [ite_eq_right (by decide), percentDecode.eq_def]; rfl

/-- Decoding the pieces between separators, from the first one. -/
theorem mapM_splitAt {α : Type} (decode : Bytes → Option α) (sep : Byte) (bs : Bytes) :
    (Bytes.splitAt sep bs).mapM decode = match cutByte sep bs with
      | none => (decode bs).map ([·])
      | some (before, after) =>
        (decode before).bind fun first => ((Bytes.splitAt sep after).mapM decode).map (first :: ·) := by
  rw [splitAt_eq_cutByte]
  cases cutByte sep bs with
  | none => cases h : decode bs <;> simp [h]
  | some x =>
    obtain ⟨before, after⟩ := x
    simp only [List.mapM_cons]
    cases decode before with
    | none => rfl
    | some first => cases List.mapM decode (Bytes.splitAt sep after) <;> rfl

theorem decodeForm_eq (form : Bytes) :
    decodeForm form = match cutByte Byte.ampersand form with
      | none => if form = [] then some [] else (decodeParam form).map ([·])
      | some (pair, after) =>
        if pair = [] then decodeForm after
        else (decodeParam pair).bind fun param => (decodeForm after).map (param :: ·) := by
  rw [decodeForm, splitAt_eq_cutByte]
  cases cutByte Byte.ampersand form with
  | none =>
    by_cases h : form = []
    · simp [h]
    · cases h' : decodeParam form <;> simp [h, h']
  | some x =>
    obtain ⟨pair, after⟩ := x
    simp only [decodeForm]
    by_cases h : pair = []
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, decide_true, List.filter_cons_of_pos, List.mapM_cons,
        ↓reduceIte]
      cases decodeParam pair with
      | none => rfl
      | some param =>
        cases ((Bytes.splitAt Byte.ampersand after).filter fun x => decide ¬x = []).mapM decodeParam <;> rfl

theorem Param.values_append (before after : List Param) (name : Bytes) :
    Param.values (before ++ after) name = Param.values before name ++ Param.values after name := by
  simp [Param.values]

theorem Param.values_single (param : Param) (name : Bytes) :
    Param.values [param] name = if param.name = name then [param.value] else [] := by
  by_cases h : param.name = name <;> simp [Param.values, h]

theorem Param.values_length (params : List Param) (name : Bytes) :
    (Param.values params name).length ≤ params.length := by
  simpa [Param.values] using List.length_filter_le _ params

/-! ## Targets -/

theorem cutByte_eq_none {sep : Byte} {bs : Bytes} : cutByte sep bs = none ↔ sep ∉ bs := by
  induction bs with
  | nil => simp [cutByte]
  | cons b bs ih =>
    rw [cutByte, List.mem_cons, not_or, ← ih]
    by_cases h : b = sep
    · simp [h]
    · simp [h, Ne.symm h]

theorem withoutAuthority_url {target rest : Bytes} (h : target.head? ≠ some Byte.slash)
    (scheme : (dropPrefixLower (ascii "http://") target).or (dropPrefixLower (ascii "https://") target) =
      some rest) (authority resource : Bytes) (split : rest = authority ++ resource)
    (hauthority : ∀ b ∈ authority, b ≠ Byte.slash ∧ b ≠ Byte.questionMark)
    (hresource : ∀ b, resource.head? = some b → b = Byte.slash ∨ b = Byte.questionMark) :
    withoutAuthority target = if authority = [] then none else some resource := by
  subst split
  have hall : ∀ b ∈ authority, (b ≠ Byte.slash && b ≠ Byte.questionMark : Bool) = true := by
    intro b hb
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact hauthority b hb
  have htake : resource.takeWhile (fun b => b ≠ Byte.slash && b ≠ Byte.questionMark : Byte → Bool) = [] ∧
      resource.dropWhile (fun b => b ≠ Byte.slash && b ≠ Byte.questionMark : Byte → Bool) = resource := by
    cases resource with
    | nil => exact ⟨rfl, rfl⟩
    | cons b resource =>
      have hb : (b ≠ Byte.slash && b ≠ Byte.questionMark : Bool) = false := by
        rcases hresource b rfl with rfl | rfl <;> rfl
      constructor
      · rw [List.takeWhile_cons, hb]; rfl
      · rw [List.dropWhile_cons, hb]; rfl
  rw [withoutAuthority, ite_eq_right h, scheme]
  simp only
  rw [List.takeWhile_append_of_pos hall, List.dropWhile_append_of_pos hall, htake.1, htake.2,
    List.append_nil]

/-- A form as the Go code reads it. -/
theorem form_eq (r : Request) :
    r.form = if (Fields.values r.fields (ascii "content-type")).length = 1 ∧
        isFormType ((Fields.values r.fields (ascii "content-type")).headD []) then decodeForm r.body
      else none := by
  rw [Request.form]
  match Fields.values r.fields (ascii "content-type") with
  | [] => rfl
  | [_] => simp
  | _ :: _ :: _ => simp

/-- A path starts with a slash. -/
theorem splitTarget_head {target path query : Bytes} (h : splitTarget target = some (path, query)) :
    path.head? = some Byte.slash := by
  rw [splitTarget] at h
  split at h
  · cases h
  obtain ⟨resource, hresource, h⟩ := Option.map_eq_some_iff.1 h
  have start : ∀ b, resource.head? = some b → b = Byte.slash ∨ b = Byte.questionMark := by
    intro b hb
    rw [withoutAuthority] at hresource
    split at hresource
    · next hslash => cases hresource; exact .inl (Option.some.inj (hb.symm.trans hslash))
    split at hresource
    · cases hresource
    · next rest _ =>
      simp only at hresource
      split at hresource
      · cases hresource
      cases hresource
      have := List.head?_dropWhile_not
        (fun b => b ≠ Byte.slash && b ≠ Byte.questionMark : Byte → Bool) rest
      rw [hb] at this
      simp only [ne_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not, Decidable.not_not] at this
      exact this
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  split
  · rfl
  · next hne =>
    rw [cutByte_eq_while] at hne ⊢
    cases resource with
    | nil => exact absurd rfl hne
    | cons b resource =>
      rcases start b rfl with rfl | rfl
      · rw [List.dropWhile_cons, List.takeWhile_cons]
        simp only [show (decide (Byte.slash ≠ Byte.questionMark)) = true from rfl, ↓reduceIte]
        split <;> rfl
      · exact absurd rfl hne

/-- The three ranges of hexadecimal digits. -/
theorem hexDigit?_eq : ∀ b : Byte, Byte.hexDigit? b =
    if 48 ≤ b.toNat ∧ b.toNat ≤ 57 then some (b - 48).toNat
    else if 65 ≤ b.toNat ∧ b.toNat ≤ 70 then some (b - 65 + 10).toNat
    else if 97 ≤ b.toNat ∧ b.toNat ≤ 102 then some (b - 97 + 10).toNat
    else none := by
  decide +kernel

theorem escape_value (high low : Byte) :
    high * 16 + low = BitVec.ofNat 8 (16 * high.toNat + low.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    show BitVec.toNat (16 : Byte) = 16 from rfl]
  omega

section
open Perennial
variable [GooseExts]

/-- A parameter, as the Go code has it. -/
def Param.toGo (param : Param) : github_com.iasakura.wandler.Param :=
  github_com.iasakura.wandler.Param.mk param.name param.value

/-- `path[1:]`. -/
theorem slice_tail [GoGlobalContext] {b : w8} {rest : GoString} {e : Expr} (h : (b :: rest).length < 2 ^ 63) :
    (if 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z (W64 ((b :: rest).length : Int)) ∧
        sint.Z (W64 ((b :: rest).length : Int)) ≤ ((b :: rest).length : Int) then
      Val #(((b :: rest).drop 1).take (sint.nat (W64 ((b :: rest).length : Int)) - 1))
      else e) = Val #rest := by
  have hs : sint.Z (W64 ((b :: rest).length : Int)) = ((b :: rest).length : Int) := by word
  rw [ite_eq_left ⟨by word, by rw [hs]; simp only [List.length_cons]; word, by omega⟩,
    show sint.nat (W64 ((b :: rest).length : Int)) = (b :: rest).length by word]
  simp

end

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

/-! ## Decoding -/

/-- The two cases of `lo <= b && b <= hi`, for the join of both. -/
local macro "byte_range" : tactic => `(tactic| (
  wp_if_destruct
  · iframe
    ipureintro
    exact congrArg _ (decide_eq_decide.2 (by constructor <;> intro <;> word))
  · iframe
    ipureintro
    exact congrArg _ (_root_.decide_eq_false (by word)).symm))

theorem wp_hexDigit (b : w8) :
    {{ (True : IProp GF) }} (App (Val (@! hexDigit)) (Val #b))
    {{ (value : w8) (ok : Bool), RET (PairV #value #ok);
        ⌜Byte.hexDigit? b = if ok then some value.toNat else none⌝ }} := by
  wp_start
  rw [hexDigit?_eq]
  wp_auto
  wp_join (v := #(decide (48 ≤ b.toNat ∧ b.toNat ≤ 57))) at
    (if: #(decide (uint.Z (W8 48) ≤ uint.Z b)) then _ else #false) with [b]
  · byte_range
  wp_if_destruct
  · iapply HΦ; ipureintro; rw [ite_eq_left Hif]; rfl
  rw [ite_eq_right Hif]
  wp_join (v := #(decide (65 ≤ b.toNat ∧ b.toNat ≤ 70))) at
    (if: #(decide (uint.Z (W8 65) ≤ uint.Z b)) then _ else #false) with [b]
  · byte_range
  wp_if_destruct
  · iapply HΦ; ipureintro; rw [ite_eq_left ‹_›]; rfl
  rw [ite_eq_right ‹_›]
  wp_join (v := #(decide (97 ≤ b.toNat ∧ b.toNat ≤ 102))) at
    (if: #(decide (uint.Z (W8 97) ≤ uint.Z b)) then _ else #false) with [b]
  · byte_range
  wp_if_destruct
  · iapply HΦ; ipureintro; rw [ite_eq_left ‹_›]; rfl
  rw [ite_eq_right ‹_›]
  iapply HΦ; ipureintro; rfl

theorem wp_percentDecode (encoded : GoString) (plusIsSpace : Bool) :
    {{ (True : IProp GF) }}
      (App (App (Val (@! percentDecode)) (Val #encoded)) (Val #plusIsSpace))
    {{ (decoded : GoString) (ok : Bool), RET (PairV #decoded #ok);
        ⌜decodeText plusIsSpace encoded = if ok then some decoded else none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_string_len as %Hl
  wp_apply wp_slice_make3 (V := w8) (t := go.byte) _ _ ⟨by word, by word⟩ as %out ⟨Hout, Hcap, -⟩
  ihave Hcap := ownSliceCapZero_ownSliceCap $$ Hcap
  ihave HI : (∃ (pre post done : GoString) (out : GoSlice), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "decoded" ∷ decoded_ptr ↦ out ∗ "Hout" ∷ out ↦* done ∗
      "Hcap" ∷ ownSliceCap w8 out (DFrac.own 1) ∗
      "%Hsplit" ∷ ⌜encoded = pre ++ post⌝ ∗
      "%Hdecode" ∷ ⌜decodeText plusIsSpace encoded =
        (decodeText plusIsSpace post).map (done ++ ·)⌝ : IProp GF) $$ [i decoded Hout Hcap]
  · iexists [], encoded, [], out
    iframe
    ipureintro; simp
  wp_for HI
  subst Hsplit
  cases post with
  | nil =>
    rw [loop_off (not_index_lt pre)]
    wp_auto
    wp_apply wp_bytes_to_string $$ [$Hout] as Hout
    iapply HΦ
    ipureintro
    rw [Hdecode, decodeText_nil]; simp
  | cons b post =>
  rw [loop_on (index_lt Hl)]
  wp_auto
  rw [byte_at Hl]
  wp_auto
  rw [next_index pre b]
  by_cases Hescape : b = Byte.percent
  · subst Hescape
    rw [decide_true_of (show Byte.percent = W8 37 from rfl)]
    wp_auto
    by_cases Hshort : post.length < 2
    · rw [decide_true_of (by simp only [List.length_append, List.length_cons, List.length_nil] at Hl ⊢; word)]
      wp_auto
      wp_for_post
      iapply HΦ $$ %([] : GoString) %false
      ipureintro
      rw [Hdecode, decodeText_short Hshort]; rfl
    obtain ⟨high, low, post, rfl⟩ : ∃ high low rest, post = high :: low :: rest := by
      match post, Hshort with
      | high :: low :: rest, _ => exact ⟨high, low, rest, rfl⟩
      | [], h => exact absurd (by simp) h
      | [_], h => exact absurd (by simp) h
    have Hlen : pre.length + post.length + 3 < 2 ^ 63 := by simp at Hl; omega
    rw [decide_false_of (by simp only [List.length_append, List.length_cons, List.length_nil]; clear Hdecode; word)]
    wp_auto
    rw [byte_at_word (k := pre.length + 1) (b := high)
      (by simp only [List.length_append, List.length_cons, List.length_nil]; clear Hdecode Hl; word) (by simp)]
    wp_auto
    wp_apply wp_hexDigit as %h %okHigh %Hhigh
    rw [byte_at_word (k := pre.length + 2) (b := low)
      (by simp only [List.length_append, List.length_cons, List.length_nil]; clear Hdecode Hl; word) (by simp)]
    wp_auto
    wp_apply wp_hexDigit as %l %okLow %Hlow
    rw [decodeText_escape, Hhigh, Hlow] at Hdecode
    cases okHigh with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ $$ %([] : GoString) %false
      ipureintro; exact Hdecode
    | true =>
    cases okLow with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ $$ %([] : GoString) %false
      ipureintro; exact Hdecode
    | true =>
    simp only [↓reduceIte, ← escape_value] at Hdecode
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %byte ⟨Hbyte, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hout $Hcap $Hbyte] as %out ⟨Hout, Hcap, -⟩
    wp_for_post
    iframe
    iexists pre ++ [Byte.percent, high, low], post, done ++ [_], out
    rw [show W64 ((pre ++ [Byte.percent]).length : Int) + W64 2 =
      W64 ((pre ++ [Byte.percent, high, low]).length : Int) by
        simp only [List.length_append, List.length_cons, List.length_nil]; clear Hdecode Hl; word]
    iframe
    ipureintro
    refine ⟨by simp, ?_⟩
    rw [Hdecode, Option.map_map]; congr 1; funext x; simp
  · rw [decide_false_of (show ¬ b = W8 37 from Hescape)]
    rw [decodeText_literal Hescape] at Hdecode
    wp_auto
    wp_join (v := #(decide (plusIsSpace = true ∧ b = Byte.plus))) at
      (if: _ then _ else #false) with [b]
    · cases plusIsSpace with
      | false => wp_auto; iframe; ipureintro; simp
      | true => wp_auto; iframe; ipureintro; simp
    wp_join iprop("b" ∷ b_ptr ↦ (if plusIsSpace = true ∧ b = Byte.plus then Byte.space else b))
      with [b] as b
    · rw [ite_eq_left Hif]; iframe
    · rw [ite_eq_right Hif]; iframe
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %byte ⟨Hbyte, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hout $Hcap $Hbyte] as %out ⟨Hout, Hcap, -⟩
    wp_for_post
    iframe
    iexists pre ++ [b], post, done ++ [_], out
    iframe
    ipureintro
    refine ⟨by simp, ?_⟩
    rw [Hdecode, Option.map_map]; congr 1; funext x; simp

theorem wp_decodePath (path : GoString) (absolute : path.head? = some Byte.slash) :
    {{ (True : IProp GF) }} (App (Val (@! decodePath)) (Val #path))
    {{ (s : GoSlice) (ok : Bool), RET (PairV #s #ok);
        if ok then ∃ segments : List GoString, ⌜Wandler.decodePath path = some segments⌝ ∗ s ↦* segments
        else ⌜Wandler.decodePath path = none⌝ }} := by
  wp_start
  obtain ⟨path, rfl⟩ : ∃ rest, path = Byte.slash :: rest := by
    cases path with
    | nil => cases absolute
    | cons b rest => cases absolute; exact ⟨rest, rfl⟩
  rw [Wandler.decodePath, List.drop_one, List.tail_cons]
  wp_auto
  wp_apply wp_string_len as %Hl
  rw [slice_tail Hl]
  wp_auto
  ihave Hnil : (slice.nil ↦* ([] : List GoString) : IProp GF) $$ []
  · iapply ownSlice_nil
  ihave Hcap : (ownSliceCap GoString slice.nil (DFrac.own 1) : IProp GF) $$ []
  · iapply ownSliceCap_empty _ rfl (by decide)
  ihave HI : (∃ (rest : GoString) (done : List GoString) (s : GoSlice), "rest" ∷ rest_ptr ↦ rest ∗
      "segments" ∷ segments_ptr ↦ s ∗ "Hs" ∷ s ↦* done ∗
      "Hcap" ∷ ownSliceCap GoString s (DFrac.own 1) ∗
      "%Hdecode" ∷ ⌜(Bytes.splitAt Byte.slash path).mapM Wandler.percentDecode =
        ((Bytes.splitAt Byte.slash rest).mapM Wandler.percentDecode).map (done ++ ·)⌝ : IProp GF)
      $$ [rest segments Hnil Hcap]
  · iexists path, [], slice.nil
    iframe
    ipureintro; simp
  wp_for HI
  rw [mapM_splitAt _ _ rest] at Hdecode
  wp_apply wp_cutByte as %segment %after %more %Hcut
  rw [show Wandler.cutByte Byte.slash rest = _ from Hcut] at Hdecode
  wp_join iprop("segment" ∷ segment_ptr ↦ (if more = true then segment else rest) ∗
      "rest" ∷ rest_ptr ↦ rest) at (if: _ then _ else _) with [segment rest] as ⟨segment, rest⟩
  · cases more with
    | false => wp_auto; wp_join_done
    | true => wp_auto; wp_join_done
  wp_apply wp_percentDecode as %decoded %ok %Hsegment
  replace Hsegment : Wandler.percentDecode (if more = true then segment else rest) =
    if ok = true then some decoded else none := Hsegment
  cases ok with
  | false =>
    wp_auto
    wp_for_post
    iapply HΦ $$ %_ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipureintro
    rw [Hdecode]
    cases more <;> simp_all
  | true =>
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %one ⟨Hone, -⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hs $Hcap $Hone] as %s ⟨Hs, Hcap, -⟩
  cases more with
  | false =>
    wp_auto
    wp_for_post
    iapply HΦ $$ %s %true
    simp only [↓reduceIte]
    iexists _
    iframe Hs
    ipureintro
    rw [Hdecode]
    simp_all
  | true =>
    wp_auto
    wp_for_post
    iframe
    iexists after, _, s
    iframe
    ipureintro
    rw [Hdecode]
    simp_all
    rfl

/-! ## Queries and forms -/

theorem wp_decodeParam (pair : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! decodeParam)) (Val #pair))
    {{ (p : Param) (ok : Bool), RET (PairV #p #ok);
        ⌜if ok then ∃ param, Wandler.decodeParam pair = some param ∧ p = param.toGo
          else Wandler.decodeParam pair = none⌝ }} := by
  wp_start
  generalize Hr : Wandler.decodeParam pair = r
  rw [Wandler.decodeParam] at Hr
  wp_auto
  wp_apply wp_cutByte as %name %value %found %Hcut
  rw [show Wandler.cutByte Byte.equalsSign pair = _ from Hcut] at Hr
  obtain ⟨name', value', Hname, Hvalue, Hparts⟩ : ∃ name' value' : GoString,
      name' = (if found = true then name else pair) ∧ value' = (if found = true then value else []) ∧
      (if found = true then some (name, value) else none).getD (pair, []) = (name', value') := by
    cases found <;> exact ⟨_, _, rfl, rfl, rfl⟩
  rw [Hparts] at Hr
  wp_join iprop("name" ∷ name_ptr ↦ name' ∗ "value" ∷ value_ptr ↦ value') at (if: _ then _ else _)
    with [name value pair] as ⟨name, value⟩
  · subst Hname Hvalue
    cases found with
    | false => wp_auto; wp_join_done
    | true => wp_auto; wp_join_done
  wp_apply wp_percentDecode as %name %ok %Hname
  replace Hname : decodeFormText name' = if ok = true then some name else none := Hname
  simp only [Hname] at Hr
  cases ok with
  | false => wp_auto; iapply HΦ $$ %_ %false; ipureintro; exact Hr.symm
  | true =>
  wp_auto
  wp_apply wp_percentDecode as %value %ok %Hvalue
  replace Hvalue : decodeFormText value' = if ok = true then some value else none := Hvalue
  simp only [Hvalue] at Hr
  cases ok with
  | false => wp_auto; iapply HΦ $$ %_ %false; ipureintro; exact Hr.symm
  | true =>
  wp_auto
  iapply HΦ $$ %_ %true
  ipureintro
  exact ⟨⟨name, value⟩, Hr.symm, rfl⟩

theorem wp_decodeForm (form : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! decodeForm)) (Val #form))
    {{ (s : GoSlice) (ok : Bool), RET (PairV #s #ok);
        if ok then ∃ params, ⌜Wandler.decodeForm form = some params⌝ ∗ s ↦* params.map Wandler.Param.toGo
        else ⌜Wandler.decodeForm form = none⌝ }} := by
  wp_start
  wp_auto
  ihave Hnil : (slice.nil ↦* ([] : List Wandler.Param).map Wandler.Param.toGo : IProp GF) $$ []
  · rw [List.map_nil]; iapply ownSlice_nil
  ihave Hcap : (ownSliceCap Param slice.nil (DFrac.own 1) : IProp GF) $$ []
  · iapply ownSliceCap_empty _ rfl (by decide)
  ihave HI : (∃ (rest : GoString) (done : List Wandler.Param) (s : GoSlice), "rest" ∷ rest_ptr ↦ rest ∗
      "params" ∷ params_ptr ↦ s ∗ "Hs" ∷ s ↦* done.map Wandler.Param.toGo ∗
      "Hcap" ∷ ownSliceCap Param s (DFrac.own 1) ∗
      "%Hdecode" ∷ ⌜Wandler.decodeForm form = (Wandler.decodeForm rest).map (done ++ ·)⌝ : IProp GF)
      $$ [rest params Hnil Hcap]
  · iexists form, [], slice.nil
    iframe
    ipureintro; simp
  wp_for HI
  rw [decodeForm_eq rest] at Hdecode
  wp_apply wp_cutByte as %pair %after %more %Hcut
  rw [show Wandler.cutByte Byte.ampersand rest = _ from Hcut] at Hdecode
  -- What is left to read after this pair.
  obtain ⟨pair', Hpair', Hstep⟩ : ∃ pair' : GoString, pair' = (if more = true then pair else rest) ∧
      Wandler.decodeForm form =
        ((if pair' = [] then some [] else (Wandler.decodeParam pair').map ([·])).bind fun now =>
          (if more = true then Wandler.decodeForm after else some []).map (done ++ now ++ ·)) := by
    refine ⟨_, rfl, ?_⟩
    rw [Hdecode]
    cases more with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; split <;> cases Wandler.decodeParam rest <;> simp
    | true =>
      simp only [↓reduceIte]
      split
      · simp
      · cases Wandler.decodeParam pair <;> simp [Function.comp_def]
  wp_join iprop("pair" ∷ pair_ptr ↦ pair' ∗ "rest" ∷ rest_ptr ↦ rest) at (if: _ then _ else _)
    with [pair rest] as ⟨pair, rest⟩
  · subst Hpair'
    cases more with
    | false => wp_auto; wp_join_done
    | true => wp_auto; wp_join_done
  clear Hdecode Hcut Hpair'
  by_cases Hempty : pair' = []
  · rw [decide_true_of (show pair' = go!"" from Hempty)]
    simp only [Hempty, ↓reduceIte, Option.bind_some, List.append_nil] at Hstep
    wp_auto
    cases more with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ $$ %s %true
      simp only [↓reduceIte]
      iexists done
      iframe Hs
      ipureintro; rw [Hstep]; simp
    | true =>
      wp_auto
      wp_for_post
      iframe
      iexists after, done, s
      iframe
      ipureintro; exact Hstep
  · rw [decide_false_of (show ¬ pair' = go!"" from Hempty)]
    simp only [Hempty, ↓reduceIte] at Hstep
    wp_auto
    wp_apply wp_decodeParam as %p %ok %Hparam
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at Hparam
      wp_auto
      wp_for_post
      iapply HΦ $$ %_ %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      ipureintro; rw [Hstep, Hparam]; rfl
    | true =>
    simp only [↓reduceIte] at Hparam
    obtain ⟨param, Hparam, rfl⟩ := Hparam
    simp only [Hparam, Option.map_some, Option.bind_some] at Hstep
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %one ⟨Hone, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hone] as %s ⟨Hs, Hcap, -⟩
    cases more with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ $$ %s %true
      simp only [↓reduceIte]
      iexists done ++ [param]
      rw [show (done ++ [param]).map Wandler.Param.toGo = done.map Wandler.Param.toGo ++ [param.toGo] by simp]
      iframe Hs
      ipureintro; rw [Hstep]; simp
    | true =>
      wp_auto
      wp_for_post
      iframe
      iexists after, done ++ [param], s
      rw [List.map_append]
      iframe
      ipureintro; exact Hstep

theorem wp_isFormType (contentType : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isFormType)) (Val #contentType))
    {{ RET #(Wandler.isFormType contentType); (True : IProp GF) }} := by
  wp_start
  wp_auto
  wp_apply wp_cutByte as %mediaType %after %found %Hcut
  have Hfirst : Wandler.isFormType contentType = decide (Bytes.toLower (Bytes.trim
      (if found = true then mediaType else contentType)) = go!"application/x-www-form-urlencoded") := by
    rw [Wandler.isFormType, splitAt_eq_cutByte, show Wandler.cutByte Byte.semicolon contentType = _ from Hcut]
    cases found <;> rfl
  wp_join iprop("mediaType" ∷ mediaType_ptr ↦ (if found = true then mediaType else contentType))
    at (if: _ then _ else _) with [mediaType contentType] as mediaType
  · cases found with
    | false => wp_auto; wp_join_done
    | true => wp_auto; wp_join_done
  wp_apply wp_trim
  wp_apply wp_equalLower
  rw [Hfirst]
  iapply HΦ
  ipureintro; trivial

/-- `Lookup(params, name)` returns the first of the values that `Param.values` lists, and their number. -/
theorem wp_Lookup (s : GoSlice) (params : List Wandler.Param) (name : GoString) (dq : DFrac) :
    {{ (s ↦*{dq} params.map Wandler.Param.toGo : IProp GF) }}
      (App (App (Val (@! Lookup)) (Val #s)) (Val #name))
    {{ RET (PairV #((Param.values params name).headD [])
          #(W64 ((Param.values params name).length : Int)));
        s ↦*{dq} params.map Wandler.Param.toGo ∗ ⌜params.length < 2 ^ 63⌝ }} := by
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : params.length = sint.nat s.len ∧ params.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  ihave HI : (∃ (before after : List Wandler.Param) (p : Param),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "p" ∷ p_ptr ↦ p ∗
      "value" ∷ value_ptr ↦ (Param.values before name).headD [] ∗
      "count" ∷ count_ptr ↦ W64 ((Param.values before name).length : Int) ∗
      "%Hsplit" ∷ ⌜params = before ++ after⌝ : IProp GF) $$ [i p value count]
  · iexists [], params, _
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
  | cons param after =>
    rw [loop_on (by simp only [List.length_append, List.length_cons] at Hlen'; word)]
    wp_auto
    have Hlt : before.length + after.length + 1 < 2 ^ 63 := by simp at Hlen'; omega
    have Hi : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by clear Hlen'; word
    rw [ite_eq_left (by simp only [List.length_append, List.length_cons] at Hlen'; word)]
    wp_apply wp_load_slice_index s _ _ dq param.toGo (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hi]; simp
    have Hvalues := Param.values_append before [param] name
    rw [Param.values_single] at Hvalues
    have Hcount := Param.values_length before name
    by_cases Hname : param.name = name
    · rw [decide_true_of Hname]
      rw [ite_eq_left Hname] at Hvalues
      wp_auto
      wp_join iprop("value" ∷ value_ptr ↦ (Param.values (before ++ [param]) name).headD [] ∗
          "count" ∷ count_ptr ↦ W64 ((Param.values before name).length : Int) ∗
          "p" ∷ p_ptr ↦ param.toGo) with [value count p] as ⟨value, count, p⟩
      · rw [Hvalues]
        cases h : Param.values before name with
        | nil => iframe
        | cons value values => exfalso; rw [h] at Hif Hcount; simp at Hif Hcount; word
      · rw [Hvalues]
        cases h : Param.values before name with
        | nil => exfalso; rw [h] at Hif; exact Hif rfl
        | cons value values => iframe
      wp_for_post
      iframe
      iexists before ++ [param], after, param.toGo
      rw [show W64 ((Param.values before name).length : Int) + W64 1 =
          W64 ((Param.values (before ++ [param]) name).length : Int) by
            rw [Hvalues, List.length_append]; simp only [List.length_singleton]; word,
        show W64 (before.length : Int) + W64 1 = W64 ((before ++ [param]).length : Int) by
            simp only [List.length_append, List.length_singleton]; word]
      iframe
      ipureintro; simp
    · rw [decide_false_of Hname]
      rw [ite_eq_right Hname, List.append_nil] at Hvalues
      wp_auto
      wp_for_post
      iframe
      iexists before ++ [param], after, param.toGo
      rw [Hvalues, show W64 (before.length : Int) + W64 1 = W64 ((before ++ [param]).length : Int) by
        simp only [List.length_append, List.length_singleton]; word]
      iframe
      ipureintro; simp

/-! ## Targets -/

theorem wp_cutPrefixLower (s pre : GoString) :
    {{ (True : IProp GF) }} (App (App (Val (@! cutPrefixLower)) (Val #s)) (Val #pre))
    {{ (rest : GoString) (ok : Bool), RET (PairV #rest #ok);
        ⌜dropPrefixLower pre s = if ok then some rest else none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_string_len as %Hpre
  wp_apply wp_string_len as %Hs
  rw [dropPrefixLower]
  by_cases Hshort : s.length < pre.length
  · rw [decide_true_of (by word)]
    wp_auto
    iapply HΦ $$ %_ %false
    ipureintro
    rw [ite_eq_right]
    · rfl
    · intro h; have := congrArg List.length h
      simp only [Bytes.toLower, List.length_map, List.length_take] at this; omega
  rw [decide_false_of (by word)]
  wp_auto
  obtain ⟨start, rest, rfl, Hstart⟩ : ∃ start rest : GoString,
      s = start ++ rest ∧ pre.length = start.length :=
    ⟨s.take pre.length, s.drop pre.length, by simp, by rw [List.length_take]; omega⟩
  rw [slice_to Hs Hstart]
  wp_auto
  wp_apply wp_equalLower
  rw [Hstart, List.take_left, List.drop_left]
  by_cases Hlower : Bytes.toLower start = pre
  · rw [decide_true_of Hlower, ite_eq_left Hlower]
    wp_auto
    wp_apply wp_string_len as -
    rw [slice_from Hs rfl]
    wp_auto
    iapply HΦ $$ %_ %true
    ipureintro; rfl
  · rw [decide_false_of Hlower, ite_eq_right Hlower]
    wp_auto
    iapply HΦ $$ %_ %false
    ipureintro; rfl

theorem wp_cutAuthority (target : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! cutAuthority)) (Val #target))
    {{ (resource : GoString) (ok : Bool), RET (PairV #resource #ok);
        ⌜withoutAuthority target = if ok then some resource else none⌝ }} := by
  wp_start
  wp_auto
  wp_join (v := #(decide (target.head? = some Byte.slash))) at (if: _ then _ else #false) with [target]
  · cases target with
    | nil => wp_auto; iframe; ipureintro; rfl
    | cons b target =>
      rw [decide_false_of (List.cons_ne_nil b target)]
      wp_auto
      iframe; ipureintro; simp
  by_cases Hpath : target.head? = some Byte.slash
  · rw [decide_true_of Hpath]
    wp_auto
    iapply HΦ $$ %_ %true
    ipureintro; rw [withoutAuthority, ite_eq_left Hpath]; rfl
  rw [decide_false_of Hpath]
  wp_auto
  wp_apply wp_cutPrefixLower as %rest %ok %Hhttp
  wp_join iprop(∃ (rest : GoString) (ok : Bool), "rest" ∷ rest_ptr ↦ rest ∗ "ok" ∷ ok_ptr ↦ ok ∗
      "%Hscheme" ∷ ⌜(dropPrefixLower (ascii "http://") target).or
        (dropPrefixLower (ascii "https://") target) = if ok = true then some rest else none⌝)
    at (if: _ then _ else _) with [rest ok target] as ⟨%rest, %ok, rest, ok, %Hscheme⟩
  · rw [show ascii "http://" = go!"http://" from rfl, Hhttp]
    cases ok with
    | true =>
      wp_auto
      wp_join_done
      iexists rest, true
      iframe
      ipureintro; rfl
    | false =>
      wp_auto
      wp_apply wp_cutPrefixLower as %rest %ok %Hhttps
      wp_join_done
      iexists rest, ok
      iframe
      ipureintro; exact Hhttps
  cases ok with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %false
    ipureintro
    rw [withoutAuthority, ite_eq_right Hpath, Hscheme]; rfl
  | true =>
  wp_auto
  wp_apply wp_string_len as %Hl
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hsplit" ∷ ⌜rest = pre ++ post⌝ ∗
      "%Hpre" ∷ ⌜∀ b ∈ pre, b ≠ Byte.slash ∧ b ≠ Byte.questionMark⌝ : IProp GF) $$ [i]
  · iexists [], rest
    iframe
    ipureintro; simp
  wp_for HI
  subst Hsplit
  -- Whether the loop goes on.
  let goesOn : Bool := post.head?.any fun b => b ≠ Byte.slash && b ≠ Byte.questionMark
  wp_join (v := #goesOn) at (if: _ then _ else #false) with [i n rest]
  · cases post with
    | nil =>
      rw [decide_false_of (not_index_lt pre)]
      wp_auto
      iframe; ipureintro; rfl
    | cons b post =>
      rw [decide_true_of (index_lt Hl)]
      wp_auto
      rw [byte_at Hl]
      wp_auto
      by_cases hslash : b = Byte.slash
      · rw [decide_true_of (show b = W8 47 from hslash)]
        wp_auto
        iframe; ipureintro; subst hslash; rfl
      rw [decide_false_of (show ¬ b = W8 47 from hslash)]
      wp_auto
      rw [byte_at Hl]
      wp_auto
      iframe; ipureintro
      have : goesOn = !decide (b = Byte.questionMark) := by
        simp only [goesOn, List.head?_cons, Option.any_some, ne_eq, _root_.decide_not,
          decide_false_of hslash, Bool.not_false, Bool.true_and]
      rw [this]; rfl
  cases Hgo : goesOn with
  | true =>
    obtain ⟨b, post, rfl⟩ : ∃ b rest, post = b :: rest := by
      cases post with
      | nil => simp [goesOn] at Hgo
      | cons b post => exact ⟨b, post, rfl⟩
    have Hb : b ≠ Byte.slash ∧ b ≠ Byte.questionMark := by
      simp only [goesOn, List.head?_cons, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at Hgo
      exact Hgo
    rw [loop_true]
    wp_auto
    wp_for_post
    iframe
    iexists pre ++ [b], post
    rw [next_index]
    iframe
    ipureintro
    refine ⟨by simp, fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact Hpre a ha
    · rw [List.mem_singleton.1 ha]; exact Hb
  | false =>
    rw [loop_false]
    wp_auto
    wp_apply wp_string_len as -
    rw [slice_from Hl rfl]
    wp_auto
    have Hresult := withoutAuthority_url Hpath Hscheme pre post rfl Hpre (by
      intro b hb
      simp only [goesOn, hb, Option.any_some, Bool.and_eq_false_iff, decide_eq_false_iff_not, ne_eq,
        Decidable.not_not] at Hgo
      exact Hgo)
    iapply HΦ
    ipureintro
    rw [Hresult]
    by_cases Hempty : pre = []
    · rw [ite_eq_left Hempty, decide_true_of (by rw [Hempty]; rfl)]; rfl
    · have : 0 < pre.length := List.length_pos_iff.2 Hempty
      rw [ite_eq_right Hempty, decide_false_of (by
        simp only [List.length_append] at Hl; clear Hresult Hscheme; word)]
      rfl

theorem wp_splitTarget (target : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! splitTarget)) (Val #target))
    {{ (path query : GoString) (ok : Bool), RET (PairV (PairV #path #query) #ok);
        ⌜Wandler.splitTarget target = if ok then some (path, query) else none⌝ }} := by
  wp_start
  rw [Wandler.splitTarget]
  wp_auto
  wp_apply wp_cutByte as %before %after %found %Hcut
  replace Hcut : Wandler.cutByte Byte.numberSign target = _ := Hcut
  cases found with
  | true =>
    rw [ite_eq_left (Decidable.not_not.1 fun h => by rw [cutByte_eq_none.2 h] at Hcut; cases Hcut)]
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro; rfl
  | false =>
  rw [ite_eq_right (cutByte_eq_none.1 Hcut)]
  wp_auto
  wp_apply wp_cutAuthority as %resource %ok %Hresource
  rw [Hresource]
  cases ok with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro; rfl
  | true =>
  simp only [↓reduceIte, Option.map_some]
  wp_auto
  wp_apply wp_cutByte as %path %query %found %Hcut
  rw [show Wandler.cutByte Byte.questionMark resource = _ from Hcut]
  obtain ⟨path', query', Hparts, Hpath, Hquery⟩ : ∃ path' query' : GoString,
      (if found = true then some (path, query) else none).getD (resource, []) = (path', query') ∧
      path' = (if found = true then path else resource) ∧ query' = (if found = true then query else []) := by
    cases found <;> exact ⟨_, _, rfl, rfl, rfl⟩
  rw [Hparts]
  wp_join iprop("path" ∷ path_ptr ↦ path' ∗ "query" ∷ query_ptr ↦ query') at (if: _ then _ else _)
    with [path query resource] as ⟨path, query⟩
  · subst Hpath Hquery
    cases found with
    | false => wp_auto; wp_join_done
    | true => wp_auto; wp_join_done
  wp_if_destruct
  · iapply HΦ $$ %_ %_ %true
    ipureintro; rfl
  · iapply HΦ $$ %_ %_ %true
    ipureintro
    simp only [↓reduceIte]
    rw [ite_eq_right Hif]

/-! ## The methods of `Request` -/

theorem wp_lowerCase (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! lowerCase)) (Val #s))
    {{ RET #(Bytes.toLower s); (True : IProp GF) }} := by
  wp_start
  wp_auto
  wp_apply wp_string_len as %Hl
  wp_apply wp_slice_make3 (V := w8) (t := go.byte) _ _ ⟨by word, by word⟩ as %out ⟨Hout, Hcap, -⟩
  ihave Hcap := ownSliceCapZero_ownSliceCap $$ Hcap
  ihave HI : (∃ (pre post : GoString) (out : GoSlice), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "lower" ∷ lower_ptr ↦ out ∗ "Hout" ∷ out ↦* Bytes.toLower pre ∗
      "Hcap" ∷ ownSliceCap w8 out (DFrac.own 1) ∗
      "%Hsplit" ∷ ⌜s = pre ++ post⌝ : IProp GF) $$ [i lower Hout Hcap]
  · iexists [], s, out
    iframe
    ipureintro; rfl
  wp_for HI
  subst Hsplit
  cases post with
  | nil =>
    rw [loop_off (not_index_lt pre)]
    wp_auto
    wp_apply wp_bytes_to_string $$ [$Hout] as -
    rw [List.append_nil]
    iapply HΦ
    ipureintro; trivial
  | cons b post =>
    rw [loop_on (index_lt Hl)]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_apply wp_toLower
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %one ⟨Hone, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hout $Hcap $Hone] as %out ⟨Hout, Hcap, -⟩
    wp_for_post
    iframe
    iexists pre ++ [b], post, out
    rw [next_index, show Bytes.toLower (pre ++ [b]) = Bytes.toLower pre ++ [Byte.toLower b] by
      simp [Bytes.toLower]]
    iframe
    ipureintro; simp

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

/-- `r.Header(name)` returns the first of the values that `Request.header` lists, and their number. -/
theorem wp_Request_Header (p : Loc) (r : Wandler.Request) (name : GoString) :
    {{ (ownRequest p r : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType Request.ty @!! go!"Header")) (Val #name))
    {{ RET (PairV #((r.header name).headD []) #(W64 ((r.header name).length : Int)));
        ownRequest p r ∗ ⌜(r.header name).length < 2 ^ 63⌝ }} := by
  wp_start as Hr
  unfold ownRequest
  icases Hr with ⟨%fields, %addr, Hr, Hfields⟩
  wp_auto
  wp_apply wp_lowerCase
  wp_apply wp_lookup $$ [$Hfields] as ⟨Hfields, %Hlen⟩
  rw [Request.header]
  iapply HΦ
  isplitl
  · iexists fields
    iframe
  · ipureintro
    exact Nat.lt_of_le_of_lt (values_length r.fields (Bytes.toLower name)) Hlen

/-- `r.PathSegments()` -/
theorem wp_Request_PathSegments (p : Loc) (r : Wandler.Request) :
    {{ (ownRequest p r : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType Request.ty @!! go!"PathSegments")) (Val #()))
    {{ (s : GoSlice) (ok : Bool), RET (PairV #s #ok); ownRequest p r ∗
        if ok then ∃ segments : List GoString, ⌜r.pathSegments = some segments⌝ ∗ s ↦* segments
        else ⌜r.pathSegments = none⌝ }} := by
  wp_start as Hr
  unfold ownRequest
  icases Hr with ⟨%fields, %addr, Hr, Hfields⟩
  rw [Request.pathSegments]
  wp_auto
  wp_apply wp_splitTarget as %path %query %ok %Hsplit
  rw [Hsplit]
  cases ok with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitl
    · iexists fields
      iframe
    · ipureintro; rfl
  | true =>
  simp only [↓reduceIte, Option.bind_some]
  wp_auto
  wp_apply wp_decodePath path (splitTarget_head Hsplit) as %s %ok Hs
  iapply HΦ $$ %s %ok
  isplitl [Hr Hfields]
  · iexists fields
    iframe
  · iexact Hs

/-- `r.Query()` -/
theorem wp_Request_Query (p : Loc) (r : Wandler.Request) :
    {{ (ownRequest p r : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType Request.ty @!! go!"Query")) (Val #()))
    {{ (s : GoSlice) (ok : Bool), RET (PairV #s #ok); ownRequest p r ∗
        if ok then ∃ params, ⌜r.query = some params⌝ ∗ s ↦* params.map Wandler.Param.toGo
        else ⌜r.query = none⌝ }} := by
  wp_start as Hr
  unfold ownRequest
  icases Hr with ⟨%fields, %addr, Hr, Hfields⟩
  rw [Request.query]
  wp_auto
  wp_apply wp_splitTarget as %path %query %ok %Hsplit
  rw [Hsplit]
  cases ok with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitl
    · iexists fields
      iframe
    · ipureintro; rfl
  | true =>
  simp only [↓reduceIte, Option.bind_some]
  wp_auto
  wp_apply wp_decodeForm as %s %ok Hs
  iapply HΦ $$ %s %ok
  isplitl [Hr Hfields]
  · iexists fields
    iframe
  · iexact Hs

/-- `r.Form()` -/
theorem wp_Request_Form (p : Loc) (r : Wandler.Request) :
    {{ (ownRequest p r : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType Request.ty @!! go!"Form")) (Val #()))
    {{ (s : GoSlice) (ok : Bool), RET (PairV #s #ok); ownRequest p r ∗
        if ok then ∃ params, ⌜r.form = some params⌝ ∗ s ↦* params.map Wandler.Param.toGo
        else ⌜r.form = none⌝ }} := by
  wp_start as Hr
  unfold ownRequest
  icases Hr with ⟨%fields, %addr, Hr, Hfields⟩
  have Hform := form_eq r
  rw [show ascii "content-type" = go!"content-type" by decide] at Hform
  have Hcount := values_length r.fields go!"content-type"
  wp_auto
  wp_apply wp_lookup $$ [$Hfields] as ⟨Hfields, %Hlen⟩
  generalize Fields.values r.fields go!"content-type" = contentTypes at *
  by_cases Hone : contentTypes.length = 1
  case neg =>
    rw [ite_eq_right (fun h => Hone h.1)] at Hform
    rw [decide_false_of (by word)]
    wp_auto
    iapply HΦ $$ %_ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitl
    · iexists fields
      iframe
    · ipureintro; exact Hform
  rw [decide_true_of (by rw [Hone]; rfl)]
  wp_auto
  wp_apply wp_isFormType
  cases Htype : Wandler.isFormType (contentTypes.headD []) with
  | false =>
    rw [ite_eq_right (fun h => by rw [Htype] at h; cases h.2)] at Hform
    wp_auto
    iapply HΦ $$ %_ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitl
    · iexists fields
      iframe
    · ipureintro; exact Hform
  | true =>
  rw [ite_eq_left ⟨Hone, Htype⟩] at Hform
  rw [Hform]
  wp_auto
  wp_apply wp_decodeForm as %s %ok Hs
  iapply HΦ $$ %s %ok
  isplitl [Hr Hfields]
  · iexists fields
    iframe
  · iexact Hs

end github_com.iasakura.wandler

end request

end Perennial
