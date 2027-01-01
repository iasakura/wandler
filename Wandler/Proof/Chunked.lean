/-
The Go functions that read a chunked body compute the Lean ones (`readChunks` in
`Wandler/Http/Message.lean`).
-/
module

public import Wandler.Proof.ChunkExt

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

theorem wp_hexValue (b : w8) (hb : Byte.isHex b = true) :
    {{ (True : IProp GF) }} (App (Val (@! hexValue)) (Val #b))
    {{ RET #(W64 (hexDigit b : Int)); True }} := by
  wp_start
  have hrange : (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∨ (65 ≤ b.toNat ∧ b.toNat ≤ 70) ∨
      (97 ≤ b.toNat ∧ b.toNat ≤ 102) := by
    simpa [Byte.isHex, Byte.isDigit, or_assoc] using hb
  wp_auto
  wp_if_destruct
  · have hd : hexDigit b = b.toNat - 48 := by
      unfold hexDigit; rw [ite_eq_left (by word)]
    rw [show W64 (uint.Z (b - W8 48)) = W64 (hexDigit b : Int) by rw [hd]; word]
    iapply HΦ; itrivial
  wp_if_destruct
  · have hd : hexDigit b = b.toNat - 55 := by
      unfold hexDigit; rw [ite_eq_right (by word), ite_eq_left (by word)]
    rw [show W64 (uint.Z (b - W8 65 + W8 10)) = W64 (hexDigit b : Int) by rw [hd]; word]
    iapply HΦ; itrivial
  · have hd : hexDigit b = b.toNat - 87 := by
      unfold hexDigit; rw [ite_eq_right (by word), ite_eq_right (by word)]
    rw [show W64 (uint.Z (b - W8 97 + W8 10)) = W64 (hexDigit b : Int) by rw [hd]; word]
    iapply HΦ; itrivial

/-- `chunkSize` returns the size that `readChunkSize` reads, if it is at most `maxBody`. -/
theorem wp_chunkSize (line : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! chunkSize)) (Val #line))
    {{ (n : w64) (ok : Bool), RET (PairV #n #ok);
        ⌜if ok then ∃ size, readChunkSize line = some size ∧ n = W64 (size : Int) ∧
            size ≤ Wandler.maxBody
          else ∀ size, readChunkSize line = some size → Wandler.maxBody < size⌝ }} := by
  wp_start
  unfold Wandler.maxBody
  wp_auto
  wp_apply wp_string_len as %Hl
  irename «end» => Hend
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "n" ∷ n_ptr ↦ W64 (hexadecimal pre : Int) ∗
      "%Hs" ∷ ⌜line = pre ++ post⌝ ∗
      "%Hpre" ∷ ⌜pre.all Byte.isHex = true ∧ hexadecimal pre ≤ 1048576⌝ : IProp GF) $$ [i n]
  · iexists [], line
    iframe
    ipureintro; exact ⟨rfl, rfl, Nat.zero_le _⟩
  wp_for HI
  obtain ⟨Hhex, Hmax⟩ := Hpre
  subst Hs
  wp_join (v := #(post.head?.any Byte.isHex)) at (if: _ then _ else #false) with [i n line Hend]
  · cases post with
    | nil =>
      rw [_root_.decide_eq_false (not_index_lt pre)]
      wp_auto
      iframe; ipureintro; rfl
    | cons b post =>
      rw [_root_.decide_eq_true (index_lt Hl)]
      wp_auto
      rw [byte_at Hl]
      wp_auto
      wp_apply wp_isHex
      iframe; ipureintro; rfl
  cases Hpost : post.head?.any Byte.isHex with
  | true =>
    obtain ⟨b, post, rfl⟩ : ∃ b rest, post = b :: rest := by
      cases post with
      | nil => cases Hpost
      | cons b post => exact ⟨b, post, rfl⟩
    have Hb : Byte.isHex b = true := by simpa using Hpost
    have Hdigit : hexDigit b < 16 :=
      (by decide : ∀ b : Wandler.Byte, Byte.isHex b = true → hexDigit b < 16) b Hb
    have Hnext : (pre ++ [b]).all Byte.isHex = true := by simp [Hhex, Hb]
    rw [loop_true]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_apply wp_hexValue b Hb
    rw [show W64 (hexadecimal pre : Int) * W64 16 + W64 (hexDigit b : Int) =
      W64 (hexadecimal (pre ++ [b]) : Int) by rw [hexadecimal_snoc]; word]
    have Hlt : hexadecimal (pre ++ [b]) < 2 ^ 32 := by rw [hexadecimal_snoc]; omega
    by_cases Hbig : 1048576 < hexadecimal (pre ++ [b])
    · rw [decide_true_of (by word)]
      wp_auto
      wp_for_post
      iapply HΦ
      ipureintro
      intro size Hsize
      rw [show pre ++ b :: post = pre ++ [b] ++ post by simp] at Hsize
      exact Nat.lt_of_lt_of_le Hbig (readChunkSize_le Hnext Hsize)
    · rw [decide_false_of (by word)]
      wp_auto
      wp_for_post
      iframe
      iexists pre ++ [b], post
      rw [next_index]
      iframe
      ipureintro
      exact ⟨by simp, Hnext, Nat.le_of_not_lt Hbig⟩
  | false =>
    rw [loop_false]
    wp_auto
    have Hsize := readChunkSize_eq Hhex Hpost
    by_cases Hempty : pre = []
    · rw [decide_true_of (by rw [Hempty]; rfl)]
      wp_auto
      iapply HΦ
      ipureintro
      intro size h
      rw [Hsize, ite_eq_right fun h => h.1 Hempty] at h
      cases h
    have Hpos : 0 < pre.length := List.length_pos_iff.2 Hempty
    rw [decide_false_of (by simp only [List.length_append] at Hl; clear Hsize; word)]
    wp_auto
    wp_apply wp_string_len as %-
    rw [slice_from Hl]
    wp_apply wp_isChunkExt
    cases Hext : Wandler.isChunkExt post with
    | false =>
      wp_auto
      iapply HΦ
      ipureintro
      intro size h
      rw [Hsize, ite_eq_right fun h => by rw [Hext] at h; cases h.2] at h
      cases h
    | true =>
      wp_auto
      iapply HΦ
      ipureintro
      exact ⟨_, by rw [Hsize, ite_eq_left ⟨Hempty, Hext⟩], rfl, Hmax⟩

/-! ## Trailer fields -/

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

/-- `chunkedEnd` gives the verdict of `readTrailers`, and with the verdict `complete` the data of
the chunks and the bytes after the body. -/
theorem wp_chunkedEnd (body s : GoString) (left : w64) :
    {{ (True : IProp GF) }}
      (App (App (App (Val (@! chunkedEnd)) (Val #body)) (Val #s)) (Val #left))
    {{ (verdict : w64) (data rest : GoString), RET (PairV (PairV #verdict #data) #rest);
        ⌜match Wandler.readTrailers (uint.nat left) body s with
          | .more => verdict = W64 0
          | .bad => verdict = W64 1
          | .done data' rest' => verdict = W64 2 ∧ data = data' ∧ rest = rest'⌝ }} := by
  wp_start
  generalize Hres : Wandler.readTrailers (uint.nat left) body s = result
  unfold refused complete
  wp_auto
  ihave HI : (∃ (cur : GoString) (left : w64) (fuel : Nat),
      "s" ∷ s_ptr ↦ cur ∗ "left" ∷ left_ptr ↦ left ∗
      "%Hfuel" ∷ ⌜cur.length < fuel⌝ ∗
      "%Hcur" ∷ ⌜readTrailersFuel fuel (uint.nat left) body cur = result⌝ : IProp GF) $$ [s left]
  · iexists s, left, s.length + 1
    iframe
    ipureintro; exact ⟨Nat.lt_succ_self _, Hres⟩
  wp_for HI
  rw [readTrailersFuel_step Hfuel] at Hcur
  wp_apply wp_nextLine as %verdict %line %rest %Hline
  cases Hread : Wandler.readLine (uint.nat left) cur with
  | more =>
    rw [Hread] at Hline Hcur
    obtain rfl : verdict = W64 0 := Hline
    wp_auto
    wp_for_post
    iapply HΦ
    ipureintro; subst Hcur; rfl
  | bad =>
    rw [Hread] at Hline Hcur
    obtain rfl : verdict = W64 1 := Hline
    wp_auto
    wp_for_post
    iapply HΦ
    ipureintro; subst Hcur; rfl
  | done line' rest' =>
  rw [Hread] at Hline Hcur
  obtain ⟨rfl, rfl, rfl⟩ := Hline
  have Hlen := readLine_length Hread
  simp only at Hcur
  wp_auto
  by_cases Hempty : line = []
  · rw [ite_eq_left Hempty] at Hcur
    erw [decide_true_of Hempty]
    wp_auto
    wp_for_post
    iapply HΦ
    ipureintro; subst Hcur; exact ⟨rfl, rfl, rfl⟩
  rw [ite_eq_right Hempty] at Hcur
  erw [decide_false_of Hempty]
  wp_auto
  wp_apply wp_parseField as %field %ok %Hfield
  cases ok with
  | false =>
    have Hfield : readField line = none := Hfield
    rw [Hfield] at Hcur
    wp_auto
    wp_for_post
    iapply HΦ
    ipureintro; subst Hcur; rfl
  | true =>
    obtain ⟨field', Hfield, -⟩ : ∃ field', readField line = some field' ∧ _ := Hfield
    rw [Hfield, ite_eq_left (show (some field').isSome = true from rfl)] at Hcur
    wp_auto
    wp_apply wp_string_len as %-
    wp_for_post
    iframe
    iexists rest, _, fuel - 1
    iframe
    ipureintro
    refine ⟨by omega, ?_⟩
    rw [show uint.nat (left - (W64 (line.length : Int) + W64 2)) =
      uint.nat left - (line.length + 2) by obtain ⟨-, h⟩ := Hlen; clear Hcur; word]
    exact Hcur

/-! ## The whole body -/

/-- `readChunked` gives the verdict of `readChunks`, and with the verdict `complete` the data of
the chunks and the bytes after the body. -/
theorem wp_readChunked (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! readChunked)) (Val #s))
    {{ (verdict : w64) (data rest : GoString), RET (PairV (PairV #verdict #data) #rest);
        ⌜match Wandler.readChunks Wandler.maxOverhead [] s with
          | .more => verdict = W64 0
          | .bad => verdict = W64 1
          | .done data' rest' => verdict = W64 2 ∧ data = data' ∧ rest = rest'⌝ }} := by
  wp_start
  generalize Hres : Wandler.readChunks Wandler.maxOverhead [] s = result
  unfold needMore refused complete github_com.iasakura.wandler.maxOverhead
  wp_auto
  ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  ihave Hcap : (ownSliceCap w8 slice.nil (DFrac.own 1) : IProp GF) $$ []
  · iapply ownSliceCap_empty _ rfl (by decide)
  ihave HI : (∃ (body cur : GoString) (sl : GoSlice) (left : w64) (fuel : Nat),
      "s" ∷ s_ptr ↦ cur ∗ "body" ∷ body_ptr ↦ sl ∗ "left" ∷ left_ptr ↦ left ∗
      "Hsl" ∷ sl ↦* body ∗ "Hcap" ∷ ownSliceCap w8 sl (DFrac.own 1) ∗
      "%Hfuel" ∷ ⌜cur.length < fuel⌝ ∗ "%Hbody" ∷ ⌜body.length ≤ Wandler.maxBody⌝ ∗
      "%Hcur" ∷ ⌜readChunksFuel fuel (uint.nat left) body cur = result⌝ : IProp GF)
      $$ [s body left Hnil Hcap]
  · iexists [], s, slice.nil, W64 1048576, s.length + 1
    iframe
    ipureintro; exact ⟨Nat.lt_succ_self _, Nat.zero_le _, Hres⟩
  wp_for HI
  ihave %Hlen := ownSlice_len $$ Hsl
  rw [readChunksFuel_step Hfuel] at Hcur
  wp_apply wp_nextLine as %verdict %line %rest %Hline
  cases Hread : Wandler.readLine (uint.nat left) cur with
  | more =>
    rw [Hread] at Hline Hcur
    obtain rfl : verdict = W64 0 := Hline
    wp_auto
    wp_for_post
    iapply HΦ
    ipureintro; subst Hcur; rfl
  | bad =>
    rw [Hread] at Hline Hcur
    obtain rfl : verdict = W64 1 := Hline
    wp_auto
    wp_for_post
    iapply HΦ
    ipureintro; subst Hcur; rfl
  | done line' rest' =>
  rw [Hread] at Hline Hcur
  obtain ⟨rfl, rfl, rfl⟩ := Hline
  obtain ⟨Hrest, Hleft⟩ := readLine_length Hread
  simp only at Hcur
  wp_auto
  wp_apply wp_string_len as %-
  have Hleft' : uint.nat (left - (W64 (line.length : Int) + W64 2)) =
      uint.nat left - (line.length + 2) := by clear Hcur; word
  generalize left - (W64 (line.length : Int) + W64 2) = left' at *
  wp_apply wp_chunkSize as %n %ok %Hsize
  unfold Wandler.maxBody at Hbody Hcur Hsize
  cases ok with
  | false =>
    obtain rfl : result = .bad := by
      rw [← Hcur]
      cases Hs : readChunkSize line with
      | none => rfl
      | some size =>
        have Hbig : 1048576 < size := Hsize size Hs
        simp only
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    wp_auto
    wp_for_post
    iapply HΦ
    ipureintro; rfl
  | true =>
  obtain ⟨size, Hs, rfl, Hbound⟩ : ∃ size, readChunkSize line = some size ∧ n = W64 (size : Int) ∧
    size ≤ 1048576 := Hsize
  rw [Hs] at Hcur
  simp only at Hcur
  wp_auto
  by_cases Hzero : size = 0
  · rw [ite_eq_left Hzero, ← Hleft'] at Hcur
    rw [decide_true_of (by rw [Hzero]; rfl)]
    wp_auto
    wp_apply wp_bytes_to_string sl body _ $$ [$Hsl] as Hsl
    wp_apply wp_chunkedEnd as %verdict %data %after %Hend
    wp_for_post
    iapply HΦ
    ipureintro; rw [← Hcur]; exact Hend
  rw [ite_eq_right Hzero] at Hcur
  rw [decide_false_of (by clear Hcur; word)]
  wp_auto
  by_cases Hmax : 1048576 < body.length + size
  · rw [ite_eq_left Hmax] at Hcur
    rw [decide_true_of (by clear Hcur; word)]
    wp_auto
    wp_for_post
    iapply HΦ
    ipureintro; subst Hcur; rfl
  rw [ite_eq_right Hmax] at Hcur
  rw [decide_false_of (by clear Hcur; word)]
  wp_auto
  wp_apply wp_string_len as %Hrl
  by_cases Hshort : rest.length < size + 2
  · rw [ite_eq_left Hshort] at Hcur
    rw [decide_true_of (by clear Hcur; word)]
    wp_auto
    wp_for_post
    iapply HΦ
    ipureintro; subst Hcur; rfl
  rw [ite_eq_right Hshort] at Hcur
  rw [decide_false_of (by clear Hcur; word)]
  wp_auto
  obtain ⟨data, c, c', after, rfl, rfl⟩ := chunk_split (Nat.le_of_not_lt Hshort)
  rw [show ((data ++ c :: c' :: after).drop data.length).take 2 = [c, c'] by simp,
    show (data ++ c :: c' :: after).take data.length = data by simp,
    show (data ++ c :: c' :: after).drop (data.length + 2) = after by
      rw [← List.drop_drop]; simp] at Hcur
  have Hdl : data.length + after.length + 2 < 2 ^ 63 := by
    simp only [List.length_append, List.length_cons] at Hrl; omega
  have Hafter : after.length < fuel - 1 := by
    simp only [List.length_append, List.length_cons] at Hrest; omega
  rw [byte_at Hrl]
  wp_auto
  by_cases Hc : c = W8 13
  case neg =>
    rw [decide_false_of Hc]
    wp_auto
    wp_for_post
    iapply HΦ
    ipureintro
    rw [← Hcur, ite_eq_right (show ¬ [c, c'] = crlf from fun h => Hc (List.cons.inj h).1)]
  rw [decide_true_of Hc]
  wp_auto
  rw [byte_at_word (k := data.length + 1) (b := c') (by clear Hcur; word) (by simp)]
  wp_auto
  by_cases Hc' : c' = W8 10
  case neg =>
    rw [decide_false_of Hc']
    wp_auto
    wp_for_post
    iapply HΦ
    ipureintro
    rw [← Hcur, ite_eq_right (show ¬ [c, c'] = crlf from
      fun h => Hc' (List.cons.inj (List.cons.inj h).2).1)]
  rw [decide_true_of Hc']
  wp_auto
  rw [ite_eq_left (show [c, c'] = crlf by rw [Hc, Hc']; rfl)] at Hcur
  by_cases Hover : uint.nat left' < 2
  · rw [decide_true_of (by clear Hcur; word)]
    wp_auto
    wp_for_post
    iapply HΦ
    ipureintro
    rw [← Hcur, show uint.nat left - (line.length + 4) = 0 by omega,
      readChunksFuel_step Hafter, readLine_zero]
  rw [decide_false_of (by clear Hcur; word)]
  wp_auto
  rw [slice_to Hrl]
  wp_apply wp_string_to_bytes data as %sl2 ⟨Hsl2, -⟩
  wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl2] as %sl' ⟨Hsl, Hcap, -⟩
  wp_apply wp_string_len as %-
  rw [slice_from_word (k := data.length + 2) (r := after) Hrl (by clear Hcur; word)
    (by simp only [List.length_append, List.length_cons]; omega)
    (by rw [← List.drop_drop]; simp)]
  wp_auto
  wp_for_post
  iframe
  iexists body ++ data, after, sl', left' - W64 2, fuel - 1
  iframe
  ipureintro
  refine ⟨Hafter, ?_, ?_⟩
  · simp only [List.length_append]; unfold Wandler.maxBody; omega
  · rw [← Hcur, show uint.nat (left' - W64 2) = uint.nat left - (line.length + 4) by
      clear Hcur; word]

end github_com.iasakura.wandler

end proof

end Perennial
