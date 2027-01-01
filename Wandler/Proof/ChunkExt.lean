/-
The Go functions that read the line of a chunk compute the Lean ones (`readLine` in
`Wandler/Http/Message.lean` and `isChunkExt` in `Wandler/Http/ChunkExt.lean`).
-/
module

public import Wandler.Proof.Uri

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

/-! ## Chunk extensions -/

theorem wp_isFieldByte (b : w8) :
    {{ (True : IProp GF) }} (App (Val (@! isFieldByte)) (Val #b))
    {{ RET #(Byte.isFieldValue b); True }} := by
  wp_start
  wp_auto
  by_cases h9 : b = W8 9
  · subst h9
    rw [decide_true_of rfl]
    wp_auto
    rw [show Byte.isFieldValue (W8 9) = true from rfl]
    iapply HΦ; itrivial
  have hb : Byte.isFieldValue b = (decide (32 ≤ b.toNat) && decide (b.toNat ≠ 127)) := by
    rw [Byte.isFieldValue, _root_.decide_eq_false (show ¬ b = 9 from h9), Bool.false_or]
  rw [decide_false_of h9]
  wp_auto
  wp_if_destruct
  · obtain e : Byte.isFieldValue b = decide (¬ b = W8 127) := by
      rw [hb, decide_true_of (show 32 ≤ b.toNat by word), Bool.true_and]
      exact decide_eq_decide.2 (by constructor <;> intro <;> word)
    rw [e, _root_.decide_not] at *
    iapply HΦ; itrivial
  · obtain e : Byte.isFieldValue b = false := by
      rw [hb, decide_false_of (show ¬ 32 ≤ b.toNat by word), Bool.false_and]
    rw [e] at *
    iapply HΦ; itrivial

theorem wp_skipBlanks (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! skipBlanks)) (Val #s))
    {{ RET #(s.dropWhile Byte.isBlank); True }} := by
  wp_start
  generalize Hr : s.dropWhile Byte.isBlank = r
  wp_auto
  wp_apply wp_string_len as %Hl
  irename «end» => Hend
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hs" ∷ ⌜s = pre ++ post⌝ ∗ "%Hpre" ∷ ⌜pre.all Byte.isBlank⌝ : IProp GF) $$ [i]
  · iexists [], s
    iframe i
    ipureintro; simp
  wp_for HI
  subst Hs
  wp_join (v := #(post.head?.any Byte.isBlank)) at (if: _ then _ else #false) with [i s Hend]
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
      wp_apply wp_isBlank
      iframe; ipureintro; rfl
  cases Hblank : post.head?.any Byte.isBlank with
  | true =>
    obtain ⟨b, post, rfl⟩ : ∃ b rest, post = b :: rest := by
      cases post with
      | nil => cases Hblank
      | cons b post => exact ⟨b, post, rfl⟩
    rw [loop_true]
    wp_auto
    wp_for_post
    iframe
    iexists pre ++ [b], post
    rw [next_index]
    iframe
    ipureintro
    simp_all
  | false =>
    rw [loop_false]
    wp_auto
    wp_apply wp_string_len as %-
    rw [slice_from Hl]
    wp_auto
    obtain rfl : post = r := by rw [← Hr, (takeWhile_split Hpre Hblank).2]
    iapply HΦ; itrivial

theorem wp_skipToken (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! skipToken)) (Val #s))
    {{ (rest : GoString) (ok : Bool), RET (PairV #rest #ok);
        ⌜afterToken s = if ok then some rest else none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_string_len as %Hl
  irename «end» => Hend
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hs" ∷ ⌜s = pre ++ post⌝ ∗ "%Hpre" ∷ ⌜pre.all Byte.isToken⌝ : IProp GF) $$ [i]
  · iexists [], s
    iframe i
    ipureintro; simp
  wp_for HI
  subst Hs
  wp_join (v := #(post.head?.any Byte.isToken)) at (if: _ then _ else #false) with [i s Hend]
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
      wp_apply wp_isTokenByte
      iframe; ipureintro; rfl
  cases Htoken : post.head?.any Byte.isToken with
  | true =>
    obtain ⟨b, post, rfl⟩ : ∃ b rest, post = b :: rest := by
      cases post with
      | nil => cases Htoken
      | cons b post => exact ⟨b, post, rfl⟩
    rw [loop_true]
    wp_auto
    wp_for_post
    iframe
    iexists pre ++ [b], post
    rw [next_index]
    iframe
    ipureintro
    simp_all
  | false =>
    rw [loop_false]
    wp_auto
    have Hafter := afterToken_eq Hpre Htoken
    by_cases Hempty : pre = []
    · rw [decide_true_of (by rw [Hempty]; rfl)]
      wp_auto
      iapply HΦ
      ipureintro; rw [Hafter, ite_eq_left Hempty]; rfl
    · have Hpos : 0 < pre.length := List.length_pos_iff.2 Hempty
      rw [decide_false_of (by
        simp only [List.length_append] at Hl; clear Hafter; word)]
      wp_auto
      wp_apply wp_string_len as %-
      rw [slice_from Hl]
      wp_auto
      iapply HΦ
      ipureintro; rw [Hafter, ite_eq_right Hempty]; rfl

theorem wp_skipQuoted (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! skipQuoted)) (Val #s))
    {{ (rest : GoString) (ok : Bool), RET (PairV #rest #ok);
        ⌜afterQuoted s = if ok then some rest else none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_string_len as %Hl
  irename «end» => Hend
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hs" ∷ ⌜s = pre ++ post⌝ ∗ "%Hpre" ∷ ⌜afterQuoted s = afterQuoted post⌝ : IProp GF) $$ [i]
  · iexists [], s
    iframe i
    ipureintro; exact ⟨rfl, rfl⟩
  wp_for HI
  subst Hs
  rw [Hpre] at *
  clear Hpre
  cases post with
  | nil =>
    rw [loop_off (not_index_lt pre)]
    wp_auto
    iapply HΦ
    ipureintro; rfl
  | cons b post =>
  rw [loop_on (index_lt Hl)]
  wp_auto
  rw [byte_at Hl]
  wp_auto
  by_cases H34 : b = W8 34
  · rw [decide_true_of H34]
    wp_auto
    wp_apply wp_string_len as %-
    rw [slice_from_word (k := pre.length + 1) (r := post) Hl
      (by simp only [List.length_append, List.length_cons] at Hl; word) (by simp) (by simp)]
    wp_auto
    wp_for_post
    iapply HΦ
    ipureintro; subst H34; exact afterQuoted_quote post
  rw [decide_false_of H34]
  wp_auto
  rw [byte_at Hl]
  wp_auto
  by_cases H92 : b = W8 92
  · rw [decide_true_of H92]
    wp_auto
    subst H92
    cases post with
    | nil =>
      rw [decide_true_of (by
        simp only [List.length_append, List.length_cons, List.length_nil] at Hl ⊢; word)]
      wp_auto
      wp_for_post
      iapply HΦ
      ipureintro; rfl
    | cons c post =>
    rw [decide_false_of (by
      simp only [List.length_append, List.length_cons] at Hl ⊢; word)]
    wp_auto
    rw [byte_at_word (k := pre.length + 1) (b := c)
      (by simp only [List.length_append, List.length_cons] at Hl; word) (by simp)]
    wp_auto
    wp_apply wp_isFieldByte
    have Hstep : afterQuoted (W8 92 :: c :: post) = _ := afterQuoted_backslash c post
    cases Hc : Byte.isFieldValue c with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ
      ipureintro; rw [Hstep, Hc]; rfl
    | true =>
      wp_auto
      wp_for_post
      iframe
      iexists pre ++ [W8 92] ++ [c], post
      rw [next_index, next_index]
      iframe
      ipureintro
      exact ⟨by simp, by rw [Hstep, Hc]; rfl⟩
  rw [decide_false_of H92]
  wp_auto
  rw [byte_at Hl]
  wp_auto
  wp_apply wp_isFieldByte
  have Hstep : afterQuoted (b :: post) = _ := afterQuoted_byte post H34 H92
  cases Hb : Byte.isFieldValue b with
  | false =>
    wp_auto
    wp_for_post
    iapply HΦ
    ipureintro; rw [Hstep, Hb]; rfl
  | true =>
    wp_auto
    wp_for_post
    iframe
    iexists pre ++ [b], post
    rw [next_index]
    iframe
    ipureintro
    exact ⟨by simp, by rw [Hstep, Hb]; rfl⟩

/-- `skipExtension` returns what `afterExtension` returns. -/
theorem wp_skipExtension (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! skipExtension)) (Val #s))
    {{ (rest : GoString) (ok : Bool), RET (PairV #rest #ok);
        ⌜afterExtension s = if ok then some rest else none⌝ }} := by
  wp_start
  generalize Hr : afterExtension s = r
  unfold afterExtension at Hr
  simp only at Hr
  wp_auto
  wp_apply wp_skipBlanks
  cases Hsemi : s.dropWhile Byte.isBlank with
  | nil =>
    rw [Hsemi] at Hr
    erw [decide_true_of rfl]
    wp_auto
    iapply HΦ
    ipureintro; exact Hr.symm
  | cons b tail =>
  rw [Hsemi] at Hr
  erw [decide_false_of (by simp)]
  wp_auto
  by_cases H59 : b = W8 59
  case neg =>
    rw [decide_false_of H59]
    wp_auto
    rw [ite_eq_right (show (b :: tail).head? ≠ some 59 from fun h => H59 (Option.some.inj h))] at Hr
    iapply HΦ
    ipureintro; exact Hr.symm
  rw [decide_true_of H59]
  wp_auto
  subst H59
  rw [ite_eq_left (show (W8 59 :: tail).head? = some 59 from rfl), List.tail_cons] at Hr
  wp_apply wp_string_len as %Hl
  rw [slice_from_one Hl]
  wp_apply wp_skipBlanks
  wp_apply wp_skipToken as %rest %ok %Hname
  rw [Hname] at Hr
  cases ok with
  | false =>
    wp_auto
    iapply HΦ
    ipureintro; exact Hr.symm
  | true =>
  simp only [↓reduceIte] at Hr
  wp_auto
  wp_apply wp_skipBlanks
  cases Hequals : rest.dropWhile Byte.isBlank with
  | nil =>
    rw [Hequals] at Hr
    erw [decide_true_of rfl]
    wp_auto
    iapply HΦ
    ipureintro; exact Hr.symm
  | cons c tail' =>
  rw [Hequals] at Hr
  erw [decide_false_of (by simp)]
  wp_auto
  by_cases H61 : c = W8 61
  case neg =>
    rw [decide_false_of H61]
    wp_auto
    rw [ite_eq_right (show (c :: tail').head? ≠ some 61 from
      fun h => H61 (Option.some.inj h))] at Hr
    iapply HΦ
    ipureintro; exact Hr.symm
  rw [decide_true_of H61]
  wp_auto
  subst H61
  rw [ite_eq_left (show (W8 61 :: tail').head? = some 61 from rfl), List.tail_cons,
    afterExtValue] at Hr
  wp_apply wp_string_len as %Hl'
  rw [slice_from_one Hl']
  wp_apply wp_skipBlanks
  cases Hvalue : tail'.dropWhile Byte.isBlank with
  | nil =>
    rw [Hvalue] at Hr
    erw [decide_true_of rfl]
    wp_auto
    wp_apply wp_skipToken as %after %ok %Hafter
    iapply HΦ
    ipureintro; rw [← Hr]; exact Hafter
  | cons d value =>
  rw [Hvalue] at Hr
  erw [decide_false_of (by simp)]
  wp_auto
  by_cases H34 : d = W8 34
  · rw [decide_true_of H34]
    wp_auto
    subst H34
    rw [ite_eq_left (show (W8 34 :: value).head? = some 34 from rfl), List.tail_cons] at Hr
    wp_apply wp_string_len as %Hl''
    rw [slice_from_one Hl'']
    wp_apply wp_skipQuoted as %after %ok %Hafter
    iapply HΦ
    ipureintro; rw [← Hr]; exact Hafter
  · rw [decide_false_of H34]
    wp_auto
    rw [ite_eq_right (show (d :: value).head? ≠ some 34 from
      fun h => H34 (Option.some.inj h))] at Hr
    wp_apply wp_skipToken as %after %ok %Hafter
    iapply HΦ
    ipureintro; rw [← Hr]; exact Hafter

theorem wp_isChunkExt (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isChunkExt)) (Val #s))
    {{ RET #(Wandler.isChunkExt s); True }} := by
  wp_start
  generalize Hr : Wandler.isChunkExt s = r
  wp_auto
  ihave HI : (∃ (cur : GoString), "rest" ∷ rest_ptr ↦ cur ∗
      "%Hcur" ∷ ⌜Wandler.isChunkExt cur = r⌝ : IProp GF) $$ [rest]
  · iexists s
    iframe rest
    ipureintro; exact Hr
  wp_for HI
  rw [isChunkExt_eq] at Hcur
  by_cases Hempty : cur = []
  · rw [ite_eq_left Hempty] at Hcur
    subst Hcur
    erw [decide_true_of Hempty]
    rw [Bool.not_true, loop_false]
    wp_auto
    iapply HΦ; itrivial
  rw [ite_eq_right Hempty] at Hcur
  erw [decide_false_of Hempty]
  rw [Bool.not_false, loop_true]
  wp_auto
  wp_apply wp_skipExtension as %after %ok %Hafter
  rw [Hafter] at Hcur
  cases ok with
  | false =>
    obtain rfl : false = r := Hcur
    wp_auto
    wp_for_post
    iapply HΦ; itrivial
  | true =>
    wp_auto
    wp_for_post
    iframe
    iexists after
    iframe
    ipureintro; exact Hcur

end github_com.iasakura.wandler

end proof

end Perennial
