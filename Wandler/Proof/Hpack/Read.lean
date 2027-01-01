/-
The Go functions that read integers and strings compute the Lean ones
(`Wandler/Http/Hpack/Decode.lean` and `Wandler/Http/Hpack/Huffman.lean`).
-/
module

public import Wandler.Http.Hpack.Decode
public import Wandler.Proof.Hpack.Tree
public import Wandler.Proof.Hpack.Words
public import Wandler.Code.github_com.iasakura.wandler.hpack
public import Wandler.GeneratedProof.github_com.iasakura.wandler.hpack

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- What `readInteger` knows after `k` octets of the tail, whose value is `value`. `j` is `k`, but
at most 9: then the weight of the next octet does not fit into 64 bits any more. -/
structure IntegerRead (N : Nat) (s post : Bytes) (value j k : Nat) : Prop where
  read : Hpack.readInteger N s =
    (Hpack.readIntegerTail post).map fun (m, rest) => (value + 2 ^ (7 * k) * m, rest)
  weight : j = k ∧ j ≤ 8 ∨ j = 9 ∧ 9 ≤ k
  small : value < 2 ^ (7 * j) + 127

namespace IntegerRead
variable {N : Nat} {s post : Bytes} {octet : Byte} {value j k : Nat}

/-- The weight, as a number. -/
theorem weight_eq (h : IntegerRead N s post value j k) :
    (j = 9 ∧ 2 ^ (7 * j) = 2 ^ 63 ∧ 2 ^ 63 ≤ 2 ^ (7 * k)) ∨
      (j = k ∧ j ≤ 8 ∧ 2 ^ (7 * j) ≤ 2 ^ 56 ∧ 2 ^ (7 * (j + 1)) = 2 ^ (7 * j) * 128) := by
  rcases h.weight with ⟨hj, hj'⟩ | ⟨hj, hk⟩
  · exact .inr ⟨hj, hj', Nat.pow_le_pow_right (by decide) (by omega), by
      rw [show 7 * (j + 1) = 7 * j + 7 by omega, Nat.pow_add]⟩
  · exact .inl ⟨hj, by rw [hj], Nat.pow_le_pow_right (by decide) (by omega)⟩

/-- The next octet is not zero, but has no weight in 64 bits. -/
theorem overflow (h : IntegerRead N s (octet :: post) value j k) (hj : 2 ^ (7 * j) = 2 ^ 63)
    (hdigit : octet.toNat % 128 ≠ 0) {n : Nat} {rest : Bytes}
    (hread : Hpack.readInteger N s = some (n, rest)) : 2 ^ 63 ≤ n := by
  have hk : 2 ^ 63 ≤ 2 ^ (7 * k) := by
    rcases h.weight_eq with h | h
    · exact h.2.2
    · omega
  rw [h.read] at hread
  obtain ⟨⟨m, rest'⟩, htail, e⟩ := Option.map_eq_some_iff.1 hread
  cases e
  have hm : 1 ≤ m := by
    rw [Hpack.readIntegerTail] at htail
    split at htail
    · cases htail; omega
    · obtain ⟨⟨m', _⟩, -, e⟩ := Option.map_eq_some_iff.1 htail
      have := octet.isLt
      cases e; omega
  have := Nat.le_mul_of_pos_right (2 ^ (7 * k)) hm
  omega

theorem value_lt (h : IntegerRead N s (octet :: post) value j k)
    (hdigit : ¬ (2 ^ (7 * j) = 2 ^ 63 ∧ octet.toNat % 128 ≠ 0)) :
    value + octet.toNat % 128 * 2 ^ (7 * j) < 2 ^ 63 + 127 := by
  have hsmall := h.small
  have hlt := Nat.mod_lt octet.toNat (show 128 > 0 by decide)
  rcases h.weight_eq with ⟨-, h', -⟩ | ⟨-, -, h', -⟩
  · rw [show octet.toNat % 128 = 0 by omega]; omega
  · have : octet.toNat % 128 * 2 ^ (7 * j) ≤ 127 * 2 ^ (7 * j) := Nat.mul_le_mul_right _ (by omega)
    omega

theorem digit_eq (h : IntegerRead N s (octet :: post) value j k)
    (hdigit : ¬ (2 ^ (7 * j) = 2 ^ 63 ∧ octet.toNat % 128 ≠ 0)) :
    octet.toNat % 128 * 2 ^ (7 * j) = 2 ^ (7 * k) * (octet.toNat % 128) := by
  rcases h.weight_eq with ⟨-, h', -⟩ | ⟨h', -⟩
  · rw [show octet.toNat % 128 = 0 by omega]; simp
  · rw [h', Nat.mul_comm]

/-- The last octet. -/
theorem last (h : IntegerRead N s (octet :: post) value j k)
    (hdigit : ¬ (2 ^ (7 * j) = 2 ^ 63 ∧ octet.toNat % 128 ≠ 0)) (hlast : octet.toNat < 128) :
    Hpack.readInteger N s = some (value + octet.toNat % 128 * 2 ^ (7 * j), post) := by
  rw [h.read, h.digit_eq hdigit, Hpack.readIntegerTail, ite_eq_left hlast, Nat.mod_eq_of_lt hlast]
  rfl

/-- An octet that another one follows. -/
theorem more (h : IntegerRead N s (octet :: post) value j k)
    (hdigit : ¬ (2 ^ (7 * j) = 2 ^ 63 ∧ octet.toNat % 128 ≠ 0)) (hmore : ¬ octet.toNat < 128) :
    IntegerRead N s post (value + octet.toNat % 128 * 2 ^ (7 * j))
      (if 2 ^ (7 * j) < 2 ^ 63 then j + 1 else j) (k + 1) where
  read := by
    have hoctet := octet.isLt
    rw [h.read, h.digit_eq hdigit, Hpack.readIntegerTail, ite_eq_right hmore, Option.map_map]
    congr 1
    funext ⟨m, rest⟩
    simp only [Function.comp, Prod.mk.injEq, and_true]
    rw [show 7 * (k + 1) = 7 * k + 7 by omega, Nat.pow_add,
      show octet.toNat % 128 = octet.toNat - 128 by omega, Nat.mul_add, Nat.mul_assoc,
      show 2 ^ 7 * m = 128 * m by rfl]
    omega
  weight := by
    rcases h.weight_eq with ⟨hj, h', -⟩ | ⟨hj, hj', h', -⟩
    · rw [ite_eq_right (by omega)]
      rcases h.weight with h | h <;> omega
    · rw [ite_eq_left (by omega)]; omega
  small := by
    have hsmall := h.small
    have hlt := Nat.mod_lt octet.toNat (show 128 > 0 by decide)
    rcases h.weight_eq with ⟨-, h', -⟩ | ⟨-, -, h', hnext⟩
    · rw [ite_eq_right (by omega), show octet.toNat % 128 = 0 by omega]; omega
    · have : octet.toNat % 128 * 2 ^ (7 * j) ≤ 127 * 2 ^ (7 * j) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [ite_eq_left (by omega), hnext]; omega

end IntegerRead

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.hpack.Assumptions]

namespace github_com.iasakura.wandler.hpack

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

/-! ## Integers -/

/-- An integer that `readInteger` refuses is at least `2 ^ 63`. The length of `s` is less than that,
which it finds out while it reads. -/
theorem wp_readInteger (s : GoString) (mask : w64) (N : Nat) (hN : N ≤ 7)
    (hmask : uint.nat mask = 2 ^ N - 1) :
    {{ (True : IProp GF) }} (App (App (Val (@! readInteger)) (Val #s)) (Val #mask))
    {{ (n : w64) (rest : GoString) (ok : Bool), RET (PairV (PairV #n #rest) #ok);
        ⌜if ok then Hpack.readInteger N s = some (uint.nat n, rest)
          else s.length < 2 ^ 63 ∧
            ∀ n rest, Hpack.readInteger N s = some (n, rest) → 2 ^ 63 ≤ n⌝ }} := by
  wp_start
  wp_auto
  by_cases hs : s = go!""
  · rw [decide_true_of hs]
    wp_auto
    iapply HΦ
    ipureintro
    subst hs
    simp [Hpack.readInteger]
  rw [decide_false_of hs]
  wp_auto
  cases s with
  | nil => exact absurd rfl hs
  | cons octet tail =>
  simp only [List.getElem?_cons_zero]
  wp_auto
  have hpow : 1 ≤ 2 ^ N ∧ 2 ^ N ≤ 128 :=
    ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (n := 2) (by decide) hN⟩
  have hprefix : uint.nat (W64 (uint.Z octet) % (mask + W64 1)) = octet.toNat % 2 ^ N := by
    have h1 : uint.nat (mask + W64 1) = 2 ^ N := by word
    have h2 : uint.nat (W64 (uint.Z octet)) = octet.toNat := by word
    rw [show uint.nat (W64 (uint.Z octet) % (mask + W64 1)) =
      uint.nat (W64 (uint.Z octet)) % uint.nat (mask + W64 1) by word, h1, h2]
  generalize W64 (uint.Z octet) % (mask + W64 1) = first at hprefix ⊢
  have hlt := Nat.mod_lt octet.toNat (show 2 ^ N > 0 by omega)
  rw [ite_eq_right (show ¬ uint.Z (mask + W64 1) = 0 by word)]
  wp_auto
  by_cases hshort : octet.toNat % 2 ^ N < 2 ^ N - 1
  · rw [decide_true_of (by word)]
    wp_auto
    wp_apply wp_string_len as %Hl
    rw [slice_tail Hl]
    wp_auto
    iapply HΦ
    ipureintro
    simp only [↓reduceIte, Hpack.readInteger, hshort, hprefix]
  rw [decide_false_of (by word)]
  wp_auto
  ihave HI : (∃ (pre post : GoString) (value j k : Nat), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "n" ∷ n_ptr ↦ W64 (value : Int) ∗ "weight" ∷ weight_ptr ↦ W64 ((2 ^ (7 * j) : Nat) : Int) ∗
      "%Hs" ∷ ⌜(octet :: tail : GoString) = pre ++ post⌝ ∗
      "%Hread" ∷ ⌜IntegerRead N (octet :: tail) post value j k⌝ : IProp GF) $$ [i n weight]
  · iexists [octet], tail, 2 ^ N - 1, 0, 0
    rw [show first = W64 ((2 ^ N - 1 : Nat) : Int) by word]
    iframe
    ipureintro
    refine ⟨rfl, ⟨?_, by omega, by omega⟩⟩
    rw [Hpack.readInteger, ite_eq_right hshort]
    simp
  wp_for HI
  wp_apply wp_string_len as %Hl
  rw [Hs] at Hl Hread ⊢
  cases post with
  | nil =>
    rw [loop_end]
    wp_auto
    iapply HΦ
    ipureintro
    rw [ite_eq_right (by decide), Hread.read]
    exact ⟨Hl, by simp [Hpack.readIntegerTail]⟩
  | cons octet post =>
    rw [loop_body Hl]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    have hw := Hread.weight_eq
    have hlt := Nat.mod_lt octet.toNat (show 128 > 0 by decide)
    have hoctet := octet.isLt
    have hweight : (2 ^ (7 * j) : Nat) ≤ 2 ^ 63 := by omega
    have hdigit : W64 (uint.Z octet) % W64 128 = W64 ((octet.toNat % 128 : Nat) : Int) := by word
    rw [hdigit]
    wp_join (v := #(decide (2 ^ (7 * j) = 2 ^ 63 ∧ octet.toNat % 128 ≠ 0))) at
      (if: _ then _ else #false) with [digit]
    · by_cases h : 2 ^ (7 * j) = 2 ^ 63
      · rw [decide_true_of (by rw [h]; rfl)]
        wp_auto
        iframe
        ipureintro
        by_cases h' : octet.toNat % 128 = 0
        · simp [h, h']
        · simp only [h, h', ne_eq, not_false_eq_true, and_self, decide_true]
          rw [_root_.decide_eq_false (by word)]
          rfl
      · rw [decide_false_of (by word)]
        wp_auto
        iframe
        ipureintro
        simp [h]
    by_cases hover : 2 ^ (7 * j) = 2 ^ 63 ∧ octet.toNat % 128 ≠ 0
    · rw [decide_true_of hover]
      wp_auto
      wp_for_post
      iapply HΦ
      ipureintro
      rw [ite_eq_right (by decide)]
      exact ⟨Hl, fun n rest h => Hread.overflow hover.1 hover.2 h⟩
    rw [decide_false_of hover]
    wp_auto
    have hvalue := Hread.value_lt hover
    rw [word_mul, word_add]
    wp_join iprop("weight" ∷ weight_ptr ↦
        W64 ((2 ^ (7 * if 2 ^ (7 * j) < 2 ^ 63 then j + 1 else j) : Nat) : Int))
      with [weight] as weight
    · rw [ite_eq_left (by word), show (W64 128 : w64) = W64 ((128 : Nat) : Int) from rfl, word_mul,
        show 2 ^ (7 * (j + 1)) = 2 ^ (7 * j) * 128 by word]
      iframe
    · rw [ite_eq_right (by word)]
      iframe
    rw [byte_at Hl]
    wp_auto
    by_cases hlast : octet.toNat < 128
    · rw [decide_true_of (by word)]
      wp_auto
      wp_apply wp_string_len as %Hl'
      rw [slice_from_word (k := pre.length + 1) (r := post) Hl
        (by simp only [List.length_append, List.length_cons] at Hl; word) (by simp) (by simp)]
      wp_auto
      wp_for_post
      iapply HΦ
      ipureintro
      rw [ite_eq_left rfl, word_nat (by omega)]
      exact Hread.last hover hlast
    · rw [decide_false_of (by word)]
      wp_auto
      wp_for_post
      iframe
      iexists pre ++ [octet], post, _, _, k + 1
      rw [next_index]
      iframe
      ipureintro
      exact ⟨by simp, Hread.more hover hlast⟩

/-! ## Huffman code -/

theorem wp_readHuffman (encoded : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! readHuffman)) (Val #encoded))
    {{ (decoded : GoString) (ok : Bool), RET (PairV #decoded #ok);
        ⌜Hpack.readHuffman encoded = if ok then some decoded else none⌝ }} := by
  obtain ⟨bytes, hbytes, hlength, hroot⟩ := Hpack.goHuffmanTree_eq
  wp_start
  rw [hbytes]
  wp_auto
  ihave HI : (∃ (pre post done : GoString) (sl : GoSlice) (n count : Nat) (ones : Bool)
      (tree : Hpack.Tree), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "decoded" ∷ decoded_ptr ↦ sl ∗ "Hs" ∷ sl ↦* done ∗ "Hcap" ∷ ownSliceCap w8 sl (DFrac.own 1) ∗
      "node" ∷ node_ptr ↦ W64 (n : Int) ∗ "count" ∷ count_ptr ↦ W64 (count : Int) ∗
      "ones" ∷ ones_ptr ↦ ones ∗ "%Hs" ∷ ⌜encoded = pre ++ post⌝ ∗
      "%Hread" ∷ ⌜Hpack.HuffmanRead (Hpack.pack bytes) encoded done n count ones (Hpack.bits post)
        tree⌝ : IProp GF) $$ [i decoded node count ones]
  · iexists [], encoded, [], slice.nil, 0, 0, true, Hpack.huffmanTree
    rw [show (zero_val GoSlice) = slice.nil from rfl]
    iframe
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_empty _ rfl (by decide)
    ipureintro
    exact ⟨rfl, .start hroot encoded⟩
  wp_for HI
  wp_apply wp_string_len as %Hl
  subst Hs
  cases post with
  | nil =>
    rw [loop_end]
    have hcount := Hread.small
    wp_auto
    wp_apply wp_bytes_to_string $$ Hs as Hs
    wp_join (v := #(decide (count ≤ 7) && ones)) at (if: _ then _ else #false) with [ones]
    · by_cases h : count ≤ 7
      · rw [decide_true_of (by word)]
        wp_auto
        iframe
        ipureintro
        simp [h]
      · rw [decide_false_of (by word)]
        wp_auto
        iframe
        ipureintro
        simp [h]
    iapply HΦ
    ipureintro
    exact Hread.finish
  | cons octet post =>
    rw [loop_body Hl]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    irename «$range_i» => Hj
    ihave HI : (∃ (j : Nat) (done : GoString) (sl : GoSlice) (n count : Nat) (ones : Bool)
        (tree : Hpack.Tree), "Hj" ∷ «$range_i_ptr» ↦ W64 (j : Int) ∗
        "octet" ∷ octet_ptr ↦ octet <<< j ∗
        "decoded" ∷ decoded_ptr ↦ sl ∗ "Hs" ∷ sl ↦* done ∗
        "Hcap" ∷ ownSliceCap w8 sl (DFrac.own 1) ∗
        "node" ∷ node_ptr ↦ W64 (n : Int) ∗ "count" ∷ count_ptr ↦ W64 (count : Int) ∗
        "ones" ∷ ones_ptr ↦ ones ∗ "%Hj8" ∷ ⌜j ≤ 8⌝ ∗
        "%Hread" ∷ ⌜Hpack.HuffmanRead (Hpack.pack bytes) (pre ++ octet :: post) done n count ones
          (Hpack.bitsFrom octet j ++ Hpack.bits post) tree⌝ : IProp GF)
        $$ [Hj octet decoded Hs Hcap node count ones]
    · iexists 0, done, sl, n, count, ones, tree
      rw [BitVec.shiftLeft_zero, show (zero_val w64) = W64 ((0 : Nat) : Int) from rfl]
      iframe
      ipureintro
      exact ⟨by omega, Hread⟩
    clear Hread
    wp_for HI
    by_cases hj : j < 8
    case neg =>
      obtain rfl : j = 8 := by omega
      rw [loop_off (by decide)]
      wp_for_post
      iframe
      iexists pre ++ [octet], post, _, _, _, _, _, _
      rw [next_index]
      iframe
      ipureintro
      exact ⟨by simp, Hread⟩
    rw [loop_on (by word)]
    rw [Hpack.bitsFrom_lt hj, List.cons_append] at Hread
    have hn := Hpack.Tree.isNode_lt Hread.node
    have hcount := Hread.small
    obtain ⟨kind, value, hkind, hvalue, hstep⟩ := Hread.step hlength hroot
    clear Hread
    generalize hbit : decide (128 ≤ (octet <<< j).toNat) = bit at *
    wp_auto
    wp_join iprop("child" ∷ child_ptr ↦ W64 ((Hpack.childAt n bit : Nat) : Int) ∗
        "ones" ∷ ones_ptr ↦ (ones && bit)) with [child ones] as ⟨child, ones⟩
    · obtain rfl : bit = true := by rw [← hbit]; exact decide_true_of (by word)
      rw [show W64 4 * W64 (n : Int) + W64 2 = W64 ((Hpack.childAt n true : Nat) : Int) by
        simp only [Hpack.childAt, ↓reduceIte]; word, Bool.and_true]
      iframe
    · obtain rfl : bit = false := by rw [← hbit]; exact decide_false_of (by word)
      rw [show W64 4 * W64 (n : Int) = W64 ((Hpack.childAt n false : Nat) : Int) by
        simp only [Hpack.childAt, Bool.false_eq_true, ↓reduceIte]; word, Bool.and_false]
      iframe
    have hchild : Hpack.childAt n bit < 1024 := by rw [Hpack.childAt]; split <;> omega
    rw [show octet <<< j * W8 2 = octet <<< (j + 1) from Hpack.shiftLeft_succ octet j,
      byte_at_word (k := Hpack.childAt n bit + 1) (by word) hvalue]
    wp_auto
    rw [byte_at_word (k := Hpack.childAt n bit) (by word) hkind]
    wp_auto
    rcases hstep with ⟨rfl, Hread⟩ | ⟨rfl, Hread⟩ | ⟨rfl, hnone⟩
    · rw [decide_true_of (by decide)]
      wp_auto
      wp_for_post
      iframe
      iexists j + 1, done, sl, _, count + 1, _, _
      rw [show W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) by word,
        show W64 (count : Int) + W64 1 = W64 ((count + 1 : Nat) : Int) by word]
      iframe
      ipureintro
      exact ⟨by omega, Hread⟩
    · rw [decide_false_of (by decide)]
      wp_auto
      rw [byte_at_word (k := Hpack.childAt n bit) (by word) hkind]
      wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %sl₁ ⟨Hs₁, -⟩
      wp_auto
      wp_apply wp_slice_append $$ [$Hs $Hcap $Hs₁] as %sl' ⟨Hs, Hcap, -⟩
      wp_for_post
      iframe
      iexists j + 1, _, sl', 0, 0, _, _
      rw [show W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) by word]
      iframe
      ipureintro
      exact ⟨by omega, Hread⟩
    · rw [decide_false_of (by decide)]
      wp_auto
      rw [byte_at_word (k := Hpack.childAt n bit) (by word) hkind]
      wp_auto
      wp_for_post
      wp_for_post
      iapply HΦ
      ipureintro
      exact hnone

/-! ## Strings -/

theorem wp_clone (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! clone)) (Val #s)) {{ RET #s; True }} := by
  wp_start
  wp_auto
  wp_apply wp_string_to_bytes as %sl ⟨Hs, -⟩
  wp_apply wp_bytes_to_string $$ Hs as -
  iapply HΦ
  itrivial

theorem wp_readString (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! readString)) (Val #s))
    {{ (string rest : GoString) (ok : Bool), RET (PairV (PairV #string #rest) #ok);
        ⌜Hpack.readString s = if ok then some (string, rest) else none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_readInteger s (W64 127) 7 (by decide) (by decide) as %length %rest %ok %Hread
  cases ok with
  | false =>
    wp_auto
    iapply HΦ
    ipureintro
    rw [ite_eq_right (by decide)] at Hread ⊢
    rw [Hpack.readString]
    split
    · rfl
    · next n rest h =>
      have := Hpack.readInteger_length h
      have := Hread.2 _ _ h
      rw [ite_eq_left (by omega)]
  | true =>
  simp only [↓reduceIte] at Hread
  wp_auto
  wp_apply wp_string_len as %Hl
  by_cases Hshort : rest.length < uint.nat length
  · rw [decide_true_of (by word)]
    wp_auto
    iapply HΦ
    ipureintro
    simp only [Hpack.readString, Hread, Hshort, ↓reduceIte, Bool.false_eq_true]
  rw [decide_false_of (by word)]
  wp_auto
  cases s with
  | nil => cases Hread
  | cons octet tail =>
  obtain ⟨string, rest, rfl, Hlength⟩ : ∃ string rest', rest = string ++ rest' ∧
      uint.nat length = string.length :=
    ⟨rest.take (uint.nat length), rest.drop (uint.nat length), (List.take_append_drop _ _).symm, by
      rw [List.length_take]; omega⟩
  have Hstring : Hpack.readString (octet :: tail) = if octet.toNat < 128 then some (string, rest)
      else (Hpack.readHuffman string).map (·, rest) := by
    simp only [Hpack.readString, Hread, Hlength, List.take_left, List.drop_left]
    rw [ite_eq_right (by simp)]
    simp
  obtain rfl : length = W64 (string.length : Int) := by word
  simp only [List.getElem?_cons_zero]
  wp_auto
  by_cases Hplain : octet.toNat < 128
  · rw [decide_true_of (by word)]
    wp_auto
    rw [slice_to Hl]
    wp_auto
    wp_apply wp_clone
    wp_apply wp_string_len as -
    rw [slice_from Hl]
    wp_auto
    iapply HΦ
    ipureintro
    rw [Hstring, ite_eq_left Hplain, ite_eq_left rfl]
  · rw [decide_false_of (by word)]
    wp_auto
    rw [slice_to Hl]
    wp_auto
    wp_apply wp_readHuffman as %decoded %ok %Hdecoded
    wp_apply wp_string_len as -
    rw [slice_from Hl]
    wp_auto
    iapply HΦ
    ipureintro
    rw [Hstring, ite_eq_right Hplain, Hdecoded]
    cases ok <;> rfl

end github_com.iasakura.wandler.hpack

end proof

end Perennial
