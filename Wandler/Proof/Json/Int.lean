/-
Integers in the Go package `json`: `formatInt` writes the text of `Json.int`, and `parseInt` reads
the texts of `Json.decimalInt?` that fit into 64 bits.
-/
module

public import Wandler.Proof.Json.Value
public import Wandler.Proof.Render
public import Wandler.Proof.Url

@[expose] public section

noncomputable section

namespace Wandler

theorem decimal_snoc (digits : Bytes) (digit : Byte) :
    decimal (digits ++ [digit]) = 10 * decimal digits + (digit.toNat - 48) := by
  simp [decimal]

/-- More digits do not make a number smaller. -/
theorem decimal_append (digits more : Bytes) : decimal digits ≤ decimal (digits ++ more) := by
  have key : ∀ (more : Bytes) (n : Nat),
      n ≤ more.foldl (fun n digit => 10 * n + (digit.toNat - 48)) n := by
    intro more
    induction more with
    | nil => exact fun n => Nat.le_refl n
    | cons d more ih => exact fun n => Nat.le_trans (by omega) (ih (10 * n + (d.toNat - 48)))
  rw [decimal, decimal, List.foldl_append]
  exact key _ _

theorem toNat?_eq (s : Bytes) :
    Bytes.toNat? s = if s ≠ [] ∧ s.all Byte.isDigit then some (decimal s) else none := rfl

end Wandler

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.json.Assumptions]

namespace github_com.iasakura.wandler.json

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

theorem wp_isDigit (b : w8) :
    {{ (True : IProp GF) }} (App (Val (@! isDigit)) (Val #b))
    {{ RET #(Byte.isDigit b); (True : IProp GF) }} := by
  wp_start
  generalize h : Byte.isDigit b = r
  wp_auto
  wp_if_destruct
  · obtain rfl : decide (uint.Z b ≤ uint.Z (W8 57)) = r := by
      rw [← h, Byte.isDigit, Bool.eq_iff_iff]; simp; word
    iapply HΦ; itrivial
  · obtain rfl : false = r := by
      rw [← h, Byte.isDigit, Bool.eq_iff_iff]; simp; word
    iapply HΦ; itrivial

theorem wp_formatUint (n : w64) :
    {{ (True : IProp GF) }} (App (Val (@! formatUint)) (Val #n))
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

/-- `formatInt(n)` is the text of the number `Json.int n`. -/
theorem wp_formatInt (n : w64) :
    {{ (True : IProp GF) }} (App (Val (@! formatInt)) (Val #n))
    {{ (text : GoString), RET #text; ⌜Json.int (sint.Z n) = .number text⌝ }} := by
  wp_start
  wp_auto
  by_cases h : sint.Z n < 0
  · rw [decide_true_of (by word)]
    wp_auto
    wp_apply wp_formatUint
    iapply HΦ
    ipureintro
    rw [Json.int, ite_eq_left h]
    congr 3
    word
  · rw [decide_false_of (by word)]
    wp_auto
    wp_apply wp_formatUint
    iapply HΦ
    ipureintro
    rw [Json.int, ite_eq_right h]
    congr 2
    word

theorem wp_parseUint (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! parseUint)) (Val #s))
    {{ (n : w64) (ok : Bool), RET (PairV #n #ok);
        ⌜if ok then Bytes.toNat? s = some (uint.nat n)
          else ∀ m, Bytes.toNat? s = some m → 2 ^ 64 ≤ m⌝ }} := by
  wp_start
  wp_auto
  ihave HI : (∃ (pre post : GoString) (n : w64), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "n" ∷ n_ptr ↦ n ∗ "%Hsplit" ∷ ⌜s = pre ++ post⌝ ∗
      "%Hdigits" ∷ ⌜pre.all Byte.isDigit = true⌝ ∗
      "%Hn" ∷ ⌜uint.nat n = Wandler.decimal pre⌝ : IProp GF) $$ [i n]
  · iexists [], s, W64 0
    iframe
    ipureintro; simp [Wandler.decimal]
  wp_for HI
  subst Hsplit
  wp_apply wp_string_len as %Hl
  cases post with
  | nil =>
    rw [loop_end]
    wp_auto
    iapply HΦ
    ipureintro
    rw [List.append_nil, toNat?_eq, Hdigits]
    cases pre with
    | nil => simp
    | cons b pre => simp [Hn]
  | cons b post =>
    rw [loop_body Hl]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_apply wp_isDigit
    cases Hb : Byte.isDigit b with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ $$ %(W64 0) %false
      ipureintro
      rw [ite_eq_right (by decide), toNat?_eq]
      simp [Hb]
    | true =>
    have Hdigit : 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
      simpa [Byte.isDigit] using Hb
    wp_auto
    have Hnext := decimal_snoc pre b
    have Hmore : Wandler.decimal (pre ++ [b]) ≤ Wandler.decimal (pre ++ b :: post) := by
      rw [show pre ++ b :: post = pre ++ [b] ++ post by simp]
      exact decimal_append _ _
    rw [byte_at Hl]
    wp_auto
    generalize Hd : W64 (uint.Z (b - W8 48)) = d at *
    have Hvalue : d.toNat = b.toNat - 48 := by rw [← Hd]; word
    by_cases Hlarge : (2 ^ 64 - 1 - d.toNat) / 10 < n.toNat
    · rw [decide_true_of (by clear Hl; word)]
      wp_auto
      wp_for_post
      iapply HΦ $$ %(W64 0) %false
      ipureintro
      rw [ite_eq_right (by decide), toNat?_eq]
      intro m Hm
      split at Hm <;> cases Hm
      simp only [uint.nat] at Hn
      omega
    rw [decide_false_of (by clear Hl; word)]
    wp_auto
    wp_for_post
    iframe
    iexists pre ++ [b], post, n * W64 10 + d
    rw [next_index]
    iframe
    ipureintro
    refine ⟨by simp, by simp [Hb] at Hdigits ⊢; exact Hdigits, ?_⟩
    rw [Hnext, ← Hn, ← Hvalue]
    clear Hl
    word

/-- `parseInt` reads the integers that fit into 64 bits. -/
theorem wp_parseInt (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! parseInt)) (Val #s))
    {{ (n : w64) (ok : Bool), RET (PairV #n #ok);
        ⌜(Json.number s).int64? = if ok then some (sint.Z n) else none⌝ }} := by
  wp_start
  wp_auto
  have small (n : Int) : (some n).filter (fun n => decide (-2 ^ 63 ≤ n ∧ n < 2 ^ 63)) =
      if -2 ^ 63 ≤ n ∧ n < 2 ^ 63 then some n else none := by simp [Option.filter_some]
  rw [Json.int64?, Json.int?, Json.decimalInt?]
  cases s with
  | nil =>
    wp_auto
    wp_apply wp_parseUint as %n %ok %Hn
    cases ok with
    | true => cases Hn
    | false =>
    wp_auto
    iapply HΦ
    ipureintro
    rfl
  | cons b rest =>
  wp_auto
  by_cases Hb : b = W8 45
  · subst Hb
    rw [decide_true_of rfl]
    wp_auto
    wp_apply wp_string_len as %Hl
    rw [slice_tail Hl]
    wp_auto
    wp_apply wp_parseUint as %n %ok %Hn
    rw [ite_eq_left (show (W8 45 :: rest : Bytes).head? = some 0x2D from rfl), List.tail_cons]
    cases ok with
    | false =>
      wp_auto
      iapply HΦ
      ipureintro
      rw [ite_eq_right (by decide)]
      cases Hm : Bytes.toNat? rest with
      | none => rfl
      | some m =>
        have := Hn m Hm
        rw [Option.map_some, small, ite_eq_right (by omega)]
    | true =>
    rw [ite_eq_left rfl] at Hn
    wp_auto
    iapply HΦ
    ipureintro
    rw [Hn, Option.map_some, small]
    by_cases Hsmall : uint.nat n ≤ 2 ^ 63
    · rw [ite_eq_left (by omega), ite_eq_left (by simp; word)]
      congr 1
      word
    · rw [ite_eq_right (by omega), ite_eq_right (by simp; word)]
  · rw [decide_false_of Hb]
    wp_auto
    wp_apply wp_parseUint as %n %ok %Hn
    rw [ite_eq_right (show (b :: rest : Bytes).head? ≠ some 0x2D by simpa using Hb)]
    cases ok with
    | false =>
      wp_auto
      iapply HΦ
      ipureintro
      rw [ite_eq_right (by decide)]
      cases Hm : Bytes.toNat? (b :: rest) with
      | none => rfl
      | some m =>
        have := Hn m Hm
        rw [Option.map_some, small, ite_eq_right (by omega)]
    | true =>
    rw [ite_eq_left rfl] at Hn
    wp_auto
    iapply HΦ
    ipureintro
    rw [Hn, Option.map_some, small]
    by_cases Hsmall : uint.nat n < 2 ^ 63
    · rw [ite_eq_left (by omega), ite_eq_left (by simp; word)]
      congr 1
      word
    · rw [ite_eq_right (by omega), ite_eq_right (by simp; word)]

end github_com.iasakura.wandler.json

end proof

end Perennial
