/-
The Go function `json.Parse` computes `Json.parse` (`Wandler/Json/Read.lean`), which finds exactly the
texts of RFC 8259 that Wandler accepts, and their values (`Json.parse_eq_some`).
-/
module

public import Wandler.Proof.Json.Lists

@[expose] public section

noncomputable section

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

theorem readsValue_of {depth : Nat} (hdepth : depth < 2 ^ 64)
    (ih : ∀ d, depth = d + 1 → ReadsValue GF d) : ReadsValue GF depth := by
  intro s
  wp_start
  wp_auto
  cases s with
  | nil =>
    rw [decide_true_of rfl]
    wp_auto
    iapply HΦ $$ %_ %_ %false
    rw [ite_eq_right (by decide)]
    ipureintro; exact Rfc8259.valueAt_nil _
  | cons b s =>
  rw [decide_false_of (List.cons_ne_nil b s)]
  wp_auto
  by_cases h₁ : b = W8 34
  · subst h₁
    rw [decide_true_of rfl]
    wp_auto
    wp_apply wp_string_len as %Hl
    rw [slice_tail Hl]
    wp_auto
    wp_apply wp_readString as %text %rest %ok %Htext
    have Hvalue : Rfc8259.valueAt depth (W8 34 :: s) = _ := Rfc8259.valueAt_string depth s
    rw [Htext] at Hvalue
    iapply HΦ $$ %_ %_ %_
    cases ok with
    | false => rw [ite_eq_right (by decide)]; ipureintro; exact Hvalue
    | true =>
      rw [ite_eq_left rfl]
      iexists .string text
      simp only [isValue]
      ipureintro; exact ⟨Hvalue, by trivial⟩
  rw [decide_false_of h₁]
  wp_auto
  by_cases h₂ : b = W8 123
  · subst h₂
    rw [decide_true_of rfl]
    wp_auto
    cases depth with
    | zero =>
      rw [decide_true_of (show W64 ((0 : Nat) : Int) = W64 0 from rfl)]
      wp_auto
      iapply HΦ $$ %_ %_ %false
      rw [ite_eq_right (by decide)]
      ipureintro; exact Rfc8259.valueAt_object_zero s
    | succ depth =>
    rw [decide_false_of (by word)]
    wp_auto
    wp_apply wp_string_len as %Hl
    rw [slice_tail Hl]
    wp_auto
    wp_apply wp_skipSpace
    rw [show W64 ((depth + 1 : Nat) : Int) - W64 1 = W64 (depth : Int) by word]
    wp_apply wp_readObject (ih depth rfl) as %v %rest %ok Hv
    have Hvalue : Rfc8259.valueAt (depth + 1) (W8 123 :: s) = _ := Rfc8259.valueAt_object depth s
    iapply HΦ $$ %_ %_ %_
    cases ok with
    | false =>
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      icases Hv with %Hv
      ipureintro; exact Hvalue.trans (congrArg _ Hv)
    | true =>
      rw [ite_eq_left rfl, ite_eq_left rfl]
      icases Hv with ⟨%members, %Hv, #Hv⟩
      obtain ⟨Hmembers, Hnames⟩ := Hv
      iexists .object members
      iframe Hv
      ipureintro
      rw [Hvalue, show Rfc8259.readList (Rfc8259.memberAt depth) 0x7D _ = _ from Hmembers,
        Option.filter_some, ite_eq_left (_root_.decide_eq_true Hnames)]
      rfl
  rw [decide_false_of h₂]
  wp_auto
  by_cases h₃ : b = W8 91
  · subst h₃
    rw [decide_true_of rfl]
    wp_auto
    cases depth with
    | zero =>
      rw [decide_true_of (show W64 ((0 : Nat) : Int) = W64 0 from rfl)]
      wp_auto
      iapply HΦ $$ %_ %_ %false
      rw [ite_eq_right (by decide)]
      ipureintro; exact Rfc8259.valueAt_array_zero s
    | succ depth =>
    rw [decide_false_of (by word)]
    wp_auto
    wp_apply wp_string_len as %Hl
    rw [slice_tail Hl]
    wp_auto
    wp_apply wp_skipSpace
    rw [show W64 ((depth + 1 : Nat) : Int) - W64 1 = W64 (depth : Int) by word]
    wp_apply wp_readArray (ih depth rfl) as %v %rest %ok Hv
    have Hvalue : Rfc8259.valueAt (depth + 1) (W8 91 :: s) = _ := Rfc8259.valueAt_array depth s
    iapply HΦ $$ %_ %_ %_
    cases ok with
    | false =>
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      icases Hv with %Hv
      ipureintro; exact Hvalue.trans (congrArg _ Hv)
    | true =>
      rw [ite_eq_left rfl, ite_eq_left rfl]
      icases Hv with ⟨%elements, %Helements, #Hv⟩
      iexists .array elements
      iframe Hv
      ipureintro; exact Hvalue.trans (congrArg _ Helements)
  rw [decide_false_of h₃]
  wp_auto
  wp_join (v := #(decide (b = W8 45 ∨ Byte.isDigit b = true))) at (if: _ then #true else _) with [b]
  · by_cases h : b = W8 45
    · rw [decide_true_of h, decide_true_of (.inl h)]
      wp_auto
      iframe; ipureintro; rfl
    · rw [decide_false_of h]
      wp_auto
      wp_apply wp_isDigit
      iframe; ipureintro
      cases Byte.isDigit b with
      | true => exact congrArg _ (decide_true_of (.inr rfl)).symm
      | false => exact congrArg _ (decide_false_of fun h' => h'.elim h nofun).symm
  by_cases h₄ : b = W8 45 ∨ Byte.isDigit b = true
  · rw [decide_true_of h₄]
    wp_auto
    wp_apply wp_readNumber as %text %rest %ok %Htext
    have Hvalue := Rfc8259.valueAt_number depth h₄ s
    rw [Htext] at Hvalue
    iapply HΦ $$ %_ %_ %_
    cases ok with
    | false => rw [ite_eq_right (by decide)]; ipureintro; exact Hvalue
    | true =>
      rw [ite_eq_left rfl]
      iexists .number text
      simp only [isValue]
      ipureintro; exact ⟨Hvalue, by trivial⟩
  rw [decide_false_of h₄]
  wp_auto
  have Hvalue : Rfc8259.valueAt depth (b :: s) =
      (if b = W8 116 then Rfc8259.readLiteral go!"true" .true (b :: s)
      else if b = W8 102 then Rfc8259.readLiteral go!"false" .false (b :: s)
      else Rfc8259.readLiteral go!"null" .null (b :: s)).map fun (tree, rest) => (tree.toJson, rest) :=
    Rfc8259.valueAt_literal depth s h₁ h₂ h₃ h₄
  by_cases h₅ : b = W8 116
  · rw [decide_true_of h₅]
    wp_auto
    wp_apply wp_cutPrefix as %rest %ok %Hrest
    rw [ite_eq_left h₅, readLiteral_of_cutPrefix _ Hrest] at Hvalue
    wp_apply wp_skipSpace
    iapply HΦ $$ %_ %_ %_
    cases ok with
    | false => rw [ite_eq_right (by decide)]; ipureintro; exact Hvalue
    | true =>
      rw [ite_eq_left rfl]
      iexists .bool true
      simp only [isValue]
      ipureintro; exact ⟨Hvalue, by trivial⟩
  rw [decide_false_of h₅]
  rw [ite_eq_right h₅] at Hvalue
  wp_auto
  by_cases h₆ : b = W8 102
  · rw [decide_true_of h₆]
    wp_auto
    wp_apply wp_cutPrefix as %rest %ok %Hrest
    rw [ite_eq_left h₆, readLiteral_of_cutPrefix _ Hrest] at Hvalue
    wp_apply wp_skipSpace
    iapply HΦ $$ %_ %_ %_
    cases ok with
    | false => rw [ite_eq_right (by decide)]; ipureintro; exact Hvalue
    | true =>
      rw [ite_eq_left rfl]
      iexists .bool false
      simp only [isValue]
      ipureintro; exact ⟨Hvalue, by trivial⟩
  rw [decide_false_of h₆]
  rw [ite_eq_right h₆] at Hvalue
  wp_auto
  wp_apply wp_cutPrefix as %rest %ok %Hrest
  rw [readLiteral_of_cutPrefix _ Hrest] at Hvalue
  wp_apply wp_skipSpace
  iapply HΦ $$ %_ %_ %_
  cases ok with
  | false => rw [ite_eq_right (by decide)]; ipureintro; exact Hvalue
  | true =>
    rw [ite_eq_left rfl]
    iexists .null
    simp only [isValue]
    ipureintro; exact ⟨Hvalue, by trivial⟩

theorem readsValue (depth : Nat) (h : depth < 2 ^ 64) : ReadsValue GF depth := by
  induction depth with
  | zero => exact readsValue_of h nofun
  | succ depth ih =>
    refine readsValue_of h fun d e => ?_
    obtain rfl : depth = d := by omega
    exact ih (by omega)

/-- `json.Parse` accepts the texts that `Json.parse` accepts, and returns their values. -/
theorem wp_Parse (text : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! Parse)) (Val #text))
    {{ (v : Value) (ok : Bool), RET (PairV #v #ok);
        match Wandler.Json.parse 128 text with
        | some json => ⌜ok = true⌝ ∗ isValue v json
        | none => ⌜ok = false⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_skipSpace
  wp_apply readsValue 128 (by decide) (Rfc8259.skipSpace text) as %v %rest %ok Hv
  have Hparse := Wandler.Json.parse_eq 128 text
  cases ok with
  | false =>
    rw [ite_eq_right (by decide)]
    icases Hv with %Hv
    rw [Hv] at Hparse
    wp_auto
    iapply HΦ $$ %_ %_
    rw [Hparse]
    ipureintro; rfl
  | true =>
    rw [ite_eq_left rfl]
    icases Hv with ⟨%json, %Hv, #Hv⟩
    rw [Hv] at Hparse
    wp_auto
    iapply HΦ $$ %_ %_
    rw [Hparse]
    cases rest with
    | nil =>
      dsimp only
      iframe Hv
      ipureintro; rfl
    | cons b rest =>
      ipureintro
      exact _root_.decide_eq_false (List.cons_ne_nil b rest)

end github_com.iasakura.wandler.json

end proof

end Perennial
