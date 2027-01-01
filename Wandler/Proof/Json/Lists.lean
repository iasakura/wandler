/-
The Go functions that read numbers, arrays and objects compute those of `Wandler/Json/Read.lean`.
The last two are for a function `readValue` that reads the values in them (`ReadsValue`).
-/
module

public import Wandler.Json.ValueSteps
public import Wandler.Proof.Json.Distinct
public import Wandler.Proof.Json.Read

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

/-! ## Numbers and literals -/

theorem wp_startsWith (s : GoString) (b : w8) :
    {{ (True : IProp GF) }} (App (App (Val (@! startsWith)) (Val #s)) (Val #b))
    {{ RET #(decide (s.head? = some b)); (True : IProp GF) }} := by
  wp_start
  generalize Hr : decide (s.head? = some b) = r
  wp_auto
  cases s with
  | nil =>
    rw [decide_true_of rfl]
    wp_auto
    subst Hr
    rw [decide_false_of (by simp)]
    iapply HΦ; itrivial
  | cons c s =>
    rw [decide_false_of (List.cons_ne_nil c s)]
    wp_auto
    have Hr : decide (c = b) = r := by rw [← Hr]; simp
    subst Hr
    iapply HΦ; itrivial

/-- The result of the Go functions that skip a part of a number. -/
theorem wp_skipDigits (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! skipDigits)) (Val #s))
    {{ (rest : GoString) (ok : Bool), RET (PairV #rest #ok);
        ⌜Rfc8259.skipDigits s = if ok then some rest else none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_string_len as %Hl
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hs" ∷ ⌜s = pre ++ post⌝ ∗ "%Hpre" ∷ ⌜pre.all Byte.isDigit⌝ : IProp GF) $$ [i]
  · iexists [], s
    iframe i
    ipureintro; simp
  wp_for HI
  subst Hs
  wp_join (v := #(post.head?.any Byte.isDigit)) at (if: _ then _ else #false) with [i s n]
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
      wp_apply wp_isDigit
      iframe; ipureintro; rfl
  have Hskip : Rfc8259.skipDigits (pre ++ post) =
      if (pre ++ post).head?.any Byte.isDigit then some (post.dropWhile Byte.isDigit) else none := by
    rw [Rfc8259.skipDigits, List.dropWhile_append_of_pos (by simpa using Hpre)]
  cases Hdigit : post.head?.any Byte.isDigit with
  | true =>
    obtain ⟨b, post, rfl⟩ : ∃ b rest, post = b :: rest := by
      cases post with
      | nil => cases Hdigit
      | cons b post => exact ⟨b, post, rfl⟩
    rw [loop_true]
    wp_auto
    rw [next_index pre b]
    wp_for_post
    iframe
    iexists pre ++ [b], post
    iframe
    ipureintro
    refine ⟨by simp, by rw [List.all_append, Hpre]; simpa using Hdigit⟩
  | false =>
    rw [loop_false]
    wp_auto
    wp_apply wp_string_len as -
    rw [slice_from Hl]
    wp_auto
    have Hpost : post.dropWhile Byte.isDigit = post := by
      cases post with
      | nil => rfl
      | cons b post => rw [List.dropWhile_cons, ite_eq_right (by simpa using Hdigit)]
    rw [Hpost] at Hskip
    cases pre with
    | nil =>
      rw [decide_true_of (show W64 (([] : GoString).length : Int) = W64 0 from rfl)]
      iapply HΦ $$ %_ %_
      ipureintro
      rw [Hskip, ite_eq_right (by simpa using Hdigit)]; rfl
    | cons b pre =>
      rw [decide_false_of (by simp only [List.length_append, List.length_cons] at Hl ⊢; clear Hskip; word)]
      iapply HΦ $$ %_ %_
      ipureintro
      simp only [List.all_cons, Bool.and_eq_true] at Hpre
      rw [Hskip, ite_eq_left (by simpa using Hpre.1)]; rfl

theorem wp_skipInt (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! skipInt)) (Val #s))
    {{ (rest : GoString) (ok : Bool), RET (PairV #rest #ok);
        ⌜Rfc8259.skipInt s = if ok then some rest else none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_startsWith
  by_cases h : s.head? = some (W8 48)
  · obtain ⟨s, rfl⟩ := List.head?_eq_some_iff.1 h
    rw [decide_true_of h]
    wp_auto
    wp_apply wp_string_len as %Hl
    rw [slice_tail Hl]
    wp_auto
    iapply HΦ $$ %_ %true
    ipureintro; rfl
  · rw [decide_false_of h]
    wp_auto
    wp_apply wp_skipDigits as %rest %ok %Hrest
    iapply HΦ $$ %_ %_
    ipureintro
    rw [Rfc8259.skipInt]
    exact (ite_eq_right h).trans Hrest

theorem wp_skipFrac (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! skipFrac)) (Val #s))
    {{ (rest : GoString) (ok : Bool), RET (PairV #rest #ok);
        ⌜Rfc8259.skipFrac s = if ok then some rest else none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_startsWith
  by_cases h : s.head? = some (W8 46)
  · obtain ⟨s, rfl⟩ := List.head?_eq_some_iff.1 h
    rw [decide_true_of h]
    wp_auto
    wp_apply wp_string_len as %Hl
    rw [slice_tail Hl]
    wp_auto
    wp_apply wp_skipDigits as %rest %ok %Hrest
    iapply HΦ $$ %_ %_
    ipureintro; exact Hrest
  · rw [decide_false_of h]
    wp_auto
    iapply HΦ $$ %_ %true
    ipureintro
    rw [Rfc8259.skipFrac]
    exact ite_eq_right h

theorem wp_skipExp (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! skipExp)) (Val #s))
    {{ (rest : GoString) (ok : Bool), RET (PairV #rest #ok);
        ⌜Rfc8259.skipExp s = if ok then some rest else none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_startsWith
  wp_join (v := #(!decide (s.head? = some (W8 101) ∨ s.head? = some (W8 69)))) at
    (if: _ then _ else #false) with [s]
  · by_cases h : s.head? = some (W8 101)
    · rw [decide_true_of h, decide_true_of (.inl h)]
      wp_auto
      iframe; ipureintro; rfl
    · rw [decide_false_of h]
      wp_auto
      wp_apply wp_startsWith
      iframe; ipureintro
      exact congrArg (fun b => (#(!b) : val))
        (decide_eq_decide.2 ⟨.inr, fun h' => h'.resolve_left h⟩)
  by_cases h : s.head? = some (W8 101) ∨ s.head? = some (W8 69)
  rotate_left
  · rw [decide_false_of h]
    wp_auto
    iapply HΦ $$ %_ %true
    ipureintro
    rw [Rfc8259.skipExp]
    exact ite_eq_right h
  rw [decide_true_of h]
  wp_auto
  have hexp : Rfc8259.skipExp s = Rfc8259.skipDigits (Rfc8259.skipSign s.tail) := ite_eq_left h
  rw [hexp]
  obtain ⟨b, s, rfl⟩ : ∃ b rest, s = b :: rest := by
    cases s with
    | nil => simp at h
    | cons b s => exact ⟨b, s, rfl⟩
  rw [List.tail_cons]
  wp_apply wp_string_len as %Hl
  rw [slice_tail Hl]
  wp_auto
  wp_apply wp_startsWith
  wp_join (v := #(decide (s.head? = some (W8 43) ∨ s.head? = some (W8 45)))) at
    (if: _ then #true else _) with [s]
  · by_cases h : s.head? = some (W8 43)
    · rw [decide_true_of h, decide_true_of (.inl h)]
      wp_auto
      iframe; ipureintro; rfl
    · rw [decide_false_of h]
      wp_auto
      wp_apply wp_startsWith
      iframe; ipureintro
      exact congrArg _ (decide_eq_decide.2 ⟨.inr, fun h' => h'.resolve_left h⟩)
  wp_join iprop("s" ∷ s_ptr ↦ Rfc8259.skipSign s) with [s] as s
  · rw [show Rfc8259.skipSign s = s.tail from ite_eq_left ‹_›]
    obtain ⟨b, s, rfl⟩ : ∃ b rest, s = b :: rest := by
      cases s with
      | nil => simp_all
      | cons b s => exact ⟨b, s, rfl⟩
    wp_apply wp_string_len as %Hl
    rw [slice_tail Hl]
    wp_auto
    wp_join_done
  · rw [show Rfc8259.skipSign s = s from ite_eq_right ‹_›]
    iframe
  wp_apply wp_skipDigits as %rest %ok %Hrest
  iapply HΦ $$ %_ %_
  ipureintro; exact Hrest

theorem wp_readNumber (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! readNumber)) (Val #s))
    {{ (text rest : GoString) (ok : Bool), RET (PairV (PairV #text #rest) #ok);
        ⌜Rfc8259.readNumber s = if ok then some (text, rest) else none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_startsWith
  wp_join iprop("rest" ∷ rest_ptr ↦ Rfc8259.skipMinus s ∗ "s" ∷ s_ptr ↦ s) with [rest s] as ⟨rest, s⟩
  · rw [show Rfc8259.skipMinus s = s.tail from ite_eq_left ‹_›]
    obtain ⟨s, rfl⟩ := List.head?_eq_some_iff.1 ‹_›
    wp_apply wp_string_len as %Hl
    rw [slice_tail Hl]
    wp_auto
    wp_join_done
  · rw [show Rfc8259.skipMinus s = s from ite_eq_right ‹_›]
    iframe
  have Hnumber : Rfc8259.readNumber s = ((((Rfc8259.skipInt (Rfc8259.skipMinus s)).bind
    Rfc8259.skipFrac).bind Rfc8259.skipExp).map fun rest =>
      (s.take (s.length - rest.length), Rfc8259.skipSpace rest)) := rfl
  wp_apply wp_skipInt as %r₁ %ok₁ %H₁
  rw [H₁] at Hnumber
  cases ok₁ with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro; exact Hnumber
  | true =>
  wp_auto
  wp_apply wp_skipFrac as %r₂ %ok₂ %H₂
  rw [ite_eq_left rfl, Option.bind_some, H₂] at Hnumber
  cases ok₂ with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro; exact Hnumber
  | true =>
  wp_auto
  wp_apply wp_skipExp as %r₃ %ok₃ %H₃
  rw [ite_eq_left rfl, Option.bind_some, H₃] at Hnumber
  cases ok₃ with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro; exact Hnumber
  | true =>
  wp_auto
  wp_apply wp_string_len as %Hl
  wp_apply wp_string_len as %Hr
  have Hlen : r₃.length ≤ s.length := by
    obtain ⟨text, -, h⟩ := Rfc8259.skipNumber_eq_some (s := s) (rest := r₃)
      (by rw [Rfc8259.skipNumber, H₁, ite_eq_left rfl, Option.bind_some, H₂, ite_eq_left rfl,
        Option.bind_some, H₃]; rfl)
    rw [h, List.length_append]; omega
  have Hsub : W64 (s.length : Int) - W64 (r₃.length : Int) =
      W64 ((s.length - r₃.length : Nat) : Int) := by
    clear Hnumber H₁ H₂ H₃; word
  rw [Hsub, ite_eq_left (by clear Hnumber H₁ H₂ H₃ Hsub; word), List.drop_zero, Nat.sub_zero,
    show sint.nat (W64 ((s.length - r₃.length : Nat) : Int)) = s.length - r₃.length by
      clear Hnumber H₁ H₂ H₃ Hsub; word]
  wp_auto
  wp_apply wp_skipSpace
  iapply HΦ $$ %_ %_ %true
  ipureintro; exact Hnumber

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
/-- `cutPrefix` and `skipSpace` read a literal. -/
theorem readLiteral_of_cutPrefix {literal s rest : GoString} {ok : Bool} (value : Rfc8259.Value)
    (h : if ok then s = literal ++ rest else ¬ literal <+: s) :
    Rfc8259.readLiteral literal value s =
      if ok then some (value, Rfc8259.skipSpace rest) else none := by
  cases ok with
  | false => exact ite_eq_right h
  | true =>
    replace h : s = literal ++ rest := h
    subst h
    exact Rfc8259.readLiteral_append literal rest value

/-! ## Values -/

omit package_sem in
theorem areElements_snoc {vs : List Value} {elements : List Json} (v : Value) (element : Json) :
    areElements vs elements ∗ isValue v element ⊢
      (areElements (vs ++ [v]) (elements ++ [element]) : IProp GF) := by
  induction elements generalizing vs with
  | nil =>
    rw [areElements]
    iintro ⟨%h, #H⟩
    subst h
    simp only [List.nil_append, areElements]
    iexists v, []
    iframe H
    ipureintro; exact ⟨rfl, rfl⟩
  | cons first elements ih =>
    rw [areElements]
    iintro ⟨⟨%w, %rest, %h, #Hw, #Hrest⟩, #H⟩
    subst h
    rw [List.cons_append, List.cons_append, areElements]
    iexists w, rest ++ [v]
    iframe Hw
    isplitr
    · ipureintro; rfl
    iapply ih
    iframe Hrest H

omit package_sem in
theorem areMembers_snoc {vs : List Member} {members : List (Bytes × Json)} (name : Bytes) (v : Value)
    (value : Json) :
    areMembers vs members ∗ isValue v value ⊢
      (areMembers (vs ++ [Member.mk name v]) (members ++ [(name, value)]) : IProp GF) := by
  induction members generalizing vs with
  | nil =>
    rw [areMembers]
    iintro ⟨%h, #H⟩
    subst h
    simp only [List.nil_append, areMembers]
    iexists v, []
    iframe H
    ipureintro; exact ⟨rfl, rfl⟩
  | cons first members ih =>
    obtain ⟨first, firstValue⟩ := first
    rw [areMembers]
    iintro ⟨⟨%w, %rest, %h, #Hw, #Hrest⟩, #H⟩
    subst h
    rw [List.cons_append, List.cons_append, areMembers]
    iexists w, rest ++ [Member.mk name v]
    iframe Hw
    isplitr
    · ipureintro; rfl
    iapply ih
    iframe Hrest H

variable (GF) in
/-- `readValue(s, depth)` reads the value at the start of `s`, for each `s`. -/
def ReadsValue (depth : Nat) : Prop :=
  ∀ s : GoString,
    {{ (True : IProp GF) }} (App (App (Val (@! readValue)) (Val #s)) (Val #(W64 (depth : Int))))
    {{ (v : Value) (rest : GoString) (ok : Bool), RET (PairV (PairV #v #rest) #ok);
        if ok then ∃ json, ⌜Rfc8259.valueAt depth s = some (json, rest)⌝ ∗ isValue v json
        else ⌜Rfc8259.valueAt depth s = none⌝ }}

theorem wp_readArray {depth : Nat} (ih : ReadsValue GF depth) (s : GoString) :
    {{ (True : IProp GF) }}
      (App (App (Val (@! readArray)) (Val #s)) (Val #(W64 (depth : Int))))
    {{ (v : Value) (rest : GoString) (ok : Bool), RET (PairV (PairV #v #rest) #ok);
        if ok then ∃ elements, ⌜Rfc8259.readList (Rfc8259.valueAt depth) (W8 93) s =
          some (elements, rest)⌝ ∗ isValue v (.array elements)
        else ⌜Rfc8259.readList (Rfc8259.valueAt depth) (W8 93) s = none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_startsWith
  by_cases h : s.head? = some (W8 93)
  · obtain ⟨s, rfl⟩ := List.head?_eq_some_iff.1 h
    rw [decide_true_of h]
    wp_auto
    ihave Hnil : (slice.nil ↦* ([] : List Value) : IProp GF) $$ []
    · iapply ownSlice_nil
    wp_apply wp_Array _ _ [] [] $$ [Hnil] as %v #Hv
    · iframe
      rw [areElements]
      ipureintro; rfl
    wp_apply wp_string_len as %Hl
    rw [slice_tail Hl]
    wp_auto
    wp_apply wp_skipSpace
    iapply HΦ $$ %_ %_ %true
    rw [ite_eq_left rfl]
    iexists []
    iframe Hv
    ipureintro
    rw [Rfc8259.readList]; exact ite_eq_left h
  rw [decide_false_of h]
  wp_auto
  ihave Hnil : (slice.nil ↦* ([] : List Value) : IProp GF) $$ []
  · iapply ownSlice_nil
  ihave Hcap : (ownSliceCap Value slice.nil (DFrac.own 1) : IProp GF) $$ []
  · iapply ownSliceCap_empty _ rfl (by decide)
  ihave HI : (∃ (cur : GoString) (sl : GoSlice) (vs : List Value) (done : List Json),
      "s" ∷ s_ptr ↦ cur ∗ "elements" ∷ elements_ptr ↦ sl ∗ "Hsl" ∷ sl ↦* vs ∗
      "Hcap" ∷ ownSliceCap Value sl (DFrac.own 1) ∗ "#Hvs" ∷ areElements vs done ∗
      "%Hread" ∷ ⌜Rfc8259.readList (Rfc8259.valueAt depth) (W8 93) s =
        (Rfc8259.itemsAt (Rfc8259.valueAt depth) (W8 93) cur).map fun (items, rest) =>
          (done ++ items, rest)⌝ : IProp GF) $$ [s elements Hnil Hcap]
  · iexists s, slice.nil, [], []
    iframe
    rw [areElements]
    isplitr
    · ipureintro; rfl
    ipureintro
    exact Rfc8259.readList_items h
  wp_for HI
  wp_apply ih cur as %v %rest %ok Hv
  cases ok with
  | false =>
    rw [ite_eq_right (by decide)]
    icases Hv with %Hv
    wp_auto
    wp_for_post
    iapply HΦ $$ %_ %_ %false
    rw [ite_eq_right (by decide)]
    ipureintro
    rw [Hread, Rfc8259.itemsAt_none Hv]; rfl
  | true =>
  rw [ite_eq_left rfl]
  icases Hv with ⟨%element, %Hv, #Hv⟩
  wp_auto
  cases rest with
  | nil =>
    rw [decide_true_of rfl]
    wp_auto
    wp_for_post
    iapply HΦ $$ %_ %_ %false
    rw [ite_eq_right (by decide)]
    ipureintro
    rw [Hread, Rfc8259.itemsAt_end Hv]; rfl
  | cons b rest =>
  rw [decide_false_of (List.cons_ne_nil b rest)]
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %one ⟨Hone, -⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hsl $Hcap $Hone] as %sl' ⟨Hsl, Hcap, -⟩
  wp_apply wp_string_len as %Hl
  rw [slice_tail Hl]
  wp_auto
  wp_apply wp_skipSpace
  ihave #Hvs' := areElements_snoc v element $$ [$Hvs $Hv]
  by_cases hclose : b = W8 93
  · subst hclose
    rw [decide_true_of rfl]
    wp_auto
    wp_apply wp_Array _ _ _ _ $$ [$Hsl $Hvs'] as %v' #Hv'
    wp_for_post
    iapply HΦ $$ %_ %_ %true
    rw [ite_eq_left rfl]
    iexists done ++ [element]
    iframe Hv'
    ipureintro
    rw [Hread, Rfc8259.itemsAt_close Hv]; rfl
  rw [decide_false_of hclose]
  wp_auto
  by_cases hcomma : b = W8 44
  rotate_left
  · rw [decide_false_of hcomma]
    wp_auto
    wp_for_post
    iapply HΦ $$ %_ %_ %false
    rw [ite_eq_right (by decide)]
    ipureintro
    rw [Hread, Rfc8259.itemsAt_other Hv hclose hcomma]; rfl
  subst hcomma
  rw [decide_true_of rfl]
  wp_auto
  wp_for_post
  iframe
  iexists Rfc8259.skipSpace rest, sl', vs ++ [v], done ++ [element]
  iframe
  iframe Hvs'
  ipureintro
  rw [Hread, Rfc8259.itemsAt_comma (Rfc8259.valueAt_shrinks depth) (by decide) Hv, Option.map_map]
  congr 1
  funext ⟨items, rest⟩
  simp

theorem wp_readMember {depth : Nat} (ih : ReadsValue GF depth) (s : GoString) :
    {{ (True : IProp GF) }}
      (App (App (Val (@! readMember)) (Val #s)) (Val #(W64 (depth : Int))))
    {{ (member : Member) (rest : GoString) (ok : Bool), RET (PairV (PairV #member #rest) #ok);
        if ok then ∃ (name : Bytes) (v : Value) (value : Json), ⌜member = Member.mk name v ∧
          Rfc8259.memberAt depth s = some ((name, value), rest)⌝ ∗ isValue v value
        else ⌜Rfc8259.memberAt depth s = none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_startsWith
  by_cases h : s.head? = some (W8 34)
  rotate_left
  · rw [decide_false_of h]
    wp_auto
    iapply HΦ $$ %_ %_ %false
    rw [ite_eq_right (by decide)]
    ipureintro; exact Rfc8259.memberAt_other h
  rw [decide_true_of h]
  obtain ⟨s, rfl⟩ := List.head?_eq_some_iff.1 h
  wp_auto
  wp_apply wp_string_len as %Hl
  rw [slice_tail Hl]
  wp_auto
  wp_apply wp_readString as %name %rest %ok %Hname
  cases ok with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %_ %false
    rw [ite_eq_right (by decide)]
    ipureintro; exact Rfc8259.memberAt_none Hname
  | true =>
  wp_auto
  wp_apply wp_startsWith
  by_cases hcolon : rest.head? = some (W8 58)
  rotate_left
  · rw [decide_false_of hcolon]
    wp_auto
    iapply HΦ $$ %_ %_ %false
    rw [ite_eq_right (by decide)]
    ipureintro; exact Rfc8259.memberAt_no_colon Hname hcolon
  rw [decide_true_of hcolon]
  obtain ⟨rest, rfl⟩ := List.head?_eq_some_iff.1 hcolon
  wp_auto
  wp_apply wp_string_len as %Hl
  rw [slice_tail Hl]
  wp_auto
  wp_apply wp_skipSpace
  wp_apply ih (Rfc8259.skipSpace rest) as %v %rest' %ok Hv
  have Hmember : Rfc8259.memberAt depth (W8 34 :: s) = _ := Rfc8259.memberAt_colon Hname
  cases ok with
  | false =>
    rw [ite_eq_right (by decide)]
    icases Hv with %Hv
    iapply HΦ $$ %_ %_ %false
    rw [ite_eq_right (by decide)]
    ipureintro
    rw [Hmember, Hv]; rfl
  | true =>
    rw [ite_eq_left rfl]
    icases Hv with ⟨%value, %Hv, #Hv⟩
    iapply HΦ $$ %_ %_ %true
    rw [ite_eq_left rfl]
    iexists name, v, value
    iframe Hv
    ipureintro
    exact ⟨rfl, by rw [Hmember, Hv]; rfl⟩

theorem wp_readObject {depth : Nat} (ih : ReadsValue GF depth) (s : GoString) :
    {{ (True : IProp GF) }}
      (App (App (Val (@! readObject)) (Val #s)) (Val #(W64 (depth : Int))))
    {{ (v : Value) (rest : GoString) (ok : Bool), RET (PairV (PairV #v #rest) #ok);
        if ok then ∃ members, ⌜Rfc8259.readList (Rfc8259.memberAt depth) (W8 125) s =
          some (members, rest) ∧ (members.map (·.1)).Nodup⌝ ∗ isValue v (.object members)
        else ⌜(Rfc8259.readList (Rfc8259.memberAt depth) (W8 125) s).filter
          (fun (members, _) => decide (members.map (·.1)).Nodup) = none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_startsWith
  by_cases h : s.head? = some (W8 125)
  · obtain ⟨s, rfl⟩ := List.head?_eq_some_iff.1 h
    rw [decide_true_of h]
    wp_auto
    ihave Hnil : (slice.nil ↦* ([] : List Member) : IProp GF) $$ []
    · iapply ownSlice_nil
    wp_apply wp_Object _ _ [] [] $$ [Hnil] as %v #Hv
    · iframe
      rw [areMembers]
      ipureintro; rfl
    wp_apply wp_string_len as %Hl
    rw [slice_tail Hl]
    wp_auto
    wp_apply wp_skipSpace
    iapply HΦ $$ %_ %_ %true
    rw [ite_eq_left rfl]
    iexists []
    iframe Hv
    ipureintro
    refine ⟨?_, List.nodup_nil⟩
    rw [Rfc8259.readList]; exact ite_eq_left h
  rw [decide_false_of h]
  wp_auto
  ihave Hnil : (slice.nil ↦* ([] : List Member) : IProp GF) $$ []
  · iapply ownSlice_nil
  ihave Hcap : (ownSliceCap Member slice.nil (DFrac.own 1) : IProp GF) $$ []
  · iapply ownSliceCap_empty _ rfl (by decide)
  ihave HI : (∃ (cur : GoString) (sl : GoSlice) (vs : List Member) (done : List (Bytes × Json)),
      "s" ∷ s_ptr ↦ cur ∗ "members" ∷ members_ptr ↦ sl ∗ "Hsl" ∷ sl ↦* vs ∗
      "Hcap" ∷ ownSliceCap Member sl (DFrac.own 1) ∗ "#Hvs" ∷ areMembers vs done ∗
      "%Hread" ∷ ⌜Rfc8259.readList (Rfc8259.memberAt depth) (W8 125) s =
        (Rfc8259.itemsAt (Rfc8259.memberAt depth) (W8 125) cur).map fun (items, rest) =>
          (done ++ items, rest)⌝ : IProp GF) $$ [s members Hnil Hcap]
  · iexists s, slice.nil, [], []
    iframe
    rw [areMembers]
    isplitr
    · ipureintro; rfl
    ipureintro
    exact Rfc8259.readList_items h
  wp_for HI
  wp_apply wp_readMember ih cur as %m %rest %ok Hm
  cases ok with
  | false =>
    rw [ite_eq_right (by decide)]
    icases Hm with %Hm
    wp_auto
    wp_for_post
    iapply HΦ $$ %_ %_ %false
    rw [ite_eq_right (by decide)]
    ipureintro
    rw [Hread, Rfc8259.itemsAt_none Hm]; rfl
  | true =>
  rw [ite_eq_left rfl]
  icases Hm with ⟨%name, %v, %value, %Hm, #Hv⟩
  obtain ⟨rfl, Hm⟩ := Hm
  wp_auto
  cases rest with
  | nil =>
    rw [decide_true_of rfl]
    wp_auto
    wp_for_post
    iapply HΦ $$ %_ %_ %false
    rw [ite_eq_right (by decide)]
    ipureintro
    rw [Hread, Rfc8259.itemsAt_end Hm]; rfl
  | cons b rest =>
  rw [decide_false_of (List.cons_ne_nil b rest)]
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %one ⟨Hone, -⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hsl $Hcap $Hone] as %sl' ⟨Hsl, Hcap, -⟩
  wp_apply wp_string_len as %Hl
  rw [slice_tail Hl]
  wp_auto
  wp_apply wp_skipSpace
  ihave #Hvs' := areMembers_snoc name v value $$ [$Hvs $Hv]
  by_cases hclose : b = W8 125
  · subst hclose
    rw [decide_true_of rfl]
    wp_auto
    ipersist Hsl
    wp_apply wp_Object _ _ _ _ $$ [$Hsl $Hvs'] as %v' #Hv'
    wp_apply wp_distinct $$ Hsl
    ihave %Hnames := areMembers_names $$ Hvs'
    rw [Hnames]
    wp_for_post
    have Hresult := Hread.trans (congrArg (Option.map _) (Rfc8259.itemsAt_close Hm))
    iapply HΦ $$ %_ %_ %_
    by_cases hnodup : ((done ++ [(name, value)]).map (·.1)).Nodup
    · rw [ite_eq_left (_root_.decide_eq_true hnodup)]
      iexists done ++ [(name, value)]
      iframe Hv'
      ipureintro
      exact ⟨Hresult, hnodup⟩
    · rw [ite_eq_right (by rw [_root_.decide_eq_false hnodup]; decide)]
      ipureintro
      rw [Hresult]
      exact ite_eq_right (by simpa using hnodup)
  rw [decide_false_of hclose]
  wp_auto
  by_cases hcomma : b = W8 44
  rotate_left
  · rw [decide_false_of hcomma]
    wp_auto
    wp_for_post
    iapply HΦ $$ %_ %_ %false
    rw [ite_eq_right (by decide)]
    ipureintro
    rw [Hread, Rfc8259.itemsAt_other Hm hclose hcomma]; rfl
  subst hcomma
  rw [decide_true_of rfl]
  wp_auto
  wp_for_post
  iframe
  iexists Rfc8259.skipSpace rest, sl', vs ++ [Member.mk name v], done ++ [(name, value)]
  iframe
  iframe Hvs'
  ipureintro
  rw [Hread, Rfc8259.itemsAt_comma (Rfc8259.memberAt_shrinks depth) (by decide) Hm, Option.map_map]
  congr 1
  funext ⟨items, rest⟩
  simp

end github_com.iasakura.wandler.json

end proof

end Perennial
