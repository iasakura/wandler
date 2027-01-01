/-
The Go code of `mux.go` does what `Wandler/Http/Routes.lean` says.
-/
module

public import Wandler.Http.RoutesFacts
public import Wandler.Http.UrlFacts
public import Wandler.Proof.Url
public import Wandler.Proof.Writer

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Wandler

section pure
open Perennial
variable [GooseExts]

/-- A segment of a pattern, as the Go code has it. -/
def PatternSegment.toGo : PatternSegment → github_com.iasakura.wandler.patternSegment
  | .constant text => ⟨false, text⟩
  | .named name => ⟨true, name⟩

end pure

theorem cutByte_eq_some {sep : Byte} {bs before after : Bytes}
    (h : cutByte sep bs = some (before, after)) : bs = before ++ sep :: after ∧ sep ∉ before := by
  induction bs generalizing before with
  | nil => cases h
  | cons b bs ih =>
    rw [cutByte] at h
    split at h
    · next hb => cases h; exact ⟨by rw [hb]; rfl, List.not_mem_nil⟩
    · next hb =>
      obtain ⟨⟨before', after'⟩, h', heq⟩ := Option.map_eq_some_iff.1 h
      cases heq
      obtain ⟨rfl, hmem⟩ := ih h'
      exact ⟨rfl, fun hm => (List.mem_cons.1 hm).elim (fun h => hb h.symm) hmem⟩

/-- `parse` as the Go code computes it. -/
theorem PatternSegment.parse_eq (text : Bytes) : PatternSegment.parse text =
    match cutByte Byte.openingBrace text with
    | none => if Byte.closingBrace ∈ text then none else some (.constant text)
    | some (before, inside) =>
      match cutByte Byte.closingBrace inside with
      | none => none
      | some (name, after) =>
        if before = [] ∧ after = [] ∧ name ≠ [] ∧ Byte.openingBrace ∉ name then some (.named name)
        else none := by
  rw [PatternSegment.parse]
  cases hopen : cutByte Byte.openingBrace text with
  | none =>
    have hno := cutByte_eq_none.1 hopen
    simp only
    by_cases hclose : Byte.closingBrace ∈ text
    · rw [ite_eq_right (fun h => h.2 hclose), ite_eq_left hclose, ite_eq_right]
      intro h
      exact hno (by rw [h.1]; simp)
    · rw [ite_eq_left ⟨hno, hclose⟩, ite_eq_right hclose]
  | some pair =>
    obtain ⟨before, inside⟩ := pair
    obtain ⟨rfl, hbefore⟩ := cutByte_eq_some hopen
    rw [ite_eq_right (fun h => h.1 (by simp))]
    -- What is read is the only way to write the text as a name in braces.
    have written {name : Bytes} (h : before ++ Byte.openingBrace :: inside =
        [Byte.openingBrace] ++ name ++ [Byte.closingBrace]) :
        before = [] ∧ inside = name ++ [Byte.closingBrace] := by
      cases before with
      | nil => exact ⟨rfl, (List.cons.inj h).2⟩
      | cons b before =>
        exact absurd ((List.cons.inj h).1 ▸ List.mem_cons_self) hbefore
    simp only
    split
    · next h =>
      obtain ⟨h, hne, hopening, hclosing⟩ := h
      obtain ⟨rfl, hinside⟩ := written h
      generalize List.dropLast _ = name at *
      rw [hinside, cutByte_append [] hclosing]
      exact (ite_eq_left ⟨rfl, rfl, hne, hopening⟩).symm
    · next h =>
      cases hcut : cutByte Byte.closingBrace inside with
      | none => rfl
      | some pair =>
        obtain ⟨name, after⟩ := pair
        obtain ⟨rfl, hclosing⟩ := cutByte_eq_some hcut
        refine (ite_eq_right ?_).symm
        rintro ⟨rfl, rfl, hne, hopening⟩
        have hname : (List.drop 1 ([] ++ Byte.openingBrace :: (name ++ [Byte.closingBrace]))).dropLast =
          name := by simp
        rw [hname] at h
        exact h ⟨rfl, hne, hopening, hclosing⟩

/-- The loops of `matchesPath`, `within` and `overlap` go through two lists at the same time. `left` and
`right` are what is left of them after `n` steps. -/
structure Lockstep {A B : Type} (xs : List A) (ys : List B) (n : Nat) (left : List A) (right : List B) :
    Prop where
  left_eq : xs.drop n = left
  right_eq : ys.drop n = right
  bound : n ≤ xs.length

theorem Lockstep.next {A B : Type} {xs : List A} {ys : List B} {n : Nat} {a : A} {b : B}
    {left : List A} {right : List B} (h : Lockstep xs ys n (a :: left) (b :: right)) :
    xs[n]? = some a ∧ ys[n]? = some b ∧ n < xs.length ∧ n < ys.length ∧
      Lockstep xs ys (n + 1) left right := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg List.head? h1; simpa [List.head?_drop] using this
  · have := congrArg List.head? h2; simpa [List.head?_drop] using this
  · have := congrArg List.length h1; simp only [List.length_drop, List.length_cons] at this; omega
  · have := congrArg List.length h2; simp only [List.length_drop, List.length_cons] at this; omega
  · rw [← List.drop_drop, h1]; rfl
  · rw [← List.drop_drop, h2]; rfl
  · have := congrArg List.length h1; simp only [List.length_drop, List.length_cons] at this; omega

/-- Two lists of the same length end together. -/
theorem Lockstep.cases {A B : Type} {xs : List A} {ys : List B} {n : Nat} {left : List A}
    {right : List B} (h : Lockstep xs ys n left right) (same : xs.length = ys.length) :
    (left = [] ∧ right = [] ∧ n = xs.length) ∨
      ∃ a b left' right', left = a :: left' ∧ right = b :: right' := by
  have h1 := congrArg List.length h.left_eq
  have h2 := congrArg List.length h.right_eq
  simp only [List.length_drop] at h1 h2
  cases left with
  | nil =>
    simp only [List.length_nil] at h1
    exact .inl ⟨rfl, List.eq_nil_of_length_eq_zero (by omega), by have := h.bound; omega⟩
  | cons a left =>
    simp only [List.length_cons] at h1
    cases right with
    | nil => simp only [List.length_nil] at h2; omega
    | cons b right => exact .inr ⟨a, b, left, right, rfl, rfl⟩

end Wandler

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

namespace github_com.iasakura.wandler

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

/-! ## Patterns -/

theorem wp_segmentMatches (part : PatternSegment) (segment : GoString) :
    {{ (True : IProp GF) }} (App (App (Val (@! segmentMatches)) (Val #part.toGo)) (Val #segment))
    {{ RET #(part.matches segment); (True : IProp GF) }} := by
  wp_start
  wp_auto
  cases part <;> simp only [PatternSegment.toGo, PatternSegment.matches, ne_eq, _root_.decide_not] <;>
    wp_auto <;> (iapply HΦ; itrivial)

theorem wp_segmentWithin (a b : PatternSegment) :
    {{ (True : IProp GF) }} (App (App (Val (@! segmentWithin)) (Val #a.toGo)) (Val #b.toGo))
    {{ RET #(a.within b); (True : IProp GF) }} := by
  wp_start
  wp_auto
  cases a <;> cases b <;>
    simp only [PatternSegment.toGo, PatternSegment.within, ne_eq, _root_.decide_not] <;>
    wp_auto <;> (iapply HΦ; itrivial)

theorem wp_segmentsOverlap (a b : PatternSegment) :
    {{ (True : IProp GF) }} (App (App (Val (@! segmentsOverlap)) (Val #a.toGo)) (Val #b.toGo))
    {{ RET #(a.overlaps b); (True : IProp GF) }} := by
  wp_start
  wp_auto
  cases a <;> cases b <;>
    simp only [PatternSegment.toGo, PatternSegment.overlaps, ne_eq, _root_.decide_not] <;>
    wp_auto <;> (iapply HΦ; itrivial)

theorem wp_matchesPath (s t : GoSlice) (pattern : Pattern) (segments : List GoString) (dp dq : DFrac) :
    {{ (s ↦*{dp} pattern.map PatternSegment.toGo ∗ t ↦*{dq} segments : IProp GF) }}
      (App (App (Val (@! matchesPath)) (Val #s)) (Val #t))
    {{ RET #(pattern.matches segments);
        s ↦*{dp} pattern.map PatternSegment.toGo ∗ t ↦*{dq} segments }} := by
  wp_start as ⟨Hs, Ht⟩
  wp_auto
  ihave %Hs := ownSlice_len $$ Hs
  ihave %Ht := ownSlice_len $$ Ht
  rw [List.length_map] at Hs
  by_cases Hlen : s.len = t.len
  case neg =>
    rw [decide_false_of Hlen]
    have : pattern.length ≠ segments.length := by
      intro h; apply Hlen; word
    rw [Pattern.matches_length this]
    wp_auto
    iapply HΦ
    iframe
  rw [decide_true_of Hlen]
  wp_auto
  have Hsame : pattern.length = segments.length := by rw [Hlen] at Hs; omega
  ihave HI : (∃ (n : Nat) (left : Pattern) (right : List GoString), "i" ∷ i_ptr ↦ W64 (n : Int) ∗
      "Hs" ∷ s ↦*{dp} pattern.map PatternSegment.toGo ∗ "Ht" ∷ t ↦*{dq} segments ∗
      "%Hstep" ∷ ⌜Lockstep pattern segments n left right⌝ ∗
      "%Hrest" ∷ ⌜pattern.matches segments = Pattern.matches left right⌝ : IProp GF) $$ [i Hs Ht]
  · iexists 0, pattern, segments
    iframe
    ipureintro; exact ⟨⟨rfl, rfl, Nat.zero_le _⟩, rfl⟩
  wp_for HI
  rcases Hstep.cases Hsame with ⟨rfl, rfl, Hend⟩ | ⟨part, segment, left, right, rfl, rfl⟩
  · rw [loop_off (by word)]
    wp_auto
    rw [show pattern.matches segments = true from Hrest]
    iapply HΦ
    iframe
  obtain ⟨Hpart, Hsegment, Hlt, Hlt', Hstep⟩ := Hstep.next
  rw [loop_on (by word)]
  wp_auto
  rw [ite_eq_left (by word)]
  have Hn : sint.Z (W64 (n : Int)) = (n : Int) := by word
  wp_apply wp_load_slice_index s _ _ dp part.toGo (by omega) $$ [Hs] as Hs
  · iframe Hs
    ipureintro
    rw [Hn, Int.toNat_natCast, List.getElem?_map, Hpart]; rfl
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index t _ _ dq segment (by omega) $$ [Ht] as Ht
  · iframe Ht
    ipureintro
    rw [Hn, Int.toNat_natCast, Hsegment]
  wp_apply wp_segmentMatches
  rw [Pattern.matches] at Hrest
  cases Hone : part.matches segment with
  | false =>
    rw [Hone, Bool.false_and] at Hrest
    wp_auto
    wp_for_post
    rw [Hrest]
    iapply HΦ
    iframe
  | true =>
    rw [Hone, Bool.true_and] at Hrest
    wp_auto
    wp_for_post
    iframe
    iexists n + 1, left, right
    rw [show W64 (n : Int) + W64 1 = W64 ((n + 1 : Nat) : Int) by word]
    iframe
    ipureintro; exact ⟨Hstep, Hrest⟩

theorem wp_within (s t : GoSlice) (p q : Pattern) (dp dq : DFrac) :
    {{ (s ↦*{dp} p.map PatternSegment.toGo ∗ t ↦*{dq} q.map PatternSegment.toGo : IProp GF) }}
      (App (App (Val (@! within)) (Val #s)) (Val #t))
    {{ RET #(p.within q);
        s ↦*{dp} p.map PatternSegment.toGo ∗ t ↦*{dq} q.map PatternSegment.toGo }} := by
  wp_start as ⟨Hs, Ht⟩
  wp_auto
  ihave %Hs := ownSlice_len $$ Hs
  ihave %Ht := ownSlice_len $$ Ht
  rw [List.length_map] at Hs Ht
  by_cases Hlen : s.len = t.len
  case neg =>
    rw [decide_false_of Hlen]
    have : p.length ≠ q.length := by
      intro h; apply Hlen; word
    rw [Pattern.within_length this]
    wp_auto
    iapply HΦ
    iframe
  rw [decide_true_of Hlen]
  wp_auto
  have Hsame : p.length = q.length := by rw [Hlen] at Hs; omega
  ihave HI : (∃ (n : Nat) (left right : Pattern), "i" ∷ i_ptr ↦ W64 (n : Int) ∗
      "Hs" ∷ s ↦*{dp} p.map PatternSegment.toGo ∗ "Ht" ∷ t ↦*{dq} q.map PatternSegment.toGo ∗
      "%Hstep" ∷ ⌜Lockstep p q n left right⌝ ∗
      "%Hrest" ∷ ⌜p.within q = Pattern.within left right⌝ : IProp GF) $$ [i Hs Ht]
  · iexists 0, p, q
    iframe
    ipureintro; exact ⟨⟨rfl, rfl, Nat.zero_le _⟩, rfl⟩
  wp_for HI
  rcases Hstep.cases Hsame with ⟨rfl, rfl, Hend⟩ | ⟨a, b, left, right, rfl, rfl⟩
  · rw [loop_off (by word)]
    wp_auto
    rw [show p.within q = true from Hrest]
    iapply HΦ
    iframe
  obtain ⟨Ha, Hb, Hlt, Hlt', Hstep⟩ := Hstep.next
  rw [loop_on (by word)]
  wp_auto
  rw [ite_eq_left (by word)]
  have Hn : sint.Z (W64 (n : Int)) = (n : Int) := by word
  wp_apply wp_load_slice_index s _ _ dp a.toGo (by omega) $$ [Hs] as Hs
  · iframe Hs
    ipureintro
    rw [Hn, Int.toNat_natCast, List.getElem?_map, Ha]; rfl
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index t _ _ dq b.toGo (by omega) $$ [Ht] as Ht
  · iframe Ht
    ipureintro
    rw [Hn, Int.toNat_natCast, List.getElem?_map, Hb]; rfl
  wp_apply wp_segmentWithin
  rw [Pattern.within] at Hrest
  cases Hone : a.within b with
  | false =>
    rw [Hone, Bool.false_and] at Hrest
    wp_auto
    wp_for_post
    rw [Hrest]
    iapply HΦ
    iframe
  | true =>
    rw [Hone, Bool.true_and] at Hrest
    wp_auto
    wp_for_post
    iframe
    iexists n + 1, left, right
    rw [show W64 (n : Int) + W64 1 = W64 ((n + 1 : Nat) : Int) by word]
    iframe
    ipureintro; exact ⟨Hstep, Hrest⟩

theorem wp_overlap (s t : GoSlice) (p q : Pattern) (dp dq : DFrac) :
    {{ (s ↦*{dp} p.map PatternSegment.toGo ∗ t ↦*{dq} q.map PatternSegment.toGo : IProp GF) }}
      (App (App (Val (@! overlap)) (Val #s)) (Val #t))
    {{ RET #(p.overlaps q);
        s ↦*{dp} p.map PatternSegment.toGo ∗ t ↦*{dq} q.map PatternSegment.toGo }} := by
  wp_start as ⟨Hs, Ht⟩
  wp_auto
  ihave %Hs := ownSlice_len $$ Hs
  ihave %Ht := ownSlice_len $$ Ht
  rw [List.length_map] at Hs Ht
  by_cases Hlen : s.len = t.len
  case neg =>
    rw [decide_false_of Hlen]
    have : p.length ≠ q.length := by
      intro h; apply Hlen; word
    rw [Pattern.overlaps_length this]
    wp_auto
    iapply HΦ
    iframe
  rw [decide_true_of Hlen]
  wp_auto
  have Hsame : p.length = q.length := by rw [Hlen] at Hs; omega
  ihave HI : (∃ (n : Nat) (left right : Pattern), "i" ∷ i_ptr ↦ W64 (n : Int) ∗
      "Hs" ∷ s ↦*{dp} p.map PatternSegment.toGo ∗ "Ht" ∷ t ↦*{dq} q.map PatternSegment.toGo ∗
      "%Hstep" ∷ ⌜Lockstep p q n left right⌝ ∗
      "%Hrest" ∷ ⌜p.overlaps q = Pattern.overlaps left right⌝ : IProp GF) $$ [i Hs Ht]
  · iexists 0, p, q
    iframe
    ipureintro; exact ⟨⟨rfl, rfl, Nat.zero_le _⟩, rfl⟩
  wp_for HI
  rcases Hstep.cases Hsame with ⟨rfl, rfl, Hend⟩ | ⟨a, b, left, right, rfl, rfl⟩
  · rw [loop_off (by word)]
    wp_auto
    rw [show p.overlaps q = true from Hrest]
    iapply HΦ
    iframe
  obtain ⟨Ha, Hb, Hlt, Hlt', Hstep⟩ := Hstep.next
  rw [loop_on (by word)]
  wp_auto
  rw [ite_eq_left (by word)]
  have Hn : sint.Z (W64 (n : Int)) = (n : Int) := by word
  wp_apply wp_load_slice_index s _ _ dp a.toGo (by omega) $$ [Hs] as Hs
  · iframe Hs
    ipureintro
    rw [Hn, Int.toNat_natCast, List.getElem?_map, Ha]; rfl
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index t _ _ dq b.toGo (by omega) $$ [Ht] as Ht
  · iframe Ht
    ipureintro
    rw [Hn, Int.toNat_natCast, List.getElem?_map, Hb]; rfl
  wp_apply wp_segmentsOverlap
  rw [Pattern.overlaps] at Hrest
  cases Hone : a.overlaps b with
  | false =>
    rw [Hone, Bool.false_and] at Hrest
    wp_auto
    wp_for_post
    rw [Hrest]
    iapply HΦ
    iframe
  | true =>
    rw [Hone, Bool.true_and] at Hrest
    wp_auto
    wp_for_post
    iframe
    iexists n + 1, left, right
    rw [show W64 (n : Int) + W64 1 = W64 ((n + 1 : Nat) : Int) by word]
    iframe
    ipureintro; exact ⟨Hstep, Hrest⟩

theorem wp_conflict (s t : GoSlice) (p q : Pattern) (dp dq : DFrac) :
    {{ (s ↦*{dp} p.map PatternSegment.toGo ∗ t ↦*{dq} q.map PatternSegment.toGo : IProp GF) }}
      (App (App (Val (@! conflict)) (Val #s)) (Val #t))
    {{ RET #(decide (p.Conflicts q));
        s ↦*{dp} p.map PatternSegment.toGo ∗ t ↦*{dq} q.map PatternSegment.toGo }} := by
  wp_start as ⟨Hs, Ht⟩
  wp_auto
  wp_apply wp_overlap $$ [$Hs $Ht] as ⟨Hs, Ht⟩
  cases Hoverlap : p.overlaps q with
  | false =>
    rw [decide_false_of fun h => by rw [Pattern.overlaps_iff.2 h.1] at Hoverlap; cases Hoverlap]
    wp_auto
    iapply HΦ
    iframe
  | true =>
  wp_auto
  wp_apply wp_within $$ [$Hs $Ht] as ⟨Hs, Ht⟩
  wp_apply wp_within $$ [$Ht $Hs] as ⟨Ht, Hs⟩
  rw [show decide (p.Conflicts q) = decide (p.within q = q.within p) from decide_eq_decide.2 (by
    rw [Pattern.Conflicts, ← Pattern.overlaps_iff, ← Pattern.within_iff, ← Pattern.within_iff,
      ← Bool.eq_iff_iff]
    exact ⟨fun h => h.2, fun h => ⟨Hoverlap, h⟩⟩)]
  iapply HΦ
  iframe

theorem wp_namedSegments (s t : GoSlice) (pattern : Pattern) (segments : List GoString)
    (dp dq : DFrac) (Hsame : pattern.length = segments.length) :
    {{ (s ↦*{dp} pattern.map PatternSegment.toGo ∗ t ↦*{dq} segments : IProp GF) }}
      (App (App (Val (@! namedSegments)) (Val #s)) (Val #t))
    {{ (values : GoSlice), RET #values;
        values ↦* (pattern.values segments).map Wandler.Param.toGo }} := by
  wp_start as ⟨Hs, Ht⟩
  wp_auto
  ihave %Hs := ownSlice_len $$ Hs
  ihave %Ht := ownSlice_len $$ Ht
  rw [List.length_map] at Hs
  ihave Hnil : (slice.nil ↦* ([] : List Wandler.Param).map Wandler.Param.toGo : IProp GF) $$ []
  · rw [List.map_nil]; iapply ownSlice_nil
  ihave Hcap : (ownSliceCap Param slice.nil (DFrac.own 1) : IProp GF) $$ []
  · iapply ownSliceCap_empty _ rfl (by decide)
  ihave HI : (∃ (n : Nat) (left : Pattern) (right : List GoString) (done : List Wandler.Param)
      (values : GoSlice), "i" ∷ i_ptr ↦ W64 (n : Int) ∗
      "Hs" ∷ s ↦*{dp} pattern.map PatternSegment.toGo ∗ "Ht" ∷ t ↦*{dq} segments ∗
      "values" ∷ values_ptr ↦ values ∗ "Hvalues" ∷ values ↦* done.map Wandler.Param.toGo ∗
      "Hcap" ∷ ownSliceCap Param values (DFrac.own 1) ∗
      "%Hstep" ∷ ⌜Lockstep pattern segments n left right⌝ ∗
      "%Hrest" ∷ ⌜pattern.values segments = done ++ Pattern.values left right⌝ : IProp GF)
      $$ [i Hs Ht values Hnil Hcap]
  · iexists 0, pattern, segments, [], slice.nil
    iframe
    ipureintro; exact ⟨⟨rfl, rfl, Nat.zero_le _⟩, rfl⟩
  wp_for HI
  rcases Hstep.cases Hsame with ⟨rfl, rfl, Hend⟩ | ⟨part, segment, left, right, rfl, rfl⟩
  · rw [loop_off (by word)]
    wp_auto
    rw [Hrest, show Pattern.values [] [] = [] from rfl, List.append_nil]
    iapply HΦ $$ %values
    iframe
  obtain ⟨Hpart, Hsegment, Hlt, Hlt', Hnext⟩ := Hstep.next
  rw [loop_on (by word)]
  wp_auto
  rw [ite_eq_left (by word)]
  have Hn : sint.Z (W64 (n : Int)) = (n : Int) := by word
  wp_apply wp_load_slice_index s _ _ dp part.toGo (by omega) $$ [Hs] as Hs
  · iframe Hs
    ipureintro
    rw [Hn, Int.toNat_natCast, List.getElem?_map, Hpart]; rfl
  have next : W64 (n : Int) + W64 1 = W64 ((n + 1 : Nat) : Int) := by word
  cases part with
  | constant text =>
    simp only [PatternSegment.toGo]
    wp_auto
    wp_for_post
    iframe
    iexists n + 1, left, right, done, values
    rw [next]
    iframe
    ipureintro; exact ⟨Hnext, Hrest⟩
  | named name =>
    simp only [PatternSegment.toGo]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index t _ _ dq segment (by omega) $$ [Ht] as Ht
    · iframe Ht
      ipureintro
      rw [Hn, Int.toNat_natCast, Hsegment]
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %one ⟨Hone, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hvalues $Hcap $Hone] as %values ⟨Hvalues, Hcap, -⟩
    wp_for_post
    iframe
    iexists n + 1, left, right, done ++ [(⟨name, segment⟩ : Wandler.Param)], values
    rw [next, List.map_append]
    iframe
    ipureintro; exact ⟨Hnext, by rw [Hrest, List.append_assoc]; rfl⟩

theorem wp_parseSegment (text : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! parseSegment)) (Val #text))
    {{ (p : patternSegment) (ok : Bool), RET (PairV #p #ok);
        ⌜if ok then ∃ part, PatternSegment.parse text = some part ∧ p = part.toGo
          else PatternSegment.parse text = none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_cutByte as %before %inside %opened %Hopened
  rw [PatternSegment.parse_eq, show Wandler.cutByte Byte.openingBrace text = _ from Hopened]
  cases opened with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply wp_cutByte as %b %a %closed %Hclosed
    iapply HΦ
    ipureintro
    replace Hclosed : Wandler.cutByte Byte.closingBrace text = _ := Hclosed
    cases closed with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      rw [ite_eq_right (cutByte_eq_none.1 Hclosed)]
      exact ⟨_, rfl, rfl⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_left (Decidable.not_not.1 fun h => by rw [cutByte_eq_none.2 h] at Hclosed; cases Hclosed)]
  | true =>
  simp only [↓reduceIte]
  wp_auto
  wp_apply wp_cutByte as %name %after %closed %Hclosed
  wp_apply wp_cutByte as %b %a %nested %Hnested
  have Hnested : nested = false ↔ Byte.openingBrace ∉ name := by
    rw [← cutByte_eq_none, show Wandler.cutByte Byte.openingBrace name = _ from Hnested]
    cases nested <;> simp
  -- The condition for a name, as the code tests it.
  let isName : Prop := before = [] ∧ closed = true ∧ after = [] ∧ name ≠ [] ∧ nested = false
  have Hresult : (match Wandler.cutByte Byte.closingBrace inside with
      | none => none
      | some (name, after) =>
        if before = [] ∧ after = [] ∧ name ≠ [] ∧ Byte.openingBrace ∉ name then
          some (PatternSegment.named name)
        else none) = if isName then some (.named name) else none := by
    rw [show Wandler.cutByte Byte.closingBrace inside = _ from Hclosed]
    cases closed <;> simp [isName, Hnested]
  rw [Hresult]
  wp_join (v := #(!decide isName)) at (if: _ then #true else _) with [closed after name nested]
  · have no (h : ¬ isName) : #(!decide isName) = #true := by rw [decide_false_of h]; rfl
    by_cases h1 : before = []
    case neg =>
      rw [decide_false_of h1, no fun h => h1 h.1]
      wp_auto; iframe; ipureintro; rfl
    rw [decide_true_of h1]
    cases closed with
    | false => rw [no fun h => by cases h.2.1]; wp_auto; iframe; ipureintro; rfl
    | true =>
    wp_auto
    by_cases h3 : after = []
    case neg =>
      rw [decide_false_of h3, no fun h => h3 h.2.2.1]
      wp_auto; iframe; ipureintro; rfl
    rw [decide_true_of h3]
    wp_auto
    by_cases h4 : name = []
    · rw [decide_true_of h4, no fun h => h.2.2.2.1 h4]
      wp_auto; iframe; ipureintro; rfl
    rw [decide_false_of h4]
    wp_auto
    cases nested with
    | true => rw [no fun h => by cases h.2.2.2.2]; iframe; ipureintro; rfl
    | false => rw [decide_true_of ⟨h1, rfl, h3, h4, rfl⟩]; iframe; ipureintro; rfl
  by_cases h : isName
  · rw [decide_true_of h, ite_eq_left h]
    wp_auto
    iapply HΦ
    ipureintro; exact ⟨_, rfl, rfl⟩
  · rw [decide_false_of h, ite_eq_right h]
    wp_auto
    iapply HΦ
    ipureintro; rfl

theorem wp_parsePattern (text : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! parsePattern)) (Val #text))
    {{ (s : GoSlice) (ok : Bool), RET (PairV #s #ok);
        if ok then ∃ pattern, ⌜Pattern.parse text = some pattern⌝ ∗ s ↦* pattern.map PatternSegment.toGo
        else ⌜Pattern.parse text = none⌝ }} := by
  wp_start
  wp_auto
  cases text with
  | nil =>
    wp_auto
    iapply HΦ $$ %_ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipureintro; rfl
  | cons first text =>
  rw [decide_false_of (List.cons_ne_nil first text)]
  wp_auto
  by_cases Hfirst : first = Byte.slash
  case neg =>
    rw [decide_false_of (show ¬ first = W8 47 from Hfirst)]
    wp_auto
    iapply HΦ $$ %_ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipureintro; rw [Pattern.parse, ite_eq_right Hfirst]
  subst Hfirst
  rw [decide_true_of (show Byte.slash = W8 47 from rfl), Pattern.parse, ite_eq_left rfl]
  wp_auto
  wp_apply wp_string_len as %Hl
  rw [slice_tail Hl]
  wp_auto
  ihave Hnil : (slice.nil ↦* ([] : Pattern).map PatternSegment.toGo : IProp GF) $$ []
  · rw [List.map_nil]; iapply ownSlice_nil
  ihave Hcap : (ownSliceCap patternSegment slice.nil (DFrac.own 1) : IProp GF) $$ []
  · iapply ownSliceCap_empty _ rfl (by decide)
  ihave HI : (∃ (rest : GoString) (done : Pattern) (s : GoSlice), "rest" ∷ rest_ptr ↦ rest ∗
      "pattern" ∷ pattern_ptr ↦ s ∗ "Hs" ∷ s ↦* done.map PatternSegment.toGo ∗
      "Hcap" ∷ ownSliceCap patternSegment s (DFrac.own 1) ∗
      "%Hparse" ∷ ⌜(Bytes.splitAt Byte.slash text).mapM PatternSegment.parse =
        ((Bytes.splitAt Byte.slash rest).mapM PatternSegment.parse).map (done ++ ·)⌝ : IProp GF)
      $$ [rest pattern Hnil Hcap]
  · iexists text, [], slice.nil
    iframe
    ipureintro; simp
  wp_for HI
  rw [mapM_splitAt _ _ rest] at Hparse
  wp_apply wp_cutByte as %part %after %more %Hcut
  rw [show Wandler.cutByte Byte.slash rest = _ from Hcut] at Hparse
  wp_join iprop("part" ∷ part_ptr ↦ (if more = true then part else rest) ∗
      "rest" ∷ rest_ptr ↦ rest) at (if: _ then _ else _) with [part rest] as ⟨part, rest⟩
  · cases more with
    | false => wp_auto; wp_join_done
    | true => wp_auto; wp_join_done
  wp_apply wp_parseSegment as %segment %ok %Hsegment
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at Hsegment
    wp_auto
    wp_for_post
    iapply HΦ $$ %_ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipureintro
    rw [Hparse]
    cases more <;> simp_all
  | true =>
  simp only [↓reduceIte] at Hsegment
  obtain ⟨parsed, Hsegment, rfl⟩ := Hsegment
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
    iexists done ++ [parsed]
    rw [show (done ++ [parsed]).map PatternSegment.toGo = done.map PatternSegment.toGo ++ [parsed.toGo] by simp]
    iframe Hs
    ipureintro
    rw [Hparse]
    simp_all
  | true =>
    wp_auto
    wp_for_post
    iframe
    iexists after, done ++ [parsed], s
    rw [show (done ++ [parsed]).map PatternSegment.toGo = done.map PatternSegment.toGo ++ [parsed.toGo] by simp]
    iframe
    ipureintro
    rw [Hparse]
    simp_all
    rfl

/-! ## Routes -/

/-- A route as the Go code has it, with the slice of its pattern. -/
def goRoute (entry : Route GoFunc × GoSlice) : route :=
  ⟨entry.1.method, entry.2, entry.1.handler⟩

/-- The slices have the patterns. -/
def isPatterns (entries : List (Route GoFunc × GoSlice)) : IProp GF :=
  iprop([∗list] entry ∈ entries, entry.2 ↦*□ entry.1.pattern.map PatternSegment.toGo)

instance isPatterns_persistent (entries : List (Route GoFunc × GoSlice)) :
    Persistent (isPatterns (GF := GF) entries) := by
  unfold isPatterns; infer_instance

theorem isPatterns_nil : ⊢ isPatterns (GF := GF) [] := by
  unfold isPatterns
  exact BigSepL.bigSepL_nil.2

theorem isPatterns_snoc (entries : List (Route GoFunc × GoSlice)) (entry : Route GoFunc × GoSlice) :
    isPatterns (GF := GF) entries ∗ entry.2 ↦*□ entry.1.pattern.map PatternSegment.toGo ⊢
      isPatterns (entries ++ [entry]) := by
  unfold isPatterns
  exact BigSepL.bigSepL_snoc.2

theorem isPatterns_mem {entries : List (Route GoFunc × GoSlice)} {entry : Route GoFunc × GoSlice}
    (h : entry ∈ entries) :
    isPatterns (GF := GF) entries ⊢ entry.2 ↦*□ entry.1.pattern.map PatternSegment.toGo := by
  unfold isPatterns
  exact BigSepL.bigSepL_mem (Φ := fun entry : Route GoFunc × GoSlice =>
    iprop(entry.2 ↦*□ entry.1.pattern.map PatternSegment.toGo)) h

/-- `r` and `found` are what `choose` returns for this choice. -/
def isChoice (choice : Option (Route GoFunc)) (r : route) (found : Bool) : IProp GF :=
  match choice with
  | none => iprop(⌜found = false⌝)
  | some chosen => iprop(∃ pattern : GoSlice, ⌜found = true ∧ r = goRoute (chosen, pattern)⌝ ∗
      pattern ↦*□ chosen.pattern.map PatternSegment.toGo)

instance isChoice_persistent (choice : Option (Route GoFunc)) (r : route) (found : Bool) :
    Persistent (isChoice (GF := GF) choice r found) := by
  unfold isChoice; cases choice <;> infer_instance

theorem isChoice_none (r : route) : ⊢ isChoice (GF := GF) none r false := by
  unfold isChoice; ipureintro; rfl

theorem isChoice_some (entry : Route GoFunc × GoSlice) :
    entry.2 ↦*□ entry.1.pattern.map PatternSegment.toGo ⊢
      isChoice (GF := GF) (some entry.1) (goRoute entry) true := by
  unfold isChoice
  iintro #H
  iexists entry.2
  iframe H
  ipureintro; exact ⟨rfl, rfl⟩

theorem wp_choose (s t : GoSlice) (entries : List (Route GoFunc × GoSlice)) (method : GoString)
    (segments : List GoString) (dq : DFrac) (unambiguous : Unambiguous (entries.map (·.1))) :
    {{ (s ↦*□ entries.map goRoute ∗ isPatterns entries ∗ t ↦*{dq} segments : IProp GF) }}
      (App (App (App (Val (@! choose)) (Val #s)) (Val #method)) (Val #t))
    {{ (r : route) (found : Bool), RET (PairV #r #found); t ↦*{dq} segments ∗
        isChoice (chosenRoute (entries.map (·.1)) method segments) r found }} := by
  wp_start as ⟨#Hs, #Hpatterns, Ht⟩
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : entries.length = sint.nat s.len ∧ entries.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  ihave HI : (∃ (before after : List (Route GoFunc × GoSlice)) (candidate best : route) (found : Bool),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "candidate" ∷ candidate_ptr ↦ candidate ∗
      "best" ∷ best_ptr ↦ best ∗ "found" ∷ found_ptr ↦ found ∗ "Ht" ∷ t ↦*{dq} segments ∗
      "#Hbest" ∷ isChoice (chosenRoute (before.map (·.1)) method segments) best found ∗
      "%Hsplit" ∷ ⌜entries = before ++ after⌝ : IProp GF) $$ [i candidate best found Ht]
  · iexists [], entries, _, _, _
    iframe
    isplitl
    · rw [show chosenRoute (([] : List (Route GoFunc × GoSlice)).map (·.1)) method segments = none from rfl]
      iapply isChoice_none
    · ipureintro; rfl
  wp_for HI
  subst Hsplit
  cases after with
  | nil =>
    rw [List.append_nil] at *
    have Hindex : ¬ sint.Z (W64 (before.length : Int)) < sint.Z s.len := by clear unambiguous; word
    rw [loop_off Hindex]
    wp_auto
    iapply HΦ $$ %best %found
    iframe Ht Hbest
  | cons entry after =>
    have Hstep : Unambiguous (before.map (·.1) ++ [entry.1]) := by
      rw [List.map_append, List.map_cons, List.append_cons] at unambiguous
      exact (List.pairwise_append.1 unambiguous).1
    replace Hstep := chosenRoute_step Hstep method segments
    have Hlt : before.length + after.length + 1 < 2 ^ 63 := by simp at Hlen'; omega
    have Hindex : sint.Z (W64 (before.length : Int)) < sint.Z s.len := by
      clear Hstep; simp only [List.length_append, List.length_cons] at Hlen'; word
    rw [loop_on Hindex]
    wp_auto
    have Hi : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by clear Hlen' Hstep; word
    rw [ite_eq_left (by rw [Hi] at Hindex ⊢; exact ⟨Int.natCast_nonneg _, Hindex⟩)]
    wp_apply wp_load_slice_index s _ _ DFrac.discard (goRoute entry) (by omega) $$ [] as -
    · iframe Hs
      ipureintro
      rw [Hi]; simp
    ihave #Hpattern := isPatterns_mem (entry := entry) (by simp) $$ Hpatterns
    generalize chosenRoute (before.map (·.1)) method segments = choice at *
    wp_join (v := #(replacesChoice choice entry.1 method segments)) at (if: _ then _ else #false)
      with [method candidate segments best found Ht]
    · by_cases Hmethod : entry.1.method = method
      case neg =>
        rw [decide_false_of Hmethod]
        wp_auto
        iframe; ipureintro
        rw [replacesChoice_of_method Hmethod]
      rw [decide_true_of Hmethod]
      wp_auto
      wp_apply wp_matchesPath $$ [$Hpattern $Ht] as ⟨-, Ht⟩
      cases Hmatch : entry.1.pattern.matches segments with
      | false =>
        wp_auto
        iframe; ipureintro
        rw [replacesChoice_of_pattern Hmatch]
      | true =>
      rw [replacesChoice_of_matches Hmethod Hmatch]
      wp_auto
      unfold isChoice
      cases choice with
      | none =>
        icases Hbest with %Hbest
        subst Hbest
        wp_auto
        iframe; ipureintro; rfl
      | some chosen =>
        icases Hbest with ⟨%pattern, ⟨%Hfound, %Hchosen⟩, #Hchosen⟩
        subst Hfound Hchosen
        wp_auto
        wp_apply wp_within entry.2 pattern entry.1.pattern chosen.pattern DFrac.discard DFrac.discard
          $$ [$Hpattern $Hchosen] as -
        iframe; ipureintro; rfl
    cases Hreplaces : replacesChoice choice entry.1 method segments with
    | true =>
      rw [Hreplaces, ite_eq_left rfl] at Hstep
      wp_auto
      wp_for_post
      iframe
      iexists before ++ [entry], after, _, _, _
      rw [show (before ++ [entry]).map (·.1) = before.map (·.1) ++ [entry.1] by simp, Hstep, show W64 (before.length : Int) + W64 1 =
        W64 ((before ++ [entry]).length : Int) by
          simp only [List.length_append, List.length_singleton]; clear Hlen' Hindex; word]
      iframe
      isplitl
      · iapply isChoice_some entry $$ Hpattern
      · ipureintro; simp
    | false =>
      rw [Hreplaces, ite_eq_right (by simp)] at Hstep
      wp_auto
      wp_for_post
      iframe
      iexists before ++ [entry], after, _, _, _
      rw [show (before ++ [entry]).map (·.1) = before.map (·.1) ++ [entry.1] by simp, Hstep, show W64 (before.length : Int) + W64 1 =
        W64 ((before ++ [entry]).length : Int) by
          simp only [List.length_append, List.length_singleton]; clear Hlen' Hindex; word]
      iframe
      isplitl
      · iexact Hbest
      · ipureintro; simp

/-! ## The allowed methods -/

/-- The order of strings in Go is that of lists in Lean. -/
theorem goStringLt_iff {a b : GoString} : go.GoStringLt a b ↔ a < b := by
  constructor <;> intro h
  · induction h with
    | nil => exact .nil
    | cons _ ih => exact .cons ih
    | rel h => exact .rel (by simp only [uint.Z] at h; exact BitVec.lt_def.2 (by omega))
  · change List.Lex _ a b at h
    induction h with
    | nil => exact .nil
    | cons _ ih => exact .cons ih
    | rel h => exact .rel (by have := BitVec.lt_def.1 h; simp only [uint.Z]; omega)

theorem wp_nextMethod (s t : GoSlice) (entries : List (Route GoFunc × GoSlice))
    (segments : List GoString) (last : GoString) (dq : DFrac) :
    {{ (s ↦*□ entries.map goRoute ∗ isPatterns entries ∗ t ↦*{dq} segments : IProp GF) }}
      (App (App (App (Val (@! nextMethod)) (Val #s)) (Val #t)) (Val #last))
    {{ (next : GoString), RET #next; t ↦*{dq} segments ∗
        ⌜IsNext (Allows (entries.map (·.1)) segments) last next⌝ }} := by
  wp_start as ⟨#Hs, #Hpatterns, Ht⟩
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : entries.length = sint.nat s.len ∧ entries.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  ihave HI : (∃ (before after : List (Route GoFunc × GoSlice)) (r : route) (next : GoString),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "r" ∷ r_ptr ↦ r ∗ "next" ∷ next_ptr ↦ next ∗
      "Ht" ∷ t ↦*{dq} segments ∗
      "%Hnext" ∷ ⌜IsNext (Allows (before.map (·.1)) segments) last next⌝ ∗
      "%Hsplit" ∷ ⌜entries = before ++ after⌝ : IProp GF) $$ [i r next Ht]
  · iexists [], entries, _, _
    iframe
    ipureintro
    exact ⟨.inl ⟨rfl, fun _ ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩, rfl⟩
  wp_for HI
  subst Hsplit
  cases after with
  | nil =>
    rw [List.append_nil] at *
    have Hindex : ¬ sint.Z (W64 (before.length : Int)) < sint.Z s.len := by clear Hnext; word
    rw [loop_off Hindex]
    wp_auto
    iapply HΦ $$ %next
    iframe Ht
    ipureintro; exact Hnext
  | cons entry after =>
    replace Hnext := Hnext.step entry.1
    have Hlt : before.length + after.length + 1 < 2 ^ 63 := by simp at Hlen'; omega
    have Hindex : sint.Z (W64 (before.length : Int)) < sint.Z s.len := by
      clear Hnext; simp only [List.length_append, List.length_cons] at Hlen'; word
    rw [loop_on Hindex]
    wp_auto
    have Hi : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by clear Hlen' Hnext; word
    rw [ite_eq_left (by rw [Hi] at Hindex ⊢; exact ⟨Int.natCast_nonneg _, Hindex⟩)]
    wp_apply wp_load_slice_index s _ _ DFrac.discard (goRoute entry) (by omega) $$ [] as -
    · iframe Hs
      ipureintro
      rw [Hi]; simp
    ihave #Hpattern := isPatterns_mem (entry := entry) (by simp) $$ Hpatterns
    let takes : Prop := last < entry.1.method ∧ (next = [] ∨ entry.1.method < next) ∧
      entry.1.pattern.matches segments
    replace Hnext : IsNext (Allows (before.map (·.1) ++ [entry.1]) segments) last
      (if takes then entry.1.method else next) := Hnext
    wp_join (v := #(decide takes)) at (if: _ then _ else #false) with [r segments next last Ht]
    · by_cases Hlast : last < entry.1.method
      case neg =>
        rw [decide_false_of (mt goStringLt_iff.1 Hlast), decide_false_of (fun h => Hlast h.1)]
        wp_auto
        iframe; ipureintro; rfl
      rw [decide_true_of (goStringLt_iff.2 Hlast)]
      wp_auto
      wp_join (v := #(decide (next = [] ∨ entry.1.method < next))) at (if: _ then #true else _)
        with [r next]
      · by_cases Hempty : next = []
        · rw [decide_true_of Hempty, decide_true_of (.inl Hempty)]
          wp_auto
          iframe; ipureintro; rfl
        · rw [decide_false_of Hempty]
          wp_auto
          iframe; ipureintro
          exact congrArg _ (decide_eq_decide.2 (by rw [goStringLt_iff]; simp [Hempty]))
      by_cases Hfirst : next = [] ∨ entry.1.method < next
      case neg =>
        rw [decide_false_of Hfirst, decide_false_of (fun h => Hfirst h.2.1)]
        wp_auto
        iframe; ipureintro; rfl
      rw [decide_true_of Hfirst]
      wp_auto
      wp_apply wp_matchesPath $$ [$Hpattern $Ht] as ⟨-, Ht⟩
      iframe; ipureintro
      exact congrArg _ (Bool.eq_iff_iff.2 (by simp only [takes, Hlast, Hfirst, _root_.true_and,
        decide_eq_true_eq]))
    have Hbefore : (before ++ [entry]).map (·.1) = before.map (·.1) ++ [entry.1] := by simp
    have Hsucc : W64 (before.length : Int) + W64 1 = W64 ((before ++ [entry]).length : Int) := by
      simp only [List.length_append, List.length_singleton]; clear Hlen' Hindex Hnext; word
    by_cases Htakes : takes
    · rw [ite_eq_left Htakes] at Hnext
      rw [decide_true_of Htakes]
      wp_auto
      wp_for_post
      iframe
      iexists before ++ [entry], after, _, _
      rw [Hbefore, Hsucc]
      iframe
      ipureintro; exact ⟨Hnext, by simp⟩
    · rw [ite_eq_right Htakes] at Hnext
      rw [decide_false_of Htakes]
      wp_auto
      wp_for_post
      iframe
      iexists before ++ [entry], after, _, _
      rw [Hbefore, Hsucc]
      iframe
      ipureintro; exact ⟨Hnext, by simp⟩

theorem wp_allowedMethods (s t : GoSlice) (entries : List (Route GoFunc × GoSlice))
    (segments : List GoString) (dq : DFrac) (tokens : MethodsAreTokens (entries.map (·.1))) :
    {{ (s ↦*□ entries.map goRoute ∗ isPatterns entries ∗ t ↦*{dq} segments : IProp GF) }}
      (App (App (Val (@! allowedMethods)) (Val #s)) (Val #t))
    {{ RET #((ascii ", ").intercalate (Wandler.allowedMethods (entries.map (·.1)) segments));
        t ↦*{dq} segments }} := by
  wp_start as ⟨#Hs, #Hpatterns, Ht⟩
  wp_auto
  have Hnonempty : ∀ method, Allows (entries.map (·.1)) segments method → method ≠ [] :=
    fun _ ⟨route, mem, _, h⟩ => h ▸ (tokens route mem).1
  ihave HI : (∃ (listed : List Bytes) (last : GoString),
      "list" ∷ list_ptr ↦ (ascii ", ").intercalate listed ∗ "last" ∷ last_ptr ↦ last ∗
      "Ht" ∷ t ↦*{dq} segments ∗
      "%Hlisted" ∷ ⌜Listed (Allows (entries.map (·.1)) segments) last listed⌝ : IProp GF)
      $$ [list last Ht]
  · iexists [], []
    rw [show (ascii ", ").intercalate [] = ([] : GoString) from rfl]
    iframe
    ipureintro; exact listed_nil Hnonempty
  wp_for HI
  wp_apply wp_nextMethod $$ [$Hs $Hpatterns $Ht] as %next ⟨Ht, %Hnext⟩
  by_cases Hend : next = []
  · subst Hend
    rw [Hlisted.all Hnext]
    wp_auto
    wp_for_post
    iapply HΦ
    iframe
  · rw [decide_false_of Hend]
    wp_auto
    have Hall : ∀ method ∈ listed, method ≠ [] := fun method h =>
      Hnonempty method ((Hlisted.upTo method).1 h).1
    have Hempty := intercalate_eq_nil (sep := ascii ", ") Hall
    replace Hlisted := Hlisted.next Hnext Hend
    by_cases Hfirst : listed = []
    · subst Hfirst
      rw [decide_true_of (Hempty.2 rfl)]
      wp_auto
      wp_for_post
      iframe
      iexists [next], next
      rw [intercalate_single, show (ascii ", ").intercalate [] ++ next = next from rfl]
      iframe
      ipureintro; exact Hlisted
    · rw [decide_false_of (mt Hempty.1 Hfirst)]
      wp_auto
      wp_for_post
      iframe
      iexists listed ++ [next], next
      rw [intercalate_snoc _ Hfirst]
      iframe
      ipureintro; exact Hlisted

/-! ## The `Mux` -/

/-- `m` is a `Mux` with these routes. The owner may add more. -/
def ownMux (m : Loc) (routes : List (Route GoFunc)) : IProp GF :=
  iprop(∃ (s : GoSlice) (entries : List (Route GoFunc × GoSlice)),
    m ↦ Mux.mk s ∗ s ↦* entries.map goRoute ∗ ownSliceCap route s (DFrac.own 1) ∗ isPatterns entries ∗
    ⌜entries.map (·.1) = routes ∧ Unambiguous routes ∧ MethodsAreTokens routes⌝)

/-- `m` is a `Mux` with these routes, for good. -/
def isMux (m : Loc) (routes : List (Route GoFunc)) : IProp GF :=
  iprop(∃ (s : GoSlice) (entries : List (Route GoFunc × GoSlice)),
    m ↦□ Mux.mk s ∗ s ↦*□ entries.map goRoute ∗ isPatterns entries ∗
    ⌜entries.map (·.1) = routes ∧ Unambiguous routes ∧ MethodsAreTokens routes⌝)

instance isMux_persistent (m : Loc) (routes : List (Route GoFunc)) :
    Persistent (isMux (GF := GF) m routes) := by
  unfold isMux; infer_instance

theorem ownMux_isMux (m : Loc) (routes : List (Route GoFunc)) :
    ownMux (GF := GF) m routes ⊢ |==> isMux m routes := by
  unfold ownMux isMux
  iintro ⟨%s, %entries, Hm, Hs, -, #Hpatterns, %Hroutes⟩
  ipersist Hm
  ipersist Hs
  imodintro
  iexists s, entries
  iframe # ∗
  ipureintro; exact Hroutes

theorem wp_NewMux :
    {{ (True : IProp GF) }} (App (Val (@! NewMux)) (Val #()))
    {{ (m : Loc), RET #m; ownMux m [] }} := by
  wp_start
  wp_auto
  iapply HΦ
  unfold ownMux
  iexists slice.nil, []
  rw [show (([] : List (Route GoFunc × GoSlice)).map goRoute) = [] from rfl]
  iframe
  isplitl []
  · iapply ownSlice_nil
  isplitl []
  · iapply ownSliceCap_empty _ rfl (by decide)
  isplitl []
  · iapply isPatterns_nil
  · ipureintro; exact ⟨rfl, .nil, fun _ h => absurd h List.not_mem_nil⟩

/-- `m.Handle(method, text, f)` adds a route. It panics if `text` is not a pattern, `method` is not a
token, or the route is ambiguous with another. -/
theorem wp_Mux_Handle (m : Loc) (routes : List (Route GoFunc)) (text : GoString) (route : Route GoFunc)
    (pattern : Pattern.parse text = some route.pattern)
    (unambiguous : Unambiguous (routes ++ [route])) (tokens : MethodsAreTokens [route]) :
    {{ (ownMux m routes : IProp GF) }}
      (App (App (App (Val (m @!! go.GoType.PointerType Mux.ty @!! go!"Handle")) (Val #route.method))
        (Val #text)) (Val #route.handler))
    {{ RET #(); ownMux m (routes ++ [route]) }} := by
  wp_start as Hm
  unfold ownMux
  icases Hm with ⟨%s, %entries, Hm, Hs, Hcap, #Hpatterns, %Hroutes⟩
  wp_auto
  wp_apply wp_parsePattern as %segments %ok Hsegments
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hsegments with %Hparse
    rw [pattern] at Hparse; cases Hparse
  | true =>
  simp only [↓reduceIte]
  icases Hsegments with ⟨%parsed, %Hparse, Hsegments⟩
  obtain rfl : route.pattern = parsed := Option.some.inj (pattern.symm.trans Hparse)
  ipersist Hsegments
  have Htoken := tokens route (List.mem_singleton.2 rfl)
  wp_auto
  wp_apply wp_isToken
  rw [show (!decide (route.method = []) && route.method.all Byte.isToken) = true by
    rw [decide_false_of Htoken.1, Htoken.2]; rfl]
  wp_auto
  obtain ⟨Hroutes, -, Holdtokens⟩ := Hroutes
  have Hnone := (unambiguous_snoc.1 unambiguous).2
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : entries.length = sint.nat s.len ∧ entries.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  ihave HI : (∃ (n : Nat) (other : wandler.route), "i" ∷ i_ptr ↦ W64 (n : Int) ∗
      "other" ∷ other_ptr ↦ other ∗ "Hs" ∷ s ↦* entries.map goRoute ∗
      "%Hn" ∷ ⌜n ≤ entries.length⌝ : IProp GF) $$ [i other Hs]
  · iexists 0, _
    iframe
    ipureintro; exact Nat.zero_le _
  wp_for HI
  have Hi : sint.Z (W64 (n : Int)) = (n : Int) := by word
  by_cases Hlt : n < entries.length
  · have Hindex : sint.Z (W64 (n : Int)) < sint.Z s.len := by word
    rw [loop_on Hindex]
    wp_auto
    rw [ite_eq_left (by rw [Hi] at Hindex ⊢; exact ⟨Int.natCast_nonneg _, Hindex⟩)]
    obtain ⟨entry, Hentry⟩ : ∃ entry, entries[n]? = some entry := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hmem := List.mem_of_getElem? Hentry
    wp_apply wp_load_slice_index s _ _ (DFrac.own 1) (goRoute entry) (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hi, Int.toNat_natCast, List.getElem?_map, Hentry]; rfl
    ihave #Hpattern := isPatterns_mem Hmem $$ Hpatterns
    have Hfine := Hnone entry.1 (Hroutes ▸ List.mem_map_of_mem Hmem)
    wp_join (v := #false) at (if: _ then _ else #false) with [other method segments]
    · by_cases Hmethod : entry.1.method = route.method
      · rw [decide_true_of Hmethod]
        wp_auto
        wp_apply wp_conflict entry.2 segments entry.1.pattern route.pattern DFrac.discard DFrac.discard
          $$ [$Hpattern $Hsegments] as -
        iframe; ipureintro
        rw [decide_false_of fun h => Hfine ⟨Hmethod, h⟩]
      · rw [decide_false_of Hmethod]
        wp_auto
        iframe; ipureintro; rfl
    wp_for_post
    iframe
    iexists n + 1, _
    rw [show W64 (n : Int) + W64 1 = W64 ((n + 1 : Nat) : Int) by word]
    iframe
    ipureintro; exact Hlt
  · have Hindex : ¬ sint.Z (W64 (n : Int)) < sint.Z s.len := by word
    rw [loop_off Hindex]
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %one ⟨Hone, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hone] as %s ⟨Hs, Hcap, -⟩
    iapply HΦ
    iexists s, entries ++ [(route, segments)]
    rw [show (entries ++ [(route, segments)]).map goRoute = entries.map goRoute ++
      [⟨route.method, segments, route.handler⟩] by simp [goRoute]]
    iframe Hm Hs Hcap
    isplitl []
    · iapply isPatterns_snoc
      iframe Hpatterns Hsegments
    · ipureintro
      refine ⟨by simp [Hroutes], unambiguous, fun r hr => ?_⟩
      exact (List.mem_append.1 hr).elim (Holdtokens r) (tokens r)

/-! ## Requests -/

/-- What the function `f` of a route has to do: given `pre`, it returns `post`, as for `isHandler`. It
is called only with a request that the routes send to it, and with the values for the names in its
pattern. -/
def handlesRoute (pre : ReqId → Wandler.Request → IProp GF)
    (post : ReqId → Wandler.Request → Response → IProp GF) (routes : List (Route GoFunc))
    (f : GoFunc) : IProp GF :=
  iprop(□ ∀ (w p : Loc) (requestId : ReqId) (request : Wandler.Request) (s : GoSlice)
      (values : List Wandler.Param),
    {{ ⌜routing routes request = .found f values⌝ ∗ ownRequest p request ∗ ownWriter w .initial ∗
        s ↦* values.map Wandler.Param.toGo ∗ pre requestId request }}
      (App (App (App (Val #f) (Val #w)) (Val #p)) (Val #s))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        post requestId request response }})

instance handlesRoute_persistent (pre : ReqId → Wandler.Request → IProp GF)
    (post : ReqId → Wandler.Request → Response → IProp GF) (routes : List (Route GoFunc))
    (f : GoFunc) : Persistent (handlesRoute pre post routes f) := by
  unfold handlesRoute; infer_instance

/-- A `Mux` is a handler for `pre` and `post` (`C.pre` and `C.post` for a contract `C`) if the function
of each route handles the requests that go to it, and if they let the `Mux` answer the others
itself. -/
theorem isMux_isHandler (pre : ReqId → Wandler.Request → IProp GF)
    (post : ReqId → Wandler.Request → Response → IProp GF) (m : Loc) (routes : List (Route GoFunc))
    (others : ∀ (requestId : ReqId) (request : Wandler.Request) (response : Response),
      routing routes request = .refused response →
      pre requestId request ⊢ |={⊤}=> post requestId request response) :
    ⊢ isMux m routes -∗
      □ (∀ route : Route GoFunc, ⌜route ∈ routes⌝ -∗ handlesRoute pre post routes route.handler) -∗
      isHandler pre post (interface.mk (go.PointerType Mux.ty) #m) := by
  iintro #Hmux #Hroutes
  unfold isHandler
  iintro !> %w %p %requestId %request
  wp_start as ⟨Hr, Hw, Hpre⟩
  unfold isMux
  icases Hmux with ⟨%s, %entries, #Hm, #Hs, #Hpatterns, ⟨%Hentries, %Hunambiguous, %Htokens⟩⟩
  subst Hentries
  iStructNamed Hm
  wp_auto
  wp_apply wp_Request_PathSegments $$ [$Hr] as %segs %readable ⟨Hr, Hsegs⟩
  generalize Hroutes : entries.map (·.1) = routes at *
  cases readable with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hsegs with %Hsegs
    have Hrouting : routing routes request = .refused { status := 400, body := ascii "Bad Request\n" } := by
      rw [routing, Hsegs]
    imod others requestId request _ Hrouting $$ Hpre with Hpost
    wp_auto
    wp_apply wp_ResponseWriter_WriteHeader w _ 400 (by omega) $$ [$Hw] as Hw
    wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
    iapply HΦ $$ %{ status := 400, body := ascii "Bad Request\n" }
    iframe
    ipureintro; decide
  | true =>
  simp only [↓reduceIte]
  icases Hsegs with ⟨%segments, %Hsegments, Hsegs⟩
  unfold ownRequest
  icases Hr with ⟨%fields, %addr, Hr, Hfields⟩
  wp_auto
  subst Hroutes
  wp_apply wp_choose s segs entries request.method segments (DFrac.own 1) Hunambiguous
    $$ [$Hs $Hpatterns $Hsegs] as %chosen %found ⟨Hsegs, Hchoice⟩
  cases Hchosen : chosenRoute (entries.map (·.1)) request.method segments with
  | some route =>
    obtain ⟨Hmem, Hmatches, -⟩ := chosenRoute_spec Hchosen
    have Hrouting : routing (entries.map (·.1)) request =
        .found route.handler (route.pattern.values segments) := by
      rw [routing, Hsegments]; simp only [Hchosen]
    have Hsame : route.pattern.length = segments.length := Classical.byContradiction fun h => by
      have := (Route.matches_iff.1 Hmatches).2
      rw [Pattern.matches_length h] at this; cases this
    unfold isChoice
    icases Hchoice with ⟨%pattern, ⟨%Hfound, %Hroute⟩, #Hpattern⟩
    subst Hfound Hroute
    wp_auto
    wp_apply wp_namedSegments pattern segs route.pattern segments DFrac.discard (DFrac.own 1) Hsame
      $$ [$Hpattern $Hsegs] as %values Hvalues
    ihave #Hroute := Hroutes $$ %route %Hmem
    unfold handlesRoute
    wp_apply Hroute $$ [Hr Hfields Hw Hvalues Hpre] as %response Hanswer
    · iframe Hw Hvalues Hpre
      isplitr
      · ipureintro; exact Hrouting
      · unfold ownRequest
        iexists fields, addr
        iframe
    wp_auto
    iapply HΦ $$ Hanswer
  | none =>
    unfold isChoice
    icases Hchoice with %Hfound
    subst Hfound
    wp_auto
    wp_apply wp_allowedMethods s segs entries segments (DFrac.own 1) Htokens
      $$ [$Hs $Hpatterns $Hsegs] as Hsegs
    have Hnonempty : ∀ method ∈ Wandler.allowedMethods (entries.map (·.1)) segments, method ≠ [] := by
      intro method h
      obtain ⟨route, mem, -, rfl⟩ := mem_allowedMethods.1 h
      exact (Htokens route mem).1
    have Hempty := intercalate_eq_nil (sep := ascii ", ") Hnonempty
    by_cases Hnone : Wandler.allowedMethods (entries.map (·.1)) segments = []
    · have Hrouting : routing (entries.map (·.1)) request =
          .refused { status := 404, body := ascii "Not Found\n" } := by
        rw [routing, Hsegments]; simp only [Hchosen, Hnone]
      imod others requestId request _ Hrouting $$ Hpre with Hpost
      rw [decide_true_of (Hempty.2 Hnone)]
      wp_auto
      wp_apply wp_ResponseWriter_WriteHeader w _ 404 (by omega) $$ [$Hw] as Hw
      wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
      iapply HΦ $$ %{ status := 404, body := ascii "Not Found\n" }
      iframe
      ipureintro; decide
    · let allow : Wandler.Field := ⟨ascii "Allow",
        (ascii ", ").intercalate (Wandler.allowedMethods (entries.map (·.1)) segments)⟩
      have Hrouting : routing (entries.map (·.1)) request = .refused
          { status := 405, fields := [allow], body := ascii "Method Not Allowed\n" } := by
        rw [routing, Hsegments]
        simp only [Hchosen]
        rfl
      have Hvalid := routing_refused_valid Htokens Hrouting
      imod others requestId request _ Hrouting $$ Hpre with Hpost
      rw [decide_false_of (mt Hempty.1 Hnone)]
      wp_auto
      wp_apply wp_ResponseWriter_WriteHeader w _ 405 (by omega) $$ [$Hw] as Hw
      wp_apply wp_ResponseWriter_AddHeader w _ (⟨go!"Allow", allow.value⟩ : Wandler.Field)
        (Hvalid.2 allow (List.mem_singleton.2 rfl)) $$ [$Hw] as Hw
      wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
      iapply HΦ $$ %{ status := 405, fields := [allow], body := ascii "Method Not Allowed\n" }
      iframe
      ipureintro; exact Hvalid

end github_com.iasakura.wandler

end proof

end Perennial
