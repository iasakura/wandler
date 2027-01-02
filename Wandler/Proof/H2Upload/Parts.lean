/-
The content of an `h2Body`: what has arrived of the body of a request, and its handler has not taken. The
server keeps it in parts, and a call of `Read` takes the first one.

* `ownContent`: the parts of the content, together.
* `wp_h2Body_add`: content arrives.
* `wp_h2Body_take`: the handler takes a part.
-/
module

public import Wandler.Proof.TcpH2
public import Wandler.Proof.H2Conn.Link

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

namespace github_com.iasakura.wandler

/-- The fields `parts` and `held` of an `h2Body` have `content`. No part of it is empty. -/
def ownContent (s : GoSlice) (held : w64) (content : Bytes) : IProp GF :=
  iprop(∃ parts : List GoString, s ↦* parts ∗ ownSliceCap GoString s (DFrac.own 1) ∗
    ⌜parts.flatten = content ∧ (∀ part ∈ parts, part ≠ []) ∧ uint.nat held = content.length⌝)

omit [HasExt tcpExt] package_sem in
theorem ownContent_nil (held : w64) (none : uint.nat held = 0) :
    ⊢ ownContent (GF := GF) slice.nil held [] := by
  unfold ownContent
  iexists []
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSliceCap_nil
  ipureintro; exact ⟨rfl, by simp, none⟩

omit [HasExt tcpExt] package_sem in
theorem ownContent_held (s : GoSlice) (held : w64) (content : Bytes) :
    ownContent (GF := GF) s held content ⊢ ⌜uint.nat held = content.length⌝ := by
  unfold ownContent
  iintro ⟨%parts, -, -, %right⟩
  ipureintro; exact right.2.2

omit [HasExt tcpExt] in
/-- `add` puts `data` at the end. -/
theorem wp_h2Body_add (at' : Loc) (b : h2Body) (content : Bytes) (data : GoString)
    (fits : content.length + data.length < 2 ^ 64) :
    {{ (at' ↦ b : IProp GF) ∗ ownContent b.parts' b.held' content }}
      (App (Val (at' @!! go.GoType.PointerType h2Body.ty @!! go!"add")) (Val #data))
    {{ (parts' : GoSlice) (held' : w64), RET #(); at' ↦ { b with parts', held' } ∗
        ownContent parts' held' (content ++ data) }} := by
  wp_start as ⟨Hb, Hcontent⟩
  unfold smallPart
  wp_auto
  by_cases none : data = []
  · subst none
    rw [decide_true_of rfl]
    wp_auto
    iapply HΦ $$ %b.parts' %b.held'
    rw [List.append_nil]
    iframe
  rw [decide_false_of none]
  iunfold ownContent at Hcontent
  icases Hcontent with ⟨%parts, Hs, Hcap, %right⟩
  obtain ⟨rfl, full, isHeld⟩ := right
  ihave %isLen := ownSlice_len $$ Hs
  wp_auto
  wp_apply wp_string_len as -
  have isHeld' : uint.nat (b.held' + W64 (data.length : Int)) = (parts.flatten ++ data).length := by
    rw [List.length_append]; word
  -- The data is a part of its own.
  have isNew : (parts ++ [data]).flatten = parts.flatten ++ data ∧ ∀ part ∈ parts ++ [data], part ≠ [] := by
    refine ⟨by simp, fun part mem => ?_⟩
    rcases List.mem_append.1 mem with old | new
    · exact full part old
    · rw [List.mem_singleton.1 new]; exact none
  rcases List.eq_nil_or_concat parts with rfl | ⟨front, last, rfl⟩
  · rw [decide_true_of (by simp only [List.length_nil] at isLen; word)]
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %more ⟨Hmore, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hmore] as %s' ⟨Hs, Hcap, -⟩
    iapply HΦ
    iframe Hb
    unfold ownContent
    iexists _
    iframe Hs Hcap
    ipureintro; exact ⟨isNew.1, isNew.2, isHeld'⟩
  rw [List.concat_eq_append] at *
  rw [List.length_append, List.length_singleton] at isLen
  rw [decide_false_of (by word)]
  wp_auto
  have isLast : (front ++ [last])[(sint.Z (b.parts'.len - W64 1)).toNat]? = some last := by
    rw [show (sint.Z (b.parts'.len - W64 1)).toNat = front.length by word]; simp
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index b.parts' _ _ _ last (by word) $$ [Hs] as Hs
  · iframe Hs
    ipureintro; exact isLast
  wp_apply wp_string_len as -
  wp_apply wp_string_len as -
  by_cases isSmall : uint.Z (W64 (last.length : Int) + W64 (data.length : Int)) ≤ 1024
  · rw [decide_true_of (by word)]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index b.parts' _ _ _ last (by word) $$ [Hs] as Hs
    · iframe Hs
      ipureintro; exact isLast
    wp_auto
    rw [ite_eq_left (by word)]
    wp_apply wp_store_slice_index b.parts' _ _ (last ++ data) $$ [Hs] as Hs
    · iframe Hs
      ipureintro; rw [List.length_append, List.length_singleton]; word
    wp_auto
    iapply HΦ
    iframe Hb
    unfold ownContent
    iexists _
    iframe Hs Hcap
    ipureintro
    rw [show (sint.Z (b.parts'.len - W64 1)).toNat = front.length by word]
    refine ⟨by simp, fun part mem => ?_, isHeld'⟩
    rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero] at mem
    rcases List.mem_append.1 mem with old | new
    · exact full part (List.mem_append_left _ old)
    · rw [List.mem_singleton.1 new]; exact fun is => none (List.append_eq_nil_iff.1 is).2
  · rw [decide_false_of (by word)]
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %more ⟨Hmore, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hmore] as %s' ⟨Hs, Hcap, -⟩
    iapply HΦ
    iframe Hb
    unfold ownContent
    iexists _
    iframe Hs Hcap
    ipureintro; exact ⟨isNew.1, isNew.2, isHeld'⟩

omit [HasExt tcpExt] package_sem in
/-- `s[1:]` -/
theorem ownContent_rest (s : GoSlice) (first : GoString) (rest : List GoString) :
    s ↦* (first :: rest) ∗ ownSliceCap GoString s (DFrac.own 1) ⊢
      (slice.slice s GoString (W64 1) s.len ↦* rest ∗
        ownSliceCap GoString (slice.slice s GoString (W64 1) s.len) (DFrac.own 1) : IProp GF) := by
  iintro ⟨Hs, Hcap⟩
  icases ownSlice_len $$ Hs with %Hlen
  icases ownSlice_wf $$ Hs with %Hwf
  rw [List.length_cons] at Hlen
  icases (ownSlice_split_all (W64 1) s (DFrac.own 1) (first :: rest) (by word)).1 $$ Hs
    with ⟨-, Hafter⟩
  rw [show sint.nat (W64 1) = 1 from rfl, List.drop_one, List.tail_cons]
  ihave Hcap := (ownSliceCap_slice s (W64 1) (DFrac.own 1) (by word)).1 $$ Hcap
  iframe

omit [HasExt tcpExt] in
/-- `take` takes the first part. -/
theorem wp_h2Body_take (at' : Loc) (b : h2Body) (content : Bytes) (some : content ≠ []) :
    {{ (at' ↦ b : IProp GF) ∗ ownContent b.parts' b.held' content }}
      (App (Val (at' @!! go.GoType.PointerType h2Body.ty @!! go!"take")) (Val #()))
    {{ (part : GoString) (rest : Bytes) (parts' : GoSlice) (held' : w64), RET #part;
        ⌜content = part ++ rest ∧ part ≠ []⌝ ∗ at' ↦ { b with parts', held' } ∗
        ownContent parts' held' rest }} := by
  wp_start as ⟨Hb, Hcontent⟩
  iunfold ownContent at Hcontent
  icases Hcontent with ⟨%parts, Hs, Hcap, %right⟩
  obtain ⟨rfl, full, isHeld⟩ := right
  ihave %isLen := ownSlice_len $$ Hs
  ihave %isWf := ownSlice_wf $$ Hs
  cases parts with
  | nil => exact absurd rfl some
  | cons part rest =>
  wp_auto
  rw [ite_eq_left (by simp only [List.length_cons] at isLen; word)]
  wp_apply wp_load_slice_index b.parts' _ _ _ part (by decide) $$ [Hs] as Hs
  · iframe Hs
    ipureintro; rfl
  rw [ite_eq_left (by simp only [List.length_cons] at isLen; word)]
  wp_apply wp_store_slice_index b.parts' _ _ ([] : GoString) $$ [Hs] as Hs
  · iframe Hs
    ipureintro; simp
  rw [ite_eq_left (by simp only [List.length_cons] at isLen; word)]
  wp_auto
  wp_apply wp_string_len as -
  rw [show (part :: rest).set 0 ([] : GoString) = [] :: rest from rfl]
  ihave Hafter := ownContent_rest b.parts' [] rest $$ [Hs Hcap]
  · iframe Hcap
    iexact Hs
  icases Hafter with ⟨Hs, Hcap⟩
  iapply HΦ $$ %part %rest.flatten
  iframe Hb
  rw [List.flatten_cons, List.length_append] at isHeld
  isplitr
  · ipureintro; exact ⟨rfl, full part (by simp)⟩
  unfold ownContent
  iexists rest
  iframe Hs Hcap
  ipureintro
  exact ⟨rfl, fun other mem => full other (List.mem_cons_of_mem _ mem), by word⟩

end github_com.iasakura.wandler

end proof

end Perennial
