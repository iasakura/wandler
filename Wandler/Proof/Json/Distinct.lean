/-
The Go function that finds a name twice in an object.
-/
module

public import Wandler.Proof.Json.Value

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

omit package_sem in
/-- The names of Go members are those of the JSON members. -/
theorem areMembers_names {vs : List Member} {members : List (Bytes × Json)} :
    areMembers vs members ⊢ (⌜vs.map (·.Name') = members.map (·.1)⌝ : IProp GF) := by
  induction members generalizing vs with
  | nil =>
    rw [areMembers]
    iintro %h
    subst h
    ipureintro; rfl
  | cons first members ih =>
    obtain ⟨name, value⟩ := first
    rw [areMembers]
    iintro ⟨%w, %rest, %h, -, #Hrest⟩
    subst h
    ihave %h := ih $$ Hrest
    ipureintro
    rw [List.map_cons, List.map_cons, h]

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
theorem nodup_middle {first rest : List GoString} {name : GoString} :
    (first ++ name :: rest).Nodup ↔ name ∉ first ∧ (first ++ rest).Nodup ∧ name ∉ rest := by
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons]
  grind

omit [GooseSemantics] [GooseInterp] go_gctx in
theorem nodup_snoc {first : List Member} {member : Member} (h : (first.map (·.Name')).Nodup)
    (h' : member.Name' ∉ first.map (·.Name')) : ((first ++ [member]).map (·.Name')).Nodup := by
  rw [List.map_append, List.map_singleton, nodup_middle]
  exact ⟨h', by rwa [List.append_nil], List.not_mem_nil⟩

omit [GooseSemantics] [GooseInterp] go_gctx in
theorem next_member (first : List Member) (member : Member) :
    W64 (first.length : Int) + W64 1 = W64 ((first ++ [member]).length : Int) := by
  rw [List.length_append, List.length_singleton]; word

theorem wp_distinctMany (s : GoSlice) (dq : DFrac) (vs : List Member) :
    {{ (s ↦*{dq} vs : IProp GF) }} (App (Val (@! distinctMany)) (Val #s))
    {{ RET #(decide (vs.map (·.Name')).Nodup); (True : IProp GF) }} := by
  wp_start as Hs
  generalize Hr : decide (vs.map (·.Name')).Nodup = r
  wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := Bool)) with %seen Hseen
  ihave %Hlen := ownSlice_len $$ Hs
  ihave HI : (∃ (first rest : List Member) (m : Member) (names : GMap GoString Bool),
      "i" ∷ i_ptr ↦ W64 (first.length : Int) ∗ "m" ∷ m_ptr ↦ m ∗ "Hseen" ∷ seen ↦$ names ∗
      "%Hsplit" ∷ ⌜vs = first ++ rest⌝ ∗ "%Hfirst" ∷ ⌜(first.map (·.Name')).Nodup⌝ ∗
      "%Hnames" ∷ ⌜∀ name, (names !! name).getD false = true ↔ name ∈ first.map (·.Name')⌝ :
      IProp GF) $$ [i m Hseen]
  · iexists [], vs, _, ∅
    iframe
    ipureintro; simp
  wp_for HI
  subst Hsplit
  cases rest with
  | nil =>
    rw [List.append_nil] at *
    rw [loop_off (by word)]
    wp_auto
    obtain rfl : true = r := by rw [← Hr, _root_.decide_eq_true Hfirst]
    iapply HΦ; itrivial
  | cons member rest =>
  have Hlt : first.length + rest.length + 1 = sint.nat s.len := by
    simp at Hlen; omega
  rw [loop_on (by word)]
  wp_auto
  have Hi : sint.Z (W64 (first.length : Int)) = (first.length : Int) := by word
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index s _ _ dq member (by omega) $$ [Hs] as Hs
  · iframe Hs
    ipureintro
    rw [Hi]; simp
  wp_apply wp_map_lookup1 $$ [$Hseen] as Hseen
  have Hdup (h : member.Name' ∈ first.map (·.Name')) : false = r := by
    rw [← Hr, _root_.decide_eq_false fun h' => ?_]
    rw [List.map_append, List.map_cons, nodup_middle] at h'
    exact h'.1 h
  cases Hlookup : (names !! member.Name').getD false with
  | true =>
    have Hmem := (Hnames member.Name').1 Hlookup
    wp_auto
    wp_for_post
    obtain rfl := Hdup Hmem
    iapply HΦ; itrivial
  | false =>
    have Hmem : member.Name' ∉ first.map (·.Name') := fun h => by
      rw [(Hnames member.Name').2 h] at Hlookup; cases Hlookup
    wp_auto
    wp_apply wp_mapInsert $$ [$Hseen] as Hseen
    wp_for_post
    iframe
    iexists first ++ [member], rest, member, _
    rw [next_member]
    iframe
    ipureintro
    refine ⟨by simp, nodup_snoc Hfirst Hmem, fun name => ?_⟩
    rw [GMap.lookup_insert_eq_iff, List.map_append, List.mem_append, List.map_singleton,
      List.mem_singleton, ← Hnames name]
    by_cases h : member.Name' = name
    · simp [h]
    · simp [h, Ne.symm h]

theorem wp_distinct (s : GoSlice) (dq : DFrac) (vs : List Member) :
    {{ (s ↦*{dq} vs : IProp GF) }} (App (Val (@! distinct)) (Val #s))
    {{ RET #(decide (vs.map (·.Name')).Nodup); (True : IProp GF) }} := by
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  wp_auto
  wp_if_destruct
  · wp_apply wp_distinctMany $$ Hs
    iapply HΦ; itrivial
  generalize Hr : decide (vs.map (·.Name')).Nodup = r
  ihave HI : (∃ (first rest : List Member),
      "i" ∷ i_ptr ↦ W64 (first.length : Int) ∗
      "%Hsplit" ∷ ⌜vs = first ++ rest⌝ ∗ "%Hfirst" ∷ ⌜(first.map (·.Name')).Nodup⌝ : IProp GF) $$ [i]
  · iexists [], vs
    iframe
    ipureintro; simp
  wp_for HI
  subst Hsplit
  cases rest with
  | nil =>
    rw [List.append_nil] at *
    rw [loop_off (by word)]
    wp_auto
    obtain rfl : true = r := by rw [← Hr, _root_.decide_eq_true Hfirst]
    iapply HΦ; itrivial
  | cons member rest =>
  have Hlt : first.length + rest.length + 1 = sint.nat s.len := by
    simp at Hlen; omega
  rw [loop_on (by word)]
  wp_auto
  have Hi : sint.Z (W64 (first.length : Int)) = (first.length : Int) := by word
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index s _ _ dq member (by omega) $$ [Hs] as Hs
  · iframe Hs
    ipureintro
    rw [Hi]; simp
  have Hdup (h : member.Name' ∈ first.map (·.Name')) : false = r := by
    rw [← Hr, _root_.decide_eq_false fun h' => ?_]
    rw [List.map_append, List.map_cons, nodup_middle] at h'
    exact h'.1 h
  ihave HJ : (∃ (before after : List Member),
      "j" ∷ j_ptr ↦ W64 (before.length : Int) ∗
      "%Hsplit" ∷ ⌜first = before ++ after⌝ ∗
      "%Hother" ∷ ⌜member.Name' ∉ before.map (·.Name')⌝ : IProp GF) $$ [j]
  · iexists [], first
    iframe
    ipureintro; simp
  wp_for HJ
  subst Hsplit
  cases after with
  | nil =>
    rw [List.append_nil] at *
    rw [loop_off (by word)]
    wp_for_post
    iframe
    iexists before ++ [member], rest
    rw [next_member]
    iframe
    ipureintro
    exact ⟨by simp, nodup_snoc Hfirst Hother⟩
  | cons other after =>
    have Hlt' : before.length + after.length + 1 = (before ++ other :: after).length := by simp; omega
    rw [loop_on (by word)]
    wp_auto
    have Hj : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by word
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index s _ _ dq other (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hj]; simp
    by_cases Hname : member.Name' = other.Name'
    · rw [decide_true_of Hname]
      wp_auto
      wp_for_post
      wp_for_post
      obtain rfl := Hdup (by rw [Hname]; simp)
      iapply HΦ; itrivial
    · rw [decide_false_of Hname]
      wp_auto
      wp_for_post
      iframe
      iexists before ++ [other], after
      rw [next_member]
      iframe
      ipureintro
      refine ⟨by simp, ?_⟩
      rw [List.map_append, List.mem_append, List.map_singleton, List.mem_singleton]
      exact fun h => h.elim Hother Hname

end github_com.iasakura.wandler.json

end proof

end Perennial
