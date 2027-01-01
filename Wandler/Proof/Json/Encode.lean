/-
The Go function `Value.Encode` computes `Json.encode` (`Wandler/Json/Encode.lean`).
-/
module

public import Wandler.Proof.Json.Write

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

variable (GF) in
/-- `appendValue(b, v)` writes the JSON value `json`, for each `v` that is this value. -/
def WritesValue (json : Json) : Prop :=
  ∀ (v : Value) (b : GoSlice) (text : Bytes),
    {{ (isValue v json ∗ b ↦* text ∗ ownSliceCap w8 b (DFrac.own 1) : IProp GF) }}
      (App (App (Val (@! appendValue)) (Val #b)) (Val #v))
    {{ (b' : GoSlice), RET #b';
        b' ↦* (text ++ json.encode) ∗ ownSliceCap w8 b' (DFrac.own 1) }}

theorem writesValue_plain {json : Json} (harray : ∀ elements, json ≠ .array elements)
    (hobject : ∀ members, json ≠ .object members) : WritesValue GF json := by
  intro v b text
  wp_start as ⟨#Hv, Hb, Hcap⟩
  ihave %Hkind := isValue_kind $$ Hv
  obtain ⟨kind, text', parts⟩ := v
  obtain rfl : kind = kindOf json := Hkind
  cases json with
  | array elements => exact absurd rfl (harray elements)
  | object members => exact absurd rfl (hobject members)
  | string text =>
    simp only [isValue]
    icases Hv with %Hv
    obtain rfl : text' = text := Hv.2
    simp only [kindOf]
    wp_auto
    wp_apply wp_appendString $$ [$Hb $Hcap] as %b' ⟨Hb, Hcap⟩
    iapply HΦ
    iframe Hcap
    iframe
  | number text =>
    simp only [isValue]
    icases Hv with %Hv
    obtain rfl : text' = text := Hv.2
    simp only [kindOf]
    wp_auto
    wp_apply wp_string_to_bytes as %more ⟨Hmore, -⟩
    wp_apply wp_slice_append $$ [$Hb $Hcap $Hmore] as %b' ⟨Hb, Hcap, -⟩
    iapply HΦ
    iframe Hcap
    iframe
  | bool value =>
    cases value with
    | false =>
      simp only [kindOf]
      wp_auto
      wp_apply wp_string_to_bytes as %more ⟨Hmore, -⟩
      wp_apply wp_slice_append $$ [$Hb $Hcap $Hmore] as %b' ⟨Hb, Hcap, -⟩
      iapply HΦ
      iframe Hcap
      iframe
    | true =>
      simp only [kindOf]
      wp_auto
      wp_apply wp_string_to_bytes as %more ⟨Hmore, -⟩
      wp_apply wp_slice_append $$ [$Hb $Hcap $Hmore] as %b' ⟨Hb, Hcap, -⟩
      iapply HΦ
      iframe Hcap
      iframe
  | null =>
    simp only [kindOf]
    wp_auto
    wp_apply wp_string_to_bytes as %more ⟨Hmore, -⟩
    wp_apply wp_slice_append $$ [$Hb $Hcap $Hmore] as %b' ⟨Hb, Hcap, -⟩
    iapply HΦ
    iframe Hcap
    iframe

theorem writesValue_array {elements : List Json}
    (ih : ∀ element ∈ elements, WritesValue GF element) :
    WritesValue GF (.array elements) := by
  intro v b text
  wp_start as ⟨#Hv, Hb, Hcap⟩
  rw [isValue]
  icases Hv with ⟨%Hkind, %p, %vs, #Hp, #Hs, #Hitems⟩
  obtain ⟨kind, text', parts⟩ := v
  obtain rfl : kind = W64 5 := Hkind
  iStructNamed Hp
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hb $Hcap $Hsl] as %b₀ ⟨Hb, Hcap, -⟩
  ihave %Hlen := ownSlice_len $$ Hs
  rename_i index_ptr
  irename i => Hi
  ihave HI : (∃ (before after : List (Json)) (first rest : List Value) (e : Value) (index : w64)
      (out : GoSlice), "Hi" ∷ i_ptr ↦ W64 (first.length : Int) ∗ "element" ∷ element_ptr ↦ e ∗
      "i" ∷ index_ptr ↦ index ∗ "b" ∷ b_ptr ↦ out ∗
      "Hb" ∷ out ↦* (text ++ [W8 91] ++ Json.encodeElements before) ∗
      "Hcap" ∷ ownSliceCap w8 out (DFrac.own 1) ∗
      "%Hsplit" ∷ ⌜elements = before ++ after ∧ vs = first ++ rest ∧ before.length = first.length⌝ ∗
      "#Hrest" ∷ areElements rest after : IProp GF) $$ [Hi i element b Hb Hcap]
  · iexists [], elements, [], vs, _, _, b₀
    iframe ∗ #
    rw [Json.encodeElements, List.append_nil]
    iframe Hb
    ipureintro; simp
  wp_for HI
  obtain ⟨rfl, rfl, Hsame⟩ := Hsplit
  cases after with
  | nil =>
    rw [areElements]
    icases Hrest with %Hrest
    subst Hrest
    rw [List.append_nil] at *
    rw [loop_off (by word)]
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %last ⟨Hlast, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $Hlast] as %b₁ ⟨Hb, Hcap, -⟩
    iapply HΦ
    iframe Hcap
    rw [Json.encode, show ascii "[" = [W8 91] from rfl, show ascii "]" = [W8 93] from rfl]
    simp only [List.append_assoc, List.append_nil]
    iframe
  | cons json after =>
    rw [areElements]
    icases Hrest with ⟨%w, %rest', %Hw, #Hw, #Hrest⟩
    subst Hw
    have Hlt : first.length + rest'.length + 1 = sint.nat p.elements'.len := by
      simp at Hlen; omega
    rw [loop_on (by word)]
    wp_auto
    have Hindex : sint.Z (W64 (first.length : Int)) = (first.length : Int) := by word
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index p.elements' _ _ DFrac.discard w (by omega) $$ []
    · iframe Hs
      ipureintro
      rw [Hindex]; simp
    iintro -
    wp_auto
    wp_join iprop(∃ out' : GoSlice, "b" ∷ b_ptr ↦ out' ∗
        "Hb" ∷ out' ↦* (text ++ [W8 91] ++
          (Json.encodeElements before ++ if before = [] then [] else [0x2C])) ∗
        "Hcap" ∷ ownSliceCap w8 out' (DFrac.own 1)) with [b Hb Hcap] as ⟨%out', b, Hb, Hcap⟩
    · have hbefore : before = [] := List.length_eq_zero_iff.1 (by rw [Hsame]; word)
      subst hbefore
      iexists out
      iframe
    · have hbefore : before ≠ [] := by
        rintro rfl
        obtain rfl := List.length_eq_zero_iff.1 Hsame.symm
        exact absurd rfl ‹¬ _›
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %comma ⟨Hcomma, -⟩
      wp_auto
      wp_apply wp_slice_append $$ [$Hb $Hcap $Hcomma] as %b₁ ⟨Hb, Hcap, -⟩
      wp_join_done
      iexists b₁
      iframe
      rw [ite_eq_right hbefore, ← List.append_assoc]
      iframe
    wp_apply ih json (by simp) _ _ _ $$ [$Hw $Hb $Hcap] as %b₂ ⟨Hb, Hcap⟩
    wp_for_post
    iframe
    iexists before ++ [json], after, first ++ [w], rest', w, _, b₂
    rw [show W64 (first.length : Int) + W64 1 = W64 ((first ++ [w]).length : Int) by
      simp only [List.length_append, List.length_singleton]; word]
    iframe ∗ #
    rw [encodeElements_snoc]
    simp only [List.append_assoc]
    iframe
    ipureintro
    refine ⟨by simp, by simp, by simp [Hsame]⟩

theorem writesValue_object {members : List (Bytes × Json)}
    (ih : ∀ member ∈ members, WritesValue GF member.2) :
    WritesValue GF (.object members) := by
  intro v b text
  wp_start as ⟨#Hv, Hb, Hcap⟩
  rw [isValue]
  icases Hv with ⟨%Hkind, %p, %vs, #Hp, #Hs, #Hitems⟩
  obtain ⟨kind, text', parts⟩ := v
  obtain rfl : kind = W64 6 := Hkind
  iStructNamed Hp
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hb $Hcap $Hsl] as %b₀ ⟨Hb, Hcap, -⟩
  ihave %Hlen := ownSlice_len $$ Hs
  rename_i index_ptr
  irename i => Hi
  ihave HI : (∃ (before after : List (Bytes × Json)) (first rest : List Member) (e : Member)
      (index : w64) (out : GoSlice), "Hi" ∷ i_ptr ↦ W64 (first.length : Int) ∗ "member" ∷ member_ptr ↦ e ∗
      "i" ∷ index_ptr ↦ index ∗ "b" ∷ b_ptr ↦ out ∗
      "Hb" ∷ out ↦* (text ++ [W8 123] ++ Json.encodeMembers before) ∗
      "Hcap" ∷ ownSliceCap w8 out (DFrac.own 1) ∗
      "%Hsplit" ∷ ⌜members = before ++ after ∧ vs = first ++ rest ∧ before.length = first.length⌝ ∗
      "#Hrest" ∷ areMembers rest after : IProp GF) $$ [Hi i member b Hb Hcap]
  · iexists [], members, [], vs, _, _, b₀
    iframe ∗ #
    rw [Json.encodeMembers, List.append_nil]
    iframe Hb
    ipureintro; simp
  wp_for HI
  obtain ⟨rfl, rfl, Hsame⟩ := Hsplit
  cases after with
  | nil =>
    rw [areMembers]
    icases Hrest with %Hrest
    subst Hrest
    rw [List.append_nil] at *
    rw [loop_off (by word)]
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %last ⟨Hlast, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $Hlast] as %b₁ ⟨Hb, Hcap, -⟩
    iapply HΦ
    iframe Hcap
    rw [Json.encode, show ascii "{" = [W8 123] from rfl, show ascii "}" = [W8 125] from rfl]
    simp only [List.append_assoc, List.append_nil]
    iframe
  | cons pair after =>
    obtain ⟨name, json⟩ := pair
    rw [areMembers]
    icases Hrest with ⟨%w, %rest', %Hw, #Hw, #Hrest⟩
    subst Hw
    have Hlt : first.length + rest'.length + 1 = sint.nat p.members'.len := by
      simp at Hlen; omega
    rw [loop_on (by word)]
    wp_auto
    have Hindex : sint.Z (W64 (first.length : Int)) = (first.length : Int) := by word
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index p.members' _ _ DFrac.discard (Member.mk name w) (by omega) $$ []
    · iframe Hs
      ipureintro
      rw [Hindex]; simp
    iintro -
    wp_auto
    wp_join iprop(∃ out' : GoSlice, "b" ∷ b_ptr ↦ out' ∗
        "Hb" ∷ out' ↦* (text ++ [W8 123] ++
          (Json.encodeMembers before ++ if before = [] then [] else [0x2C])) ∗
        "Hcap" ∷ ownSliceCap w8 out' (DFrac.own 1)) with [b Hb Hcap] as ⟨%out', b, Hb, Hcap⟩
    · have hbefore : before = [] := List.length_eq_zero_iff.1 (by rw [Hsame]; word)
      subst hbefore
      iexists out
      iframe
    · have hbefore : before ≠ [] := by
        rintro rfl
        obtain rfl := List.length_eq_zero_iff.1 Hsame.symm
        exact absurd rfl ‹¬ _›
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %comma ⟨Hcomma, -⟩
      wp_auto
      wp_apply wp_slice_append $$ [$Hb $Hcap $Hcomma] as %b₁ ⟨Hb, Hcap, -⟩
      wp_join_done
      iexists b₁
      iframe
      rw [ite_eq_right hbefore, ← List.append_assoc]
      iframe
    wp_apply wp_appendString $$ [$Hb $Hcap] as %b₃ ⟨Hb, Hcap⟩
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %colon ⟨Hcolon, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $Hcolon] as %b₄ ⟨Hb, Hcap, -⟩
    wp_apply ih (name, json) (by simp) _ _ _ $$ [$Hw $Hb $Hcap] as %b₂ ⟨Hb, Hcap⟩
    wp_for_post
    iframe
    iexists before ++ [(name, json)], after, first ++ [Member.mk name w], rest', Member.mk name w, _, b₂
    rw [show W64 (first.length : Int) + W64 1 = W64 ((first ++ [Member.mk name w]).length : Int) by
      simp only [List.length_append, List.length_singleton]; word]
    iframe ∗ #
    rw [encodeMembers_snoc]
    simp only [List.append_assoc]
    iframe
    ipureintro
    refine ⟨by simp, by simp, by simp [Hsame]⟩

set_option linter.unusedSectionVars false in
mutual

theorem writesValue : (json : Json) → WritesValue GF json
  | .null | .bool _ | .number _ | .string _ => writesValue_plain nofun nofun
  | .array elements => writesValue_array (writesElements elements)
  | .object members => writesValue_object (writesMembers members)

theorem writesElements : (elements : List Json) → ∀ element ∈ elements, WritesValue GF element
  | [] => nofun
  | element :: elements => List.forall_mem_cons.2 ⟨writesValue element, writesElements elements⟩

theorem writesMembers : (members : List (Bytes × Json)) → ∀ member ∈ members, WritesValue GF member.2
  | [] => nofun
  | (_, value) :: members => List.forall_mem_cons.2 ⟨writesValue value, writesMembers members⟩

end

/-- `v.Encode()` is the text `Json.encode` of the value. -/
theorem wp_Value_Encode (v : Value) (json : Json) :
    {{ (isValue v json : IProp GF) }} (App (Val (v @!! Value.ty @!! go!"Encode")) (Val #()))
    {{ RET #(json.encode : GoString); (True : IProp GF) }} := by
  wp_start as #Hv
  wp_auto
  ihave Hnil : (slice.nil ↦* ([] : Bytes) : IProp GF) $$ []
  · iapply ownSlice_nil
  ihave Hcap : (ownSliceCap w8 slice.nil (DFrac.own 1) : IProp GF) $$ []
  · iapply ownSliceCap_empty _ rfl (by decide)
  wp_apply writesValue json v _ _ $$ [$Hv $Hnil $Hcap] as %b ⟨Hb, -⟩
  wp_apply wp_bytes_to_string $$ Hb as -
  rw [List.nil_append]
  iapply HΦ; itrivial

end github_com.iasakura.wandler.json

end proof

end Perennial
