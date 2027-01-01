/-
The functions of the Go package `json` that make values and take them apart compute those of
`Wandler/Json/Value.lean`.
-/
module

public import Wandler.Proof.Json.Int

@[expose] public section

noncomputable section

namespace Wandler

/-- The members in front do not have the name. -/
theorem lookup_append {name : Bytes} {before after : List (Bytes × Json)}
    (h : ∀ member ∈ before, member.1 ≠ name) :
    (before ++ after).lookup name = after.lookup name := by
  induction before with
  | nil => rfl
  | cons member before ih =>
    rw [List.cons_append, List.lookup_cons, show (name == member.1) = false by
      simpa using fun e => h member (by simp) e.symm]
    exact ih fun m hm => h m (by simp [hm])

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

/-! ## Making values -/

/-- The members of an object that a caller of `Object` writes one by one. -/
theorem areMembers_nil : ⊢ areMembers (GF := GF) [] [] := by
  rw [areMembers]
  ipureintro; rfl

theorem areMembers_cons {name : Bytes} {v : Value} {value : Json} {vs : List Member}
    {members : List (Bytes × Json)} :
    isValue (GF := GF) v value ∗ areMembers vs members ⊢
      areMembers (Member.mk name v :: vs) ((name, value) :: members) := by
  rw [areMembers]
  iintro ⟨Hv, Hvs⟩
  iexists v, vs
  iframe
  ipureintro; rfl

theorem wp_Null :
    {{ (True : IProp GF) }} (App (Val (@! Null)) (Val #()))
    {{ (v : Value), RET #v; isValue v .null }} := by
  wp_start
  wp_auto
  iapply HΦ
  rw [isValue]
  ipureintro
  rfl

theorem wp_Bool (b : Bool) :
    {{ (True : IProp GF) }} (App (Val (@! Bool')) (Val #b))
    {{ (v : Value), RET #v; isValue v (.bool b) }} := by
  wp_start
  wp_auto
  cases b <;>
  · wp_auto
    iapply HΦ
    rw [isValue]
    ipureintro
    rfl

theorem wp_String (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! String)) (Val #s))
    {{ (v : Value), RET #v; isValue v (.string s) }} := by
  wp_start
  wp_auto
  iapply HΦ
  rw [isValue]
  ipureintro
  exact ⟨rfl, rfl⟩

/-- `Int(n)` is the number `n`, in decimal. -/
theorem wp_Int (n : w64) :
    {{ (True : IProp GF) }} (App (Val (@! Int')) (Val #n))
    {{ (v : Value), RET #v; isValue v (.int (sint.Z n)) }} := by
  wp_start
  wp_auto
  wp_apply wp_formatInt as %text %Htext
  iapply HΦ
  rw [Htext, isValue]
  ipureintro
  exact ⟨rfl, rfl⟩

/-- `Array(elements)` is the array of the values in the slice. The slice is given up: nobody may change it
after this. -/
theorem wp_Array (s : GoSlice) (dq : DFrac) (vs : List Value) (elements : List Json) :
    {{ (s ↦*{dq} vs ∗ areElements vs elements : IProp GF) }} (App (Val (@! Array)) (Val #s))
    {{ (v : Value), RET #v; isValue v (.array elements) }} := by
  wp_start as ⟨Hs, #Helements⟩
  iapply wp_fupd
  wp_auto
  irename «$v1» => Hp
  ipersist Hs
  ipersist Hp
  imodintro
  iapply HΦ
  rw [isValue]
  isplitr
  · ipureintro; rfl
  iexists _, vs
  iframe Hp
  iframe Hs
  iframe Helements

/-- `Object(members)` is the object with the members in the slice, which is given up too. -/
theorem wp_Object (s : GoSlice) (dq : DFrac) (vs : List Member) (members : List (Bytes × Json)) :
    {{ (s ↦*{dq} vs ∗ areMembers vs members : IProp GF) }} (App (Val (@! Object)) (Val #s))
    {{ (v : Value), RET #v; isValue v (.object members) }} := by
  wp_start as ⟨Hs, #Hmembers⟩
  iapply wp_fupd
  wp_auto
  irename «$v1» => Hp
  ipersist Hs
  ipersist Hp
  imodintro
  iapply HΦ
  rw [isValue]
  isplitr
  · ipureintro; rfl
  iexists _, vs
  iframe Hp
  iframe Hs
  iframe Hmembers

/-! ## Taking values apart -/

theorem wp_Value_IsNull (v : Value) (json : Json) :
    {{ (isValue v json : IProp GF) }} (App (Val (v @!! Value.ty @!! go!"IsNull")) (Val #()))
    {{ RET #(decide (json = .null)); (True : IProp GF) }} := by
  wp_start as #Hv
  ihave %Hkind := isValue_kind $$ Hv
  wp_auto
  rw [Hkind, show decide (kindOf json = W64 0) = decide (json = .null) by
    rcases json with _ | (_ | _) | _ | _ | _ | _ <;> simp [kindOf]]
  iapply HΦ
  ipureintro; trivial

theorem wp_Value_AsBool (v : Value) (json : Json) :
    {{ (isValue v json : IProp GF) }} (App (Val (v @!! Value.ty @!! go!"AsBool")) (Val #()))
    {{ (b ok : Bool), RET (PairV #b #ok); ⌜json.bool? = if ok then some b else none⌝ }} := by
  wp_start as #Hv
  ihave %Hkind := isValue_kind $$ Hv
  wp_auto
  rw [Hkind]
  rcases json with _ | (_ | _) | _ | _ | _ | _ <;>
  · simp only [kindOf]
    wp_auto
    iapply HΦ
    ipureintro
    first | rfl | (rw [Hkind]; rfl)

theorem wp_clone (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! clone)) (Val #s))
    {{ RET #s; (True : IProp GF) }} := by
  wp_start
  wp_auto
  wp_apply wp_string_to_bytes as %bytes ⟨Hbytes, -⟩
  wp_apply wp_bytes_to_string $$ [$Hbytes] as Hbytes
  iapply HΦ
  ipureintro; trivial

theorem wp_Value_AsString (v : Value) (json : Json) :
    {{ (isValue v json : IProp GF) }} (App (Val (v @!! Value.ty @!! go!"AsString")) (Val #()))
    {{ (s : GoString) (ok : Bool), RET (PairV #s #ok);
        ⌜json.string? = if ok then some s else none⌝ }} := by
  wp_start as #Hv
  ihave %Hkind := isValue_kind $$ Hv
  wp_auto
  rw [Hkind]
  cases json with
  | string text =>
    rw [isValue]
    icases Hv with %Hv
    simp only [kindOf]
    wp_auto
    wp_apply wp_clone
    iapply HΦ
    ipureintro
    rw [Hv.2]; rfl
  | bool b =>
    cases b <;>
    · simp only [kindOf]
      wp_auto
      iapply HΦ
      ipureintro
      rfl
  | _ =>
    simp only [kindOf]
    wp_auto
    iapply HΦ
    ipureintro
    rfl

theorem wp_Value_AsNumber (v : Value) (json : Json) :
    {{ (isValue v json : IProp GF) }} (App (Val (v @!! Value.ty @!! go!"AsNumber")) (Val #()))
    {{ (s : GoString) (ok : Bool), RET (PairV #s #ok);
        ⌜json.number? = if ok then some s else none⌝ }} := by
  wp_start as #Hv
  ihave %Hkind := isValue_kind $$ Hv
  wp_auto
  rw [Hkind]
  cases json with
  | number text =>
    rw [isValue]
    icases Hv with %Hv
    simp only [kindOf]
    wp_auto
    wp_apply wp_clone
    iapply HΦ
    ipureintro
    rw [Hv.2]; rfl
  | bool b =>
    cases b <;>
    · simp only [kindOf]
      wp_auto
      iapply HΦ
      ipureintro
      rfl
  | _ =>
    simp only [kindOf]
    wp_auto
    iapply HΦ
    ipureintro
    rfl

theorem wp_Value_AsInt (v : Value) (json : Json) :
    {{ (isValue v json : IProp GF) }} (App (Val (v @!! Value.ty @!! go!"AsInt")) (Val #()))
    {{ (n : w64) (ok : Bool), RET (PairV #n #ok);
        ⌜json.int64? = if ok then some (sint.Z n) else none⌝ }} := by
  wp_start as #Hv
  ihave %Hkind := isValue_kind $$ Hv
  wp_auto
  rw [Hkind]
  cases json with
  | number text =>
    rw [isValue]
    icases Hv with %Hv
    simp only [kindOf]
    wp_auto
    wp_apply wp_parseInt as %n %ok %Hn
    iapply HΦ
    ipureintro
    rw [← Hv.2, Hn]
  | bool b =>
    cases b <;>
    · simp only [kindOf]
      wp_auto
      iapply HΦ
      ipureintro
      rfl
  | _ =>
    simp only [kindOf]
    wp_auto
    iapply HΦ
    ipureintro
    rfl

/-- `v.AsArray()` is the slice of the elements of an array, which nobody changes. -/
theorem wp_Value_AsArray (v : Value) (json : Json) :
    {{ (isValue v json : IProp GF) }} (App (Val (v @!! Value.ty @!! go!"AsArray")) (Val #()))
    {{ (s : GoSlice) (ok : Bool), RET (PairV #s #ok);
        if ok then ∃ (vs : List Value) (elements : List Json), ⌜json = .array elements⌝ ∗
            s ↦*□ vs ∗ areElements vs elements
          else ⌜json.array? = none⌝ }} := by
  wp_start as #Hv
  ihave %Hkind := isValue_kind $$ Hv
  wp_auto
  rw [Hkind]
  cases json with
  | array elements =>
    rw [show kindOf (.array elements) = W64 5 from rfl, isValue]
    icases Hv with ⟨-, %p, %vs, #Hp, #Hs, #Helements⟩
    iStructNamed Hp
    wp_auto
    iapply HΦ $$ %_ %true
    rw [ite_eq_left rfl]
    iexists vs, elements
    iframe #
    ipureintro; rfl
  | bool b =>
    cases b <;>
    · simp only [kindOf]
      wp_auto
      iapply HΦ $$ %_ %false
      rw [ite_eq_right (by decide)]
      ipureintro
      rfl
  | _ =>
    simp only [kindOf]
    wp_auto
    iapply HΦ $$ %_ %false
    rw [ite_eq_right (by decide)]
    ipureintro
    rfl

/-- `v.AsObject()` is the slice of the members of an object, in their order. -/
theorem wp_Value_AsObject (v : Value) (json : Json) :
    {{ (isValue v json : IProp GF) }} (App (Val (v @!! Value.ty @!! go!"AsObject")) (Val #()))
    {{ (s : GoSlice) (ok : Bool), RET (PairV #s #ok);
        if ok then ∃ (vs : List Member) (members : List (Bytes × Json)), ⌜json = .object members⌝ ∗
            s ↦*□ vs ∗ areMembers vs members
          else ⌜json.object? = none⌝ }} := by
  wp_start as #Hv
  ihave %Hkind := isValue_kind $$ Hv
  wp_auto
  rw [Hkind]
  cases json with
  | object members =>
    rw [show kindOf (.object members) = W64 6 from rfl, isValue]
    icases Hv with ⟨-, %p, %vs, #Hp, #Hs, #Hmembers⟩
    iStructNamed Hp
    wp_auto
    iapply HΦ $$ %_ %true
    rw [ite_eq_left rfl]
    iexists vs, members
    iframe #
    ipureintro; rfl
  | bool b =>
    cases b <;>
    · simp only [kindOf]
      wp_auto
      iapply HΦ $$ %_ %false
      rw [ite_eq_right (by decide)]
      ipureintro
      rfl
  | _ =>
    simp only [kindOf]
    wp_auto
    iapply HΦ $$ %_ %false
    rw [ite_eq_right (by decide)]
    ipureintro
    rfl

/-- `v.Lookup(name)` is the value of the member with this name. -/
theorem wp_Value_Lookup (v : Value) (json : Json) (name : GoString) :
    {{ (isValue v json : IProp GF) }}
      (App (Val (v @!! Value.ty @!! go!"Lookup")) (Val #name))
    {{ (member : Value) (ok : Bool), RET (PairV #member #ok);
        match json.lookup name with
        | some value => ⌜ok = true⌝ ∗ isValue member value
        | none => ⌜ok = false⌝ ∗ isValue member .null }} := by
  wp_start as #Hv
  ihave %Hkind := isValue_kind $$ Hv
  wp_auto
  rw [Hkind]
  cases json with
  | object members =>
    rw [show kindOf (.object members) = W64 6 from rfl, isValue]
    icases Hv with ⟨-, %p, %vs, #Hp, #Hs, #Hmembers⟩
    iStructNamed Hp
    wp_auto
    ihave %Hlen := ownSlice_len $$ Hs
    ihave %Hlen' := areMembers_length members vs $$ Hmembers
    ihave HI : (∃ (before after : List (Bytes × Json)) (first rest : List Member) (m : Member),
        "i" ∷ i_ptr ↦ W64 (first.length : Int) ∗ "m" ∷ m_ptr ↦ m ∗
        "%Hsplit" ∷ ⌜members = before ++ after ∧ vs = first ++ rest⌝ ∗
        "#Hrest" ∷ areMembers rest after ∗
        "%Hother" ∷ ⌜∀ member ∈ before, member.1 ≠ name⌝ : IProp GF) $$ [i m]
    · iexists [], members, [], vs, _
      iframe ∗ #
      ipureintro; simp
    wp_for HI
    obtain ⟨rfl, rfl⟩ := Hsplit
    cases after with
    | nil =>
      rw [areMembers]
      icases Hrest with %Hrest
      subst Hrest
      rw [List.append_nil] at *
      rw [loop_off (by word)]
      wp_auto
      iapply HΦ
      rw [Json.lookup, lookup_append Hother, List.lookup_nil]
      dsimp only
      rw [isValue]
      ipureintro
      exact ⟨rfl, rfl⟩
    | cons member after =>
    obtain ⟨memberName, value⟩ := member
    rw [areMembers]
    icases Hrest with ⟨%w, %rest', %Hw, #Hw, #Hrest⟩
    subst Hw
    have Hlt : first.length + rest'.length + 1 = sint.nat p.members'.len := by
      simp at Hlen; omega
    rw [loop_on (by word)]
    wp_auto
    have Hi : sint.Z (W64 (first.length : Int)) = (first.length : Int) := by word
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index p.members' _ _ DFrac.discard (Member.mk memberName w) (by omega) $$ []
    · iframe Hs
      ipureintro
      rw [Hi]; simp
    iintro -
    wp_auto
    by_cases Hname : memberName = name
    · rw [decide_true_of Hname]
      wp_auto
      wp_for_post
      iapply HΦ
      rw [Json.lookup, lookup_append Hother, List.lookup_cons, Hname, beq_self_eq_true]
      dsimp only
      iframe Hw
      ipureintro; rfl
    · rw [decide_false_of Hname]
      wp_auto
      wp_for_post
      iframe
      iexists before ++ [(memberName, value)], after, first ++ [Member.mk memberName w], rest', _
      rw [show W64 (first.length : Int) + W64 1 =
          W64 ((first ++ [Member.mk memberName w]).length : Int) by
        simp only [List.length_append, List.length_singleton]; word]
      iframe ∗ #
      ipureintro
      refine ⟨⟨by simp, by simp⟩, ?_⟩
      intro member hmember
      rcases List.mem_append.1 hmember with h | h
      · exact Hother member h
      · rw [List.mem_singleton.1 h]; exact Hname
  | bool b =>
    cases b <;>
    · simp only [kindOf]
      wp_auto
      iapply HΦ
      simp only [Json.lookup, isValue]
      ipureintro
      exact ⟨trivial, rfl⟩
  | _ =>
    simp only [kindOf]
    wp_auto
    iapply HΦ
    simp only [Json.lookup, isValue]
    ipureintro
    exact ⟨trivial, rfl⟩

/-- `v.Get(name)` is the value of the member with this name, or null. -/
theorem wp_Value_Get (v : Value) (json : Json) (name : GoString) :
    {{ (isValue v json : IProp GF) }}
      (App (Val (v @!! Value.ty @!! go!"Get")) (Val #name))
    {{ (member : Value), RET #member; isValue member (json.get name) }} := by
  wp_start as #Hv
  wp_auto
  wp_apply wp_Value_Lookup v json name $$ [$Hv] as %member %ok Hmember
  iapply HΦ
  rw [Json.get]
  cases json.lookup name with
  | none => icases Hmember with ⟨-, H⟩; rw [Option.getD_none]; iexact H
  | some value => icases Hmember with ⟨-, H⟩; rw [Option.getD_some]; iexact H

end github_com.iasakura.wandler.json

end proof

end Perennial
