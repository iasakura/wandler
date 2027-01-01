/-
The Go functions that look at the fields of an HTTP/2 message one by one (`h2message.go`): which
fields are allowed, and where the pseudo-header fields end.
-/
module

public import Wandler.Http.H2.ReadSteps
public import Wandler.Proof.Hpack.Static
public import Wandler.Proof.Parse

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

theorem wp_isLowerField (name value : GoString) :
    {{ (True : IProp GF) }} (App (App (Val (@! isLowerField)) (Val #name)) (Val #value))
    {{ RET #(decide (H2.ValidField ⟨name, value⟩)); (True : IProp GF) }} := by
  wp_start
  have Hvalid : decide (H2.ValidField ⟨name, value⟩) =
      ((decide (name ≠ []) && name.all Byte.isToken) &&
        (decide (Bytes.toLower name = name) && (value.all Byte.isFieldValue &&
          decide (Bytes.trim value = value)))) := by
    rw [Bool.eq_iff_iff]
    simp only [H2.ValidField, Wandler.Field.WellFormed, decide_eq_true_eq, Bool.and_eq_true]
    grind
  rw [Hvalid]
  wp_auto
  wp_apply wp_isToken
  cases (decide (name ≠ []) && name.all Byte.isToken) with
  | false =>
    simp only [Bool.false_and]
    wp_auto; iapply HΦ; ipureintro; trivial
  | true =>
  wp_auto
  wp_apply wp_equalLower
  cases decide (Bytes.toLower name = name) with
  | false =>
    simp only [Bool.false_and, Bool.true_and]
    wp_auto; iapply HΦ; ipureintro; trivial
  | true =>
  wp_auto
  wp_apply wp_isFieldValue
  cases value.all Byte.isFieldValue with
  | false =>
    simp only [Bool.false_and, Bool.true_and]
    wp_auto; iapply HΦ; ipureintro; trivial
  | true =>
  wp_auto
  wp_apply wp_trim
  simp only [Bool.true_and]
  iapply HΦ; ipureintro; trivial

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
/-- What `isH2Field` checks. That a field is not a pseudo-header field follows. -/
theorem isRegular_iff {field : Wandler.Field} :
    H2.IsRegular field ↔ H2.ValidField field ∧ field.name ∉ H2.connectionSpecific ∧
      (field.name = ascii "te" → field.value = ascii "trailers") :=
  ⟨fun h => h.2, fun h => ⟨H2.isPseudo_wellFormed h.1.1, h⟩⟩

theorem wp_isH2Field (name value : GoString) :
    {{ (True : IProp GF) }} (App (App (Val (@! isH2Field)) (Val #name)) (Val #value))
    {{ RET #(decide (H2.IsRegular ⟨name, value⟩)); (True : IProp GF) }} := by
  wp_start
  have Hregular : decide (H2.IsRegular ⟨name, value⟩) = decide (H2.ValidField ⟨name, value⟩ ∧
      name ∉ H2.connectionSpecific ∧ (name = ascii "te" → value = ascii "trailers")) :=
    decide_eq_decide.2 isRegular_iff
  rw [Hregular]
  wp_auto
  wp_apply wp_isLowerField
  by_cases Hvalid : H2.ValidField ⟨name, value⟩
  · rw [decide_true_of Hvalid]
    wp_auto
    by_cases Hte : name = go!"te"
    · subst Hte
      rw [decide_true_of rfl]
      wp_auto
      rw [show decide (H2.ValidField ⟨go!"te", value⟩ ∧ go!"te" ∉ H2.connectionSpecific ∧
          (go!"te" = ascii "te" → value = ascii "trailers")) = decide (value = go!"trailers") from
        decide_eq_decide.2 ⟨fun h => h.2.2 (by decide), fun h => ⟨Hvalid, by decide, fun _ => h⟩⟩]
      iapply HΦ; ipureintro; trivial
    · rw [decide_false_of Hte]
      wp_auto
      generalize Hr : decide (H2.ValidField ⟨name, value⟩ ∧ name ∉ H2.connectionSpecific ∧
          (name = ascii "te" → value = ascii "trailers")) = r
      have Hspecific {other : GoString} (mem : other ∈ H2.connectionSpecific)
          (same : name = other) : false = r := by
        rw [← Hr, decide_false_of fun h => h.2.1 (same ▸ mem)]
      by_cases Hname1 : name = go!"connection"
      · rw [decide_true_of Hname1]
        wp_auto
        obtain rfl := Hspecific (by decide) Hname1
        iapply HΦ; ipureintro; trivial
      rw [decide_false_of Hname1]
      wp_auto
      by_cases Hname2 : name = go!"proxy-connection"
      · rw [decide_true_of Hname2]
        wp_auto
        obtain rfl := Hspecific (by decide) Hname2
        iapply HΦ; ipureintro; trivial
      rw [decide_false_of Hname2]
      wp_auto
      by_cases Hname3 : name = go!"keep-alive"
      · rw [decide_true_of Hname3]
        wp_auto
        obtain rfl := Hspecific (by decide) Hname3
        iapply HΦ; ipureintro; trivial
      rw [decide_false_of Hname3]
      wp_auto
      by_cases Hname4 : name = go!"transfer-encoding"
      · rw [decide_true_of Hname4]
        wp_auto
        obtain rfl := Hspecific (by decide) Hname4
        iapply HΦ; ipureintro; trivial
      rw [decide_false_of Hname4]
      wp_auto
      by_cases Hname5 : name = go!"upgrade"
      · rw [decide_true_of Hname5, Bool.not_true]
        obtain rfl := Hspecific (by decide) Hname5
        iapply HΦ; ipureintro; trivial
      rw [decide_false_of Hname5, Bool.not_false]
      obtain rfl : true = r := by
        have Hother : name ∉ H2.connectionSpecific := by
          simp only [H2.connectionSpecific, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨Hname1, Hname2, Hname3, Hname4, Hname5⟩
        rw [← Hr, decide_true_of ⟨Hvalid, Hother, fun h => absurd h Hte⟩]
      iapply HΦ; ipureintro; trivial
  · rw [decide_false_of Hvalid]
    wp_auto
    rw [decide_false_of fun h => Hvalid h.1]
    iapply HΦ; ipureintro; trivial

theorem wp_pseudoValue (s : GoSlice) (fields : List Wandler.Field) (name : GoString) (dq : DFrac) :
    {{ (s ↦*{dq} fields.map Wandler.Field.toGo : IProp GF) }}
      (App (App (Val (@! pseudoValue)) (Val #s)) (Val #name))
    {{ RET (PairV #((H2.pseudoValue name fields).getD []) #((H2.pseudoValue name fields).isSome));
        s ↦*{dq} fields.map Wandler.Field.toGo }} := by
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : fields.length = sint.nat s.len ∧ fields.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  ihave HI : (∃ (before after : List Wandler.Field) (f : Field),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "f" ∷ f_ptr ↦ f ∗
      "%Hsplit" ∷ ⌜fields = before ++ after⌝ ∗
      "%Hrest" ∷ ⌜H2.pseudoValue name fields = H2.pseudoValue name after⌝ : IProp GF) $$ [i f]
  · iexists [], fields, _
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  wp_for HI
  rw [Hrest]
  cases after with
  | nil =>
    rw [List.append_nil] at Hsplit
    rw [loop_off (by rw [← Hsplit]; word)]
    wp_auto
    rw [show H2.pseudoValue name [] = none from rfl]
    simp only [Option.getD_none, Option.isSome_none]
    iapply HΦ $$ Hs
  | cons field after =>
    have Hlt : before.length + after.length + 1 = fields.length := by simp [Hsplit]; omega
    rw [loop_on (by word)]
    wp_auto
    have Hi : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by word
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index s _ _ _ field.toGo (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hi, Hsplit]; simp
    by_cases Hname : field.name = name
    · have Hfound : H2.pseudoValue name (field :: after) = some field.value := by
        simp [H2.pseudoValue, Hname]
      rw [Hfound, decide_true_of Hname]
      wp_auto
      wp_for_post
      simp only [Option.getD_some, Option.isSome_some]
      iapply HΦ $$ Hs
    · have Hnext : H2.pseudoValue name (field :: after) = H2.pseudoValue name after := by
        simp [H2.pseudoValue, Hname]
      rw [decide_false_of Hname]
      wp_auto
      wp_for_post
      iframe
      iexists before ++ [field], after, field.toGo
      rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
        simp only [List.length_append, List.length_singleton]; word]
      iframe
      ipureintro
      exact ⟨by simp [Hsplit], Hnext⟩

theorem wp_isH2Trailer (s : GoSlice) (fields : List Wandler.Field) (dq : DFrac) :
    {{ (s ↦*{dq} fields.map Wandler.Field.toHpack : IProp GF) }}
      (App (Val (@! isH2Trailer)) (Val #s))
    {{ RET #(decide (H2.IsTrailerSection fields));
        s ↦*{dq} fields.map Wandler.Field.toHpack }} := by
  wp_start as Hs
  rw [show decide (H2.IsTrailerSection fields) = decide (∀ field ∈ fields, H2.ValidField field) from
    decide_eq_decide.2 ⟨fun h => h.2, fun h =>
      ⟨fun field mem => H2.isPseudo_wellFormed (h field mem).1, h⟩⟩]
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : fields.length = sint.nat s.len ∧ fields.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  ihave HI : (∃ (before after : List Wandler.Field) (f : hpack.Field),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "f" ∷ f_ptr ↦ f ∗
      "%Hsplit" ∷ ⌜fields = before ++ after⌝ ∗
      "%Hbefore" ∷ ⌜∀ field ∈ before, H2.ValidField field⌝ : IProp GF) $$ [i f]
  · iexists [], fields, _
    iframe
    ipureintro; exact ⟨rfl, fun _ h => by cases h⟩
  wp_for HI
  cases after with
  | nil =>
    rw [List.append_nil] at Hsplit
    rw [loop_off (by rw [← Hsplit]; word)]
    wp_auto
    rw [Hsplit, decide_true_of Hbefore]
    iapply HΦ $$ Hs
  | cons field after =>
    have Hlt : before.length + after.length + 1 = fields.length := by simp [Hsplit]; omega
    rw [loop_on (by word)]
    wp_auto
    have Hi : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by word
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index s _ _ _ field.toHpack (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hi, Hsplit]; simp
    wp_apply wp_isLowerField
    by_cases Hvalid : H2.ValidField field
    · rw [decide_true_of (P := H2.ValidField ⟨field.name, field.value⟩) Hvalid]
      wp_auto
      wp_for_post
      iframe
      iexists before ++ [field], after, field.toHpack
      rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
        simp only [List.length_append, List.length_singleton]; word]
      iframe
      ipureintro
      refine ⟨by simp [Hsplit], fun other mem => ?_⟩
      rcases List.mem_append.1 mem with mem | mem
      · exact Hbefore other mem
      · exact List.mem_singleton.1 mem ▸ Hvalid
    · rw [decide_false_of (P := H2.ValidField ⟨field.name, field.value⟩) Hvalid]
      wp_auto
      wp_for_post
      rw [decide_false_of (P := ∀ field ∈ fields, H2.ValidField field) fun h =>
        Hvalid (h field (by simp [Hsplit]))]
      iapply HΦ $$ Hs

/-- What `cutPseudo` returns for `fields`. -/
def cutInto (fields : List Wandler.Field) (pseudo regular : GoSlice) (ok : Bool) : IProp GF :=
  if ok then
    iprop(∃ before after : List Wandler.Field,
      pseudo ↦* before.map Wandler.Field.toGo ∗ regular ↦* after.map Wandler.Field.toGo ∗
      ⌜fields = before ++ after ∧ (∀ field ∈ before, H2.isPseudo field = true) ∧
        ∀ field ∈ after, H2.IsRegular field⌝)
  else iprop(⌜∃ field ∈ fields.dropWhile H2.isPseudo, ¬ H2.IsRegular field⌝)

theorem wp_cutPseudo (s : GoSlice) (fields : List Wandler.Field) (dq : DFrac) :
    {{ (s ↦*{dq} fields.map Wandler.Field.toHpack : IProp GF) }}
      (App (Val (@! cutPseudo)) (Val #s))
    {{ (pseudo regular : GoSlice) (ok : Bool), RET (PairV (PairV #pseudo #regular) #ok);
        cutInto fields pseudo regular ok }} := by
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : fields.length = sint.nat s.len ∧ fields.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  ihave Hnil : (slice.nil ↦* ([] : List Wandler.Field).map Wandler.Field.toGo : IProp GF) $$ []
  · rw [List.map_nil]; iapply ownSlice_nil
  ihave Hnil' : (slice.nil ↦* ([] : List Wandler.Field).map Wandler.Field.toGo : IProp GF) $$ []
  · rw [List.map_nil]; iapply ownSlice_nil
  ihave Hcap : (ownSliceCap Field slice.nil (DFrac.own 1) : IProp GF) $$ []
  · iapply ownSliceCap_empty _ rfl (by decide)
  ihave Hcap' : (ownSliceCap Field slice.nil (DFrac.own 1) : IProp GF) $$ []
  · iapply ownSliceCap_empty _ rfl (by decide)
  ihave HI : (∃ (before middle after : List Wandler.Field) (f : hpack.Field) (ps rs : GoSlice),
      "i" ∷ i_ptr ↦ W64 ((before ++ middle).length : Int) ∗ "f" ∷ f_ptr ↦ f ∗
      "pseudo" ∷ pseudo_ptr ↦ ps ∗ "regular" ∷ regular_ptr ↦ rs ∗
      "Hps" ∷ ps ↦* before.map Wandler.Field.toGo ∗
      "Hpcap" ∷ ownSliceCap Field ps (DFrac.own 1) ∗
      "Hrs" ∷ rs ↦* middle.map Wandler.Field.toGo ∗
      "Hrcap" ∷ ownSliceCap Field rs (DFrac.own 1) ∗
      "%Hsplit" ∷ ⌜fields = before ++ middle ++ after⌝ ∗
      "%Hbefore" ∷ ⌜∀ field ∈ before, H2.isPseudo field = true⌝ ∗
      "%Hmiddle" ∷ ⌜∀ field ∈ middle, H2.IsRegular field⌝ : IProp GF)
      $$ [i f pseudo regular Hnil Hnil' Hcap Hcap']
  · iexists [], [], fields, _, slice.nil, slice.nil
    iframe
    ipureintro; exact ⟨rfl, (fun _ h => by cases h), fun _ h => by cases h⟩
  wp_for HI
  cases after with
  | nil =>
    rw [List.append_nil] at Hsplit
    rw [loop_off (by rw [← Hsplit]; word)]
    wp_auto
    iapply HΦ
    unfold cutInto
    rw [ite_eq_left rfl]
    iexists before, middle
    iframe
    ipureintro
    exact ⟨Hsplit, Hbefore, Hmiddle⟩
  | cons field after =>
    have Hlt : (before ++ middle).length + after.length + 1 = fields.length := by
      rw [Hsplit]; simp; omega
    rw [loop_on (by word)]
    wp_auto
    have Hi : sint.Z (W64 ((before ++ middle).length : Int)) =
        ((before ++ middle).length : Int) := by word
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index s _ _ _ field.toHpack (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hi, Hsplit, Int.toNat_natCast, List.map_append, List.getElem?_append_right (by simp)]
      simp
    wp_join (v := #(H2.isPseudo field)) at (if: _ then _ else #false) with [f]
    · obtain ⟨name, value⟩ := field
      cases name with
      | nil =>
        erw [decide_true_of rfl]
        wp_auto
        iframe
        ipureintro; rfl
      | cons first name =>
        erw [decide_false_of (List.cons_ne_nil first name)]
        wp_auto
        iframe
        ipureintro
        simp [H2.isPseudo]
    have Hplain : ∀ field ∈ middle, H2.isPseudo field = false := fun field mem =>
      (Hmiddle field mem).1
    cases Hcolon : H2.isPseudo field with
    | true =>
      wp_auto
      ihave %Hrlen := ownSlice_len $$ Hrs
      have Hirregular : ¬ H2.IsRegular field := fun h => by
        rw [h.1] at Hcolon; cases Hcolon
      cases middle with
      | cons first middle =>
        rw [decide_false_of (by
          simp only [List.length_map, List.length_cons] at Hrlen; word)]
        wp_auto
        wp_for_post
        iapply HΦ
        unfold cutInto
        rw [ite_eq_right (show ¬ false = true by decide)]
        ipureintro
        exact ⟨field, Hsplit ▸ H2.mem_dropWhile_pseudo Hbefore Hplain (.inl (by simp)), Hirregular⟩
      | nil =>
      rw [decide_true_of (by simp only [List.length_map, List.length_nil] at Hrlen; word)]
      wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %new ⟨Hnew, -⟩
      wp_auto
      wp_apply wp_slice_append $$ [$Hps $Hpcap $Hnew] as %ps' ⟨Hps, Hpcap, -⟩
      wp_for_post
      iframe
      iexists before ++ [field], [], after, field.toHpack, ps', rs
      rw [List.append_nil, List.append_nil, show W64 (before.length : Int) + W64 1 =
        W64 ((before ++ [field]).length : Int) by
          simp only [List.length_append, List.length_singleton]; word, List.map_append]
      iframe
      ipureintro
      refine ⟨by simp [Hsplit], fun other mem => ?_, Hmiddle⟩
      rcases List.mem_append.1 mem with mem | mem
      · exact Hbefore other mem
      · exact List.mem_singleton.1 mem ▸ Hcolon
    | false =>
      wp_auto
      wp_apply wp_isH2Field
      by_cases Hregular : H2.IsRegular field
      · rw [decide_true_of (P := H2.IsRegular ⟨field.name, field.value⟩) Hregular]
        wp_auto
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %new ⟨Hnew, -⟩
        wp_auto
        wp_apply wp_slice_append $$ [$Hrs $Hrcap $Hnew] as %rs' ⟨Hrs, Hrcap, -⟩
        wp_for_post
        iframe
        iexists before, middle ++ [field], after, field.toHpack, ps, rs'
        rw [show W64 ((before ++ middle).length : Int) + W64 1 =
          W64 ((before ++ (middle ++ [field])).length : Int) by
            simp only [List.length_append, List.length_singleton]; word, List.map_append]
        iframe
        ipureintro
        refine ⟨by simp [Hsplit], Hbefore, fun other mem => ?_⟩
        rcases List.mem_append.1 mem with mem | mem
        · exact Hmiddle other mem
        · exact List.mem_singleton.1 mem ▸ Hregular
      · rw [decide_false_of (P := H2.IsRegular ⟨field.name, field.value⟩) Hregular]
        wp_auto
        wp_for_post
        iapply HΦ
        unfold cutInto
        rw [ite_eq_right (show ¬ false = true by decide)]
        ipureintro
        exact ⟨field, Hsplit ▸ H2.mem_dropWhile_pseudo Hbefore Hplain (.inr Hcolon), Hregular⟩

end github_com.iasakura.wandler

end proof

end Perennial
