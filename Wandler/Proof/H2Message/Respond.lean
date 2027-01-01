/-
The Go function `h2ResponseFields` (`h2message.go`) computes `datedSection`.
-/
module

public import Wandler.Http.H2.DatedSection
public import Wandler.Proof.Date
public import Wandler.Proof.Hpack.Static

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

/-- A field with its name in lower case, as HTTP/2 sends it. -/
def lowered (field : Wandler.Field) : Wandler.Field := ⟨Bytes.toLower field.name, field.value⟩

/-- The header section of a response. `date` is the line of the date that HTTP/1.1 sends, so one
`dateCache` serves both versions. -/
theorem wp_h2ResponseFields (now : Nat) (v : Response) (sized : Bool) (fields : GoSlice)
    (dq : DFrac) (hv : v.status < 2 ^ 64) (hb : v.body.length < 2 ^ 64) :
    {{ (fields ↦*{dq} v.fields.map Wandler.Field.toGo : IProp GF) }}
      (App (App (App (App (App (Val (@! h2ResponseFields)) (Val #(W64 (v.status : Int))))
        (Val #fields)) (Val #(W64 (v.body.length : Int)))) (Val #sized))
        (Val #(Wandler.dateLine now)))
    {{ (out : GoSlice), RET #out; out ↦* (H2.datedSection now v sized).map Wandler.Field.toHpack ∗
        fields ↦*{dq} v.fields.map Wandler.Field.toGo }} := by
  wp_start as Hs
  have Hno : Bool.or (decide (W64 (v.status : Int) = W64 204))
      (decide (W64 (v.status : Int) = W64 304)) = v.noBody := by
    rw [Response.noBody, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor <;> rintro (h | h) <;> first | (left; word) | (right; word)
  wp_auto
  wp_apply wp_decimal
  rw [show uint.nat (W64 (v.status : Int)) = v.status by word]
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %out₀ ⟨Hout, Hcap⟩
  wp_auto
  generalize Hb : v.noBody = nb
  generalize Hc : (sized && !nb) = c
  wp_join (v := #c) at (if: _ then _ else #false) with [status]
  · cases sized with
    | false => wp_auto; iframe; ipureintro; rw [← Hc]
    | true =>
      wp_auto
      wp_apply wp_noBody
      rw [Hno, Hb]
      iframe
      ipureintro; rw [← Hc]
  have Hone : [(⟨go!":status", Bytes.ofNat v.status⟩ : hpack.Field)] =
      [(⟨ascii ":status", Bytes.ofNat v.status⟩ : Wandler.Field)].map Wandler.Field.toHpack := rfl
  rw [Hone]
  clear Hone
  generalize Hstart : [(⟨ascii ":status", Bytes.ofNat v.status⟩ : Wandler.Field)] = start
  generalize Hmore : start ++ (if c then
    [(⟨ascii "content-length", Bytes.ofNat v.body.length⟩ : Wandler.Field)] else []) = more
  wp_join iprop(∃ out : GoSlice, "out" ∷ out_ptr ↦ out ∗
      "Hout" ∷ out ↦* more.map Wandler.Field.toHpack ∗
      "Hcap" ∷ ownSliceCap hpack.Field out (DFrac.own 1)) with [out Hout Hcap length] as Hh
  · rw [ite_eq_right (by simp_all), List.append_nil] at Hmore
    subst Hmore
    iexists _
    iframe
  · rw [ite_eq_left (by simp_all)] at Hmore
    wp_apply wp_decimal
    rw [show uint.nat (W64 (v.body.length : Int)) = v.body.length by word]
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %new ⟨Hnew, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hout $Hcap $Hnew] as %out' ⟨Hout, Hcap, -⟩
    isplitr
    · ipureintro; rfl
    iexists out'
    rw [← Hmore, List.map_append]
    iframe
  icases Hh with ⟨%out₁, out, Hout, Hcap⟩
  generalize Hdated : more ++ H2.dateFields now = dated
  wp_join iprop(∃ out : GoSlice, "out" ∷ out_ptr ↦ out ∗
      "Hout" ∷ out ↦* dated.map Wandler.Field.toHpack ∗
      "Hcap" ∷ ownSliceCap hpack.Field out (DFrac.own 1)) with [out Hout Hcap date] as Hh
  · have late : ¬ now < Wandler.endOfDates := fun clock => by
      unfold Wandler.dateLine at Hif
      rw [ite_eq_left clock] at Hif
      simp [ascii] at Hif
    rw [H2.dateFields, ite_eq_right late, List.append_nil] at Hdated
    subst Hdated
    iexists _
    iframe
  · have clock : now < Wandler.endOfDates := Decidable.not_not.1 fun late => by
      unfold Wandler.dateLine at Hif
      rw [ite_eq_right late] at Hif
      exact Hif rfl
    have Hline : Wandler.dateLine now = go!"\r\nDate: " ++ Wandler.httpDate now := by
      unfold Wandler.dateLine
      rw [ite_eq_left clock, show ascii "\r\nDate: " = go!"\r\nDate: " by decide]
    have Hdrop : (Wandler.dateLine now).drop 8 = Wandler.httpDate now := by rw [Hline]; rfl
    have Hlong : 8 ≤ (Wandler.dateLine now).length := by rw [Hline]; simp
    generalize Hvalue : Wandler.httpDate now = value at *
    generalize Wandler.dateLine now = line at *
    clear Hline
    wp_apply wp_string_len as %Hl
    have Hint : sint.Z (W64 (line.length : Int)) = (line.length : Int) := by word
    have Hnat : sint.nat (W64 (line.length : Int)) = line.length := by word
    have Height : sint.Z (W64 8) = 8 := rfl
    rw [ite_eq_left (by omega), Hnat, List.take_of_length_le (by simp), Hdrop]
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %new ⟨Hnew, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hout $Hcap $Hnew] as %out' ⟨Hout, Hcap, -⟩
    isplitr
    · ipureintro; rfl
    iexists out'
    rw [← Hdated, H2.dateFields, ite_eq_left clock, Hvalue, List.map_append]
    iframe
  icases Hh with ⟨%out₂, out, Hout, Hcap⟩
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : v.fields.length = sint.nat fields.len ∧ v.fields.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  ihave HI : (∃ (before after : List Wandler.Field) (f : Field) (out : GoSlice),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "f" ∷ f_ptr ↦ f ∗ "out" ∷ out_ptr ↦ out ∗
      "Hout" ∷ out ↦* (dated ++ before.map lowered).map Wandler.Field.toHpack ∗
      "Hcap" ∷ ownSliceCap hpack.Field out (DFrac.own 1) ∗
      "%Hsplit" ∷ ⌜v.fields = before ++ after⌝ : IProp GF) $$ [i f out Hout Hcap]
  · iexists [], v.fields, _, _
    rw [List.map_nil, List.append_nil]
    iframe
    ipureintro; rfl
  wp_for HI
  cleanup_bool_decide
  cases after with
  | nil =>
    rw [List.append_nil] at Hsplit
    rw [loop_off (by rw [← Hsplit]; word)]
    wp_auto
    wp_apply wp_lookup fields v.fields go!"content-type" $$ Hs as Hs
    wp_apply wp_noBody
    rw [Hno, Hb]
    have Hsection : H2.datedSection now v sized = (dated ++ before.map lowered) ++
        if !nb && decide (Fields.values v.fields (ascii "content-type") = []) then
          [Wandler.defaultType] else [] := by
      rw [← Hsplit, H2.datedSection, Response.sentFields, Hb, Hc, ← Hdated, ← Hmore, ← Hstart]
      have Htype : (⟨Bytes.toLower Wandler.defaultType.name, Wandler.defaultType.value⟩ :
          Wandler.Field) = Wandler.defaultType := by decide
      cases nb <;> by_cases h : Fields.values v.fields (ascii "content-type") = [] <;>
        simp [h, lowered, Htype]
    icases Hs with ⟨Hs, %Hfew⟩
    have Hnone : decide (W64 ((Fields.values v.fields go!"content-type").length : Int) = W64 0) =
        decide (Fields.values v.fields (ascii "content-type") = []) :=
      count_zero (Nat.lt_of_le_of_lt (values_length _ _) Hfew)
    wp_join (v := #(!nb && decide (Fields.values v.fields (ascii "content-type") = []))) at
      (if: _ then _ else #false) with [types]
    · rw [← Hnone]
      cases nb with
      | true => wp_auto; iframe; ipureintro; rfl
      | false => wp_auto; iframe; ipureintro; rfl
    cases Hadd : (!nb && decide (Fields.values v.fields (ascii "content-type") = [])) with
    | true =>
      rw [Hadd, ite_eq_left rfl] at Hsection
      wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %new ⟨Hnew, -⟩
      wp_auto
      wp_apply wp_slice_append $$ [$Hout $Hcap $Hnew] as %out' ⟨Hout, Hcap, -⟩
      have Hdefault : [Wandler.defaultType].map Wandler.Field.toHpack =
          [(⟨go!"content-type", go!"text/plain; charset=utf-8"⟩ : hpack.Field)] := by
        rw [Wandler.defaultType, show ascii "content-type" = go!"content-type" by decide,
          show ascii "text/plain; charset=utf-8" = go!"text/plain; charset=utf-8" by decide]
        rfl
      iapply HΦ
      rw [Hsection]
      simp only [List.map_append, Hdefault]
      iframe
    | false =>
      rw [Hadd, ite_eq_right (show ¬ false = true by decide), List.append_nil] at Hsection
      wp_auto
      iapply HΦ
      rw [Hsection]
      iframe
  | cons field after =>
    have Hlt : before.length + after.length + 1 = v.fields.length := by simp [Hsplit]; omega
    rw [loop_on (by word)]
    wp_auto
    have Hi : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by word
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index fields _ _ _ field.toGo (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hi, Hsplit]; simp
    wp_apply wp_lower
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %new ⟨Hnew, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hout $Hcap $Hnew] as %out' ⟨Hout, Hcap, -⟩
    wp_for_post
    iframe
    iexists before ++ [field], after, field.toGo, out'
    rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
      simp only [List.length_append, List.length_singleton]; word,
      show (dated ++ (before ++ [field]).map lowered).map Wandler.Field.toHpack =
        (dated ++ before.map lowered).map Wandler.Field.toHpack ++
          [(lowered field).toHpack] by simp]
    iframe
    ipureintro
    simp [Hsplit]

end github_com.iasakura.wandler

end proof

end Perennial
