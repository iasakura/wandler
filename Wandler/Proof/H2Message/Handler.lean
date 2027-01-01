/-
The Go functions that check and make the fields that a handler sees (`h2message.go`): the length of
the content, the host and the cookies.
-/
module

public import Wandler.Http.H2.ReadSteps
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

/-! ## The length of the content -/

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
theorem contentLengthIs_step {before : List Wandler.Field} {field : Wandler.Field} {length : Nat} :
    H2.ContentLengthIs (before ++ [field]) length ↔
      H2.ContentLengthIs before length ∧
        (Bytes.toLower field.name = ascii "content-length" →
          Bytes.toNat? field.value = some length) := by
  unfold H2.ContentLengthIs
  rw [values_append, values_single]
  by_cases h : Bytes.toLower field.name = ascii "content-length" <;>
    simp [h, or_imp, forall_and]

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
theorem contentLengthIs_mono {before after : List Wandler.Field} {length : Nat}
    (h : H2.ContentLengthIs (before ++ after) length) : H2.ContentLengthIs before length :=
  fun value mem => h value (by rw [values_append]; exact List.mem_append_left _ mem)

theorem wp_agreesWithLength (s : GoSlice) (fields : List Wandler.Field) (length : w64)
    (dq : DFrac) :
    {{ (s ↦*{dq} fields.map Wandler.Field.toGo : IProp GF) }}
      (App (App (Val (@! agreesWithLength)) (Val #s)) (Val #length))
    {{ RET #(decide (H2.ContentLengthIs fields (uint.nat length)));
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
      "%Hbefore" ∷ ⌜H2.ContentLengthIs before (uint.nat length)⌝ : IProp GF) $$ [i f]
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
    wp_apply wp_load_slice_index s _ _ _ field.toGo (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hi, Hsplit]; simp
    have Hwrong (h : ¬ H2.ContentLengthIs (before ++ [field]) (uint.nat length)) :
        decide (H2.ContentLengthIs fields (uint.nat length)) = false :=
      _root_.decide_eq_false fun all => h (contentLengthIs_mono (after := after) (by
        rw [List.append_assoc, List.singleton_append, ← Hsplit]; exact all))
    have Hstep := contentLengthIs_step (before := before) (field := field)
      (length := uint.nat length)
    wp_apply wp_equalLower
    by_cases Hname : Bytes.toLower field.name = ascii "content-length"
    · rw [decide_true_of (P := Bytes.toLower field.name = go!"content-length") Hname]
      wp_auto
      have Hvalue : Bytes.toNat? field.value =
          if field.value ≠ [] ∧ field.value.all Byte.isDigit then
            some (digitsFrom 0 field.value) else none := rfl
      wp_join (v := #(decide (field.value = []) || !field.value.all Byte.isDigit)) at
        (if: _ then #true else _) with [f]
      · by_cases Hempty : field.value = []
        · erw [decide_true_of Hempty]
          wp_auto
          iframe
          ipureintro; rfl
        · erw [decide_false_of Hempty]
          wp_auto
          wp_apply wp_isDigits
          iframe
          ipureintro; rfl
      cases Hbad : (decide (field.value = []) || !field.value.all Byte.isDigit) with
      | true =>
        wp_auto
        wp_for_post
        rw [Hwrong fun h => by
          have := (Hstep.1 h).2 Hname
          rw [Hvalue, ite_eq_right (by
            rintro ⟨notEmpty, digits⟩
            simp [notEmpty, digits] at Hbad)] at this
          cases this]
        iapply HΦ $$ Hs
      | false =>
      have Hdigits : field.value ≠ [] ∧ field.value.all Byte.isDigit = true := by
        simpa using Hbad
      rw [ite_eq_left Hdigits] at Hvalue
      wp_auto
      wp_apply wp_parseLength _ _ Hdigits.2 as %n %ok %Hn
      cases ok with
      | false =>
        rw [ite_eq_right (show ¬ false = true by decide)] at Hn
        wp_auto
        wp_for_post
        rw [Hwrong fun h => by
          have := (Hstep.1 h).2 Hname
          rw [Hvalue] at this
          exact Nat.ne_of_gt Hn (Option.some.inj this)]
        iapply HΦ $$ Hs
      | true =>
      rw [ite_eq_left rfl] at Hn
      wp_auto
      by_cases Hsame : n = length
      · rw [decide_true_of Hsame]
        wp_auto
        wp_for_post
        iframe
        iexists before ++ [field], after, field.toGo
        rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
          simp only [List.length_append, List.length_singleton]; word]
        iframe
        ipureintro
        exact ⟨by simp [Hsplit], Hstep.2 ⟨Hbefore, fun _ => by
          rw [Hvalue, ← Hn.1, Hsame]⟩⟩
      · rw [decide_false_of Hsame]
        wp_auto
        wp_for_post
        rw [Hwrong fun h => by
          have := (Hstep.1 h).2 Hname
          rw [Hvalue] at this
          have := Option.some.inj this
          exact Hsame (BitVec.eq_of_toNat_eq (Hn.1.trans this))]
        iapply HΦ $$ Hs
    · rw [decide_false_of (P := Bytes.toLower field.name = go!"content-length") Hname]
      wp_auto
      wp_for_post
      iframe
      iexists before ++ [field], after, field.toGo
      rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
        simp only [List.length_append, List.length_singleton]; word]
      iframe
      ipureintro
      exact ⟨by simp [Hsplit], Hstep.2 ⟨Hbefore, fun h => absurd h Hname⟩⟩

/-! ## The host -/

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
theorem hostAgrees_iff {authority : Bytes} {fields : List Wandler.Field} :
    H2.HostAgrees (some authority) fields ↔
      ∀ field ∈ fields, Bytes.toLower field.name = ascii "host" →
        Bytes.toLower field.value = Bytes.toLower authority := by
  simp only [H2.HostAgrees, Option.mem_some_iff, forall_eq', Fields.values, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · exact fun h field mem name => h _ ⟨field, ⟨mem, name⟩, rfl⟩
  · rintro h _ ⟨field, ⟨mem, name⟩, rfl⟩
    exact h field mem name

theorem wp_agreesWithHost (s : GoSlice) (fields : List Wandler.Field) (authority : GoString)
    (dq : DFrac) :
    {{ (s ↦*{dq} fields.map Wandler.Field.toGo : IProp GF) }}
      (App (App (Val (@! agreesWithHost)) (Val #s)) (Val #authority))
    {{ RET #(decide (H2.HostAgrees (some authority) fields));
        s ↦*{dq} fields.map Wandler.Field.toGo }} := by
  wp_start as Hs
  have Hagrees : decide (H2.HostAgrees (some authority) fields) =
      decide (∀ field ∈ fields, Bytes.toLower field.name = ascii "host" →
        Bytes.toLower field.value = Bytes.toLower authority) := decide_eq_decide.2 hostAgrees_iff
  rw [Hagrees]
  wp_auto
  wp_apply wp_lower
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : fields.length = sint.nat s.len ∧ fields.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  ihave HI : (∃ (before after : List Wandler.Field) (f : Field),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "f" ∷ f_ptr ↦ f ∗
      "%Hsplit" ∷ ⌜fields = before ++ after⌝ ∗
      "%Hbefore" ∷ ⌜∀ field ∈ before, Bytes.toLower field.name = ascii "host" →
        Bytes.toLower field.value = Bytes.toLower authority⌝ : IProp GF) $$ [i f]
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
    wp_apply wp_load_slice_index s _ _ _ field.toGo (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hi, Hsplit]; simp
    have Hnext (h : Bytes.toLower field.name = ascii "host" →
        Bytes.toLower field.value = Bytes.toLower authority) :
        ∀ other ∈ before ++ [field], Bytes.toLower other.name = ascii "host" →
          Bytes.toLower other.value = Bytes.toLower authority := fun other mem => by
      rcases List.mem_append.1 mem with mem | mem
      · exact Hbefore other mem
      · obtain rfl := List.mem_singleton.1 mem
        exact h
    wp_apply wp_equalLower
    by_cases Hname : Bytes.toLower field.name = ascii "host"
    · rw [decide_true_of (P := Bytes.toLower field.name = go!"host") Hname]
      wp_auto
      wp_apply wp_equalLower
      by_cases Hvalue : Bytes.toLower field.value = Bytes.toLower authority
      · rw [decide_true_of Hvalue]
        wp_auto
        wp_for_post
        iframe
        iexists before ++ [field], after, field.toGo
        rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
          simp only [List.length_append, List.length_singleton]; word]
        iframe
        ipureintro
        exact ⟨by simp [Hsplit], Hnext fun _ => Hvalue⟩
      · rw [decide_false_of Hvalue]
        wp_auto
        wp_for_post
        rw [decide_false_of (P := ∀ field ∈ fields, Bytes.toLower field.name = ascii "host" →
          Bytes.toLower field.value = Bytes.toLower authority) fun h =>
          Hvalue (h field (by simp [Hsplit]) Hname)]
        iapply HΦ $$ Hs
    · rw [decide_false_of (P := Bytes.toLower field.name = go!"host") Hname]
      wp_auto
      wp_for_post
      iframe
      iexists before ++ [field], after, field.toGo
      rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
        simp only [List.length_append, List.length_singleton]; word]
      iframe
      ipureintro
      exact ⟨by simp [Hsplit], Hnext fun h => absurd h Hname⟩

theorem wp_withHost (authority : GoString) (s : GoSlice) (fields : List Wandler.Field)
    (dq : DFrac) :
    {{ (s ↦*{dq} fields.map Wandler.Field.toGo : IProp GF) }}
      (App (App (Val (@! withHost)) (Val #authority)) (Val #s))
    {{ (out : GoSlice), RET #out;
        out ↦* (H2.withHost (some authority) fields).map Wandler.Field.toGo }} := by
  wp_start as Hs
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %out₀ ⟨Hout, Hcap⟩
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : fields.length = sint.nat s.len ∧ fields.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  ihave HI : (∃ (before after : List Wandler.Field) (f : Field) (out : GoSlice),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "f" ∷ f_ptr ↦ f ∗ "out" ∷ out_ptr ↦ out ∗
      "Hout" ∷ out ↦* (H2.withHost (some authority) before).map Wandler.Field.toGo ∗
      "Hcap" ∷ ownSliceCap Field out (DFrac.own 1) ∗
      "%Hsplit" ∷ ⌜fields = before ++ after⌝ : IProp GF) $$ [i f out Hout Hcap]
  · iexists [], fields, _, _
    rw [show (H2.withHost (some authority) []).map Wandler.Field.toGo =
      [(⟨go!"host", authority⟩ : Field)] from rfl]
    iframe
    ipureintro; rfl
  wp_for HI
  cases after with
  | nil =>
    rw [List.append_nil] at Hsplit
    rw [loop_off (by rw [← Hsplit]; word)]
    wp_auto
    rw [Hsplit]
    iapply HΦ $$ Hout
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
    by_cases Hname : field.name = go!"host"
    · have Hsame : H2.withHost (some authority) (before ++ [field]) =
          H2.withHost (some authority) before := by
        simp [H2.withHost, show field.name = ascii "host" from Hname]
      rw [decide_true_of Hname]
      wp_auto
      wp_for_post
      iframe
      iexists before ++ [field], after, field.toGo, out
      rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
        simp only [List.length_append, List.length_singleton]; word, Hsame]
      iframe
      ipureintro
      simp [Hsplit]
    · have Hmore : H2.withHost (some authority) (before ++ [field]) =
          H2.withHost (some authority) before ++ [field] := by
        simp [H2.withHost, show ¬ field.name = ascii "host" from Hname]
      rw [decide_false_of Hname]
      wp_auto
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
        simp only [List.length_append, List.length_singleton]; word, Hmore, List.map_append]
      iframe
      ipureintro
      simp [Hsplit]

/-! ## Cookies -/

theorem wp_cookieValue (s : GoSlice) (fields : List Wandler.Field) (dq : DFrac) :
    {{ (s ↦*{dq} fields.map Wandler.Field.toGo : IProp GF) }}
      (App (Val (@! cookieValue)) (Val #s))
    {{ RET #(H2.cookieRest false fields); s ↦*{dq} fields.map Wandler.Field.toGo }} := by
  wp_start as Hs
  wp_auto
  ihave Hnil : (slice.nil ↦* ([] : GoString) : IProp GF) $$ []
  · iapply ownSlice_nil
  ihave Hcap : (ownSliceCap w8 slice.nil (DFrac.own 1) : IProp GF) $$ []
  · iapply ownSliceCap_empty _ rfl (by decide)
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : fields.length = sint.nat s.len ∧ fields.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  ihave HI : (∃ (before after : List Wandler.Field) (f : Field) (v : GoSlice) (found : Bool)
        (done : GoString),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "f" ∷ f_ptr ↦ f ∗ "value" ∷ value_ptr ↦ v ∗
      "found" ∷ found_ptr ↦ found ∗ "Hv" ∷ v ↦* done ∗
      "Hcap" ∷ ownSliceCap w8 v (DFrac.own 1) ∗ "%Hsplit" ∷ ⌜fields = before ++ after⌝ ∗
      "%Hrest" ∷ ⌜H2.cookieRest false fields = done ++ H2.cookieRest found after⌝ : IProp GF)
      $$ [i f value found Hnil Hcap]
  · iexists [], fields, _, slice.nil, false, []
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  wp_for HI
  cases after with
  | nil =>
    rw [List.append_nil] at Hsplit
    rw [loop_off (by rw [← Hsplit]; word)]
    wp_auto
    wp_apply wp_bytes_to_string $$ Hv as -
    rw [show H2.cookieRest false fields = done by rw [Hrest]; simp [H2.cookieRest]]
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
    by_cases Hname : field.name = go!"cookie"
    · have Hcookie : H2.cookieRest found (field :: after) =
          (if found then ascii "; " else []) ++ field.value ++ H2.cookieRest true after := by
        rw [H2.cookieRest, ite_eq_left (show field.name = ascii "cookie" from Hname)]
      rw [decide_true_of Hname]
      wp_auto
      wp_join iprop(∃ v : GoSlice, "value" ∷ value_ptr ↦ v ∗
          "Hv" ∷ v ↦* (done ++ if found then ascii "; " else []) ∗
          "Hcap" ∷ ownSliceCap w8 v (DFrac.own 1)) with [value Hv Hcap] as Hh
      · iexists v
        rw [List.append_nil]
        iframe
      · wp_apply wp_string_to_bytes as %sep ⟨Hsep, -⟩
        wp_apply wp_slice_append $$ [$Hv $Hcap $Hsep] as %v' ⟨Hv, Hcap, -⟩
        isplitr
        · ipureintro; rfl
        iexists v'
        iframe
      icases Hh with ⟨%v', value, Hv, Hcap⟩
      wp_auto
      wp_apply wp_string_to_bytes as %more ⟨Hmore, -⟩
      wp_apply wp_slice_append $$ [$Hv $Hcap $Hmore] as %v'' ⟨Hv, Hcap, -⟩
      wp_for_post
      iframe
      iexists before ++ [field], after, field.toGo, v'', true, _
      rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
        simp only [List.length_append, List.length_singleton]; word]
      iframe
      ipureintro
      exact ⟨by simp [Hsplit], by rw [Hrest, Hcookie]; simp⟩
    · have Hother : H2.cookieRest found (field :: after) = H2.cookieRest found after := by
        rw [H2.cookieRest, ite_eq_right (show ¬ field.name = ascii "cookie" from Hname)]
      rw [decide_false_of Hname]
      wp_auto
      wp_for_post
      iframe
      iexists before ++ [field], after, field.toGo, v, found, done
      rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
        simp only [List.length_append, List.length_singleton]; word]
      iframe
      ipureintro
      exact ⟨by simp [Hsplit], by rw [Hrest, Hother]⟩

theorem wp_joinCookies (s : GoSlice) (fields : List Wandler.Field) (dq : DFrac) :
    {{ (s ↦*{dq} fields.map Wandler.Field.toGo : IProp GF) }}
      (App (Val (@! joinCookies)) (Val #s))
    {{ (out : GoSlice), RET #out;
        out ↦* (H2.joinWith (H2.cookieRest false fields) false fields).map
          Wandler.Field.toGo }} := by
  wp_start as Hs
  wp_auto
  wp_apply wp_cookieValue $$ Hs as Hs
  generalize H2.cookieRest false fields = cookies
  ihave Hnil : (slice.nil ↦* ([] : List Wandler.Field).map Wandler.Field.toGo : IProp GF) $$ []
  · rw [List.map_nil]; iapply ownSlice_nil
  ihave Hcap : (ownSliceCap Field slice.nil (DFrac.own 1) : IProp GF) $$ []
  · iapply ownSliceCap_empty _ rfl (by decide)
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : fields.length = sint.nat s.len ∧ fields.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  ihave HI : (∃ (before after : List Wandler.Field) (f : Field) (out : GoSlice) (found : Bool)
        (done : List Wandler.Field),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "f" ∷ f_ptr ↦ f ∗ "out" ∷ out_ptr ↦ out ∗
      "found" ∷ found_ptr ↦ found ∗ "Hout" ∷ out ↦* done.map Wandler.Field.toGo ∗
      "Hcap" ∷ ownSliceCap Field out (DFrac.own 1) ∗ "%Hsplit" ∷ ⌜fields = before ++ after⌝ ∗
      "%Hrest" ∷ ⌜H2.joinWith cookies false fields = done ++ H2.joinWith cookies found after⌝ :
      IProp GF) $$ [i f out found Hnil Hcap]
  · iexists [], fields, _, slice.nil, false, []
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  wp_for HI
  cases after with
  | nil =>
    rw [List.append_nil] at Hsplit
    rw [loop_off (by rw [← Hsplit]; word)]
    wp_auto
    rw [show H2.joinWith cookies false fields = done by rw [Hrest]; simp [H2.joinWith]]
    iapply HΦ $$ Hout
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
    by_cases Hname : field.name = go!"cookie"
    · rw [decide_true_of Hname]
      wp_auto
      cases found with
      | true =>
        have Hdrop : H2.joinWith cookies true (field :: after) =
            H2.joinWith cookies true after := by
          rw [H2.joinWith,
            ite_eq_right (not_not_intro (show field.name = ascii "cookie" from Hname)),
            ite_eq_left rfl]
        wp_auto
        wp_for_post
        iframe
        iexists before ++ [field], after, field.toGo, out, true, done
        rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
          simp only [List.length_append, List.length_singleton]; word]
        iframe
        ipureintro
        exact ⟨by simp [Hsplit], by rw [Hrest, Hdrop]⟩
      | false =>
      have Hfirst : H2.joinWith cookies false (field :: after) =
          ⟨ascii "cookie", cookies⟩ :: H2.joinWith cookies true after := by
        rw [H2.joinWith, ite_eq_right (not_not_intro (show field.name = ascii "cookie" from Hname)),
          ite_eq_right (show ¬ false = true by decide)]
      wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %new ⟨Hnew, -⟩
      wp_auto
      wp_apply wp_slice_append $$ [$Hout $Hcap $Hnew] as %out' ⟨Hout, Hcap, -⟩
      wp_for_post
      iframe
      iexists before ++ [field], after, field.toGo, out', true, done ++ [⟨ascii "cookie", cookies⟩]
      rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
        simp only [List.length_append, List.length_singleton]; word, List.map_append]
      iframe
      ipureintro
      exact ⟨by simp [Hsplit], by rw [Hrest, Hfirst]; simp⟩
    · have Hkeep : H2.joinWith cookies found (field :: after) =
          field :: H2.joinWith cookies found after := by
        rw [H2.joinWith, ite_eq_left (show field.name ≠ ascii "cookie" from Hname)]
      rw [decide_false_of Hname]
      wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %new ⟨Hnew, -⟩
      wp_auto
      wp_apply wp_slice_append $$ [$Hout $Hcap $Hnew] as %out' ⟨Hout, Hcap, -⟩
      wp_for_post
      iframe
      iexists before ++ [field], after, field.toGo, out', found, done ++ [field]
      rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
        simp only [List.length_append, List.length_singleton]; word, List.map_append]
      iframe
      ipureintro
      exact ⟨by simp [Hsplit], by rw [Hrest, Hkeep]; simp⟩

end github_com.iasakura.wandler

end proof

end Perennial
