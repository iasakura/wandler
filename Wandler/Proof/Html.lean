/-
The functions of package html write the pages of `Wandler/Html/Encode.lean`: a Go `Content` has the bytes of a `Html.Content`
(`goContent`), and an `Attribute` those of a `Html.Attribute` (`goAttribute`).
-/
module

public import Wandler.Html.Http
public import Wandler.Proof.AppSteps
public import Wandler.Proof.Init
public import Wandler.Proof.Program
public import Wandler.Proof.Writer
public import Wandler.GeneratedProof.github_com.iasakura.wandler.html

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

namespace github_com.iasakura.wandler.html

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.html.Assumptions]

package_initialization pkg_id.github_com.iasakura.wandler.html

variable [HasExt tcpExt]

/-! ## Names -/

/-- One more `|| name == other` in a condition. -/
theorem wp_or_equal (p : Loc) (name other : GoString) (found : Bool) :
    {{ (p ↦ name : IProp GF) }}
      (If (Val #found) (Val #true) (App (Val (GoInstruction (GoOp GoEquals go.string)))
        (Pair (App (Val (GoInstruction (GoLoad go.string))) (Val #p)) (Val #other))))
    {{ RET #(found || decide (name = other)); p ↦ name }} := by
  iintro %Φ Hp HΦ
  cases found
  all_goals
    wp_auto
    iapply HΦ $$ Hp

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx hG sem package_sem [HasExt tcpExt] in
theorem decide_mem_eq (name : GoString) (names : List GoString) :
    decide (name ∈ names) = names.any fun other => decide (name = other) := by
  induction names with
  | nil => rfl
  | cons other names ih => simp [List.any_cons, ← ih]

theorem answer_same (Φ : val → IProp GF) {is other : Bool} (same : is = other) : ⊢ (True -∗ Φ #is) -∗ Φ #other := by
  subst same
  iintro HΦ
  iapply HΦ; itrivial

theorem wp_isVoid (name : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isVoid)) (Val #name))
    {{ RET #(decide (name ∈ Html.voidElements)); True }} := by
  obtain ⟨is, same⟩ : ∃ is, is = decide (name ∈ Html.voidElements) := ⟨_, rfl⟩
  rw [← same]
  rw [decide_mem_eq] at same
  simp only [Html.voidElements, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
    Bool.or_false, ← Bool.or_assoc] at same
  wp_start
  wp_auto
  repeat wp_apply wp_or_equal $$ [$name] as name
  iapply answer_same Φ ?_ $$ HΦ
  exact same

theorem wp_isElement (name : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isElement)) (Val #name))
    {{ RET #(decide (name ∈ Html.normalElements.drop 3)); True }} := by
  obtain ⟨is, same⟩ : ∃ is, is = decide (name ∈ Html.normalElements.drop 3) := ⟨_, rfl⟩
  rw [← same]
  rw [decide_mem_eq] at same
  simp only [Html.normalElements, List.map_cons, List.map_nil, List.drop_succ_cons, List.drop_zero, List.any_cons, List.any_nil,
    Bool.or_false, ← Bool.or_assoc] at same
  wp_start
  wp_auto
  repeat wp_apply wp_or_equal $$ [$name] as name
  iapply answer_same Φ ?_ $$ HΦ
  exact same

theorem wp_isURLAttribute (name : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isURLAttribute)) (Val #name))
    {{ RET #(decide (name ∈ Html.urlAttributes)); True }} := by
  obtain ⟨is, same⟩ : ∃ is, is = decide (name ∈ Html.urlAttributes) := ⟨_, rfl⟩
  rw [← same]
  rw [decide_mem_eq] at same
  simp only [Html.urlAttributes, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
    Bool.or_false, ← Bool.or_assoc] at same
  wp_start
  wp_auto
  repeat wp_apply wp_or_equal $$ [$name] as name
  iapply answer_same Φ ?_ $$ HΦ
  exact same

theorem wp_isAttribute (name : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isAttribute)) (Val #name))
    {{ RET #(decide (name ∈ Html.plainAttributes)); True }} := by
  obtain ⟨is, same⟩ : ∃ is, is = decide (name ∈ Html.plainAttributes) := ⟨_, rfl⟩
  rw [← same]
  rw [decide_mem_eq] at same
  simp only [Html.plainAttributes, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
    Bool.or_false, ← Bool.or_assoc] at same
  wp_start
  wp_auto
  repeat wp_apply wp_or_equal $$ [$name] as name
  iapply answer_same Φ ?_ $$ HΦ
  exact same

/-! ## Texts -/

/-- The Go value of a part of a page. -/
def goContent (content : Html.Content) : Content := ⟨Html.encode content⟩

/-- The bytes of an attribute. -/
def _root_.Wandler.Html.Attribute.encode (attr : Html.Attribute) : Bytes :=
  ascii " " ++ attr.name ++ ascii "=\"" ++ attr.value.flatMap Html.escapeByte ++ ascii "\""

/-- The Go value of an attribute. -/
def goAttribute (attr : Html.Attribute) : Attribute := ⟨attr.encode⟩

/-- The bytes that are written as they are. -/
abbrev IsPlain (byte : Byte) : Prop := Html.escapeByte byte = [byte] ∧ ¬ Html.IsControl byte

theorem wp_isPlain (b : w8) :
    {{ (True : IProp GF) }} (App (Val (@! isPlain)) (Val #b)) {{ RET #(decide (IsPlain b)); True }} := by
  wp_start
  have all : ∀ b : w8, decide (IsPlain b) =
      if uint.Z b < uint.Z (W8 32) then decide (b = W8 9 ∨ b = W8 10)
      else decide (b ≠ W8 34 ∧ b ≠ W8 38 ∧ b ≠ W8 60 ∧ b ≠ W8 62 ∧ b ≠ W8 127) := by decide +kernel
  rw [all]
  clear all
  wp_auto
  repeat' wp_if_destruct
  all_goals
    iapply answer_same Φ ?_ $$ HΦ
    simp_all

/-- How a byte that is not plain is written. -/
theorem wp_reference (b : w8) (special : ¬ IsPlain b) :
    {{ (True : IProp GF) }} (App (Val (@! reference)) (Val #b))
    {{ RET #((Html.shown [b]).flatMap Html.escapeByte : GoString); True }} := by
  wp_start
  have all : ∀ b : w8, ¬ IsPlain b → (Html.shown [b]).flatMap Html.escapeByte =
      if b = W8 34 then go!"&quot;" else if b = W8 38 then go!"&amp;" else if b = W8 60 then go!"&lt;"
      else if b = W8 62 then go!"&gt;" else if b = W8 13 then go!"&#13;" else [W8 0xEF, W8 0xBF, W8 0xBD] := by
    decide +kernel
  rw [all b special]
  clear all special
  wp_auto
  repeat' wp_if_destruct
  all_goals
    try simp_all
    iapply HΦ; itrivial

/-- How a text is written. -/
abbrev written (text : Bytes) : Bytes := (Html.shown text).flatMap Html.escapeByte

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx hG sem package_sem [HasExt tcpExt] in
theorem written_append (a b : Bytes) : written (a ++ b) = written a ++ written b := by
  simp [written, Html.shown, List.flatMap_append]

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx hG sem package_sem [HasExt tcpExt] in
theorem written_plain {text : Bytes} (isPlain : ∀ byte ∈ text, IsPlain byte) : written text = text := by
  rw [written, Html.shown_eq fun byte mem => (isPlain byte mem).2]
  induction text with
  | nil => rfl
  | cons byte text ih =>
    rw [List.flatMap_cons, (isPlain _ List.mem_cons_self).1, ih fun byte mem => isPlain byte (List.mem_cons_of_mem _ mem)]
    rfl

theorem wp_escape (text : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! escape)) (Val #text)) {{ RET #(written text : GoString); True }} := by
  wp_start
  wp_auto
  wp_apply wp_string_len as %Hl
  ihave HI : (∃ (pre mid post : GoString) (out : GoSlice),
      "start" ∷ start_ptr ↦ W64 (pre.length : Int) ∗
      "i" ∷ i_ptr ↦ W64 ((pre ++ mid).length : Int) ∗ "b" ∷ b_ptr ↦ out ∗
      "Hb" ∷ out ↦* written pre ∗ "Hcap" ∷ ownSliceCap w8 out (DFrac.own 1) ∗
      "%Hsplit" ∷ ⌜text = pre ++ mid ++ post⌝ ∗ "%Hplain" ∷ ⌜∀ byte ∈ mid, IsPlain byte⌝ : IProp GF)
      $$ [start i b]
  · iexists [], [], text, slice.nil
    iframe
    isplitr
    · unfold named
      rw [show written [] = ([] : List w8) from rfl]
      iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_empty _ rfl (by decide)
    ipureintro; exact ⟨rfl, nofun⟩
  wp_for HI
  subst Hsplit
  cases post with
  | nil =>
    rw [loop_off (not_index_lt (pre ++ mid))]
    wp_auto
    simp only [List.append_nil] at *
    by_cases none : pre = []
    · subst none
      wp_if rfl
      rw [List.nil_append, written_plain Hplain]
      iapply HΦ; itrivial
    have some : 0 < pre.length := List.length_pos_iff.2 none
    wp_if (by rw [List.length_append] at Hl; word)
    wp_apply wp_string_len as -
    rw [slice_from Hl]
    wp_apply wp_string_to_bytes as %last ⟨Hlast, -⟩
    wp_apply wp_slice_append $$ [$Hb $Hcap $Hlast] as %b₁ ⟨Hb, Hcap, -⟩
    wp_apply wp_bytes_to_string $$ [$Hb] as Hb
    rw [written_append, written_plain Hplain]
    iapply HΦ; itrivial
  | cons character post =>
  rw [loop_on (index_lt Hl)]
  wp_auto
  rw [byte_at Hl]
  wp_auto
  wp_apply wp_isPlain
  by_cases isPlain : IsPlain character
  · wp_if isPlain
    wp_for_post
    iframe
    iexists pre, mid ++ [character], post, out
    rw [next_index (pre ++ mid) character, List.append_assoc pre mid [character]]
    iframe
    ipureintro
    refine ⟨by simp, fun byte mem => ?_⟩
    rcases List.mem_append.1 mem with mem | mem
    · exact Hplain byte mem
    · rw [List.mem_singleton.1 mem]; exact isPlain
  wp_if isPlain
  have Hassoc : pre ++ mid ++ character :: post = pre ++ (mid ++ character :: post) := List.append_assoc ..
  rw [Hassoc, slice_eq (by rw [← Hassoc]; exact Hl), ← Hassoc]
  wp_apply wp_string_to_bytes as %last ⟨Hlast, -⟩
  wp_apply wp_slice_append $$ [$Hb $Hcap $Hlast] as %b₁ ⟨Hb, Hcap, -⟩
  rw [byte_at Hl]
  wp_auto
  wp_apply wp_reference character isPlain
  wp_apply wp_string_to_bytes as %more ⟨Hmore, -⟩
  wp_apply wp_slice_append $$ [$Hb $Hcap $Hmore] as %b₂ ⟨Hb, Hcap, -⟩
  wp_for_post
  iframe
  iexists pre ++ mid ++ [character], [], post, b₂
  rw [next_index (pre ++ mid) character, List.append_nil, written_append, written_append, written_plain Hplain]
  iframe
  ipureintro
  exact ⟨by simp, nofun⟩

/-! ## URLs -/

theorem wp_hasPrefix (text start : GoString) :
    {{ (True : IProp GF) }} (App (App (Val (@! hasPrefix)) (Val #text)) (Val #start))
    {{ RET #(decide (start <+: text)); True }} := by
  obtain ⟨is, same⟩ : ∃ is, is = decide (start <+: text) := ⟨_, rfl⟩
  rw [← same]
  wp_start
  wp_auto
  wp_apply wp_string_len as %startFits
  wp_apply wp_string_len as %textFits
  by_cases long : start.length ≤ text.length
  · rw [decide_true_of (by word)]
    wp_auto
    rw [ite_eq_left (by refine ⟨?_, ?_, ?_⟩ <;> word)]
    wp_auto
    iapply answer_same Φ ?_ $$ HΦ
    rw [same]
    refine decide_eq_decide.2 ?_
    rw [List.prefix_iff_eq_take, show sint.nat (W64 (start.length : Int)) - 0 = start.length by word]
    exact eq_comm
  · rw [decide_false_of (by word)]
    wp_auto
    iapply answer_same Φ ?_ $$ HΦ
    rw [same]
    exact decide_false_of fun starts => long starts.length_le

/-- One more `|| hasPrefix(url, start)` in a condition. -/
theorem wp_or_hasPrefix (p : Loc) (url start : GoString) (found : Bool) :
    {{ (p ↦ url : IProp GF) }}
      (If (Val #found) (Val #true) (Let "$a0" (App (Val (GoInstruction (GoLoad go.string))) (Val #p))
        (Let "$a1" (Val #start)
          (App (App (App (Val (GoInstruction (FuncResolve hasPrefix []))) (Val #())) (Var "$a0")) (Var "$a1")))))
    {{ RET #(Bool.or found (decide (start <+: url))); p ↦ url }} := by
  iintro %Φ Hp HΦ
  cases found with
  | true => wp_auto; iapply HΦ $$ Hp
  | false => wp_auto; wp_apply wp_hasPrefix; iapply HΦ $$ Hp

theorem wp_IsSafeURL (url : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! IsSafeURL)) (Val #url))
    {{ RET #(decide (Html.IsSafeUrl url)); True }} := by
  obtain ⟨is, same⟩ : ∃ is, is = decide (Html.IsSafeUrl url) := ⟨_, rfl⟩
  rw [← same]
  rw [show decide (Html.IsSafeUrl url) = (["/", "?", "#", "http://", "https://", "mailto:"].map ascii).any
      fun start => decide (start <+: url) by
    rw [Bool.eq_iff_iff, List.any_eq_true]; simp only [decide_eq_true_eq]; exact Iff.rfl] at same
  simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, ← Bool.or_assoc] at same
  wp_start
  wp_auto
  wp_apply wp_hasPrefix
  repeat wp_apply wp_or_hasPrefix $$ [$url] as url
  iapply answer_same Φ ?_ $$ HΦ
  exact same

/-! ## Attributes and elements -/

/-- `Attr(name, value)`, for a name that a page may have. -/
theorem wp_Attr (name value : GoString) (isName : name ∈ Html.plainAttributes ∨ name ∈ Html.urlAttributes) :
    {{ (True : IProp GF) }} (App (App (Val (@! Attr)) (Val #name)) (Val #value))
    {{ RET #(goAttribute (Html.attr name value)); True }} := by
  wp_start
  wp_auto
  wp_apply wp_isURLAttribute
  by_cases isUrl : name ∈ Html.urlAttributes
  · wp_if isUrl
    wp_apply wp_IsSafeURL
    by_cases isSafe : Html.IsSafeUrl value
    · wp_if isSafe
      wp_apply wp_escape
      rw [show goAttribute (Html.attr name value) = ⟨go!" " ++ name ++ go!"=\"" ++ written value ++ go!"\""⟩ by
        rw [goAttribute, Html.Attribute.encode, Html.attr, ite_eq_right fun h => h.2 isSafe]; rfl]
      iapply HΦ; itrivial
    · wp_if isSafe
      rw [show goAttribute (Html.attr name value) = ⟨go!" " ++ name ++ go!"=\"#\""⟩ by
        rw [goAttribute, Html.Attribute.encode, Html.attr, ite_eq_left ⟨isUrl, isSafe⟩]
        dsimp only
        rw [show (ascii "#").flatMap Html.escapeByte = ascii "#" by decide, List.append_assoc, List.append_assoc]
        rfl]
      iapply HΦ; itrivial
  · wp_if isUrl
    wp_apply wp_isAttribute
    wp_if (isName.resolve_right isUrl)
    wp_apply wp_escape
    rw [show goAttribute (Html.attr name value) = ⟨go!" " ++ name ++ go!"=\"" ++ written value ++ go!"\""⟩ by
      rw [goAttribute, Html.Attribute.encode, Html.attr, ite_eq_right fun h => isUrl h.1]; rfl]
    iapply HΦ; itrivial

/-- `attributes[i].written` -/
theorem wp_attributes_written (sl : GoSlice) (i : Int) (attributes : List Html.Attribute) (dq : DFrac) (one : Html.Attribute)
    (natural : 0 ≤ i) :
    {{ (sl ↦*{dq} attributes.map goAttribute ∗ ⌜attributes[i.toNat]? = some one⌝ : IProp GF) }}
      (App (Val (GoInstruction (GoLoad go.string))) (Val #(structFieldRef Attribute go!"written" (sliceIndexRef Attribute i sl))))
    {{ RET #(one.encode : GoString); sl ↦*{dq} attributes.map goAttribute }} := by
  iintro %Φ ⟨Hsl, %here⟩ HΦ
  have here' : (attributes.map goAttribute)[i.toNat]? = some (goAttribute one) := by rw [List.getElem?_map, here]; rfl
  icases ownSlice_elem_acc i (goAttribute one) sl dq (attributes.map goAttribute) natural here' $$ Hsl with ⟨Hone, Hsl⟩
  have load := (Attribute.Attribute_access_load_written (GF := GF) (sliceIndexRef Attribute i sl) (goAttribute one) dq).access_strict
  icases load $$ Hone with ⟨Hfield, Hone⟩
  wp_apply IntoValTyped.wp_load (t := go.string) _ _ _ $$ Hfield as Hfield
  rw [show (goAttribute one).written' = one.encode from rfl]
  ihave Hsl := Hsl $$ [Hone Hfield]
  · iapply Hone $$ Hfield
  rw [list_set_lookup_self _ i.toNat (goAttribute one) here']
  iapply HΦ $$ Hsl

/-- `parts[i].written` -/
theorem wp_parts_written (sl : GoSlice) (i : Int) (parts : List Html.Content) (dq : DFrac) (one : Html.Content)
    (natural : 0 ≤ i) :
    {{ (sl ↦*{dq} parts.map goContent ∗ ⌜parts[i.toNat]? = some one⌝ : IProp GF) }}
      (App (Val (GoInstruction (GoLoad go.string))) (Val #(structFieldRef Content go!"written" (sliceIndexRef Content i sl))))
    {{ RET #(Html.encode one : GoString); sl ↦*{dq} parts.map goContent }} := by
  iintro %Φ ⟨Hsl, %here⟩ HΦ
  have here' : (parts.map goContent)[i.toNat]? = some (goContent one) := by rw [List.getElem?_map, here]; rfl
  icases ownSlice_elem_acc i (goContent one) sl dq (parts.map goContent) natural here' $$ Hsl with ⟨Hone, Hsl⟩
  have load := (Content.Content_access_load_written (GF := GF) (sliceIndexRef Content i sl) (goContent one) dq).access_strict
  icases load $$ Hone with ⟨Hfield, Hone⟩
  wp_apply IntoValTyped.wp_load (t := go.string) _ _ _ $$ Hfield as Hfield
  rw [show (goContent one).written' = Html.encode one from rfl]
  ihave Hsl := Hsl $$ [Hone Hfield]
  · iapply Hone $$ Hfield
  rw [list_set_lookup_self _ i.toNat (goContent one) here']
  iapply HΦ $$ Hsl

/-- The items of a slice, joined in a loop. -/
theorem flatMap_take_succ {Item : Type} {items : List Item} {bytes : Item → Bytes} {done : Nat} (more : done < items.length) :
    (items.take (done + 1)).flatMap bytes = (items.take done).flatMap bytes ++ bytes items[done] := by
  rw [← List.take_append_getElem more, List.flatMap_append, List.flatMap_singleton]

/-- `startTag` writes the start tag of the grammar. -/
theorem wp_startTag (name : GoString) (sl : GoSlice) (attributes : List Html.Attribute) (dq : DFrac) :
    {{ (sl ↦*{dq} attributes.map goAttribute : IProp GF) }} (App (App (Val (@! startTag)) (Val #name)) (Val #sl))
    {{ RET #(Html.startTag name attributes : GoString); True }} := by
  wp_start as Hattributes
  wp_auto
  wp_apply wp_string_to_bytes as %first ⟨Hb, Hcap⟩
  ihave %Hlen := ownSlice_len $$ Hattributes
  rw [List.length_map] at Hlen
  ihave HI : (∃ (done : Nat) (out : GoSlice),
      "i" ∷ i_ptr ↦ W64 (done : Int) ∗ "b" ∷ b_ptr ↦ out ∗
      "Hb" ∷ out ↦* ((go!"<" ++ name) ++ (attributes.take done).flatMap Html.Attribute.encode) ∗
      "Hcap" ∷ ownSliceCap w8 out (DFrac.own 1) ∗ "Hattributes" ∷ sl ↦*{dq} attributes.map goAttribute ∗
      "%Hdone" ∷ ⌜done ≤ attributes.length⌝ : IProp GF) $$ [i b Hb Hcap Hattributes]
  · iexists 0, first
    rw [List.take_zero, List.flatMap_nil, List.append_nil]
    iframe
    ipureintro; exact Nat.zero_le _
  wp_for HI
  by_cases more : done < attributes.length
  · rw [decide_true_of (by word), ite_eq_left rfl]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_apply wp_attributes_written sl _ attributes dq attributes[done] (by word) $$ [$Hattributes] as Hattributes
    · ipureintro
      rw [show (sint.Z (W64 (done : Int))).toNat = done by word, List.getElem?_eq_getElem more]
    wp_apply wp_string_to_bytes as %next ⟨Hnext, -⟩
    wp_apply wp_slice_append $$ [$Hb $Hcap $Hnext] as %out' ⟨Hb, Hcap, -⟩
    wp_for_post
    iframe
    iexists done + 1, out'
    rw [show W64 ((done + 1 : Nat) : Int) = W64 (done : Int) + W64 1 by word, flatMap_take_succ more, ← List.append_assoc]
    iframe
    ipureintro; exact more
  · obtain rfl : done = attributes.length := by omega
    rw [decide_false_of (by word), ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    wp_auto
    wp_apply wp_bytes_to_string $$ [$Hb] as Hb
    rw [List.take_length, show go!"<" ++ name ++ attributes.flatMap Html.Attribute.encode ++ go!">" =
      Html.startTag name attributes from rfl]
    iapply HΦ; itrivial

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx hG sem package_sem [HasExt tcpExt] in
theorem encode_flatten (parts : List Html.Content) : Html.encode parts.flatten = parts.flatMap Html.encode := by
  induction parts with
  | nil => rfl
  | cons part parts ih => rw [List.flatten_cons, Html.encode_append, ih, List.flatMap_cons]

theorem wp_join (sl : GoSlice) (parts : List Html.Content) (dq : DFrac) :
    {{ (sl ↦*{dq} parts.map goContent : IProp GF) }} (App (Val (@! join)) (Val #sl))
    {{ RET #(Html.encode parts.flatten : GoString); True }} := by
  wp_start as Hparts
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hparts
  rw [List.length_map] at Hlen
  ihave HI : (∃ (done : Nat) (out : GoSlice),
      "i" ∷ i_ptr ↦ W64 (done : Int) ∗ "b" ∷ b_ptr ↦ out ∗
      "Hb" ∷ out ↦* (parts.take done).flatMap Html.encode ∗
      "Hcap" ∷ ownSliceCap w8 out (DFrac.own 1) ∗ "Hparts" ∷ sl ↦*{dq} parts.map goContent ∗
      "%Hdone" ∷ ⌜done ≤ parts.length⌝ : IProp GF) $$ [i b Hparts]
  · iexists 0, slice.nil
    rw [List.take_zero, List.flatMap_nil, show (zero_val GoSlice) = slice.nil from rfl]
    iframe
    isplitr
    · unfold named; iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_empty _ rfl (by decide)
    ipureintro; exact Nat.zero_le _
  wp_for HI
  by_cases more : done < parts.length
  · rw [decide_true_of (by word), ite_eq_left rfl]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_apply wp_parts_written sl _ parts dq parts[done] (by word) $$ [$Hparts] as Hparts
    · ipureintro
      rw [show (sint.Z (W64 (done : Int))).toNat = done by word, List.getElem?_eq_getElem more]
    wp_apply wp_string_to_bytes as %next ⟨Hnext, -⟩
    wp_apply wp_slice_append $$ [$Hb $Hcap $Hnext] as %out' ⟨Hb, Hcap, -⟩
    wp_for_post
    iframe
    iexists done + 1, out'
    rw [show W64 ((done + 1 : Nat) : Int) = W64 (done : Int) + W64 1 by word, flatMap_take_succ more]
    iframe
    ipureintro; exact more
  · obtain rfl : done = parts.length := by omega
    rw [decide_false_of (by word), ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    wp_auto
    wp_apply wp_bytes_to_string $$ [$Hb] as Hb
    rw [List.take_length, ← encode_flatten]
    iapply HΦ; itrivial

/-- `Text(text)` -/
theorem wp_Text (text : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! Text)) (Val #text)) {{ RET #(goContent (Html.text text)); True }} := by
  wp_start
  wp_auto
  wp_apply wp_escape
  rw [show goContent (Html.text text) = ⟨written text⟩ by rw [goContent, Html.text, Html.encode_bytes]]
  iapply HΦ; itrivial

/-- `Element(name, attributes, children...)`, for the name of an element with an end tag. -/
theorem wp_Element (name : GoString) (attributesSl childrenSl : GoSlice) (attributes : List Html.Attribute)
    (children : List Html.Content) (dq dq' : DFrac) (isElement : name ∈ Html.normalElements.drop 3) :
    {{ (attributesSl ↦*{dq} attributes.map goAttribute ∗ childrenSl ↦*{dq'} children.map goContent : IProp GF) }}
      (App (App (App (Val (@! Element)) (Val #name)) (Val #attributesSl)) (Val #childrenSl))
    {{ RET #(goContent (Html.element name attributes children.flatten)); True }} := by
  wp_start as ⟨Hattributes, Hchildren⟩
  wp_auto
  wp_apply wp_isElement
  wp_if isElement
  wp_apply wp_startTag $$ [$Hattributes]
  wp_apply wp_join $$ [$Hchildren]
  have isNormal := List.mem_of_mem_drop isElement
  have notVoid : name ∉ Html.voidElements := fun isVoid => (Html.names_differ.1 _ isVoid).1 isNormal
  rw [show goContent (Html.element name attributes children.flatten) =
      ⟨Html.startTag name attributes ++ Html.encode children.flatten ++ go!"</" ++ name ++ go!">"⟩ by
    rw [goContent, Html.element, Html.encode, Html.encode, Html.Node.encode, ite_eq_right notVoid,
      ite_eq_right (Html.names_differ.2.1 _ isNormal).2, List.append_nil, List.append_nil, Html.endTag]
    simp only [List.append_assoc]
    rfl]
  iapply HΦ; itrivial

/-- `Void(name, attributes...)`, for the name of an element without an end tag. -/
theorem wp_Void (name : GoString) (sl : GoSlice) (attributes : List Html.Attribute) (dq : DFrac)
    (isVoid : name ∈ Html.voidElements) :
    {{ (sl ↦*{dq} attributes.map goAttribute : IProp GF) }} (App (App (Val (@! Void)) (Val #name)) (Val #sl))
    {{ RET #(goContent (Html.void name attributes)); True }} := by
  wp_start as Hattributes
  wp_auto
  wp_apply wp_isVoid
  wp_if isVoid
  wp_apply wp_startTag $$ [$Hattributes]
  rw [show goContent (Html.void name attributes) = ⟨Html.startTag name attributes⟩ by
    rw [goContent, Html.void, Html.element, Html.encode, Html.encode, Html.Node.encode, ite_eq_left isVoid, List.append_nil]]
  iapply HΦ; itrivial

/-- `TextArea(attributes, text)` -/
theorem wp_TextArea (sl : GoSlice) (attributes : List Html.Attribute) (text : GoString) (dq : DFrac) :
    {{ (sl ↦*{dq} attributes.map goAttribute : IProp GF) }} (App (App (Val (@! TextArea)) (Val #sl)) (Val #text))
    {{ RET #(goContent (Html.textArea attributes text)); True }} := by
  wp_start as Hattributes
  wp_auto
  wp_apply wp_startTag $$ [$Hattributes]
  wp_apply wp_escape
  have notVoid : go!"textarea" ∉ Html.voidElements := by decide +kernel
  rw [show goContent (Html.textArea attributes text) =
      ⟨Html.startTag go!"textarea" attributes ++ go!"\n" ++ written text ++ go!"</textarea>"⟩ by
    rw [goContent, Html.textArea, show ascii "textarea" = go!"textarea" from rfl, Html.element, Html.encode, Html.encode,
      Html.Node.encode, ite_eq_right notVoid, show ascii "textarea" = go!"textarea" from rfl, ite_eq_left rfl,
      List.append_nil, Html.text, Html.encode_bytes]
    rfl]
  iapply HΦ; itrivial

/-- `Group(parts...)` -/
theorem wp_Group (sl : GoSlice) (parts : List Html.Content) (dq : DFrac) :
    {{ (sl ↦*{dq} parts.map goContent : IProp GF) }} (App (Val (@! Group)) (Val #sl))
    {{ RET #(goContent parts.flatten); True }} := by
  wp_start as Hparts
  wp_auto
  wp_apply wp_join $$ [$Hparts]
  rw [show (⟨Html.encode parts.flatten⟩ : Content) = goContent parts.flatten from rfl]
  iapply HΦ; itrivial

/-- `Each(length, part)` is `parts` one after the other, if `part(i)` is the part `i`. What `part` needs is `R`, such as the
slice that it reads. -/
theorem wp_Each (length : w64) (part : GoFunc) (parts : List Html.Content) (R : IProp GF)
    (same : parts.length = uint.nat length) :
    {{ R ∗ □ (∀ (i : w64) (content : Html.Content), ⌜parts[uint.nat i]? = some content⌝ -∗
        {{ R }} (App (Val #part) (Val #i)) {{ RET #(goContent content); R }}) }}
      (App (App (Val (@! Each)) (Val #length)) (Val #part))
    {{ RET #(goContent parts.flatten); R }} := by
  wp_start as ⟨HR, #Hpart⟩
  wp_auto
  ihave HI : (∃ (done : Nat) (out : GoSlice),
      "i" ∷ i_ptr ↦ W64 (done : Int) ∗ "b" ∷ b_ptr ↦ out ∗
      "Hb" ∷ out ↦* (parts.take done).flatMap Html.encode ∗
      "Hcap" ∷ ownSliceCap w8 out (DFrac.own 1) ∗ "HR" ∷ R ∗
      "%Hdone" ∷ ⌜done ≤ parts.length⌝ : IProp GF) $$ [i b HR]
  · iexists 0, slice.nil
    rw [List.take_zero, List.flatMap_nil, show (zero_val GoSlice) = slice.nil from rfl]
    iframe
    isplitr
    · unfold named; iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_empty _ rfl (by decide)
    ipureintro; exact Nat.zero_le _
  wp_for HI
  by_cases more : done < parts.length
  · rw [decide_true_of (by word), ite_eq_left rfl]
    wp_auto
    wp_apply Hpart $$ %_ %parts[done] [] [$HR] as HR
    · ipureintro
      rw [show uint.nat (W64 (done : Int)) = done by word]; exact List.getElem?_eq_getElem more
    wp_apply wp_string_to_bytes as %next ⟨Hnext, -⟩
    wp_apply wp_slice_append $$ [$Hb $Hcap $Hnext] as %out' ⟨Hb, Hcap, -⟩
    wp_for_post
    iframe
    iexists done + 1, out'
    rw [show W64 ((done + 1 : Nat) : Int) = W64 (done : Int) + W64 1 by word, flatMap_take_succ more]
    iframe
    ipureintro; exact more
  · obtain rfl : done = parts.length := by omega
    rw [decide_false_of (by word), ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    wp_auto
    wp_apply wp_bytes_to_string $$ [$Hb] as Hb
    rw [List.take_length, ← encode_flatten,
      show (⟨Html.encode parts.flatten⟩ : Content) = goContent parts.flatten from rfl]
    iapply HΦ $$ HR

/-! ## Pages -/

/-- The Go value of a page. -/
def goDocument (page : Html.Document) : Document :=
  ⟨page.language, page.title, goContent page.head, goContent page.body⟩

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx hG sem package_sem [HasExt tcpExt] in
theorem document_encode (page : Html.Document) :
    page.encode = go!"<!DOCTYPE html><html lang=\"" ++ written page.language ++
      go!"\"><head><meta charset=\"utf-8\"><title>" ++ written page.title ++ go!"</title>" ++ Html.encode page.head ++
      go!"</head><body>" ++ Html.encode page.body ++ go!"</body></html>" := by
  have notVoid : ∀ name ∈ ["html", "head", "body", "title"].map ascii,
      name ∉ Html.voidElements ∧ name ≠ ascii "textarea" := by decide +kernel
  have isVoid : ascii "meta" ∈ Html.voidElements := by decide +kernel
  have language : Html.attr (ascii "lang") page.language = ⟨ascii "lang", Html.shown page.language⟩ := by
    rw [Html.attr, ite_eq_right fun h => absurd h.1 (by decide +kernel)]
  have tag : Html.startTag (ascii "meta") [⟨ascii "charset", ascii "utf-8"⟩] = ascii "<meta charset=\"utf-8\">" := by
    decide +kernel
  have node {name : Bytes} (mem : name ∈ ["html", "head", "body", "title"].map ascii) (attributes : List Html.Attribute)
      (children : Html.Content) : Html.encode (Html.element name attributes children) =
      Html.startTag name attributes ++ Html.encode children ++ Html.endTag name := by
    rw [Html.element, Html.encode, Html.encode, Html.Node.encode, ite_eq_right (notVoid _ mem).1,
      ite_eq_right (notVoid _ mem).2, List.append_nil, List.append_nil]
  have void : Html.encode (Html.void (ascii "meta") [⟨ascii "charset", ascii "utf-8"⟩]) =
      ascii "<meta charset=\"utf-8\">" := by
    rw [Html.void, Html.element, Html.encode, Html.encode, Html.Node.encode, ite_eq_left isVoid, List.append_nil, tag]
  rw [Html.Document.encode, Html.Document.root]
  change ascii "<!DOCTYPE html>" ++ Html.encode (Html.element _ _ _) = _
  rw [node (by decide), Html.encode_append, node (by decide), node (by decide), Html.encode_append, Html.encode_append,
    node (by decide), void, language, Html.text, Html.encode_bytes]
  simp only [Html.startTag, Html.endTag, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rfl

/-- `d.Encode()` -/
theorem wp_Document_Encode (page : Html.Document) :
    {{ (True : IProp GF) }} (App (Val ((goDocument page) @!! Document.ty @!! go!"Encode")) (Val #()))
    {{ RET #(page.encode : GoString); True }} := by
  wp_start
  rw [document_encode]
  have parts : goDocument page = ⟨page.language, page.title, ⟨Html.encode page.head⟩, ⟨Html.encode page.body⟩⟩ := rfl
  rw [parts]
  wp_auto
  iStructNamed d
  wp_apply wp_escape
  wp_apply wp_escape
  iapply HΦ; itrivial

/-- `Respond(w, status, d)` adds to a response what makes the first one `Response.html`. -/
theorem wp_Respond_add (w : Loc) (response : Response) (status : Nat) (page : Html.Document)
    (isStatus : 200 ≤ status ∧ status ≤ 599) :
    {{ (ownWriter w response : IProp GF) }}
      (App (App (App (Val (@! Respond)) (Val #w)) (Val #(W64 (status : Int)))) (Val #(goDocument page)))
    {{ RET #(); ownWriter w { response with
        status := status
        fields := response.fields ++ (Response.html status page).fields
        body := response.body ++ page.encode } }} := by
  wp_start as Hw
  wp_auto
  wp_apply wp_ResponseWriter_WriteHeader w _ status isStatus $$ [$Hw] as Hw
  wp_apply wp_ResponseWriter_AddHeader w _ ⟨go!"Content-Type", go!"text/html; charset=utf-8"⟩
    (by decide +kernel) $$ [$Hw] as Hw
  wp_apply wp_ResponseWriter_AddHeader w _ ⟨go!"Content-Security-Policy",
    go!"default-src 'none'; style-src 'self'; img-src 'self'; form-action 'self'; frame-ancestors 'none'; base-uri 'none'"⟩
    (by decide +kernel) $$ [$Hw] as Hw
  wp_apply wp_ResponseWriter_AddHeader w _ ⟨go!"X-Content-Type-Options", go!"nosniff"⟩ (by decide +kernel) $$ [$Hw] as Hw
  wp_apply wp_ResponseWriter_AddHeader w _ ⟨go!"Cache-Control", go!"no-store"⟩ (by decide +kernel) $$ [$Hw] as Hw
  wp_apply wp_Document_Encode
  wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
  have fields : (Response.html status page).fields =
      [⟨Bytes.toLower go!"Content-Type", go!"text/html; charset=utf-8"⟩, ⟨Bytes.toLower go!"Content-Security-Policy",
        go!"default-src 'none'; style-src 'self'; img-src 'self'; form-action 'self'; frame-ancestors 'none'; base-uri 'none'"⟩,
        ⟨Bytes.toLower go!"X-Content-Type-Options", go!"nosniff"⟩, ⟨Bytes.toLower go!"Cache-Control", go!"no-store"⟩] := by
    unfold Response.html; dsimp only; decide +kernel
  rw [fields]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  iapply HΦ $$ Hw

/-- A handler that only calls `html.Respond(w, status, d)` gives the response `Response.html`. -/
theorem wp_Respond (w : Loc) (status : Nat) (page : Html.Document) (isStatus : 200 ≤ status ∧ status ≤ 599) :
    {{ (ownWriter w .initial : IProp GF) }}
      (App (App (App (Val (@! Respond)) (Val #w)) (Val #(W64 (status : Int)))) (Val #(goDocument page)))
    {{ RET #(); ownWriter w (Response.html status page) }} :=
  wp_Respond_add w .initial status page isStatus

end proof
end github_com.iasakura.wandler.html
end Perennial
