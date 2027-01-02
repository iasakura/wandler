/-
The functions of package input compute what `Wandler/Http/Input.lean` defines: `wp_IsName`, `wp_Text`, `wp_Number`,
`wp_Page` and `wp_TextPage`.
-/
module

public import Wandler.Http.Input
public import Wandler.Proof.AppSteps
public import Wandler.Proof.Init
public import Wandler.Proof.Number
public import Wandler.Proof.Program
public import Wandler.Proof.Request
public import Wandler.Proof.Url
public import Wandler.GeneratedProof.github_com.iasakura.wandler.input

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

namespace github_com.iasakura.wandler.input

/-- `numberOf` of digits that were sent once, as `ParseUint` computes it. -/
theorem numberOf_parsed {digits : GoString} {number max : w64} {ok : Bool}
    (parsed : if ok then digits ≠ [] ∧ digits.all Byte.isDigit = true ∧
        uint.nat number = decimalOf digits ∧ uint.nat number ≤ uint.nat max
      else digits = [] ∨ digits.all Byte.isDigit = false ∨ uint.nat max < decimalOf digits) :
    (Bytes.toNat? digits).filter (· ≤ uint.nat max) =
      if ok then some (uint.nat number) else none := by
  unfold Bytes.toNat?
  cases ok with
  | true =>
    obtain ⟨nonempty, isNumber, same, small⟩ := parsed
    rw [ite_eq_left ⟨nonempty, isNumber⟩, same]
    rw [same] at small
    exact Option.filter_some_pos (decide_eq_true small)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases parsed with none | notDigits | over
    · rw [ite_eq_right fun h => h.1 none]; rfl
    · rw [ite_eq_right fun h => by rw [notDigits] at h; exact Bool.false_ne_true h.2]; rfl
    · split
      · exact Option.filter_some_neg (Bool.not_eq_true _ ▸ decide_false_of (Nat.not_le.2 over))
      · rfl

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.input.Assumptions]

package_initialization pkg_id.github_com.iasakura.wandler.input

variable [HasExt tcpExt]

/-! ## Names -/

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx hG sem package_sem [HasExt tcpExt] in
/-- The bytes of a name, as the comparisons in `isNameByte`. -/
theorem isNameByte_iff (b : w8) : (Byte.isAlpha b ∨ Byte.isDigit b ∨ b ∈ ascii "-_") ↔
    (uint.Z (W8 65) ≤ uint.Z b ∧ uint.Z b ≤ uint.Z (W8 90)) ∨
      (uint.Z (W8 97) ≤ uint.Z b ∧ uint.Z b ≤ uint.Z (W8 122)) ∨
      (uint.Z (W8 48) ≤ uint.Z b ∧ uint.Z b ≤ uint.Z (W8 57)) ∨ b = W8 45 ∨ b = W8 95 := by
  rw [show b ∈ ascii "-_" ↔ b = W8 45 ∨ b = W8 95 by simp [ascii]]
  simp only [Byte.isAlpha, Byte.isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> intro h <;> rcases h with h | h | h <;> word

theorem wp_isNameByte (b : w8) :
    {{ (True : IProp GF) }} (App (Val (@! isNameByte)) (Val #b))
    {{ RET #(decide (Byte.isAlpha b ∨ Byte.isDigit b ∨ b ∈ ascii "-_")); True }} := by
  wp_start
  generalize h : decide (Byte.isAlpha b ∨ Byte.isDigit b ∨ b ∈ ascii "-_") = r
  wp_auto
  repeat' wp_if_destruct
  all_goals cases r
  all_goals
    first
    | iapply HΦ; itrivial
    | have isByte := (isNameByte_iff _).1 (of_decide_eq_true h)
      grind
    | have notByte := mt (isNameByte_iff _).2 (of_decide_eq_false h)
      grind

/-- `IsName` is the definition of the same name. -/
theorem wp_IsName (name : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! IsName)) (Val #name))
    {{ RET #(decide (Wandler.IsName name)); True }} := by
  wp_start
  generalize Hr : decide (Wandler.IsName name) = r
  wp_auto
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hs" ∷ ⌜name = pre ++ post⌝ ∗
      "%Hpre" ∷ ⌜∀ byte ∈ pre, Byte.isAlpha byte ∨ Byte.isDigit byte ∨ byte ∈ ascii "-_"⌝ :
      IProp GF) $$ [i]
  · iexists [], name
    iframe i
    ipureintro; simp
  wp_for HI
  subst Hs
  wp_apply wp_string_len as %Hl
  cases post with
  | nil =>
    rw [loop_end]
    simp only [List.append_nil] at Hr Hl ⊢
    wp_auto
    by_cases isEmpty : pre = []
    · obtain rfl : false = r := by
        rw [← Hr, isEmpty]; rfl
      wp_if isEmpty
      iapply HΦ; itrivial
    · have isSome : 1 ≤ pre.length := List.length_pos_iff.2 isEmpty
      wp_if isEmpty
      wp_apply wp_string_len as %_
      obtain rfl : decide (uint.Z (W64 (pre.length : Int)) ≤ uint.Z (W64 64)) = r := by
        rw [← Hr]
        exact decide_eq_decide.2 ⟨fun h => ⟨isSome, by word, Hpre⟩, fun h => by have := h.2.1; word⟩
      iapply HΦ; itrivial
  | cons b post =>
    rw [loop_body Hl]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_apply wp_isNameByte
    by_cases Hb : Byte.isAlpha b ∨ Byte.isDigit b ∨ b ∈ ascii "-_"
    · wp_if Hb
      wp_for_post
      iframe
      iexists pre ++ [b], post
      rw [next_index]
      iframe
      ipureintro
      refine ⟨by simp, fun byte mem => ?_⟩
      rcases List.mem_append.1 mem with mem | mem
      · exact Hpre byte mem
      · rw [List.mem_singleton.1 mem]; exact Hb
    · obtain rfl : false = r := by
        rw [← Hr]; exact (decide_false_of fun isName => Hb (isName.2.2 b (by simp))).symm
      wp_if Hb
      wp_for_post
      iapply HΦ; itrivial

/-! ## Parameters -/

/-- How often a parameter was sent fits into a `uint64`, as the parameters do. -/
theorem values_length_le (params : List Wandler.Param) (name : GoString) :
    (Param.values params name).length ≤ params.length := by
  unfold Param.values; rw [List.length_map]; exact List.length_filter_le _ _

/-- `Text` reads a parameter as `textOf` does. -/
theorem wp_Text (params : GoSlice) (values : List Wandler.Param) (name otherwise : GoString) (dq : DFrac) :
    {{ (params ↦*{dq} values.map Wandler.Param.toGo : IProp GF) }}
      (App (App (App (Val (@! Text)) (Val #params)) (Val #name)) (Val #otherwise))
    {{ (value : GoString) (ok : Bool), RET (PairV #value #ok); params ↦*{dq} values.map Wandler.Param.toGo ∗
        ⌜Wandler.textOf values name otherwise = if ok then some value else none⌝ }} := by
  wp_start as Hparams
  wp_auto
  wp_apply wandler.wp_Lookup $$ [$Hparams] as ⟨Hparams, %few⟩
  have fewer := values_length_le values name
  unfold Wandler.textOf
  cases sent : Param.values values name with
  | nil =>
    wp_if
    iapply HΦ $$ %_ %true
    iframe
    ipureintro; rfl
  | cons value others =>
    rw [sent] at fewer
    simp only [List.length_cons] at fewer ⊢
    wp_if
    cases others with
    | nil =>
      rw [decide_true_of (by decide)]
      iapply HΦ $$ %_ %true
      iframe
      ipureintro; rfl
    | cons other others =>
      simp only [List.length_cons] at fewer ⊢
      rw [decide_false_of (by word)]
      iapply HΦ $$ %_ %false
      iframe
      ipureintro; rfl

/-- `Number` reads a parameter as `numberOf` does. -/
theorem wp_Number (params : GoSlice) (values : List Wandler.Param) (name : GoString)
    (otherwise most : w64) (dq : DFrac) :
    {{ (params ↦*{dq} values.map Wandler.Param.toGo : IProp GF) }}
      (App (App (App (App (Val (@! Number)) (Val #params)) (Val #name)) (Val #otherwise)) (Val #most))
    {{ (n : w64) (ok : Bool), RET (PairV #n #ok); params ↦*{dq} values.map Wandler.Param.toGo ∗
        ⌜Wandler.numberOf values name (uint.nat otherwise) (uint.nat most) =
          if ok then some (uint.nat n) else none⌝ }} := by
  wp_start as Hparams
  wp_auto
  wp_apply wandler.wp_Lookup $$ [$Hparams] as ⟨Hparams, %few⟩
  have fewer := values_length_le values name
  unfold Wandler.numberOf
  cases sent : Param.values values name with
  | nil =>
    wp_if
    iapply HΦ $$ %_ %true
    iframe
    ipureintro; rfl
  | cons digits others =>
    rw [sent] at fewer
    simp only [List.length_cons] at fewer ⊢
    wp_if
    cases others with
    | nil =>
      wp_if
      wp_apply wp_ParseUint as %n %ok %parsed
      iapply HΦ $$ %n %ok
      iframe
      ipureintro; exact numberOf_parsed parsed
    | cons other others =>
      simp only [List.length_cons] at fewer ⊢
      wp_if
      iapply HΦ $$ %_ %false
      iframe
      ipureintro; rfl

/-- The last line of `Page` and `TextPage`. -/
theorem limit_eq {params : List Wandler.Param} {limit : w64} {hasLimit : Bool}
    (isLimit : Wandler.numberOf params go!"limit" (uint.nat (W64 100)) (uint.nat (W64 1000)) =
      if hasLimit then some (uint.nat limit) else none) :
    limitOf params = if hasLimit && !decide (limit = W64 0) then some (uint.nat limit) else none := by
  rw [show uint.nat (W64 100) = 100 by decide, show uint.nat (W64 1000) = 1000 by decide] at isLimit
  rw [limitOf, show ascii "limit" = go!"limit" from rfl, isLimit]
  cases hasLimit with
  | false => rfl
  | true =>
  by_cases isZero : limit = W64 0
  · subst isZero; rfl
  · have positive : 1 ≤ uint.nat limit := Nat.one_le_iff_ne_zero.2 fun zero => isZero (by word)
    rw [decide_false_of isZero]
    exact Option.filter_some_pos (decide_eq_true positive)

/-- `Page` is `Request.page`: it reads what the query asks for. -/
theorem wp_Page (r : Loc) (request : Wandler.Request) (most : w64) :
    {{ (ownRequest r request : IProp GF) }} (App (App (Val (@! Page)) (Val #r)) (Val #most))
    {{ (after limit : w64) (ok : Bool), RET (PairV (PairV #after #limit) #ok); ownRequest r request ∗
        ⌜request.page (uint.nat most) = if ok then some ⟨uint.nat after, uint.nat limit⟩ else none⌝ ∗
        ⌜ok = true → uint.nat after ≤ uint.nat most⌝ }} := by
  wp_start as Hr
  wp_auto
  wp_apply wp_Request_Query $$ [$Hr] as %sl %isQuery ⟨Hr, Hquery⟩
  unfold Wandler.Request.page
  cases isQuery with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hquery with %noQuery
    wp_auto
    iapply HΦ $$ %_ %_ %false
    iframe
    ipureintro; rw [noQuery]; exact ⟨rfl, nofun⟩
  | true =>
  simp only [↓reduceIte]
  icases Hquery with ⟨%params, %isQuery, Hparams⟩
  rw [isQuery]
  simp only [Option.bind_eq_bind, Option.bind_some]
  wp_auto
  wp_apply wp_Number $$ [$Hparams] as %after %hasAfter ⟨Hparams, %isAfter⟩
  wp_apply wp_Number $$ [$Hparams] as %limit %hasLimit ⟨Hparams, %isLimit⟩
  rw [show uint.nat (W64 0) = 0 by decide] at isAfter
  rw [show ascii "after" = go!"after" from rfl, isAfter, limit_eq isLimit]
  cases hasAfter with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %_ %false
    iframe
    ipureintro; exact ⟨rfl, nofun⟩
  | true =>
  have small := numberOf_le isAfter (Nat.zero_le _)
  cases hasLimit with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %_ %false
    iframe
    ipureintro; exact ⟨rfl, nofun⟩
  | true =>
  wp_auto
  iapply HΦ $$ %_ %_ %(!decide (limit = W64 0))
  iframe
  ipureintro
  refine ⟨?_, fun _ => small⟩
  cases decide (limit = W64 0) <;> rfl

/-- `TextPage` is `Request.textPage`. -/
theorem wp_TextPage (r : Loc) (request : Wandler.Request) :
    {{ (ownRequest r request : IProp GF) }} (App (Val (@! TextPage)) (Val #r))
    {{ (after : GoString) (limit : w64) (ok : Bool), RET (PairV (PairV #after #limit) #ok); ownRequest r request ∗
        ⌜request.textPage = if ok then some ⟨after, uint.nat limit⟩ else none⌝ }} := by
  wp_start as Hr
  wp_auto
  wp_apply wp_Request_Query $$ [$Hr] as %sl %isQuery ⟨Hr, Hquery⟩
  unfold Wandler.Request.textPage
  cases isQuery with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hquery with %noQuery
    wp_auto
    iapply HΦ $$ %_ %_ %false
    iframe
    ipureintro; rw [noQuery]; rfl
  | true =>
  simp only [↓reduceIte]
  icases Hquery with ⟨%params, %isQuery, Hparams⟩
  rw [isQuery]
  simp only [Option.bind_eq_bind, Option.bind_some]
  wp_auto
  wp_apply wp_Text $$ [$Hparams] as %after %hasAfter ⟨Hparams, %isAfter⟩
  wp_apply wp_Number $$ [$Hparams] as %limit %hasLimit ⟨Hparams, %isLimit⟩
  rw [show ascii "after" = go!"after" from rfl, show ([] : Bytes) = go!"" from rfl, isAfter, limit_eq isLimit]
  cases hasAfter with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %_ %false
    iframe
    ipureintro; rfl
  | true =>
  cases hasLimit with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %_ %false
    iframe
    ipureintro; rfl
  | true =>
  wp_auto
  iapply HΦ $$ %_ %_ %(!decide (limit = W64 0))
  iframe
  ipureintro
  cases decide (limit = W64 0) <;> rfl

end proof

end github_com.iasakura.wandler.input

end Perennial
