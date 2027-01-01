/-
`Expect: 100-continue`: the Go code finds it in the request whose head has arrived.
-/
module

public import Wandler.Http.Cut
public import Wandler.Proof.Reader

@[expose] public section

noncomputable section

namespace Wandler

/-- The field says that the client may wait for `continueResponse`. -/
def Field.expectsContinue (f : Field) : Bool :=
  decide (Bytes.toLower f.name = ascii "expect") &&
    decide (Bytes.toLower f.value = ascii "100-continue")

theorem any_expectsContinue (fields : List Field) :
    (Fields.values fields (ascii "expect")).any
        (fun value => decide (Bytes.toLower value = ascii "100-continue")) =
      fields.any Field.expectsContinue := by
  induction fields with
  | nil => rfl
  | cons field fields ih =>
    rw [show field :: fields = [field] ++ fields from rfl, values_append, values_single,
      List.any_append, List.any_append, ih]
    by_cases h : Bytes.toLower field.name = ascii "expect" <;> simp [Field.expectsContinue, h]

theorem expectsContinue_eq (r : Request) :
    r.expectsContinue = (decide (r.proto = ascii "HTTP/1.1") &&
      r.fields.any Field.expectsContinue) := by
  rw [Request.expectsContinue, ← any_expectsContinue]

end Wandler

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

namespace github_com.iasakura.wandler

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

theorem wp_expectsContinue (p : Loc) (r : Wandler.Request) :
    {{ (ownRequest p r : IProp GF) }} (App (Val (@! expectsContinue)) (Val #p))
    {{ RET #r.expectsContinue; ownRequest p r }} := by
  wp_start as Hr
  unfold ownRequest
  icases Hr with ⟨%s, %addr, Hp, Hs⟩
  rw [expectsContinue_eq, show ascii "HTTP/1.1" = go!"HTTP/1.1" by decide]
  wp_auto
  by_cases Hnew : r.proto = go!"HTTP/1.1"
  case neg =>
    rw [decide_false_of Hnew]
    wp_auto
    iapply HΦ
    iexists s, addr
    iframe
  rw [decide_true_of Hnew]
  simp only [Bool.true_and]
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : r.fields.length = sint.nat s.len ∧ r.fields.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  ihave HI : (∃ (before after : List Wandler.Field) (f : Field),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "f" ∷ f_ptr ↦ f ∗
      "%Hsplit" ∷ ⌜r.fields = before ++ after⌝ ∗
      "%Hbefore" ∷ ⌜before.any Wandler.Field.expectsContinue = false⌝ : IProp GF) $$ [i f]
  · iexists [], r.fields, _
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  wp_for HI
  cases after with
  | nil =>
    rw [List.append_nil] at Hsplit
    rw [loop_off (by rw [← Hsplit]; word)]
    wp_auto
    rw [Hsplit, Hbefore]
    iapply HΦ
    iexists s, addr
    iframe
  | cons field after =>
    have Hlt : before.length + after.length + 1 = r.fields.length := by simp [Hsplit]; omega
    rw [loop_on (by word)]
    wp_auto
    have Hi : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by word
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index s _ _ _ field.toGo (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hi, Hsplit]; simp
    wp_apply wp_equalLower
    wp_join (v := #field.expectsContinue) at (if: _ then _ else #false) with [f]
    · rw [Wandler.Field.expectsContinue, show ascii "expect" = go!"expect" by decide,
        show ascii "100-continue" = go!"100-continue" by decide]
      by_cases Hname : Bytes.toLower field.name = go!"expect"
      · erw [decide_true_of Hname]
        wp_auto
        wp_apply wp_equalLower
        iframe
        ipureintro; simp
      · erw [decide_false_of Hname]
        wp_auto
        iframe
        ipureintro; simp
    cases Hexpects : field.expectsContinue with
    | true =>
      wp_auto
      wp_for_post
      rw [show r.fields.any Wandler.Field.expectsContinue = true by simp [Hsplit, Hexpects]]
      iapply HΦ
      iexists s, addr
      iframe
    | false =>
      wp_auto
      wp_for_post
      iframe
      iexists before ++ [field], after, field.toGo
      rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
        simp only [List.length_append, List.length_singleton]; word]
      iframe
      ipureintro
      exact ⟨by simp [Hsplit], by simp [Hbefore, Hexpects]⟩

/-- `waiting` lends the request whose head has arrived, and whose body `next` has not read. -/
theorem wp_requestReader_waiting (config : Config) (p : Loc) (bs : Bytes) :
    {{ (ownReader config p bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"waiting")) (Val #()))
    {{ (request : Loc), RET #request;
        (⌜request = null⌝ ∗ ownReader config p bs) ∨
        (∃ r, ⌜request ≠ null ∧ Wandler.expectsContinue config.words bs = r.expectsContinue⌝ ∗
          ownRequest request r ∗ (ownRequest request r -∗ ownReader config p bs)) }} := by
  wp_start as Hp
  unfold ownReader
  wp_auto
  icases Hp with (Hp | Hp | Hp)
  · iunfold beforeHead at Hp
    icases Hp with ⟨%s, %searched, %length, %chunked, %left, %ended, %size, Hp, Hs, Hcap,
      %Hsearched⟩
    wp_auto
    iapply HΦ
    ileft
    isplitr
    · ipureintro; rfl
    ileft
    unfold beforeHead
    iexists s, searched, length, chunked, left, ended, size
    iframe
    ipureintro; exact Hsearched
  · iunfold afterHead at Hp
    icases Hp with ⟨%s, %buf, %more, %request, %r, %n, %left, %ended, %size, Hp, Hs, Hcap, Hr,
      ⟨%Hnull, %Hn, %Hread, %Hmore⟩⟩
    wp_auto
    iapply HΦ
    iright
    iexists r
    iframe Hr
    isplitr
    · ipureintro; exact ⟨Hnull, Hread.expects⟩
    iintro Hr
    iright; ileft
    unfold afterHead
    iexists s, buf, more, request, r, n, left, ended, size
    iframe
    ipureintro; exact ⟨Hnull, Hn, Hread, Hmore⟩
  · iunfold inChunks at Hp
    icases Hp with ⟨%request, %searched, %c, %buf, %r, Hp, Hr, ⟨%Hnull, %Hread⟩⟩
    icases atChunks_open $$ Hp with ⟨%s, %length, %body, Hp, Hback⟩
    wp_auto
    iapply HΦ
    iright
    iexists r
    iframe Hr
    isplitr
    · ipureintro
      obtain ⟨⟨_, Hhead⟩, -⟩ := Hread
      exact ⟨Hnull, Hhead.expects⟩
    iintro Hr
    iright; iright
    unfold inChunks
    iexists request, searched, c, buf, r
    iframe Hr
    isplitl
    · iapply Hback $$ Hp
    · ipureintro; exact ⟨Hnull, Hread⟩

end github_com.iasakura.wandler

end proof

end Perennial
