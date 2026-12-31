/-
The methods of `Request` compute the Lean functions of `Wandler/Http/Request.lean`.
-/
module

public import Wandler.Http.Request
public import Wandler.Proof.Parse

@[expose] public section

noncomputable section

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

theorem wp_Request_Match (p : Loc) (r : Wandler.Request) (method pre : GoString) :
    {{ (ownRequest p r : IProp GF) }}
      (App (App (Val (p @!! go.GoType.PointerType Request.ty @!! go!"Match")) (Val #method))
        (Val #pre))
    {{ (rest : GoString) (ok : Bool), RET (PairV #rest #ok);
        ownRequest p r ∗ ⌜r.match? method pre = if ok then some rest else none⌝ }} := by
  wp_start as Hr
  unfold ownRequest
  icases Hr with ⟨%fields, %addr, Hr, Hfields⟩
  wp_auto
  wp_apply wp_string_len as %Hpre
  by_cases Hmethod : r.method = method
  · rw [decide_true_of Hmethod]
    wp_auto
    wp_apply wp_string_len as %Htarget
    by_cases Hlt : r.target.length < pre.length
    · rw [decide_true_of (by word)]
      wp_auto
      iapply HΦ $$ %([] : GoString) %false
      iframe
      ipureintro
      rw [Request.match?, ite_eq_right]
      · rfl
      · rintro ⟨-, h⟩; have := h.length_le; omega
    · rw [decide_false_of (by word)]
      wp_auto
      obtain ⟨start, rest, Hsplit, Hstart⟩ : ∃ start rest : GoString,
          r.target = start ++ rest ∧ pre.length = start.length :=
        ⟨r.target.take pre.length, r.target.drop pre.length, by simp,
          by rw [List.length_take]; omega⟩
      rw [Hsplit] at Htarget ⊢
      rw [slice_to Htarget Hstart]
      wp_auto
      have Hmatch : r.match? method pre = if start = pre then some rest else none := by
        unfold Request.match?
        rw [Hsplit, Hstart, List.drop_left]
        by_cases h : start = pre
        · subst h; simp [Hmethod]
        · rw [ite_eq_right h, ite_eq_right]
          rintro ⟨-, h'⟩
          have h' := List.prefix_iff_eq_take.1 h'
          rw [Hstart, List.take_left] at h'
          exact h h'.symm
      by_cases Heq : start = pre
      · rw [decide_true_of Heq]
        wp_auto
        wp_apply wp_string_len as %-
        rw [slice_from Htarget Hstart]
        wp_auto
        iapply HΦ $$ %rest %true
        iframe
        ipureintro
        rw [Hmatch, ite_eq_left Heq]; rfl
      · rw [decide_false_of Heq]
        wp_auto
        iapply HΦ $$ %([] : GoString) %false
        iframe
        ipureintro
        rw [Hmatch, ite_eq_right Heq]; rfl
  · rw [decide_false_of Hmethod]
    wp_auto
    iapply HΦ $$ %([] : GoString) %false
    iframe
    ipureintro
    rw [Request.match?, ite_eq_right (fun h => Hmethod h.1)]
    rfl

theorem wp_Request_Cookie (p : Loc) (r : Wandler.Request) (name : GoString) :
    {{ (ownRequest p r : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType Request.ty @!! go!"Cookie")) (Val #name))
    {{ RET #(r.cookie name); ownRequest p r }} := by
  wp_start as Hr
  unfold ownRequest
  icases Hr with ⟨%fields, %addr, Hr, Hfields⟩
  wp_auto
  wp_apply wp_lookup $$ [$Hfields] as ⟨Hfields, -⟩
  ihave HI : (∃ (rest : GoString), "rest" ∷ rest_ptr ↦ rest ∗
      "%Hrest" ∷ ⌜r.cookie name = cookieValue name (Bytes.splitAt 59 rest)⌝ : IProp GF) $$ [rest]
  · iexists _
    iframe rest
    ipureintro; rfl
  wp_for HI
  wp_apply wp_cutByte as %pair %after %more %Hcut
  have Hcut : Wandler.cutByte 59 rest = if more = true then some (pair, after) else none := Hcut
  rw [splitAt_eq_cutByte, Hcut] at Hrest
  cases more with
  | true =>
    replace Hrest : r.cookie name = cookieValue name (pair :: Bytes.splitAt 59 after) := Hrest
    wp_auto
    wp_apply wp_trim
    wp_apply wp_cutByte as %key %value %ok %Hkey
    rw [cookieValue_cons Hkey] at Hrest
    rcases ok with _ | _
    · replace Hrest : r.cookie name = cookieValue name (Bytes.splitAt 59 after) := by simpa using Hrest
      wp_auto
      wp_for_post
      iframe HΦ Hr Hfields name «$res0»
      iexists after
      iframe
      ipureintro; exact Hrest
    by_cases Hname : key = name
    · rw [ite_eq_left ⟨rfl, Hname⟩] at Hrest
      wp_auto
      rw [decide_true_of Hname]
      wp_auto
      wp_for_post
      rw [Hrest]
      iapply HΦ
      iframe
    · rw [ite_eq_right (fun h => Hname h.2)] at Hrest
      wp_auto
      rw [decide_false_of Hname]
      wp_auto
      wp_for_post
      iframe HΦ Hr Hfields name «$res0»
      iexists after
      iframe
      ipureintro; exact Hrest
  | false =>
    replace Hrest : r.cookie name = cookieValue name [rest] := Hrest
    wp_auto
    wp_apply wp_trim
    wp_apply wp_cutByte as %key %value %ok %Hkey
    rw [cookieValue_cons Hkey, cookieValue.eq_1] at Hrest
    rcases ok with _ | _
    · replace Hrest : r.cookie name = [] := by simpa using Hrest
      wp_auto
      wp_for_post
      rw [Hrest]
      iapply HΦ
      iframe
    by_cases Hname : key = name
    · rw [ite_eq_left ⟨rfl, Hname⟩] at Hrest
      wp_auto
      rw [decide_true_of Hname]
      wp_auto
      wp_for_post
      rw [Hrest]
      iapply HΦ
      iframe
    · rw [ite_eq_right (fun h => Hname h.2)] at Hrest
      wp_auto
      rw [decide_false_of Hname]
      wp_auto
      wp_for_post
      rw [Hrest]
      iapply HΦ
      iframe

end github_com.iasakura.wandler

end proof

end Perennial
