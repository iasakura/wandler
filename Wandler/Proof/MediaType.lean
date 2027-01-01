/-
The Go method `HasType` of requests computes `Request.hasType` (`Wandler/Http/MediaType.lean`).
-/
module

public import Wandler.Http.MediaType
public import Wandler.Proof.Url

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

/-- `r.HasType(mediaType)` is `Request.hasType`. -/
theorem wp_Request_HasType (p : Loc) (r : Wandler.Request) (mediaType : GoString) :
    {{ (ownRequest p r : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType Request.ty @!! go!"HasType")) (Val #mediaType))
    {{ RET #(r.hasType mediaType); ownRequest p r }} := by
  wp_start as Hr
  unfold ownRequest
  icases Hr with ⟨%fields, %addr, Hr, Hfields⟩
  generalize Htype : r.hasType mediaType = result
  rw [Request.hasType, show ascii "content-type" = go!"content-type" by decide] at Htype
  have Hcount := values_length r.fields go!"content-type"
  wp_auto
  wp_apply wp_lookup $$ [$Hfields] as ⟨Hfields, %Hlen⟩
  generalize Fields.values r.fields go!"content-type" = contentTypes at *
  by_cases Hone : contentTypes.length = 1
  case neg =>
    rw [decide_false_of (by word)]
    wp_auto
    obtain rfl : false = result := by
      rw [← Htype]
      split
      · exact absurd rfl Hone
      · rfl
    iapply HΦ
    iexists fields, addr
    iframe
  obtain ⟨contentType, rfl⟩ := List.length_eq_one_iff.1 Hone
  rw [decide_true_of (by rfl)]
  wp_auto
  wp_apply wp_cutByte as %essence %after %found %Hcut
  have Hfirst : isMediaType mediaType contentType = decide (Bytes.toLower (Bytes.trim
      (if found = true then essence else contentType)) = mediaType) := by
    rw [isMediaType, splitAt_eq_cutByte, show Wandler.cutByte Byte.semicolon contentType = _ from Hcut]
    cases found <;> rfl
  wp_join iprop("essence" ∷ essence_ptr ↦ (if found = true then essence else contentType))
    at (if: _ then _ else _) with [essence contentType] as essence
  · cases found with
    | false => wp_auto; wp_join_done
    | true => wp_auto; wp_join_done
  wp_apply wp_trim
  wp_apply wp_equalLower
  rw [← Hfirst, show isMediaType mediaType contentType = result from Htype]
  iapply HΦ
  iexists fields, addr
  iframe

end github_com.iasakura.wandler

end proof

end Perennial
