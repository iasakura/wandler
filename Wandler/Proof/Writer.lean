/-
What a handler uses: the methods of `ResponseWriter`, and a function as a `Handler`.
-/
module

public import Wandler.Proof.Render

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

/-! ## ResponseWriter -/

/-- `w.WriteHeader(status)` panics unless a response may have this status. -/
theorem wp_ResponseWriter_WriteHeader (w : Loc) (v : Response) (status : Nat)
    (hstatus : 200 ≤ status ∧ status ≤ 599) :
    {{ (ownWriter w v : IProp GF) }}
      (App (Val (w @!! go.GoType.PointerType ResponseWriter.ty @!! go!"WriteHeader"))
        (Val #(W64 (status : Int))))
    {{ RET #(); ownWriter w { v with status := status } }} := by
  wp_start as Hw
  unfold ownWriter ownWriterAfter
  iNamed Hw
  wp_auto
  rw [decide_false_of (by word)]
  wp_auto
  rw [decide_false_of (by word)]
  wp_auto
  iapply HΦ
  iexists fields
  iframe

/-- `ValidHeader(name, value)` says whether a handler may add this field, which is what
`wp_ResponseWriter_AddHeader` asks. -/
theorem wp_ValidHeader (field : Wandler.Field) :
    {{ (True : IProp GF) }}
      (App (App (Val (@! ValidHeader)) (Val #field.name)) (Val #field.value))
    {{ RET #(decide field.Addable); (True : IProp GF) }} := by
  wp_start
  wp_auto
  rw [show github_com.iasakura.wandler.Field.mk field.name field.value = field.toGo from rfl]
  wp_apply wp_isAddable field
  iapply HΦ
  ipureintro; trivial

/-- `w.AddHeader(name, value)` panics unless a handler may add this field. It keeps the name in
lower case. -/
theorem wp_ResponseWriter_AddHeader (w : Loc) (v : Response) (field : Wandler.Field)
    (hfield : field.Addable) :
    {{ (ownWriter w v : IProp GF) }}
      (App (App (Val (w @!! go.GoType.PointerType ResponseWriter.ty @!! go!"AddHeader"))
        (Val #field.name)) (Val #field.value))
    {{ RET #();
        ownWriter w
          { v with fields := v.fields ++ [⟨Bytes.toLower field.name, field.value⟩] } }} := by
  wp_start as Hw
  unfold ownWriter ownWriterAfter
  iNamed Hw
  wp_auto
  wp_apply wp_lower
  rw [show github_com.iasakura.wandler.Field.mk (Bytes.toLower field.name) field.value =
    Wandler.Field.toGo ⟨Bytes.toLower field.name, field.value⟩ from rfl]
  wp_apply wp_isAddable ⟨Bytes.toLower field.name, field.value⟩
  rw [decide_true_of ((Wandler.Field.addable_lower field).2 hfield)]
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %s1 ⟨Hs1, -⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hfields $HfieldsCap $Hs1] as %fields' ⟨Hfields, HfieldsCap, -⟩
  iapply HΦ
  iexists fields'
  rw [List.map_append]
  iframe

/-- A handler may write after `Flush` too. -/
theorem wp_ResponseWriter_Write_after (flushed : Bool) (w : Loc) (v : Response) (p : GoString) :
    {{ (ownWriterAfter flushed w v : IProp GF) }}
      (App (Val (w @!! go.GoType.PointerType ResponseWriter.ty @!! go!"Write")) (Val #p))
    {{ RET #(); ownWriterAfter flushed w { v with body := v.body ++ p } }} := by
  wp_start as Hw
  unfold ownWriterAfter
  iNamed Hw
  iunfold ownBody at Hbody
  iNamed Hbody
  ihave %Hlen := ownSlice_len $$ Hmore
  wp_auto
  unfold ownBody
  by_cases nothing : first = []
  · rw [decide_true_of nothing]
    wp_auto
    by_cases nothing' : more = []
    · rw [decide_true_of (by rw [nothing', List.length_nil] at Hlen; word)]
      wp_auto
      iapply HΦ
      iexists fields
      iframe
      iexists p, body, more
      iframe
      ipureintro; rw [Hparts, nothing, nothing', List.append_nil, List.nil_append, List.append_nil]
    have : more.length ≠ 0 := fun h => nothing' (List.length_eq_zero_iff.1 h)
    rw [decide_false_of (by word)]
    wp_auto
    wp_apply wp_string_to_bytes as %bytes ⟨Hbytes, -⟩
    wp_apply wp_slice_append $$ [$Hmore $HbodyCap $Hbytes] as %body' ⟨Hmore, HbodyCap, -⟩
    iapply HΦ
    iexists fields
    iframe
    iexists _, body', more ++ p
    iframe
    ipureintro; rw [Hparts, List.append_assoc]
  · rw [decide_false_of nothing]
    wp_auto
    wp_apply wp_string_to_bytes as %bytes ⟨Hbytes, -⟩
    wp_apply wp_slice_append $$ [$Hmore $HbodyCap $Hbytes] as %body' ⟨Hmore, HbodyCap, -⟩
    iapply HΦ
    iexists fields
    iframe
    iexists _, body', more ++ p
    iframe
    ipureintro; rw [Hparts, List.append_assoc]

theorem wp_ResponseWriter_Write (w : Loc) (v : Response) (p : GoString) :
    {{ (ownWriter w v : IProp GF) }}
      (App (Val (w @!! go.GoType.PointerType ResponseWriter.ty @!! go!"Write")) (Val #p))
    {{ RET #(); ownWriter w { v with body := v.body ++ p } }} :=
  wp_ResponseWriter_Write_after false w v p

/-! ## A function as a handler -/

/-- `HandlerFunc(f)` is a handler if `f` is one. -/
theorem isHandler_HandlerFunc (pre : ReqId → Wandler.Request → IProp GF)
    (post : ReqId → Wandler.Request → Response → IProp GF) (f : GoFunc) :
    □ (∀ (w : Loc) (p : Loc) (i : ReqId) (r : Wandler.Request),
      {{ ownRequest p r ∗ ownWriter w .initial ∗ pre i r }}
        (App (App (Val #f) (Val #w)) (Val #p))
      {{ (v : Response), RET #(); ownWriter w v ∗ ⌜v.Valid⌝ ∗ post i r v }})
    ⊢ isHandler pre post (interface.mk HandlerFunc.ty #f) := by
  unfold isHandler
  iintro #Hf !> %w %p %i %r
  wp_start as ⟨Hr, Hw, Hpre⟩
  wp_auto
  wp_apply Hf $$ [$Hr $Hw $Hpre] as %v Hv
  iapply HΦ $$ Hv

/-! ## The body, for the server -/

omit package_sem in
/-- A new writer has no body. -/
theorem ownBody_nil (w : Loc) :
    ⊢ structFieldRef ResponseWriter go!"first" w ↦ go!"" -∗
      structFieldRef ResponseWriter go!"body" w ↦ slice.nil -∗ (ownBody w [] : IProp GF) := by
  iintro Hfirst Hbody
  unfold ownBody
  iexists go!"", slice.nil, []
  iframe
  isplitl []
  · iapply ownSlice_nil
  isplitl []
  · iapply ownSliceCap_nil
  ipureintro; rfl

/-- `w.size()` is the length of the body that `w` has. -/
theorem wp_ResponseWriter_size (w : Loc) (bs : Bytes) :
    {{ (ownBody w bs : IProp GF) }}
      (App (Val (w @!! go.GoType.PointerType ResponseWriter.ty @!! go!"size")) (Val #()))
    {{ RET #(W64 (bs.length : Int)); ownBody w bs ∗ ⌜bs.length < 2 ^ 64⌝ }} := by
  wp_start as Hbody
  unfold ownBody
  iNamed Hbody
  ihave %Hlen := ownSlice_len $$ Hmore
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hfirst
  have Hsize : bs.length = first.length + more.length := by rw [Hparts, List.length_append]
  rw [show W64 (first.length : Int) + body.len = W64 (bs.length : Int) by word]
  iapply HΦ
  isplitl
  · iexists first, body, more
    iframe
    ipureintro; exact Hparts
  · ipureintro; word

/-- `w.content()` is the body that `w` has. -/
theorem wp_ResponseWriter_content (w : Loc) (bs : Bytes) :
    {{ (ownBody w bs : IProp GF) }}
      (App (Val (w @!! go.GoType.PointerType ResponseWriter.ty @!! go!"content")) (Val #()))
    {{ RET #(bs : GoString); ownBody w bs }} := by
  wp_start as Hbody
  unfold ownBody
  iNamed Hbody
  wp_auto
  wp_apply wp_bytes_to_string $$ Hmore as Hmore
  rw [← Hparts]
  iapply HΦ
  iexists first, body, more
  iframe
  ipureintro; exact Hparts

/-- `w.take()` takes the body out of `w`. -/
theorem wp_ResponseWriter_take (w : Loc) (bs : Bytes) :
    {{ (ownBody w bs : IProp GF) }}
      (App (Val (w @!! go.GoType.PointerType ResponseWriter.ty @!! go!"take")) (Val #()))
    {{ RET #(bs : GoString); ownBody w [] }} := by
  wp_start as Hbody
  wp_auto
  wp_apply wp_ResponseWriter_content $$ Hbody as Hbody
  iunfold ownBody at Hbody
  iNamed Hbody
  wp_auto
  iapply HΦ
  iapply ownBody_nil $$ HfirstAt HbodyAt

end github_com.iasakura.wandler

end proof

end Perennial
