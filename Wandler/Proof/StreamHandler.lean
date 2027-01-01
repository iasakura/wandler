/-
What a handler that may call `Flush` uses (`isStreamHandler` in `Wandler/Framework/Contract.lean`):
the methods of `ResponseWriter`, on the writer of a response that may be sent in parts. And a
handler that does not call `Flush` is such a handler too.
-/
module

public import Wandler.Proof.Writer
public import Wandler.Spec.Serve

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

namespace github_com.iasakura.wandler

/-! ## ResponseWriter -/

omit [HasExt tcpExt] package_sem in
/-- Before the first call of `Flush`, the writer is that of any handler. -/
theorem ownStreamWriter_false (taken : Option Response → IProp GF) (w : Loc) (v : Response) :
    ownStreamWriter taken false w v ⊣⊢ ownWriter w v ∗ taken none := by
  unfold ownStreamWriter ownWriter
  simp only [Bool.false_eq_true, ↓reduceIte]
  constructor
  · iintro ⟨%before, %rest, %whole, Hw, %none, Htaken⟩
    subst none
    rw [List.nil_append] at whole
    subst whole
    iframe
  · iintro ⟨Hw, Htaken⟩
    iexists [], v.body
    iframe
    ipureintro; exact ⟨rfl, rfl⟩

omit [HasExt tcpExt] in
/-- `w.WriteHeader(status)` panics after `Flush`, and unless a response may have this status. -/
theorem wp_stream_WriteHeader (taken : Option Response → IProp GF) (w : Loc) (v : Response)
    (status : Nat) (hstatus : 200 ≤ status ∧ status ≤ 599) :
    {{ (ownStreamWriter taken false w v : IProp GF) }}
      (App (Val (w @!! go.GoType.PointerType ResponseWriter.ty @!! go!"WriteHeader"))
        (Val #(W64 (status : Int))))
    {{ RET #(); ownStreamWriter taken false w { v with status := status } }} := by
  iintro %Φ Hw HΦ
  icases (ownStreamWriter_false taken w v).1 $$ Hw with ⟨Hw, Htaken⟩
  wp_apply wp_ResponseWriter_WriteHeader w v status hstatus $$ Hw as Hw
  iapply HΦ
  iapply (ownStreamWriter_false taken w _).2
  iframe

omit [HasExt tcpExt] in
/-- `w.AddHeader(name, value)` panics after `Flush`, and unless a handler may add this field. -/
theorem wp_stream_AddHeader (taken : Option Response → IProp GF) (w : Loc) (v : Response)
    (field : Wandler.Field) (hfield : field.Addable) :
    {{ (ownStreamWriter taken false w v : IProp GF) }}
      (App (App (Val (w @!! go.GoType.PointerType ResponseWriter.ty @!! go!"AddHeader"))
        (Val #field.name)) (Val #field.value))
    {{ RET #();
        ownStreamWriter taken false w
          { v with fields := v.fields ++ [⟨Bytes.toLower field.name, field.value⟩] } }} := by
  iintro %Φ Hw HΦ
  icases (ownStreamWriter_false taken w v).1 $$ Hw with ⟨Hw, Htaken⟩
  wp_apply wp_ResponseWriter_AddHeader w v field hfield $$ Hw as Hw
  iapply HΦ
  iapply (ownStreamWriter_false taken w _).2
  iframe

omit [HasExt tcpExt] in
/-- The handler may write before and after `Flush`. -/
theorem wp_stream_Write (taken : Option Response → IProp GF) (flushed : Bool) (w : Loc)
    (v : Response) (p : GoString) :
    {{ (ownStreamWriter taken flushed w v : IProp GF) }}
      (App (Val (w @!! go.GoType.PointerType ResponseWriter.ty @!! go!"Write")) (Val #p))
    {{ RET #(); ownStreamWriter taken flushed w { v with body := v.body ++ p } }} := by
  iintro %Φ Hw HΦ
  unfold ownStreamWriter
  icases Hw with ⟨%before, %rest, %whole, Hw, Htaken⟩
  wp_apply wp_ResponseWriter_Write_after flushed w { v with body := rest } p $$ Hw as Hw
  iapply HΦ
  iexists before, rest ++ p
  iframe Hw Htaken
  ipureintro; simp [whole]

/-! ## Handlers that do not call `Flush` -/

omit [HasExt tcpExt] package_sem in
/-- A handler that does not call `Flush` is one that may. It gives the whole response at the end. -/
theorem isStreamHandler_of (R : Qp → IProp GF) (pre : ReqId → Wandler.Request → IProp GF)
    (post : ReqId → Wandler.Request → Response → IProp GF)
    (progress : ReqId → Wandler.Request → Response → Bool → IProp GF) (h : GoInterfaceOk)
    (whole : ∀ i r v, post i r v ⊢ progress i r v true) :
    isHandlerUsing R pre post h ⊢ isStreamHandler R pre progress h := by
  unfold isHandlerUsing isStreamHandler
  iintro #Hh !> %w %p %i %r %q %taken %lost %Φ !> ⟨Hr, Hw, -, Hpre, HR⟩ HΦ
  unfold ownStreamWriter
  icases Hw with ⟨%before, %rest, %empty, Hw, Htaken⟩
  rw [ite_eq_right (by decide)]
  icases Htaken with ⟨%none, Htaken⟩
  subst none
  rw [List.nil_append] at empty
  subst empty
  wp_apply Hh $$ [$Hr $Hpre $HR Hw] as %v ⟨Hw, Hvalid, Hpost, HR⟩
  · unfold ownWriter; iexact Hw
  iapply HΦ
  iframe HR
  ileft
  iexists v, false
  ihave Hprogress := whole i r v $$ Hpost
  iframe Hvalid Hprogress
  iexists [], v.body
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold ownWriter
  iframe
  ipureintro; rfl

omit package_sem in
/-- So a handler of an application that does not know of parts can be one of `Serve.stream_spec`. -/
theorem OrderedContract.isStreamHandler (R : Qp → IProp GF) (C : OrderedContract GF)
    (h : GoInterfaceOk) :
    isHandlerUsing R C.pre C.post h ⊢
      Wandler.isStreamHandler R C.onWire.toStream.pre C.onWire.toStream.mayGive h :=
  isStreamHandler_of R C.pre C.post C.onWire.toStream.mayGive h fun i r v => by
    unfold StreamContract.mayGive
    rw [OrderedContract.toStream_progress]
    iintro Hpost
    isplitr
    · ipureintro; rfl
    · iapply onWire_post C i r v $$ Hpost

omit [HasExt tcpExt] package_sem in
theorem isHandler_using (pre : ReqId → Wandler.Request → IProp GF)
    (post : ReqId → Wandler.Request → Response → IProp GF) (h : GoInterfaceOk) :
    isHandler pre post h ⊢ isHandlerUsing (fun _ => iprop(True)) pre post h := by
  unfold isHandler isHandlerUsing
  iintro #Hh !> %w %p %i %r %q %Φ !> ⟨Hr, Hw, Hpre, -⟩ HΦ
  wp_apply Hh $$ [$Hr $Hw $Hpre] as %v ⟨Hw, Hvalid, Hpost⟩
  iapply HΦ
  iframe

end github_com.iasakura.wandler

end proof

end Perennial
