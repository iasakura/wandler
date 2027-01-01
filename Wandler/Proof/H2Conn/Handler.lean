/-
The writer of a handler on a connection of HTTP/2.

Over HTTP/2 the server does not send parts of a response yet: the writer does not say where `Flush`
sends to (`stream` is nil). Then `Flush` sends nothing and returns true, so the writer still has the
whole response when the handler returns.
-/
module

public import Wandler.Proof.Serve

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

/-- What the server knows of a writer whose `Flush` sends nothing: it has taken nothing of the
body. -/
def nothingTaken : Option Response → IProp GF
  | none => iprop(True)
  | some response => iprop(⌜response.body = []⌝)

omit [HasExt tcpExt] in
/-- `w.Flush()`, if `w` does not say where it sends to. -/
theorem wp_ResponseWriter_Flush_nothing
    (progress : ReqId → Wandler.Request → Response → Bool → IProp GF) (i : ReqId)
    (r : Wandler.Request) (w : Loc) :
    ⊢ structFieldRef ResponseWriter go!"stream" w ↦□ null -∗
      canFlush progress i r nothingTaken iprop(False) w := by
  iintro #Hstream
  unfold canFlush
  iintro !> %v %flushed %ended
  wp_start as ⟨Hw, %valid, Hprogress⟩
  unfold ownStreamWriter
  icases Hw with ⟨%before, %rest, %whole, Hw, Htaken⟩
  ihave %none : ⌜before = []⌝ $$ [Htaken]
  · cases flushed with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      icases Htaken with ⟨%none, -⟩
      ipureintro; exact none
    | true =>
      simp only [↓reduceIte]
      unfold nothingTaken
      iexact Htaken
  subst none
  unfold ownWriterAfter
  iNamed Hw
  wp_auto
  iapply HΦ $$ %true
  simp only [↓reduceIte]
  iframe Hprogress
  iexists [], rest
  isplitr
  · ipureintro; exact whole
  isplitl
  · iexists fields, body
    iframe
  · unfold nothingTaken
    ipureintro; rfl

omit [HasExt tcpExt] in
/-- After the handler, such a writer has the whole response. -/
theorem ownStreamWriter_whole (flushed : Bool) (w : Loc) (response : Response) :
    ownStreamWriter nothingTaken flushed w response ⊢
      (ownWriterAfter flushed w response : IProp GF) := by
  unfold ownStreamWriter
  iintro ⟨%before, %rest, %whole, Hw, Htaken⟩
  ihave %none : ⌜before = []⌝ $$ [Htaken]
  · cases flushed with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      icases Htaken with ⟨%none, -⟩
      ipureintro; exact none
    | true =>
      simp only [↓reduceIte]
      unfold nothingTaken
      iexact Htaken
  subst none
  rw [show ({ response with body := rest } : Response) = response by
    rw [← List.nil_append rest, ← whole]]
  iexact Hw

end github_com.iasakura.wandler

end proof

end Perennial
