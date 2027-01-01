/-
The simplest application: a handler that computes a function of the request.

It is here to check that a `Contract` can be built, and that `httpInv_good` says something: for
this one, every response is the function's value at the request it answers.
-/
module

public import Wandler.Framework.Contract

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-- Every response is `f` of its request, or the framework's own answer to what it refuses. -/
def Computes (f : Request → Response) (H : List Event) : Prop :=
  ∀ i v, .resp i v ∈ H →
    (∃ r, .req i r ∈ H ∧ v = f r) ∨ (∃ why, .bad i why ∈ H ∧ v = .refusal why)

theorem Computes.snoc {f : Request → Response} {H : List Event} {e : Event} (h : Computes f H)
    (he : ∀ i v, e = .resp i v →
      (∃ r, .req i r ∈ H ∧ v = f r) ∨ (∃ why, .bad i why ∈ H ∧ v = .refusal why)) :
    Computes f (H ++ [e]) := by
  intro i v hv
  have : (∃ r, .req i r ∈ H ∧ v = f r) ∨ (∃ why, .bad i why ∈ H ∧ v = .refusal why) := by
    rcases List.mem_append.1 hv with hv | hv
    · exact h i v hv
    · exact he i v (List.mem_singleton.1 hv).symm
  rcases this with ⟨r, hr, hv⟩ | ⟨why, hb, hv⟩
  · exact .inl ⟨r, List.mem_append_left _ hr, hv⟩
  · exact .inr ⟨why, List.mem_append_left _ hb, hv⟩

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]

/-- The application that answers `r` with `f r`. -/
def Contract.pure (f : Request → Response) : Contract GF where
  inv H := iprop(⌜Computes f H⌝)
  pre _ _ := iprop(True)
  post _ r v := iprop(⌜v = f r⌝)
  on_req H i r _ := by
    iintro %h
    imodintro
    isplitr
    · ipureintro; exact h.snoc (by simp)
    · itrivial
  on_resp H i r v _ hr := by
    iintro %h %hv
    imodintro
    ipureintro
    refine h.snoc fun i' v' he => ?_
    cases he
    exact .inl ⟨r, hr, hv⟩
  on_bad H i why _ := by
    iintro %h
    imodintro
    ipureintro; exact h.snoc (by simp)
  on_refuse H i why _ hb := by
    iintro %h
    imodintro
    ipureintro
    refine h.snoc fun i' v' he => ?_
    cases he
    exact .inr ⟨why, hb, rfl⟩

/-- Every history of a server for `f` answers requests with `f`. -/
theorem pure_good (limits : Limits) (f : Request → Response) (h : List NetEvent) :
    ⊢ httpInv (GF := GF) limits (Contract.pure f).toOrdered -∗
      tcpHalf (extGlobalGS tcpExt) h ={⊤, ⊤ ∖ ↑httpN}=∗
      ⌜Wf (httpOf limits h) ∧ Computes f (httpOf limits h)⌝ :=
  httpInv_good_of_inv limits _ _ (fun _ => .rfl) h

end pure

end Wandler
