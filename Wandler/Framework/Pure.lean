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

/-- Every response is `f` of its request, or refuses bytes that are not a request. -/
def Computes (f : Request → Response) (H : List Event) : Prop :=
  ∀ i v, .resp i v ∈ H →
    (∃ r, .req i r ∈ H ∧ v = f r) ∨ (.bad i ∈ H ∧ v = .badRequest)

theorem Computes.snoc {f : Request → Response} {H : List Event} {e : Event} (h : Computes f H)
    (he : ∀ i v, e = .resp i v → (∃ r, .req i r ∈ H ∧ v = f r) ∨ (.bad i ∈ H ∧ v = .badRequest)) :
    Computes f (H ++ [e]) := by
  intro i v hv
  have : (∃ r, .req i r ∈ H ∧ v = f r) ∨ (.bad i ∈ H ∧ v = .badRequest) := by
    rcases List.mem_append.1 hv with hv | hv
    · exact h i v hv
    · exact he i v (List.mem_singleton.1 hv).symm
  rcases this with ⟨r, hr, hv⟩ | ⟨hb, hv⟩
  · exact .inl ⟨r, List.mem_append_left _ hr, hv⟩
  · exact .inr ⟨List.mem_append_left _ hb, hv⟩

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]

/-- The application that answers `r` with `f r`. -/
def Contract.pure (f : Request → Response) : Contract GF where
  inv H := iprop(⌜Computes f H⌝)
  queued _ _ := iprop(True)
  pre _ _ := iprop(True)
  post _ r v := iprop(⌜v = f r⌝)
  on_req H i r _ := by
    iintro %h
    imodintro
    isplitr
    · ipureintro; exact h.snoc (by simp)
    · itrivial
  on_turn H i r _ _ _ := by
    iintro HC -
    imodintro
    iframe HC
  on_resp H i r v _ hr := by
    iintro %h %hv
    imodintro
    ipureintro
    refine h.snoc fun i' v' he => ?_
    cases he
    exact .inl ⟨r, hr, hv⟩
  on_bad H i _ := by
    iintro %h
    imodintro
    ipureintro; exact h.snoc (by simp)
  on_refuse H i _ hb := by
    iintro %h
    imodintro
    ipureintro
    refine h.snoc fun i' v' he => ?_
    cases he
    exact .inr ⟨hb, rfl⟩

/-- Every history of a server for `f` answers requests with `f`. -/
theorem pure_good (f : Request → Response) (h : List NetEvent) :
    ⊢ httpInv (GF := GF) (Contract.pure f) -∗ tcpHalf (extGlobalGS tcpExt) h ={⊤, ⊤ ∖ ↑httpN}=∗
      ⌜Wf (httpOf h) ∧ Computes f (httpOf h)⌝ :=
  httpInv_good_of_inv _ _ (fun _ => .rfl) h

end pure

end Wandler
