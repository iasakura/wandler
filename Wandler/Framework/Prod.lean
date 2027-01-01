/-
Two contracts at once. An application whose specification is a model can also keep a promise that
is not about the model: the handler gets what both contracts give, and owes what both ask.
-/
module

public import Wandler.Framework.Contract

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]

def Contract.prod (C D : Contract GF) : Contract GF where
  inv H := iprop(C.inv H ∗ D.inv H)
  pre i r := iprop(C.pre i r ∗ D.pre i r)
  post i r v := iprop(C.post i r v ∗ D.post i r v)
  on_req H i r wf := by
    iintro ⟨HC, HD⟩
    imod C.on_req H i r wf $$ HC with ⟨HC, Hp⟩
    imod D.on_req H i r wf $$ HD with ⟨HD, Hp'⟩
    imodintro
    iframe HC HD Hp Hp'
  on_resp H i r v wf hr := by
    iintro ⟨HC, HD⟩ ⟨Hp, Hp'⟩
    imod C.on_resp H i r v wf hr $$ HC Hp with HC
    imod D.on_resp H i r v wf hr $$ HD Hp' with HD
    imodintro
    iframe HC HD
  on_bad H i why wf := by
    iintro ⟨HC, HD⟩
    imod C.on_bad H i why wf $$ HC with HC
    imod D.on_bad H i why wf $$ HD with HD
    imodintro
    iframe HC HD
  on_refuse H i why wf hb := by
    iintro ⟨HC, HD⟩
    imod C.on_refuse H i why wf hb $$ HC with HC
    imod D.on_refuse H i why wf hb $$ HD with HD
    imodintro
    iframe HC HD

/-- The same for contracts that rely on the order of HTTP/1.1. -/
def OrderedContract.prod (C D : OrderedContract GF) : OrderedContract GF where
  inv H := iprop(C.inv H ∗ D.inv H)
  queued i r := iprop(C.queued i r ∗ D.queued i r)
  pre i r := iprop(C.pre i r ∗ D.pre i r)
  post i r v := iprop(C.post i r v ∗ D.post i r v)
  on_req H i r wf order := by
    iintro ⟨HC, HD⟩
    imod C.on_req H i r wf order $$ HC with ⟨HC, Hq⟩
    imod D.on_req H i r wf order $$ HD with ⟨HD, Hq'⟩
    imodintro
    iframe HC HD Hq Hq'
  on_turn H i r wf order hr ht := by
    iintro ⟨HC, HD⟩ ⟨Hq, Hq'⟩
    imod C.on_turn H i r wf order hr ht $$ HC Hq with ⟨HC, Hp⟩
    imod D.on_turn H i r wf order hr ht $$ HD Hq' with ⟨HD, Hp'⟩
    imodintro
    iframe HC HD Hp Hp'
  on_resp H i r v wf order hr := by
    iintro ⟨HC, HD⟩ ⟨Hp, Hp'⟩
    imod C.on_resp H i r v wf order hr $$ HC Hp with HC
    imod D.on_resp H i r v wf order hr $$ HD Hp' with HD
    imodintro
    iframe HC HD
  on_bad H i why wf order := by
    iintro ⟨HC, HD⟩
    imod C.on_bad H i why wf order $$ HC with HC
    imod D.on_bad H i why wf order $$ HD with HD
    imodintro
    iframe HC HD
  on_refuse H i why wf order hb := by
    iintro ⟨HC, HD⟩
    imod C.on_refuse H i why wf order hb $$ HC with HC
    imod D.on_refuse H i why wf order hb $$ HD with HD
    imodintro
    iframe HC HD

end Wandler
