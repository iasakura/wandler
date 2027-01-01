/-
The contract of the document app: what its handlers are to be proved against, and what follows for
the server.
-/
module

public import Wandler.App.Contract
public import Wandler.Examples.Docs

@[expose] public section

noncomputable section

namespace Wandler.Docs

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

instance tokenStatus_countable : Pos.Countable TokenStatus :=
  .ofInjective (fun
    | .unused => Pos.Countable.encode (none : Option (Option UserName))
    | .valid user => Pos.Countable.encode (some (some user))
    | .revoked => Pos.Countable.encode (some (none : Option UserName))) fun s t h => by
    cases s <;> cases t <;> have h := Pos.encode_inj h <;> simp_all

instance docState_countable : Pos.Countable DocState :=
  .ofInjective (fun s => Pos.Countable.encode (s.tokens, (s.readers, s.contents))) fun s t h => by
    have h := Pos.encode_inj h
    cases s; cases t; cases h; rfl

instance docResult_countable : Pos.Countable DocResult :=
  .ofInjective (fun
    | .issued t => Pos.Countable.encode (Sum.inl (Sum.inl t) : (Token ⊕ Bytes) ⊕ Bool)
    | .content bytes => Pos.Countable.encode (Sum.inl (Sum.inr bytes) : (Token ⊕ Bytes) ⊕ Bool)
    | .done => Pos.Countable.encode (Sum.inr true : (Token ⊕ Bytes) ⊕ Bool)
    | .denied => Pos.Countable.encode (Sum.inr false : (Token ⊕ Bytes) ⊕ Bool))
    fun s t h => by
      cases s <;> cases t <;> have h := Pos.encode_inj h <;> simp_all

section contract
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable (settings : DocSettings) (procedureOf : Request → Procedure DocAction DocResult)

instance (environment : Environment) :
    Pos.Countable (docApp settings procedureOf environment).State := docState_countable
instance (environment : Environment) :
    Pos.Countable (docApp settings procedureOf environment).Result := docResult_countable

/-- What the handlers are to be proved against. -/
def docContract (names : AppNames) : Contract GF := .ofApp (docApp settings procedureOf) names

end contract

end Wandler.Docs
