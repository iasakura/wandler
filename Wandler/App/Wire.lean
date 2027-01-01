/-
What clients see of a server for a model.

The model of an application says what its handlers answer. The server adds the type of the body where
a handler has not said one, and sends the response to a `HEAD` request without its body. So what
clients see is the history on the wire (`wire`, `Wandler/Framework/Wire.lean`) of a history that the
model produces: `App.ProducesOnWire`.
`ofApp_wire_good` is the main theorem about models, for the invariant that `Serve` keeps.
-/
module

public import Wandler.App.Contract
public import Wandler.Framework.Wire

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-- `history` is what clients may see of a server for `A`: the history on the wire of what `A`
produces, which is the history of what the handlers answered. -/
def App.ProducesOnWire (A : App) (history : List Event) : Prop :=
  ∃ answers, A.Produces answers ∧ wire answers = history

/-- If `B` allows every history of `A`, clients of `A` see only what those of `B` may see. -/
theorem App.ProducesOnWire.mono {A B : App}
    (allows : ∀ answers, A.Produces answers → B.Produces answers) {history : List Event}
    (produces : A.ProducesOnWire history) : B.ProducesOnWire history :=
  let ⟨answers, produced, onWire⟩ := produces
  ⟨answers, allows answers produced, onWire⟩

/-- Without `HEAD` requests, clients see a history that the model produces, with the default type
where the model's response has none (`typedEvent`). -/
theorem App.ProducesOnWire.produces {A : App} {history : List Event}
    (produces : A.ProducesOnWire history)
    (noHead : ∀ i r, .req i r ∈ history → r.method ≠ ascii "HEAD") :
    ∃ answers, A.Produces answers ∧ history = answers.map typedEvent := by
  obtain ⟨answers, produced, rfl⟩ := produces
  exact ⟨answers, produced,
    wire_of_no_head fun i r arrived => noHead i r (mem_wire_req.2 arrived)⟩

/-- A client is told the type of every body: each response has a `Content-Type`, except those with the
status 204 or 304, which have no body. It is what the handler said, or else `defaultType`. So no
browser has to guess. -/
theorem App.ProducesOnWire.typed {A : App} {history : List Event}
    (produces : A.ProducesOnWire history) {i : ReqId} {v : Response} (sent : .resp i v ∈ history)
    (mayHaveBody : v.noBody = false) : Fields.values v.fields (ascii "content-type") ≠ [] := by
  obtain ⟨answers, -, onWire⟩ := produces
  obtain ⟨before, after, rfl⟩ := List.append_of_mem sent
  obtain ⟨_, answer, _, -, -, rfl, -⟩ := wire_split onWire
  exact Response.sentFields_typed mayHaveBody

section app
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable (A : App) [Pos.Countable A.State] [Pos.Countable A.Result] (names : AppNames)

/-- What the contract of `A` holds of a history on the wire: it is what clients see of a history
that the model `A` produces. Both versions of the framework's invariant hold this. -/
theorem ofApp_wire_produces (history : List Event) :
    ⊢ A.isApp (GF := GF) names -∗
      ▷ (∃ answers, (Contract.ofApp A names).inv answers ∗ ⌜wire answers = history⌝)
        ={⊤ ∖ ↑httpN, ∅}=∗ ⌜A.ProducesOnWire history⌝ := by
  iintro #Happ ⟨%answers, Hanswers, >%Hwire⟩
  rw [ofApp_inv]
  icases Hanswers with ⟨>Hh, -⟩
  unfold App.isApp
  imod inv_acc (E := ⊤ ∖ ↑httpN) (N := appN) appN_sub $$ Happ with ⟨>Hbody, -⟩
  unfold App.body
  icases Hbody with ⟨%H, %stream, %state, %log, Hh', -, -, -, ⟨%trace, %Hrun, %HT, -⟩, -⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hh Hh' with %Heq
  subst Heq
  iapply fupd_mask_intro_discard Std.LawfulSet.empty_subset
  ipureintro
  exact ⟨_, ⟨trace, state, _, Hrun, HT⟩, Hwire⟩

/-- What the contract of `A` accepts on the wire is what clients may see of a server for `A`. -/
theorem ofApp_wire_possible {history : List Event}
    (possible : (Contract.ofApp (GF := GF) A names).toOrdered.onWire.Possible history) :
    A.ProducesOnWire history := by
  refine possible _ ?_
  rw [onWire_inv, Contract.toOrdered_inv]
  iintro ⟨%answers, Hanswers, %Hwire⟩
  rw [ofApp_inv]
  icases Hanswers with ⟨Hh, Hp, #Happ⟩
  iapply ofApp_wire_produces A names history $$ Happ
  inext
  iexists answers
  rw [ofApp_inv]
  iframe Hh Hp Happ
  ipureintro; exact Hwire

/-- `ofApp_wire_good`, with the parts of responses: each belongs to a response that the model could
have given at that moment, as clients see it. -/
theorem ofApp_wire_good_parts (limits : Limits) (networkHistory : List NetEvent) :
    ⊢ httpInv (GF := GF) limits (Contract.ofApp A names).toOrdered.onWire -∗
      A.isApp names -∗
      tcpHalf (extGlobalGS tcpExt) networkHistory ={⊤, ∅}=∗
      ⌜(Wf (httpOf limits networkHistory) ∧ A.ProducesOnWire (httpOf limits networkHistory)) ∧
        PartsFit A.ProducesOnWire (streamOf limits networkHistory)⌝ := by
  iintro #Hinv #Happ Hnet
  imod httpInv_good_parts limits _ A.ProducesOnWire ∅ networkHistory $$ Hinv [] Hnet with %good
  · rw [onWire_inv, Contract.toOrdered_inv]
    iapply ofApp_wire_produces A names $$ Happ
  imodintro
  ipureintro
  exact ⟨good.1, good.2.mono fun _ => ofApp_wire_possible A names⟩

/-- At any moment, the HTTP history computed from the network's record is well-formed, and it is
what clients see of a history that the model `A` produces. -/
theorem ofApp_wire_good (limits : Limits) (networkHistory : List NetEvent) :
    ⊢ httpInv (GF := GF) limits (Contract.ofApp A names).toOrdered.onWire -∗
      A.isApp names -∗
      tcpHalf (extGlobalGS tcpExt) networkHistory ={⊤, ∅}=∗
      ⌜Wf (httpOf limits networkHistory) ∧ A.ProducesOnWire (httpOf limits networkHistory)⌝ := by
  iintro #Hinv #Happ Hnet
  iapply httpInv_good limits _ A.ProducesOnWire ∅ networkHistory $$ Hinv [] Hnet
  rw [onWire_inv, Contract.toOrdered_inv]
  iapply ofApp_wire_produces A names $$ Happ

end app

end Wandler
