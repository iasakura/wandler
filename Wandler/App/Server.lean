/-
What the theorems about executions use of the framework.

`Serve` keeps `httpInv`, which is about the history `httpOf`, and `ServeAll` keeps `httpInvAll`,
which is about `historyOf`. The theorems about the executions of a program are the same for both,
and so are their proofs. `HttpServer` has what these proofs use of either: how the HTTP history is
read off the octets, what is said of the parts of responses, and four facts about the invariant.
`HttpServer.http1` is the one of `Serve`, and `HttpServer.all` in `Wandler/App/ServerAll.lean` that
of `ServeAll`. `HttpServer.streams` in `Wandler/App/ServerStreams.lean` is the one of `Serve` for
handlers that may send their response in parts.
-/
module

public import Wandler.App.Wire

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [GoGlobalContext]
variable {GF : BundledGFunctors}

/-- A kind of server for the application `A`: how it reads the HTTP history off the octets, and the
framework's invariant for it. -/
structure HttpServer (GF : BundledGFunctors) (A : App) [Pos.Countable A.State]
    [Pos.Countable A.Result] where
  /-- The HTTP history of a history of the network. -/
  history : List NetEvent → List Event
  /-- What is true of the parts of responses in a history of the network. -/
  Parts : List NetEvent → Prop
  /-- The framework's invariant, for `A` with these ghost names. -/
  invariant : ∀ [HeapGS .hasLC GF], AppNames → IProp GF
  persistent : ∀ [HeapGS .hasLC GF] (names : AppNames), Persistent (invariant names)
  /-- It holds at the start, when nothing was received or sent. -/
  start : ∀ [HeapGS .hasLC GF] (names : AppNames),
    ⊢ tcpHist (GF := GF) [] -∗ (Contract.ofApp A names).inv [] ={⊤}=∗ invariant names
  /-- What it is for: at any moment, the HTTP history computed from the network's record is
  well-formed, and it is what clients see of a history that `A` produces. And the parts of responses
  are right. -/
  good : ∀ [HeapGS .hasLC GF] (names : AppNames) (networkHistory : List NetEvent),
    ⊢ invariant names -∗ A.isApp names -∗
      tcpHalf (extGlobalGS tcpExt) networkHistory ={⊤, ∅}=∗
      ⌜(Wf (history networkHistory) ∧ A.ProducesOnWire (history networkHistory)) ∧
        Parts networkHistory⌝
  /-- It does not depend on the local ghost state. So it still holds in the next run after a crash,
  and it holds for all nodes that share the network's record. -/
  next : ∀ [G : GooseGlobalGS .hasLC GF] (L L' : GooseLocalGS GF) (names : AppNames),
    @invariant ⟨G, L⟩ names ⊢ @invariant ⟨G, L'⟩ names

attribute [instance] HttpServer.persistent

/-- The server of `Serve`, whose connections speak HTTP/1.1. -/
def HttpServer.http1 (A : App) [Pos.Countable A.State] [Pos.Countable A.Result] (limits : Limits) :
    HttpServer GF A where
  history := httpOf limits
  -- each part belongs to a response that `A` could have given when it left
  Parts history := PartsFit A.ProducesOnWire (streamOf limits history)
  invariant names := httpInv limits (Contract.ofApp A names).toOrdered.onWire
  persistent _ := inferInstance
  start names := by
    iintro Hh Hinv
    rw [← Contract.toOrdered_inv]
    ihave Hinv := onWire_start (Contract.ofApp A names).toOrdered $$ Hinv
    iapply httpInv_alloc limits $$ Hh Hinv
  good names := ofApp_wire_good_parts A names limits
  next _ _ _ := .rfl

end Wandler
