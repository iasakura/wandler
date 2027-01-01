/-
From proofs in Iris to runs of a program that serves clients and opens connections to other servers.

`DialExecution program history dialed threads machine` says that `program` can run, from a fresh
start, so that the record of its clients' connections is `history`, the record of the connections
that it opened is `dialed`, and the threads are in the state `threads`. It is `Execution` of
`Wandler/App/Adequacy.lean` for a machine with two extensions.

The requests and the responses are those of `history`: what is sent and received on a connection
that the program opened is not one of them (`httpOf_of_dialed`).

`App.adequacy_dial` turns a proof in Iris about a program that serves the application `A` into
statements about these executions. The proof gets `dialHist []`: the program has opened no
connection when it starts.
-/
module

public import Wandler.App.Adequacy
public import Wandler.Dial.Specs

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-! ## The machine: a computer on the network, for clients and for connections of its own -/

@[reducible] def dialExts : GooseExts := ⟨[tcpExt, dialExt]⟩

attribute [local instance] dialExts

@[reducible] def dialExtsSemantics : GooseSemantics := ⟨(tcp_semantics, (dial_semantics, ⟨⟩))⟩

@[reducible] def dialExtsInterp : GooseInterp := ⟨(tcp_interp, (dial_interp, ⟨⟩))⟩

attribute [local instance] dialExtsSemantics dialExtsInterp

theorem dialExts_hasTcp : HasExt tcpExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

theorem dialExts_hasDial : HasExt dialExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

attribute [local instance] dialExts_hasTcp dialExts_hasDial

/-- The record of the clients' connections. -/
def clientHistory (g : GlobalState) : List NetEvent := extGlobal tcpExt g.globalWorld

/-- The record of the connections that the program opened. -/
def dialHistory (g : GlobalState) : List DialEvent := extGlobal dialExt g.globalWorld

/-- A fresh start: one thread, no package initialized, nothing received or sent, and no connection
opened. The heap may hold anything. -/
structure DialFreshStart [lctx : GoLocalContext] (σ : state) (g : GlobalState) : Prop where
  goLctx : σ.goState.goLctx = lctx
  threads : σ.threads = 1
  packageState : σ.goState.packageState = ∅
  history : clientHistory g = []
  dialed : dialHistory g = []

/-- `program` can run from a fresh start until the record of the clients' connections is `history`
and that of the connections it opened is `dialed`, and its threads are at `threads`, on the machine
`machine`. It need not have ended. -/
def DialExecution [GoGlobalContext] [GoLocalContext] (program : Expr) (history : List NetEvent)
    (dialed : List DialEvent) (threads : List Expr) (machine : CfgState) : Prop :=
  ∃ (σ : state) (g : GlobalState) (steps : Nat) (observations : List Observation),
    DialFreshStart σ g ∧
    RealNsteps steps ([program], ((σ, g) : CfgState)) observations (threads, machine) ∧
    clientHistory machine.2 = history ∧ dialHistory machine.2 = dialed

/-! ## Two records -/

section records
variable [GoGlobalContext]

theorem extStep_records {ext op : String} {argument : val} {before after : CfgState} {result : Expr}
    (step : extStep ext op argument before result after) :
    clientHistory after.2 = clientHistory before.2 ∨
      dialHistory after.2 = dialHistory before.2 := by
  by_cases isTcp : ext = tcpExt.name
  · subst isTcp
    obtain ⟨_, _, _, _, rfl⟩ := (extStep_named (E := tcpExt) _ _ _ _ _).1 step
    exact .inr rfl
  by_cases isDial : ext = dialExt.name
  · subst isDial
    obtain ⟨_, _, _, _, rfl⟩ := (extStep_named (E := dialExt) _ _ _ _ _).1 step
    exact .inl rfl
  obtain ⟨_, named, _⟩ := step
  rw [show extNamed exts ext = none by
    show extNamed [tcpExt, dialExt] ext = none
    simp only [extNamed, ite_eq_right (Ne.symm isTcp), ite_eq_right (Ne.symm isDial)]] at named
  cases named

/-- A step of a thread changes at most one of the two records. -/
theorem records_apart {thread next : Expr} {before after : CfgState}
    {observations : List Observation} {forked : List Expr}
    (step : RealPrimStep thread before observations next after forked) :
    clientHistory after.2 = clientHistory before.2 ∨
      dialHistory after.2 = dialHistory before.2 := by
  obtain ⟨step⟩ := step
  cases step with
  | unwind => exact .inl rfl
  | base _ step =>
    cases step with
    | ExternalOpS _ _ _ _ _ _ step => exact extStep_records step
    | _ => exact .inl rfl

/-- What the program sends and receives on the connections that it opened is no request and no
response, whatever the bytes are: a step that adds something to their record adds nothing to the
HTTP history. -/
theorem httpOf_of_dialed (limits : Limits) {thread next : Expr} {before after : CfgState}
    {observations : List Observation} {forked : List Expr}
    (step : RealPrimStep thread before observations next after forked)
    (dialed : dialHistory after.2 ≠ dialHistory before.2) :
    httpOf limits (clientHistory after.2) = httpOf limits (clientHistory before.2) :=
  congrArg _ ((records_apart step).resolve_right dialed)

end records

/-! ## Adequacy -/

instance serverDialGpreS : GooseGpreS serverGF where
  goose_preG_iris := ⟨⟨⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩⟩, ⟨⟨4, rfl⟩⟩⟩
  goose_preG_heap := ⟨⟨5, rfl⟩⟩
  goose_preG_proph := ⟨⟨⟨6, rfl⟩⟩⟩
  goosePreGExts := (allGOfSlot 0 rfl, (allGOfSlot 0 rfl, PUnit.unit))
  goose_preG_go_state := ⟨@GhostVarG.mk _ _ ⟨7, rfl⟩⟩
  goosePreGAllG := allGOfSlot 0 rfl

section adequacy
variable [GoGlobalContext] [lctx : GoLocalContext]

omit [GoGlobalContext] lctx in
/-- What the start gives a program: the two records. -/
theorem dialStart {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF]
    (g : ExtsGlobalState exts) :
    extsGlobalStart (GF := GF) g ⊢
      tcpHalf (extGlobalGS tcpExt) (extGlobal tcpExt g) ∗
      dialHalf (extGlobalGS dialExt) (extGlobal dialExt g) := by
  show iprop(tcpHalf (extGlobalGS tcpExt) (extGlobal tcpExt g) ∗
    (dialHalf (extGlobalGS dialExt) (extGlobal dialExt g) ∗ emp)) ⊢ _
  iintro ⟨Hh, Hs, -⟩
  iframe Hh Hs

/-- `App.adequacy_dial`, for any kind of server. -/
theorem HttpServer.adequacy_dial {A : App} [Pos.Countable A.State] [Pos.Countable A.Result]
    (server : HttpServer serverGF A) (program : Expr)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} server.invariant names -∗
        A.isApp names -∗
        A.modelState names A.initial -∗ dialHist [] -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {dialed : List DialEvent} {threads : List Expr} {machine : CfgState}
    (execution : DialExecution program history dialed threads machine) :
    ((Wf (server.history history) ∧ A.ProducesOnWire (server.history history)) ∧
        PartsFit A.ProducesOnWire (server.stream history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread := by
  obtain ⟨σ, g, n, κs, start, steps, rfl, -⟩ := execution
  refine server.adequacy_on program σ g ⟨trivial, trivial, trivial⟩
    ⟨trivial, trivial, trivial⟩ start.goLctx start.threads start.packageState
    (fun {_} => dialHist []) ?_ (fun {hG} names sameContext => ?_) steps
  · intro hG
    iintro ⟨Hg, -⟩
    icases dialStart g.globalWorld $$ Hg with ⟨Hh, Hs⟩
    rw [show extGlobal tcpExt g.globalWorld = [] from start.history,
      show extGlobal dialExt g.globalWorld = [] from start.dialed]
    iframe Hh Hs
  · exact proof names sameContext

/-- If `program` is proved with the resources of the application `A` and the empty record of the
connections that it opens, then in each of its executions the HTTP history is what clients see of a
history that `A` produces (`App.ProducesOnWire`), no thread has panicked, and none is stuck. -/
theorem App.adequacy_dial (A : App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (limits : Limits) (program : Expr)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInv limits (Contract.ofApp A names).toOrdered.onWire -∗
        A.isApp names -∗
        A.modelState names A.initial -∗ dialHist [] -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {dialed : List DialEvent} {threads : List Expr} {machine : CfgState}
    (execution : DialExecution program history dialed threads machine) :
    (Wf (httpOf limits history) ∧ A.ProducesOnWire (httpOf limits history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  have all := (HttpServer.http1 A limits).adequacy_dial program proof execution
  ⟨all.1.1, all.2⟩

/-- `App.adequacy_dial`, for the parts of responses. Whatever a client has of a response,
also of one that never becomes complete, is the beginning of a response that `A` could have given
when the last of it left. -/
theorem App.adequacy_dial_parts (A : App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (limits : Limits) (program : Expr)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInv limits (Contract.ofApp A names).toOrdered.onWire -∗
        A.isApp names -∗
        A.modelState names A.initial -∗ dialHist [] -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {dialed : List DialEvent} {threads : List Expr} {machine : CfgState}
    (execution : DialExecution program history dialed threads machine) :
    PartsFit A.ProducesOnWire (streamOf limits history) :=
  ((HttpServer.http1 A limits).adequacy_dial program proof execution).1.2

end adequacy

end Wandler
