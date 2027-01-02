/-
From proofs in Iris to runs of a program that uses the network and the database.

`DbExecution program store history threads machine` says that `program` can run, from a fresh start
with the database holding `store`, so that the network's record is `history` and the threads are in
the state `threads`. It is `Execution` of `Wandler/App/Adequacy.lean` for a machine with more
extensions: also the database, the computer's clocks, which may show anything at any time
(`Wandler/App/ClockAdequacy.lean`), and two without a state. `DbCrashExecution` is the same for a server that crashes and starts again, any number
of times: a crash ends every thread, and `program` runs again. The record of the network and the
database stay.

`App.adequacy_database` turns a proof in Iris about a program that serves the application `A` into
statements about its executions without crashes. The proof gets `kvDb`: the database when the
program starts.

`App.adequacy_database_crash` is for executions with crashes, and for an application whose state
is in the database. The proof of the program gets the invariant `A.inDatabase` and nothing that a
crash would take away, so it holds of every run. The history of all the runs together is then one
that the model produces: a request that a crash leaves without a response is one that the model
has not answered yet.
-/
module

public import Perennial.GooseLang.Ext.Clock.CrashInterp
public import Perennial.GooseLang.Ext.Reflect.CrashInterp
public import Wandler.App.Adequacy
public import Wandler.App.CrashInvariance
public import Wandler.Kv.App
public import Wandler.Secret.Specs

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-! ## The machine: a computer with the network, the database and the clock, and the functions of package `secret` and
the reflection that Go's package time uses through package errors, which have no state -/

@[reducible] def dbExts : GooseExts := ⟨[tcpExt, kvExt, secretExt, clockExt, reflectExt]⟩

attribute [local instance] dbExts

@[reducible] def dbExtsSemantics : GooseSemantics :=
  ⟨(tcp_semantics, (kv_semantics, (secret_semantics, (clock_semantics, (reflect_semantics, ⟨⟩)))))⟩

@[reducible] def dbExtsInterp : GooseInterp :=
  ⟨(tcp_interp, (kv_interp, (secret_interp, (clock_interp, (reflect_interp, ⟨⟩)))))⟩

attribute [local instance] dbExtsSemantics dbExtsInterp

theorem dbExts_hasTcp : HasExt tcpExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

theorem dbExts_hasKv : HasExt kvExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

theorem dbExts_hasSecret : HasExt secretExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

theorem dbExts_hasClock : HasExt clockExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

theorem dbExts_hasReflect : HasExt reflectExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

attribute [local instance] dbExts_hasTcp dbExts_hasKv dbExts_hasSecret dbExts_hasClock dbExts_hasReflect

@[reducible] def dbExtsCrashInterp : GooseCrashInterp :=
  ⟨(tcp_crash_interp, (kv_crash_interp, (secret_crash_interp, (clock_crash_interp, (reflect_crash_interp, ⟨⟩)))))⟩

attribute [local instance] dbExtsCrashInterp

/-- A fresh start with the database holding `store`: one thread, no package initialized, nothing
received or sent, and no transaction in doubt. The heap may hold anything, and the clocks may show anything. -/
structure DbFreshStart [lctx : GoLocalContext] (store : KvStore) (σ : state) (g : GlobalState) :
    Prop where
  goLctx : σ.goState.goLctx = lctx
  threads : σ.threads = 1
  packageState : σ.goState.packageState = ∅
  history : extGlobal tcpExt g.globalWorld = []
  database : extGlobal kvExt g.globalWorld = { store := store }

/-- `program` can run from a fresh start with the database holding `store` until the network's
record is `history`, and its threads are at `threads`, on the machine `machine`. It need not have
ended. -/
def DbExecution [GoGlobalContext] [GoLocalContext] (program : Expr) (store : KvStore)
    (history : List NetEvent) (threads : List Expr) (machine : CfgState) : Prop :=
  ∃ (σ : state) (g : GlobalState) (steps : Nat) (observations : List Observation),
    DbFreshStart store σ g ∧
    RealNsteps steps ([program], ((σ, g) : CfgState)) observations (threads, machine) ∧
    extGlobal tcpExt machine.2.globalWorld = history

/-- `program` can run from a fresh start with the database holding `store`, crash and start again
any number of times, until the network's record is `history` and the threads of its last run are
at `threads`, on the machine `machine`. -/
def DbCrashExecution [GoGlobalContext] [GoLocalContext] (program : Expr) (store : KvStore)
    (history : List NetEvent) (threads : List Expr) (machine : CfgState) : Prop :=
  ∃ (σ : state) (g : GlobalState) (steps : Nat) (observations : List Observation)
      (crashed : Bool),
    DbFreshStart store σ g ∧
    RealCrashNsteps program steps ([program], ((σ, g) : CfgState)) observations
      (threads, machine) crashed ∧
    extGlobal tcpExt machine.2.globalWorld = history

/-- An execution without crashes is one with crashes. -/
theorem DbExecution.withCrashes [GoGlobalContext] [GoLocalContext] {program : Expr}
    {store : KvStore} {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : DbExecution program store history threads machine) :
    DbCrashExecution program store history threads machine := by
  obtain ⟨σ, g, n, κs, start, steps, rfl⟩ := execution
  exact ⟨σ, g, n, κs, false, start, .done steps, rfl⟩

/-! ## Adequacy -/

instance serverDbGpreS : GooseGpreS serverGF where
  goose_preG_iris := ⟨⟨⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩⟩, ⟨⟨4, rfl⟩⟩⟩
  goose_preG_heap := ⟨⟨5, rfl⟩⟩
  goose_preG_proph := ⟨⟨⟨6, rfl⟩⟩⟩
  goosePreGExts := (allGOfSlot 0 rfl, (allGOfSlot 0 rfl, ((), (allGOfSlot 0 rfl, ((), PUnit.unit)))))
  goose_preG_go_state := ⟨@GhostVarG.mk _ _ ⟨7, rfl⟩⟩
  goosePreGAllG := allGOfSlot 0 rfl

section adequacy
variable [GoGlobalContext] [lctx : GoLocalContext]

omit [GoGlobalContext] lctx in
/-- What the start gives a program: the network's record, and what the database holds. -/
theorem dbStart {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF]
    (g : ExtsGlobalState exts) :
    extsGlobalStart (GF := GF) g ⊢
      tcpHalf (extGlobalGS tcpExt) (extGlobal tcpExt g) ∗
      kvHalf (extGlobalGS kvExt) (extGlobal kvExt g) := by
  show iprop(tcpHalf (extGlobalGS tcpExt) (extGlobal tcpExt g) ∗
    (kvHalf (extGlobalGS kvExt) (extGlobal kvExt g) ∗ (True ∗ (True ∗ (True ∗ emp))))) ⊢ _
  iintro ⟨Hh, Hs, -⟩
  iframe Hh Hs

/-- `App.adequacy_database`, for any kind of server. -/
theorem HttpServer.adequacy_database {A : App} [Pos.Countable A.State] [Pos.Countable A.Result]
    (server : HttpServer serverGF A) (program : Expr) (store : KvStore)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} server.invariant names -∗
        A.isApp names -∗
        A.modelState names A.initial -∗ kvDb { store := store } -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : DbExecution program store history threads machine) :
    ((Wf (server.history history) ∧ A.ProducesOnWire (server.history history)) ∧
        server.Parts history) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread := by
  obtain ⟨σ, g, n, κs, start, steps, rfl⟩ := execution
  refine server.adequacy_on program σ g ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ start.goLctx start.threads start.packageState
    (fun {_} => kvDb { store := store }) ?_ (fun {hG} names sameContext => ?_) steps
  · intro hG
    iintro ⟨Hg, -⟩
    icases dbStart g.globalWorld $$ Hg with ⟨Hh, Hs⟩
    rw [show extGlobal tcpExt g.globalWorld = [] from start.history,
      show extGlobal kvExt g.globalWorld = { store := store } from start.database]
    iframe Hh Hs
  · exact proof names sameContext

/-- If `program` is proved with the resources of the application `A` and the database as it is
when the program starts, then in each of its executions the HTTP history is what clients see of a
history that `A` produces (`App.ProducesOnWire`), no thread has panicked, and none is stuck. -/
theorem App.adequacy_database (A : App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (limits : Limits) (program : Expr) (store : KvStore)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInv limits (Contract.ofApp A names).toOrdered.onWire -∗
        A.isApp names -∗
        A.modelState names A.initial -∗ kvDb { store := store } -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : DbExecution program store history threads machine) :
    (Wf (httpOf limits history) ∧ A.ProducesOnWire (httpOf limits history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  have all := (HttpServer.http1 A limits).adequacy_database program store proof execution
  ⟨all.1.1, all.2⟩

/-- `App.adequacy_database`, for the parts of responses. Whatever a client has of a response,
also of one that never becomes complete, is the beginning of a response that `A` could have given
when the last of it left. -/
theorem App.adequacy_database_parts (A : App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (limits : Limits) (program : Expr) (store : KvStore)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInv limits (Contract.ofApp A names).toOrdered.onWire -∗
        A.isApp names -∗
        A.modelState names A.initial -∗ kvDb { store := store } -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : DbExecution program store history threads machine) :
    PartsFit A.ProducesOnWire (streamOf limits history) :=
  ((HttpServer.http1 A limits).adequacy_database program store proof execution).1.2

/-- The invariants of the framework, of `A` and of the database, in the run with the local
ghost state `L`. -/
def HttpServer.invariants {A : App} [Pos.Countable A.State] [Pos.Countable A.Result]
    (server : HttpServer serverGF A) (Stores : KvStore → A.State → Prop) (names : AppNames)
    [G : GooseGlobalGS .hasLC serverGF]
    (L : GooseLocalGS serverGF) : IProp serverGF :=
  letI : HeapGS .hasLC serverGF := ⟨G, L⟩
  iprop(server.invariant names ∗ A.isApp names ∗ A.inDatabase names Stores)

omit lctx in
instance HttpServer.invariants_persistent {A : App} [Pos.Countable A.State]
    [Pos.Countable A.Result] (server : HttpServer serverGF A)
    (Stores : KvStore → A.State → Prop) (names : AppNames)
    [G : GooseGlobalGS .hasLC serverGF]
    (L : GooseLocalGS serverGF) : Persistent (server.invariants Stores names L) := by
  unfold HttpServer.invariants; infer_instance

omit lctx in
/-- The invariants do not depend on the run. -/
theorem HttpServer.invariants_next {A : App} [Pos.Countable A.State] [Pos.Countable A.Result]
    (server : HttpServer serverGF A) (Stores : KvStore → A.State → Prop) (names : AppNames)
    [G : GooseGlobalGS .hasLC serverGF]
    (L L' : GooseLocalGS serverGF) :
    server.invariants Stores names L ⊢ server.invariants Stores names L' :=
  sep_mono_left (server.next L L' names)

omit lctx in
theorem HttpServer.invariants_iff {A : App} [Pos.Countable A.State] [Pos.Countable A.Result]
    (server : HttpServer serverGF A) (Stores : KvStore → A.State → Prop) (names : AppNames)
    [hG : HeapGS .hasLC serverGF] :
    server.invariants Stores names hG.goose_localGS ⊣⊢
      iprop(server.invariant names ∗ A.isApp names ∗ A.inDatabase names Stores) := .rfl

/-- What every run of a server for `A` starts from: no package is initialized, and the invariants
hold. -/
def HttpServer.restart {A : App} [Pos.Countable A.State] [Pos.Countable A.Result]
    (server : HttpServer serverGF A) (Stores : KvStore → A.State → Prop)
    [G : GooseGlobalGS .hasLC serverGF] (L : GooseLocalGS serverGF) : IProp serverGF :=
  iprop(ownGoState (hG := L.goose_go_stateGS) ∅ ∗
    ∃ names : AppNames, server.invariants Stores names L)

/-- A run of a server for `A` that is proved with the invariants: the program, and what the run
after its crash starts from. -/
theorem HttpServer.restart_run {A : App} [Pos.Countable A.State] [Pos.Countable A.Result]
    (server : HttpServer serverGF A) (program : Expr) (Stores : KvStore → A.State → Prop)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} server.invariant names -∗
        A.isApp names -∗
        A.inDatabase names Stores -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    [hG : HeapGS .hasLC serverGF]
    (sameContext : hG.goose_localGS.goose_go_local_context = lctx) :
    ⊢@{IProp serverGF} server.restart Stores hG.goose_localGS ={⊤}=∗
      WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} ∗
      ∀ L' : GooseLocalGS serverGF, crashed (hC := hG.goose_localGS.goose_crashGS) -∗
        extsCrashStart hG.goose_localGS L' -∗
        ownGoState (hG := L'.goose_go_stateGS) ∅ -∗ £ 1 ={⊤}=∗ server.restart Stores L' := by
  unfold HttpServer.restart
  iintro ⟨Hgs, %names, #Hinvs⟩
  imodintro
  isplitl [Hgs]
  · icases (server.invariants_iff Stores names).mp $$ Hinvs with ⟨#Hhttp, #Happ, #Hdb⟩
    iapply proof names sameContext $$ Hhttp Happ Hdb Hgs
  · iintro %L' - - Hgs -
    imodintro
    iframe Hgs
    iexists names
    iapply server.invariants_next Stores names hG.goose_localGS L' $$ Hinvs

/-- `App.adequacy_database_crash`, for any kind of server. -/
theorem HttpServer.adequacy_database_crash {A : App} [Pos.Countable A.State]
    [Pos.Countable A.Result] (server : HttpServer serverGF A) (program : Expr) (store : KvStore)
    (Stores : KvStore → A.State → Prop) (stores : Stores store A.initial)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} server.invariant names -∗
        A.isApp names -∗
        A.inDatabase names Stores -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : DbCrashExecution program store history threads machine) :
    ((Wf (server.history history) ∧ A.ProducesOnWire (server.history history)) ∧
        server.Parts history) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread := by
  obtain ⟨σ, g, n, κs, didCrash, start, steps, rfl⟩ := execution
  have below : RealCrashThreadsBelow program (n + 2) n ([program], ((σ, g) : CfgState)) :=
    RealCrashThreadsBelow.of_single start.threads
  -- the first run: the invariants, from the empty record and the database
  have first [hG : HeapGS .hasLC serverGF] :
      ⊢@{IProp serverGF} extsGlobalStart (GF := serverGF) g.globalWorld -∗
        ownGoState σ.goState.packageState ={⊤}=∗
        server.restart Stores hG.goose_localGS ∗
        (∀ w, extsGlobalCtx (GF := serverGF) w ={⊤,∅}=∗
          ⌜(Wf (server.history (extGlobal tcpExt w)) ∧
            A.ProducesOnWire (server.history (extGlobal tcpExt w))) ∧
            server.Parts (extGlobal tcpExt w)⌝) := by
    iintro Hg Hgs
    icases dbStart g.globalWorld $$ Hg with ⟨Hh, Hs⟩
    rw [show extGlobal tcpExt g.globalWorld = [] from start.history,
      show extGlobal kvExt g.globalWorld = { store := store } from start.database,
      start.packageState]
    imod A.start with ⟨%names, Hstate, #Happ, Hinv⟩
    imod server.start names $$ Hh Hinv with #Hhttp
    imod A.inDatabase_alloc names Stores store stores $$ Hs Hstate with #Hdb
    imodintro
    isplitl [Hgs]
    · unfold HttpServer.restart
      iframe Hgs
      iexists names
      iapply (server.invariants_iff Stores names).mpr
      iframe #
    · iintro %w Hw
      ihave Hw := tcpHalf_of_ctx w $$ Hw
      iapply server.good names $$ Hhttp Happ Hw
  -- every run: the program, and the invariants for the next run
  have run [hG : HeapGS .hasLC serverGF]
      (sameContext : hG.goose_localGS.goose_go_local_context = σ.goState.goLctx) :=
    server.restart_run program Stores proof (sameContext.trans start.goLctx)
  refine ⟨?_, ?_⟩
  · refine goose_crash_invariance (GF := serverGF) (n + 1) (n + 2) program σ g
      (fun w => (Wf (server.history (extGlobal tcpExt w)) ∧
        A.ProducesOnWire (server.history (extGlobal tcpExt w))) ∧
        server.Parts (extGlobal tcpExt w))
      ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ (server.restart Stores) ?_ ?_ steps
      (by omega) start.threads below
    · intro hG _ _ _
      iintro Hg - Hgs
      iapply first $$ Hg Hgs
    · intro hG _ _ sameContext
      iintro HP -
      imod run sameContext $$ HP with ⟨Hwp, Hnext⟩
      imodintro
      iframe Hnext
      iapply wp_wand $$ Hwp
      iintro %v _; itrivial
  · have := goose_crash_adequacy (GF := serverGF) (n + 1) (n + 2) program σ g (fun v => v = #())
      (fun p h => intoVal_ne_PanicV () p h.symm)
      ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ (server.restart Stores) ?_ ?_ n κs
      threads machine didCrash steps (by omega) start.threads below
    · exact fun thread h => ⟨this.2.1 thread h, this.2.2 thread h⟩
    · intro hG _ _ _
      iintro Hg - Hgs
      imod first $$ Hg Hgs with ⟨HP, -⟩
      imodintro
      iexact HP
    · intro hG _ _ sameContext
      iintro HP -
      iapply run sameContext $$ HP

/-- If the state of the application `A` is in the database, and `program` is proved with what
holds across crashes, the invariants of the framework, of `A` and of the database, then in each
execution of `program` with crashes the HTTP history of all its runs is what clients see of a
history that `A` produces, no thread has panicked, and none is stuck. -/
theorem App.adequacy_database_crash (A : App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (limits : Limits) (program : Expr) (store : KvStore)
    (Stores : KvStore → A.State → Prop) (stores : Stores store A.initial)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInv limits (Contract.ofApp A names).toOrdered.onWire -∗
        A.isApp names -∗
        A.inDatabase names Stores -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : DbCrashExecution program store history threads machine) :
    (Wf (httpOf limits history) ∧ A.ProducesOnWire (httpOf limits history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  have all := (HttpServer.http1 A limits).adequacy_database_crash program store Stores stores
    proof execution
  ⟨all.1.1, all.2⟩

/-- `App.adequacy_database_crash`, for the parts of responses. Whatever a client has of a response,
also of one that a crash cut off, is the beginning of a response that `A` could have given when the
last of it left. -/
theorem App.adequacy_database_crash_parts (A : App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (limits : Limits) (program : Expr) (store : KvStore)
    (Stores : KvStore → A.State → Prop) (stores : Stores store A.initial)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInv limits (Contract.ofApp A names).toOrdered.onWire -∗
        A.isApp names -∗
        A.inDatabase names Stores -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : DbCrashExecution program store history threads machine) :
    PartsFit A.ProducesOnWire (streamOf limits history) :=
  ((HttpServer.http1 A limits).adequacy_database_crash program store Stores stores
    proof execution).1.2

end adequacy

end Wandler
