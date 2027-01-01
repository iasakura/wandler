/-
From proofs in Iris to runs of a service: several servers that use one database and call other
servers, each of which may crash and start again.

`App.adequacy_service` is `App.adequacy_database_nodes` (`Wandler/Kv/Nodes.lean`) and
`App.adequacy_calls` (`Wandler/Dial/CallsAdequacy.lean`) in one theorem, for the executions of
`Wandler/Service/Machine.lean`. It asks one proof of the program, from four invariants, which hold
for every node and every run:

* that of the framework (`httpInv`);
* that of the model (`App.isApp`);
* that of its calls (`callsInv`): the record of the connections that the nodes opened is that of
  the calls of the model;
* that of the database (`ownInDatabase`): the state of the application itself is in the database.

The HTTP history of all the nodes and all their runs together, and the connections that all of them
opened, then come from one run of the model (`App.ProducesWithCalls`). So the nodes together are one
server of the model: what a client did at one node holds at the others, and a call that one node
made is a call of the model for all.

The model is one for all nodes. Where it depends on a setting, such as the address of a server that
the program asks, `configured` says which settings the theorem is about, and the proof of the
program may use that `configured` holds of the settings of its node (`nodeSettings`).

`App.adequacy_service_of` is for nodes that run different programs, or the same with settings that
matter to the program in different ways: every program that a node may run, with the settings that
it may have, is proved from the same four invariants. So the programs have the same model and keep
its state in the database in the same way. The conclusion is the same.

A crash takes from a node what it had for the calls that it was making (`onCall`). In the model
these calls stay without an answer, which the model allows of any call. The request that made such
a call gets no response, as any request that a crash interrupts.

`App.adequacy_service_all` and `App.adequacy_service_all_of` are the same for programs that call
`ServeAll`. All come from one proof, `CallsServer.adequacy_service_of`.
-/
module

public import Wandler.App.NodesInvariance
public import Wandler.Service.Database
public import Wandler.Service.Machine
public import Wandler.Service.Server

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

attribute [local instance] serviceExts serviceExtsSemantics serviceExtsInterp serviceExts_hasTcp
  serviceExts_hasKv serviceExts_hasDial serviceExts_hasClock serviceExts_hasReflect
  serviceExts_hasSettings serviceExtsCrashInterp

section adequacy
variable [GoGlobalContext] [lctx : GoLocalContext]
variable {State Action Result : Type} [Pos.Countable State] [Pos.Countable Result]
variable {initial : State} {step : State → Action → Result → State → Prop}
  {procedure : Request → Procedure (CallAction Action) (CallResult Result)}
  {environment : WithCalls State → WithCalls State → Prop}

/- Under the global ghost state alone, the invariants of the fancy updates are its own. -/
set_option warn.classDefReducibility false in
attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ## How an application keeps its own state -/

/-- How an application keeps the state of its own, as the theorems about executions need it: an
invariant that all nodes and all runs share, made when the nodes first start, from what the
database holds then and the state of the application itself. `Keeper.database` is the one of an
application that keeps this state in the database. -/
structure Keeper (State : Type) [Pos.Countable State] (initial : State) (store : KvStore) where
  /-- The invariant, for these ghost names. -/
  holds : ∀ [HeapGS .hasLC serverGF], CallNames → IProp serverGF
  persistent : ∀ [HeapGS .hasLC serverGF] (names : CallNames), Persistent (holds names)
  /-- It does not depend on the local ghost state: it holds in the next run after a crash, and for
  every node. -/
  next : ∀ [G : GooseGlobalGS .hasLC serverGF] (L L' : GooseLocalGS serverGF)
      (names : CallNames), @holds ⟨G, L⟩ names ⊢ @holds ⟨G, L'⟩ names
  /-- It holds from the first start on. -/
  start : ∀ [HeapGS .hasLC serverGF] (names : CallNames),
    ⊢ kvDb { store := store } -∗ ownState names initial ={⊤}=∗ holds names

attribute [instance] Keeper.persistent

omit lctx in
/-- The application keeps its own state in the database (`ownInDatabase`). -/
def Keeper.database (step : State → Action → Result → State → Prop)
    (procedure : Request → Procedure (CallAction Action) (CallResult Result))
    (environment : WithCalls State → WithCalls State → Prop) {store : KvStore}
    (Stores : KvStore → State → Prop) (stores : Stores store initial) :
    Keeper State initial store where
  holds names := ownInDatabase initial step procedure names Stores environment
  persistent _ := inferInstance
  next _ _ _ := .rfl
  start names := ownInDatabase_alloc initial step procedure names Stores environment store stores

/-! ## The invariants, for every node and every run -/

/-- The invariants of the framework, of the model, of its calls and of the database, in the run
with the local ghost state `L`. -/
def CallsServer.invariants (server : CallsServer serverGF initial step procedure environment)
    (keeper : Keeper State initial store) (names : CallNames) [G : GooseGlobalGS .hasLC serverGF]
    (L : GooseLocalGS serverGF) : IProp serverGF :=
  letI : HeapGS .hasLC serverGF := ⟨G, L⟩
  iprop(server.invariant names.app ∗
    (App.withCalls initial step procedure environment).isApp names.app ∗
    callsInv State names ∗ keeper.holds names)

omit lctx in
instance CallsServer.invariants_persistent
    (server : CallsServer serverGF initial step procedure environment)
    (keeper : Keeper State initial store) (names : CallNames) [G : GooseGlobalGS .hasLC serverGF]
    (L : GooseLocalGS serverGF) : Persistent (server.invariants keeper names L) := by
  unfold CallsServer.invariants; infer_instance

omit lctx in
/-- The invariants do not depend on the run: they are about the two records, the database and the
ghost state of the model, which all runs of all nodes share. So they hold in the next run after a
crash, and for every node. -/
theorem CallsServer.invariants_next
    (server : CallsServer serverGF initial step procedure environment)
    (keeper : Keeper State initial store) (names : CallNames) [G : GooseGlobalGS .hasLC serverGF]
    (L L' : GooseLocalGS serverGF) :
    server.invariants keeper names L ⊢ server.invariants keeper names L' :=
  sep_mono (server.next L L' names.app)
    (sep_mono .rfl (sep_mono .rfl (keeper.next L L' names)))

omit lctx in
theorem CallsServer.invariants_iff
    (server : CallsServer serverGF initial step procedure environment)
    (keeper : Keeper State initial store) (names : CallNames) [hG : HeapGS .hasLC serverGF] :
    server.invariants keeper names hG.goose_localGS ⊣⊢
      iprop(server.invariant names.app ∗
        (App.withCalls initial step procedure environment).isApp names.app ∗
        callsInv State names ∗ keeper.holds names)
          := .rfl

/-- What every run of a node with the settings `settings` starts from: no package is initialized,
the run knows the settings, and the invariants hold. -/
def CallsServer.restart (server : CallsServer serverGF initial step procedure environment)
    (keeper : Keeper State initial store) (settings : Settings)
    [G : GooseGlobalGS .hasLC serverGF]
    (L : GooseLocalGS serverGF) : IProp serverGF :=
  iprop(ownGoState (hG := L.goose_go_stateGS) ∅ ∗
    ⌜nodeSettings serverGF (L := L) = settings⌝ ∗
    ∃ names : CallNames, server.invariants keeper names L)

/-- A run of a node that is proved with the invariants: the program, and what the run after its
crash starts from. -/
theorem CallsServer.restart_run (server : CallsServer serverGF initial step procedure environment)
    (program : Expr) (keeper : Keeper State initial store) (settings : Settings)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : CallNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      nodeSettings serverGF = settings →
      ⊢@{IProp serverGF} server.invariant names.app -∗
        (App.withCalls initial step procedure environment).isApp names.app -∗
        callsInv State names -∗
        keeper.holds names -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    [hG : HeapGS .hasLC serverGF]
    (sameContext : hG.goose_localGS.goose_go_local_context = lctx) :
    ⊢@{IProp serverGF} server.restart keeper settings hG.goose_localGS ={⊤}=∗
      WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} ∗
      ∀ L' : GooseLocalGS serverGF, crashed (hC := hG.goose_localGS.goose_crashGS) -∗
        extsCrashStart hG.goose_localGS L' -∗
        ownGoState (hG := L'.goose_go_stateGS) ∅ -∗ £ 1 ={⊤}=∗
        server.restart keeper settings L' := by
  unfold CallsServer.restart
  iintro ⟨Hgs, %known, %names, #Hinvs⟩
  imodintro
  isplitl [Hgs]
  · icases (server.invariants_iff keeper names).mp $$ Hinvs with ⟨#Hhttp, #Happ, #Hcalls, #Hdb⟩
    iapply proof names sameContext known $$ Hhttp Happ Hcalls Hdb Hgs
  · iintro %L' - Hcrash Hgs -
    icases serviceSettings_of_crash hG.goose_localGS L' $$ Hcrash with %same
    imodintro
    iframe Hgs
    isplitr
    · ipureintro; exact same.trans known
    iexists names
    iapply server.invariants_next keeper names hG.goose_localGS L' $$ Hinvs

omit lctx in
/-- What the nodes share: the invariants, from the two empty records and the database, and how to
read the theorem's conclusion off any later state. The invariants are stated with a local ghost
state, on which they do not depend (`CallsServer.invariants_next`). -/
theorem CallsServer.invariants_alloc
    (server : CallsServer serverGF initial step procedure environment)
    (keeper : Keeper State initial store)
    (g : GlobalState) (shared : ServiceSharedStart store g)
    [G : GooseGlobalGS .hasLC serverGF] :
    ⊢@{IProp serverGF} extsGlobalStart (GF := serverGF) g.globalWorld ={⊤}=∗
      (∃ (names : CallNames) (L : GooseLocalGS serverGF),
        □ server.invariants keeper names L) ∗
      (∀ w, extsGlobalCtx (GF := serverGF) w ={⊤,∅}=∗
        ⌜Wf (server.history (extGlobal tcpExt w)) ∧
          (App.withCalls initial step procedure environment).ProducesWithCalls WithCalls.calls
            (server.history (extGlobal tcpExt w)) (exchanges (extGlobal dialExt w))⌝) := by
  iintro Hg
  -- a local ghost state, only to state the invariants with
  imod goose_local_init (G := G) 2 (by omega) default g
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ with ⟨%L, -⟩
  letI hG : HeapGS .hasLC serverGF := ⟨G, L⟩
  icases serviceStart g.globalWorld $$ Hg with ⟨Hh, Hs, Hd⟩
  rw [shared.history, shared.database, shared.dialed]
  imod (App.withCalls initial step procedure environment).start with ⟨%app, Hstate, #Happ, Hinv⟩
  imod server.start app $$ Hh Hinv with #Hhttp
  unfold App.modelState
  imod callsInv_alloc app initial $$ Hd Hstate with ⟨%names, %same, #Hcalls, Hown⟩
  subst same
  imod keeper.start names $$ Hs Hown with #Hdb
  imodintro
  isplitr
  · iexists names, L
    imodintro
    iapply (server.invariants_iff keeper names).mpr
    iframe #
  · iintro %w Hw
    icases serviceRecords_of_ctx w $$ Hw with ⟨Hh, Hd⟩
    iapply server.callsGood names $$ Hhttp Happ Hcalls Hh Hd

/-! ## The theorems -/

/-- `App.adequacy_service_of`, for any kind of server. -/
theorem CallsServer.adequacy_service_of
    (server : CallsServer serverGF initial step procedure environment)
    (allowed : Expr → Settings → Prop) (store : KvStore) (keeper : Keeper State initial store)
    (proof : ∀ (program : Expr) [hG : HeapGS .hasLC serverGF] (names : CallNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      allowed program (nodeSettings serverGF) →
      ⊢@{IProp serverGF} server.invariant names.app -∗
        (App.withCalls initial step procedure environment).isApp names.app -∗
        callsInv State names -∗
        keeper.holds names -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {dialed : List DialEvent} {system : DistCfg}
    (execution : ServiceExecutionOf allowed store history dialed system) :
    (Wf (server.history history) ∧
      (App.withCalls initial step procedure environment).ProducesWithCalls WithCalls.calls
        (server.history history) (exchanges dialed)) ∧
      ∀ (node : Nat) (threads : List Expr) (σ : state),
        system.nodes[node]? = some (threads, σ) →
        ∀ thread ∈ threads,
          RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread := by
  obtain ⟨nodes, g, n, κs, fresh, shared, steps, rfl, rfl⟩ := execution
  -- the settings of each node
  let settingsAt (i : Nat) : Settings :=
    ((nodes[i]?).map fun node => extLocal settingsExt node.2.world).getD default
  have settings_here : ∀ (i : Nat) (e : Expr) (σ : state), nodes[i]? = some (e, σ) →
      settingsAt i = extLocal settingsExt σ.world := by
    intro i e σ hi
    simp only [settingsAt, hi, Option.map_some, Option.getD_some]
  have oneThread : ∀ node, node ∈ nodes → node.2.threads = 1 := by
    intro node h
    obtain ⟨i, hi⟩ := List.getElem?_of_mem h
    exact (fresh i node.1 node.2 hi).2.threads
  have below : DistCrashThreadsBelow (nodes.map Prod.fst) (n + 2) n (distInit nodes g) := by
    refine DistCrashThreadsBelow.of_single fun i tp σ hi => ?_
    simp only [distInit, List.getElem?_map, Option.map_eq_some_iff, Prod.mk.injEq] at hi
    obtain ⟨node, hnode, -, rfl⟩ := hi
    exact oneThread node (List.mem_of_getElem? hnode)
  have initGlobal : extsInitgP g.globalWorld :=
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  have initLocal : ∀ node, node ∈ nodes → extsInitP node.2.world g.globalWorld :=
    fun _ _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  -- the first run of every node: its settings, and the invariants, which all nodes share
  have first [G : GooseGlobalGS .hasLC serverGF] (names : CallNames)
      (L : GooseLocalGS serverGF) :
      □ server.invariants keeper names L ⊢
        [∗list] i ↦ node ∈ nodes,
          nodeStart (n + 2) node.2 (server.restart keeper (settingsAt i)) := by
    refine BigSepL.bigSepL_intro fun i node hi => ?_
    unfold nodeStart CallsServer.restart
    iintro #Hinvs %L' _ _ Hlocal Hgs
    icases serviceSettings_of_start L' node.2.world $$ Hlocal with %known
    imodintro
    rw [(fresh i node.1 node.2 hi).2.packageState]
    iframe Hgs
    isplitr
    · ipureintro; exact known.trans (settings_here i node.1 node.2 hi).symm
    iexists names
    iapply server.invariants_next keeper names L L' $$ Hinvs
  -- every run of every node: its program, which is proved for its settings
  have run [hG : HeapGS .hasLC serverGF] (i : Nat) (e : Expr) (σ : state)
      (hi : nodes[i]? = some (e, σ))
      (sameContext : hG.goose_localGS.goose_go_local_context = σ.goState.goLctx) :=
    server.restart_run e keeper (settingsAt i)
      (fun {_} names same known => proof e names same
        (by rw [known, settings_here i e σ hi]; exact (fresh i e σ hi).1))
      (sameContext.trans (fresh i e σ hi).2.goLctx)
  refine ⟨?_, ?_⟩
  · refine goose_dist_crash_invariance (GF := serverGF) (n + 1) (n + 2) nodes g
      (fun w => Wf (server.history (extGlobal tcpExt w)) ∧
        (App.withCalls initial step procedure environment).ProducesWithCalls WithCalls.calls
          (server.history (extGlobal tcpExt w)) (exchanges (extGlobal dialExt w)))
      initGlobal initLocal (fun {_} i => server.restart keeper (settingsAt i)) ?_ ?_ n κs
      system steps (by omega) oneThread below
    · intro G _
      iintro Hg
      imod server.invariants_alloc keeper g shared $$ Hg
        with ⟨⟨%names, %L, #Hinvs⟩, Hφ⟩
      imodintro
      iframe Hφ
      iapply first names L $$ Hinvs
    · intro hG _ _ i e σ hi sameContext
      iintro HP -
      imod run i e σ hi sameContext $$ HP with ⟨Hwp, Hnext⟩
      imodintro
      iframe Hnext
      iapply wp_wand $$ Hwp
      iintro %v _; itrivial
  · have := goose_dist_crash_adequacy (GF := serverGF) (n + 1) (n + 2) nodes g
      (fun _ v => v = #()) (fun _ p h => intoVal_ne_PanicV () p h.symm)
      initGlobal initLocal (fun {_} i => server.restart keeper (settingsAt i)) ?_ ?_ n κs
      system steps (by omega) oneThread below
    · intro node threads σ at_node thread h
      obtain ⟨-, notStuck, noPanic⟩ := this node threads σ at_node
      exact ⟨notStuck thread h, noPanic thread h⟩
    · intro G _
      iintro Hg
      imod server.invariants_alloc keeper g shared $$ Hg
        with ⟨⟨%names, %L, #Hinvs⟩, -⟩
      imodintro
      iapply first names L $$ Hinvs
    · intro hG _ _ i e σ hi sameContext
      iintro HP -
      iapply run i e σ hi sameContext $$ HP

/-- If the state of the application itself is in the database, and `program` is proved with the
invariants of the framework, of the model, of its calls and of the database, for the settings of
which `configured` holds, then in each execution of `program` on several nodes with such settings
and that database, with crashes, the HTTP history of all the nodes and all their runs together and
the connections that all of them opened are those of one run of the model, no thread of any node
has panicked, and none is stuck. -/
theorem App.adequacy_service (initial : State) (step : State → Action → Result → State → Prop)
    (procedure : Request → Procedure (CallAction Action) (CallResult Result))
    (limits : Limits) (program : Expr) (configured : Settings → Prop) (store : KvStore)
    (Stores : KvStore → State → Prop) (stores : Stores store initial)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : CallNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      configured (nodeSettings serverGF) →
      ⊢@{IProp serverGF} httpInv limits
          (Contract.ofApp (App.withCalls initial step procedure) names.app).toOrdered.onWire -∗
        (App.withCalls initial step procedure).isApp names.app -∗
        callsInv State names -∗
        ownInDatabase initial step procedure names Stores -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {dialed : List DialEvent} {system : DistCfg}
    (execution : ServiceExecution program configured store history dialed system) :
    (Wf (httpOf limits history) ∧
      (App.withCalls initial step procedure).ProducesWithCalls WithCalls.calls
        (httpOf limits history) (exchanges dialed)) ∧
      ∀ (node : Nat) (threads : List Expr) (σ : state),
        system.nodes[node]? = some (threads, σ) →
        ∀ thread ∈ threads,
          RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  (CallsServer.http1 initial step procedure limits).adequacy_service_of _ store
    (Keeper.database step procedure (fun _ _ => False) Stores stores)
    (fun other {_} names sameContext ok => by
      obtain ⟨rfl, ok⟩ := ok
      exact proof names sameContext ok)
    execution

/-- `App.adequacy_service`, for nodes that need not run the same program: each runs a program with
settings that `allowed` holds of, and every such program is proved for such settings, with the same
invariants. -/
theorem App.adequacy_service_of (initial : State)
    (step : State → Action → Result → State → Prop)
    (procedure : Request → Procedure (CallAction Action) (CallResult Result))
    (limits : Limits) (allowed : Expr → Settings → Prop) (store : KvStore)
    (Stores : KvStore → State → Prop) (stores : Stores store initial)
    (proof : ∀ (program : Expr) [hG : HeapGS .hasLC serverGF] (names : CallNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      allowed program (nodeSettings serverGF) →
      ⊢@{IProp serverGF} httpInv limits
          (Contract.ofApp (App.withCalls initial step procedure) names.app).toOrdered.onWire -∗
        (App.withCalls initial step procedure).isApp names.app -∗
        callsInv State names -∗
        ownInDatabase initial step procedure names Stores -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {dialed : List DialEvent} {system : DistCfg}
    (execution : ServiceExecutionOf allowed store history dialed system) :
    (Wf (httpOf limits history) ∧
      (App.withCalls initial step procedure).ProducesWithCalls WithCalls.calls
        (httpOf limits history) (exchanges dialed)) ∧
      ∀ (node : Nat) (threads : List Expr) (σ : state),
        system.nodes[node]? = some (threads, σ) →
        ∀ thread ∈ threads,
          RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  (CallsServer.http1 initial step procedure limits).adequacy_service_of allowed store
    (Keeper.database step procedure (fun _ _ => False) Stores stores) proof execution

/-- `App.adequacy_service`, for a program that calls `ServeAll`: each client may speak HTTP/1.1 or
HTTP/2, the program is proved with the invariant that `ServeAll` keeps, and the HTTP history is
`historyOf`. -/
theorem App.adequacy_service_all (initial : State)
    (step : State → Action → Result → State → Prop)
    (procedure : Request → Procedure (CallAction Action) (CallResult Result))
    (limits : Limits) (program : Expr) (configured : Settings → Prop) (store : KvStore)
    (Stores : KvStore → State → Prop) (stores : Stores store initial)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : CallNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      configured (nodeSettings serverGF) →
      ⊢@{IProp serverGF} httpInvAll limits
          (Contract.ofApp (App.withCalls initial step procedure) names.app).onWire -∗
        (App.withCalls initial step procedure).isApp names.app -∗
        callsInv State names -∗
        ownInDatabase initial step procedure names Stores -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {dialed : List DialEvent} {system : DistCfg}
    (execution : ServiceExecution program configured store history dialed system) :
    (Wf (historyOf limits H2.hpack history) ∧
      (App.withCalls initial step procedure).ProducesWithCalls WithCalls.calls
        (historyOf limits H2.hpack history) (exchanges dialed)) ∧
      ∀ (node : Nat) (threads : List Expr) (σ : state),
        system.nodes[node]? = some (threads, σ) →
        ∀ thread ∈ threads,
          RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  (CallsServer.all initial step procedure limits).adequacy_service_of _ store
    (Keeper.database step procedure (fun _ _ => False) Stores stores)
    (fun other {_} names sameContext ok => by
      obtain ⟨rfl, ok⟩ := ok
      exact proof names sameContext ok)
    execution

/-- `App.adequacy_service_of`, for programs that call `ServeAll`. -/
theorem App.adequacy_service_all_of (initial : State)
    (step : State → Action → Result → State → Prop)
    (procedure : Request → Procedure (CallAction Action) (CallResult Result))
    (limits : Limits) (allowed : Expr → Settings → Prop) (store : KvStore)
    (Stores : KvStore → State → Prop) (stores : Stores store initial)
    (proof : ∀ (program : Expr) [hG : HeapGS .hasLC serverGF] (names : CallNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      allowed program (nodeSettings serverGF) →
      ⊢@{IProp serverGF} httpInvAll limits
          (Contract.ofApp (App.withCalls initial step procedure) names.app).onWire -∗
        (App.withCalls initial step procedure).isApp names.app -∗
        callsInv State names -∗
        ownInDatabase initial step procedure names Stores -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {dialed : List DialEvent} {system : DistCfg}
    (execution : ServiceExecutionOf allowed store history dialed system) :
    (Wf (historyOf limits H2.hpack history) ∧
      (App.withCalls initial step procedure).ProducesWithCalls WithCalls.calls
        (historyOf limits H2.hpack history) (exchanges dialed)) ∧
      ∀ (node : Nat) (threads : List Expr) (σ : state),
        system.nodes[node]? = some (threads, σ) →
        ∀ thread ∈ threads,
          RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  (CallsServer.all initial step procedure limits).adequacy_service_of allowed store
    (Keeper.database step procedure (fun _ _ => False) Stores stores) proof execution

end adequacy

end Wandler
