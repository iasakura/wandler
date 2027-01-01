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

A crash takes from a node what it had for the calls that it was making (`onCall`). In the model
these calls stay without an answer, which the model allows of any call. The request that made such
a call gets no response, as any request that a crash interrupts.

`App.adequacy_service_all` is the same for a program that calls `ServeAll`. Both come from one
proof, `CallsServer.adequacy_service`.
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
  serviceExtsCrashInterp

section adequacy
variable [GoGlobalContext] [lctx : GoLocalContext]
variable {State Action Result : Type} [Pos.Countable State] [Pos.Countable Result]
variable {initial : State} {step : State → Action → Result → State → Prop}
  {procedure : Request → Procedure (CallAction Action) (CallResult Result)}

/- Under the global ghost state alone, the invariants of the fancy updates are its own. -/
set_option warn.classDefReducibility false in
attribute [local instance] GooseGlobalGS.gooseInvGS

/-! ## The invariants, for every node and every run -/

/-- The invariants of the framework, of the model, of its calls and of the database, in the run
with the local ghost state `L`. -/
def CallsServer.invariants (server : CallsServer serverGF initial step procedure)
    (Stores : KvStore → State → Prop) (names : CallNames) [G : GooseGlobalGS .hasLC serverGF]
    (L : GooseLocalGS serverGF) : IProp serverGF :=
  letI : HeapGS .hasLC serverGF := ⟨G, L⟩
  iprop(server.invariant names.app ∗ (App.withCalls initial step procedure).isApp names.app ∗
    callsInv State names ∗ ownInDatabase initial step procedure names Stores)

omit lctx in
instance CallsServer.invariants_persistent (server : CallsServer serverGF initial step procedure)
    (Stores : KvStore → State → Prop) (names : CallNames) [G : GooseGlobalGS .hasLC serverGF]
    (L : GooseLocalGS serverGF) : Persistent (server.invariants Stores names L) := by
  unfold CallsServer.invariants; infer_instance

omit lctx in
/-- The invariants do not depend on the run: they are about the two records, the database and the
ghost state of the model, which all runs of all nodes share. So they hold in the next run after a
crash, and for every node. -/
theorem CallsServer.invariants_next (server : CallsServer serverGF initial step procedure)
    (Stores : KvStore → State → Prop) (names : CallNames) [G : GooseGlobalGS .hasLC serverGF]
    (L L' : GooseLocalGS serverGF) :
    server.invariants Stores names L ⊢ server.invariants Stores names L' :=
  sep_mono_left (server.next L L' names.app)

omit lctx in
theorem CallsServer.invariants_iff (server : CallsServer serverGF initial step procedure)
    (Stores : KvStore → State → Prop) (names : CallNames) [hG : HeapGS .hasLC serverGF] :
    server.invariants Stores names hG.goose_localGS ⊣⊢
      iprop(server.invariant names.app ∗ (App.withCalls initial step procedure).isApp names.app ∗
        callsInv State names ∗ ownInDatabase initial step procedure names Stores) := .rfl

/-- What every run of a node starts from: no package is initialized, and the invariants hold. -/
def CallsServer.restart (server : CallsServer serverGF initial step procedure)
    (Stores : KvStore → State → Prop) [G : GooseGlobalGS .hasLC serverGF]
    (L : GooseLocalGS serverGF) : IProp serverGF :=
  iprop(ownGoState (hG := L.goose_go_stateGS) ∅ ∗
    ∃ names : CallNames, server.invariants Stores names L)

/-- A run of a node that is proved with the invariants: the program, and what the run after its
crash starts from. -/
theorem CallsServer.restart_run (server : CallsServer serverGF initial step procedure)
    (program : Expr) (Stores : KvStore → State → Prop)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : CallNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} server.invariant names.app -∗
        (App.withCalls initial step procedure).isApp names.app -∗
        callsInv State names -∗
        ownInDatabase initial step procedure names Stores -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    [hG : HeapGS .hasLC serverGF]
    (sameContext : hG.goose_localGS.goose_go_local_context = lctx) :
    ⊢@{IProp serverGF} server.restart Stores hG.goose_localGS ={⊤}=∗
      WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} ∗
      ∀ L' : GooseLocalGS serverGF, crashed (hC := hG.goose_localGS.goose_crashGS) -∗
        extsCrashStart hG.goose_localGS L' -∗
        ownGoState (hG := L'.goose_go_stateGS) ∅ -∗ £ 1 ={⊤}=∗ server.restart Stores L' := by
  unfold CallsServer.restart
  iintro ⟨Hgs, %names, #Hinvs⟩
  imodintro
  isplitl [Hgs]
  · icases (server.invariants_iff Stores names).mp $$ Hinvs with ⟨#Hhttp, #Happ, #Hcalls, #Hdb⟩
    iapply proof names sameContext $$ Hhttp Happ Hcalls Hdb Hgs
  · iintro %L' - - Hgs -
    imodintro
    iframe Hgs
    iexists names
    iapply server.invariants_next Stores names hG.goose_localGS L' $$ Hinvs

omit lctx in
/-- What the nodes share: the invariants, from the two empty records and the database, and how to
read the theorem's conclusion off any later state. The invariants are stated with a local ghost
state, on which they do not depend (`CallsServer.invariants_next`). -/
theorem CallsServer.invariants_alloc (server : CallsServer serverGF initial step procedure)
    (store : KvStore) (Stores : KvStore → State → Prop) (stores : Stores store initial)
    (g : GlobalState) (shared : ServiceSharedStart store g)
    [G : GooseGlobalGS .hasLC serverGF] :
    ⊢@{IProp serverGF} extsGlobalStart (GF := serverGF) g.globalWorld ={⊤}=∗
      (∃ (names : CallNames) (L : GooseLocalGS serverGF),
        □ server.invariants Stores names L) ∗
      (∀ w, extsGlobalCtx (GF := serverGF) w ={⊤,∅}=∗
        ⌜Wf (server.history (extGlobal tcpExt w)) ∧
          (App.withCalls initial step procedure).ProducesWithCalls WithCalls.calls
            (server.history (extGlobal tcpExt w)) (exchanges (extGlobal dialExt w))⌝) := by
  iintro Hg
  -- a local ghost state, only to state the invariants with
  imod goose_local_init (G := G) 2 (by omega) default g
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ with ⟨%L, -⟩
  letI hG : HeapGS .hasLC serverGF := ⟨G, L⟩
  icases serviceStart g.globalWorld $$ Hg with ⟨Hh, Hs, Hd⟩
  rw [shared.history, shared.database, shared.dialed]
  imod (App.withCalls initial step procedure).start with ⟨%app, Hstate, #Happ, Hinv⟩
  imod server.start app $$ Hh Hinv with #Hhttp
  unfold App.modelState
  imod callsInv_alloc app initial $$ Hd Hstate with ⟨%names, %same, #Hcalls, Hown⟩
  subst same
  imod ownInDatabase_alloc initial step procedure names Stores store stores $$ Hs Hown
    with #Hdb
  imodintro
  isplitr
  · iexists names, L
    imodintro
    iapply (server.invariants_iff Stores names).mpr
    iframe #
  · iintro %w Hw
    icases serviceRecords_of_ctx w $$ Hw with ⟨Hh, Hd⟩
    iapply server.callsGood names $$ Hhttp Happ Hcalls Hh Hd

/-! ## The theorems -/

/-- `App.adequacy_service`, for any kind of server. -/
theorem CallsServer.adequacy_service (server : CallsServer serverGF initial step procedure)
    (program : Expr) (store : KvStore)
    (Stores : KvStore → State → Prop) (stores : Stores store initial)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : CallNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} server.invariant names.app -∗
        (App.withCalls initial step procedure).isApp names.app -∗
        callsInv State names -∗
        ownInDatabase initial step procedure names Stores -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {dialed : List DialEvent} {system : DistCfg}
    (execution : ServiceExecution program store history dialed system) :
    (Wf (server.history history) ∧
      (App.withCalls initial step procedure).ProducesWithCalls WithCalls.calls
        (server.history history) (exchanges dialed)) ∧
      ∀ (node : Nat) (threads : List Expr) (σ : state),
        system.nodes[node]? = some (threads, σ) →
        ∀ thread ∈ threads,
          RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread := by
  obtain ⟨starts, g, n, κs, fresh, shared, steps, rfl, rfl⟩ := execution
  -- the nodes, as Perennial lists them: the program and the first state of each
  let nodes : List (Expr × state) := starts.map fun σ => (program, σ)
  have programs : nodes.map Prod.fst = starts.map fun _ => program := by
    simp [nodes, List.map_map]
  rw [← programs] at steps
  have node_start : ∀ (i : Nat) (e : Expr) (σ : state), nodes[i]? = some (e, σ) →
      e = program ∧ ServiceNodeStart i σ := by
    intro i e σ hi
    simp only [nodes, List.getElem?_map, Option.map_eq_some_iff, Prod.mk.injEq] at hi
    obtain ⟨τ, hτ, rfl, rfl⟩ := hi
    exact ⟨rfl, fresh i τ hτ⟩
  have oneThread : ∀ node, node ∈ nodes → node.2.threads = 1 := by
    intro node h
    obtain ⟨i, hi⟩ := List.getElem?_of_mem h
    exact (node_start i node.1 node.2 hi).2.threads
  have below : DistCrashThreadsBelow (nodes.map Prod.fst) (n + 2) n (distInit nodes g) := by
    refine DistCrashThreadsBelow.of_single fun i tp σ hi => ?_
    simp only [distInit, List.getElem?_map, Option.map_eq_some_iff, Prod.mk.injEq] at hi
    obtain ⟨node, hnode, -, rfl⟩ := hi
    exact oneThread node (List.mem_of_getElem? hnode)
  have initGlobal : extsInitgP g.globalWorld :=
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  have initLocal : ∀ node, node ∈ nodes → extsInitP node.2.world g.globalWorld :=
    fun _ _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  -- the first run of every node: the invariants, which all nodes share
  have first [G : GooseGlobalGS .hasLC serverGF] (names : CallNames)
      (L : GooseLocalGS serverGF) :
      □ server.invariants Stores names L ⊢
        [∗list] _i ↦ node ∈ nodes, nodeStart (n + 2) node.2 (server.restart Stores) := by
    refine BigSepL.bigSepL_intro fun i node hi => ?_
    unfold nodeStart CallsServer.restart
    iintro #Hinvs %L' _ _ - Hgs
    imodintro
    rw [(node_start i node.1 node.2 hi).2.packageState]
    iframe Hgs
    iexists names
    iapply server.invariants_next Stores names L L' $$ Hinvs
  refine ⟨?_, ?_⟩
  · refine goose_dist_crash_invariance (GF := serverGF) (n + 1) (n + 2) nodes g
      (fun w => Wf (server.history (extGlobal tcpExt w)) ∧
        (App.withCalls initial step procedure).ProducesWithCalls WithCalls.calls
          (server.history (extGlobal tcpExt w)) (exchanges (extGlobal dialExt w)))
      initGlobal initLocal (fun {_} _ => server.restart Stores) ?_ ?_ n κs
      system steps (by omega) oneThread below
    · intro G _
      iintro Hg
      imod server.invariants_alloc store Stores stores g shared $$ Hg
        with ⟨⟨%names, %L, #Hinvs⟩, Hφ⟩
      imodintro
      iframe Hφ
      iapply first names L $$ Hinvs
    · intro hG _ _ i e σ hi sameContext
      obtain ⟨rfl, start⟩ := node_start i e σ hi
      iintro HP -
      imod server.restart_run e Stores proof (sameContext.trans start.goLctx) $$ HP
        with ⟨Hwp, Hnext⟩
      imodintro
      iframe Hnext
      iapply wp_wand $$ Hwp
      iintro %v _; itrivial
  · have := goose_dist_crash_adequacy (GF := serverGF) (n + 1) (n + 2) nodes g
      (fun _ v => v = #()) (fun _ p h => intoVal_ne_PanicV () p h.symm)
      initGlobal initLocal (fun {_} _ => server.restart Stores) ?_ ?_ n κs
      system steps (by omega) oneThread below
    · intro node threads σ at_node thread h
      obtain ⟨-, notStuck, noPanic⟩ := this node threads σ at_node
      exact ⟨notStuck thread h, noPanic thread h⟩
    · intro G _
      iintro Hg
      imod server.invariants_alloc store Stores stores g shared $$ Hg
        with ⟨⟨%names, %L, #Hinvs⟩, -⟩
      imodintro
      iapply first names L $$ Hinvs
    · intro hG _ _ i e σ hi sameContext
      obtain ⟨rfl, start⟩ := node_start i e σ hi
      iintro HP -
      iapply server.restart_run e Stores proof (sameContext.trans start.goLctx) $$ HP

/-- If the state of the application itself is in the database, and `program` is proved with the
invariants of the framework, of the model, of its calls and of the database, then in each execution
of `program` on several nodes with that database, with crashes, the HTTP history of all the nodes
and all their runs together and the connections that all of them opened are those of one run of the
model, no thread of any node has panicked, and none is stuck. -/
theorem App.adequacy_service (initial : State) (step : State → Action → Result → State → Prop)
    (procedure : Request → Procedure (CallAction Action) (CallResult Result))
    (limits : Limits) (program : Expr) (store : KvStore)
    (Stores : KvStore → State → Prop) (stores : Stores store initial)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : CallNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInv limits
          (Contract.ofApp (App.withCalls initial step procedure) names.app).toOrdered.onWire -∗
        (App.withCalls initial step procedure).isApp names.app -∗
        callsInv State names -∗
        ownInDatabase initial step procedure names Stores -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {dialed : List DialEvent} {system : DistCfg}
    (execution : ServiceExecution program store history dialed system) :
    (Wf (httpOf limits history) ∧
      (App.withCalls initial step procedure).ProducesWithCalls WithCalls.calls
        (httpOf limits history) (exchanges dialed)) ∧
      ∀ (node : Nat) (threads : List Expr) (σ : state),
        system.nodes[node]? = some (threads, σ) →
        ∀ thread ∈ threads,
          RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  (CallsServer.http1 initial step procedure limits).adequacy_service program store Stores stores
    proof execution

/-- `App.adequacy_service`, for a program that calls `ServeAll`: each client may speak HTTP/1.1 or
HTTP/2, the program is proved with the invariant that `ServeAll` keeps, and the HTTP history is
`historyOf`. -/
theorem App.adequacy_service_all (initial : State)
    (step : State → Action → Result → State → Prop)
    (procedure : Request → Procedure (CallAction Action) (CallResult Result))
    (limits : Limits) (program : Expr) (store : KvStore)
    (Stores : KvStore → State → Prop) (stores : Stores store initial)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : CallNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInvAll limits
          (Contract.ofApp (App.withCalls initial step procedure) names.app).onWire -∗
        (App.withCalls initial step procedure).isApp names.app -∗
        callsInv State names -∗
        ownInDatabase initial step procedure names Stores -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {dialed : List DialEvent} {system : DistCfg}
    (execution : ServiceExecution program store history dialed system) :
    (Wf (historyOf limits H2.hpack history) ∧
      (App.withCalls initial step procedure).ProducesWithCalls WithCalls.calls
        (historyOf limits H2.hpack history) (exchanges dialed)) ∧
      ∀ (node : Nat) (threads : List Expr) (σ : state),
        system.nodes[node]? = some (threads, σ) →
        ∀ thread ∈ threads,
          RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  (CallsServer.all initial step procedure limits).adequacy_service program store Stores stores
    proof execution

end adequacy

end Wandler
