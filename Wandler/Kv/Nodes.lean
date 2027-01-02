/-
From proofs in Iris to runs of several servers that use one database.

A service often runs as several processes, all with one database, behind a load balancer that gives
each connection to one of them. Here each process is a node. A node has its own memory, its own
threads and its own connections. The nodes share the database, and the network's record is one
list for all of them, in the order in which things happened. Any node may crash and start again at
any time, while the others go on.

`DbNodesExecution program store history system` says that some nodes can run `program` so, each
from a fresh start, with the database holding `store` at first, until the network's record is
`history` and the nodes are at `system`. It is defined by the operational semantics alone, that of
Perennial for several nodes (`DistCrashNsteps`, Perennial/GooseLang/DistLang.lean).

`App.adequacy_database_nodes` is `App.adequacy_database_crash` (`Wandler/Kv/Adequacy.lean`) for
these executions. It asks the same of the program: a proof from the invariants of the framework, of
the application and of the database, which hold for every node and every run. The HTTP history of
all the nodes together is then what clients see of one history that the model produces. So the
nodes together are one server of the model: what a client did at one node holds at the others.
-/
module

public import Wandler.App.NodesInvariance
public import Wandler.Kv.Adequacy

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

attribute [local instance] dbExts dbExtsSemantics dbExtsInterp dbExts_hasTcp dbExts_hasKv
  dbExtsCrashInterp

/-- A fresh start of the node `node`: one thread, no package initialized, and the model of the
network names the runs of this node by `node`, so that two nodes never give one name to two
connections. The name is in the model only: this asks nothing of a real process. The heap may hold
anything. -/
structure NodeFreshStart [lctx : GoLocalContext] (node : Nat) (σ : state) : Prop where
  goLctx : σ.goState.goLctx = lctx
  threads : σ.threads = 1
  packageState : σ.goState.packageState = ∅
  name : (extLocal tcpExt σ.world).node = node

/-- What the nodes share when they start, with the database holding `store`: nothing was received
or sent, and no transaction is in doubt. -/
structure SharedFreshStart (store : KvStore) (g : GlobalState) : Prop where
  history : extGlobal tcpExt g.globalWorld = []
  database : extGlobal kvExt g.globalWorld = { store := store }

/-- Some nodes can run `program`, each from a fresh start, all with one database, which holds
`store` at first, until the network's record of all of them is `history` and they are at `system`:
for each node its threads and its own state, and the state that they share. A step is a step of
one thread of one node. At any time a node may crash and start again: its threads end, and it
runs `program` again. The other nodes, the record of the network and the database stay. No node
need have ended. -/
def DbNodesExecution [GoGlobalContext] [GoLocalContext] (program : Expr) (store : KvStore)
    (history : List NetEvent) (system : DistCfg) : Prop :=
  ∃ (starts : List state) (g : GlobalState) (steps : Nat) (observations : List Observation),
    (∀ (node : Nat) (σ : state), starts[node]? = some σ → NodeFreshStart node σ) ∧
    SharedFreshStart store g ∧
    DistCrashNsteps (starts.map fun _ => program) steps
      (distInit (starts.map fun σ => (program, σ)) g) observations system ∧
    extGlobal tcpExt system.global.globalWorld = history

/-- Such executions exist: any number of nodes can start, with any database. -/
example [GoGlobalContext] [lctx : GoLocalContext] (program : Expr) (store : KvStore)
    (count : Nat) :
    ∃ system : DistCfg, DbNodesExecution program store [] system ∧
      system.nodes.length = count := by
  let first (node : Nat) : state :=
    { heap := ∅, goState := ⟨lctx, ∅⟩, world := (⟨node, 0⟩, (⟨∅, ∅⟩, (default, (default, (default, ⟨⟩))))),
      threads := 1 }
  let g : GlobalState :=
    { globalWorld := ([], ({ store := store }, (default, (default, (default, ⟨⟩))))), usedProphId := ∅ }
  refine ⟨distInit (((List.range count).map first).map fun σ => (program, σ)) g,
    ⟨(List.range count).map first, g, 0, [], ?_, ⟨rfl, rfl⟩, .refl _, rfl⟩, by simp [distInit]⟩
  intro node σ h
  simp only [List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨i, hi, rfl⟩ := h
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  exact ⟨rfl, rfl, rfl, List.getElem_range _⟩

section adequacy
variable [GoGlobalContext] [lctx : GoLocalContext]

/- Under the global ghost state alone, the invariants of the fancy updates are its own. -/
set_option warn.classDefReducibility false in
attribute [local instance] GooseGlobalGS.gooseInvGS

omit lctx in
/-- What the nodes share: the invariants, from the empty record and the database, and how to read
the theorem's conclusion off any later state. The invariants are stated with a local ghost state,
on which they do not depend (`HttpServer.invariants_next`). -/
theorem HttpServer.invariants_alloc {A : App} [Pos.Countable A.State] [Pos.Countable A.Result]
    (server : HttpServer serverGF A) (store : KvStore) (Stores : KvStore → A.State → Prop)
    (stores : Stores store A.initial) (g : GlobalState) (shared : SharedFreshStart store g)
    [G : GooseGlobalGS .hasLC serverGF] :
    ⊢@{IProp serverGF} extsGlobalStart (GF := serverGF) g.globalWorld ={⊤}=∗
      (∃ (names : AppNames) (L : GooseLocalGS serverGF),
        □ server.invariants Stores names L) ∗
      (∀ w, extsGlobalCtx (GF := serverGF) w ={⊤,∅}=∗
        ⌜(Wf (server.history (extGlobal tcpExt w)) ∧
          A.ProducesOnWire (server.history (extGlobal tcpExt w))) ∧
          server.Parts (extGlobal tcpExt w)⌝) := by
  iintro Hg
  -- a local ghost state, only to state the invariants with
  imod goose_local_init (G := G) 2 (by omega) default g ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    with ⟨%L, -⟩
  letI hG : HeapGS .hasLC serverGF := ⟨G, L⟩
  icases dbStart g.globalWorld $$ Hg with ⟨Hh, Hs⟩
  rw [shared.history, shared.database]
  imod A.start with ⟨%names, Hstate, #Happ, Hinv⟩
  imod server.start names $$ Hh Hinv with #Hhttp
  imod A.inDatabase_alloc names Stores store stores $$ Hs Hstate with #Hdb
  imodintro
  isplitr
  · iexists names, L
    imodintro
    iapply (server.invariants_iff Stores names).mpr
    iframe #
  · iintro %w Hw
    ihave Hw := tcpHalf_of_ctx w $$ Hw
    iapply server.good names $$ Hhttp Happ Hw

/-- `App.adequacy_database_nodes`, for any kind of server. -/
theorem HttpServer.adequacy_database_nodes {A : App} [Pos.Countable A.State]
    [Pos.Countable A.Result] (server : HttpServer serverGF A) (program : Expr) (store : KvStore)
    (Stores : KvStore → A.State → Prop) (stores : Stores store A.initial)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} server.invariant names -∗
        A.isApp names -∗
        A.inDatabase names Stores -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {system : DistCfg}
    (execution : DbNodesExecution program store history system) :
    ((Wf (server.history history) ∧ A.ProducesOnWire (server.history history)) ∧
        server.Parts history) ∧
      ∀ (node : Nat) (threads : List Expr) (σ : state),
        system.nodes[node]? = some (threads, σ) →
        ∀ thread ∈ threads,
          RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread := by
  obtain ⟨starts, g, n, κs, fresh, shared, steps, rfl⟩ := execution
  -- the nodes, as Perennial lists them: the program and the first state of each
  let nodes : List (Expr × state) := starts.map fun σ => (program, σ)
  have programs : nodes.map Prod.fst = starts.map fun _ => program := by
    simp [nodes, List.map_map]
  rw [← programs] at steps
  have node_start : ∀ (i : Nat) (e : Expr) (σ : state), nodes[i]? = some (e, σ) →
      e = program ∧ NodeFreshStart i σ := by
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
  have initLocal : ∀ node, node ∈ nodes → extsInitP node.2.world g.globalWorld :=
    fun _ _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  -- the first run of every node: the invariants, which all nodes share
  have first [G : GooseGlobalGS .hasLC serverGF] (names : AppNames)
      (L : GooseLocalGS serverGF) :
      □ server.invariants Stores names L ⊢
        [∗list] _i ↦ node ∈ nodes, nodeStart (n + 2) node.2 (server.restart Stores) := by
    refine BigSepL.bigSepL_intro fun i node hi => ?_
    unfold nodeStart HttpServer.restart
    iintro #Hinvs %L' _ _ - Hgs
    imodintro
    rw [(node_start i node.1 node.2 hi).2.packageState]
    iframe Hgs
    iexists names
    iapply server.invariants_next Stores names L L' $$ Hinvs
  refine ⟨?_, ?_⟩
  · refine goose_dist_crash_invariance (GF := serverGF) (n + 1) (n + 2) nodes g
      (fun w => (Wf (server.history (extGlobal tcpExt w)) ∧
        A.ProducesOnWire (server.history (extGlobal tcpExt w))) ∧
        server.Parts (extGlobal tcpExt w))
      ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ initLocal (fun {_} _ => server.restart Stores) ?_ ?_ n κs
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
      ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ initLocal (fun {_} _ => server.restart Stores) ?_ ?_ n κs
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

/-- If the state of the application `A` is in the database, and `program` is proved with the
invariants of the framework, of `A` and of the database, then in each execution of `program` on
several nodes with that database, with crashes, the HTTP history of all the nodes and all their
runs together is what clients see of a history that `A` produces, no thread of any node has
panicked, and none is stuck. -/
theorem App.adequacy_database_nodes (A : App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (limits : Limits) (program : Expr) (store : KvStore)
    (Stores : KvStore → A.State → Prop) (stores : Stores store A.initial)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInv limits (Contract.ofApp A names).toOrdered.onWire -∗
        A.isApp names -∗
        A.inDatabase names Stores -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {system : DistCfg}
    (execution : DbNodesExecution program store history system) :
    (Wf (httpOf limits history) ∧ A.ProducesOnWire (httpOf limits history)) ∧
      ∀ (node : Nat) (threads : List Expr) (σ : state),
        system.nodes[node]? = some (threads, σ) →
        ∀ thread ∈ threads,
          RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  have all := (HttpServer.http1 A limits).adequacy_database_nodes program store Stores stores
    proof execution
  ⟨all.1.1, all.2⟩

/-- `App.adequacy_database_nodes`, for the parts of responses. Whatever a client has of a response,
also of one that the crash of a node cut off, is the beginning of a response that `A` could have
given when the last of it left. -/
theorem App.adequacy_database_nodes_parts (A : App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (limits : Limits) (program : Expr) (store : KvStore)
    (Stores : KvStore → A.State → Prop) (stores : Stores store A.initial)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInv limits (Contract.ofApp A names).toOrdered.onWire -∗
        A.isApp names -∗
        A.inDatabase names Stores -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {system : DistCfg}
    (execution : DbNodesExecution program store history system) :
    PartsFit A.ProducesOnWire (streamOf limits history) :=
  ((HttpServer.http1 A limits).adequacy_database_nodes program store Stores stores
    proof execution).1.2

end adequacy

end Wandler
