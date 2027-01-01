/-
The machine of a service, and its executions.

A service runs as several processes, all with one database, and asks other servers. Here each
process is a node. A node has the network for its clients, the database, the connections that it
opens to other servers, and the computer's clocks. It has its own memory, its own threads and its
own connections. The nodes share the database, and each of the two records is one list for all of
them, in the order in which things happened: the record of the clients' connections, and the record
of the connections that the nodes opened. Any node may crash and start again at any time, while the
others go on.

`ServiceExecution program store history dialed system` says that some nodes can run `program` so,
each from a fresh start, with the database holding `store` at first, until the record of the
clients' connections is `history`, that of the connections that the nodes opened is `dialed`, and
the nodes are at `system`. It is defined by the operational semantics alone, that of Perennial for
several nodes (`DistCrashNsteps`, Perennial/GooseLang/DistLang.lean). It is `DbNodesExecution`
(`Wandler/Kv/Nodes.lean`) for a machine that also has `tcp.Dial` and the clocks.

The machine is made of extensions that exist: `tcpExt`, `kvExt`, `dialExt`, and Perennial's
`clockExt` and `reflectExt`. Nothing is added to what is trusted of each.
-/
module

public import Perennial.GooseLang.DistAdequacy
public import Perennial.GooseLang.Ext.Clock.CrashInterp
public import Perennial.GooseLang.Ext.Reflect.CrashInterp
public import Wandler.App.Adequacy
public import Wandler.Dial.Specs
public import Wandler.Kv.Specs

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-! ## The machine -/

@[reducible] def serviceExts : GooseExts := ⟨[tcpExt, kvExt, dialExt, clockExt, reflectExt]⟩

attribute [local instance] serviceExts

@[reducible] def serviceExtsSemantics : GooseSemantics :=
  ⟨(tcp_semantics, (kv_semantics, (dial_semantics, (clock_semantics, (reflect_semantics, ⟨⟩)))))⟩

@[reducible] def serviceExtsInterp : GooseInterp :=
  ⟨(tcp_interp, (kv_interp, (dial_interp, (clock_interp, (reflect_interp, ⟨⟩)))))⟩

attribute [local instance] serviceExtsSemantics serviceExtsInterp

theorem serviceExts_hasTcp : HasExt tcpExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

theorem serviceExts_hasKv : HasExt kvExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

theorem serviceExts_hasDial : HasExt dialExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

theorem serviceExts_hasClock : HasExt clockExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

theorem serviceExts_hasReflect : HasExt reflectExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

attribute [local instance] serviceExts_hasTcp serviceExts_hasKv serviceExts_hasDial
  serviceExts_hasClock serviceExts_hasReflect

/-- What a crash of a node does to each part of the machine: the node is in its next run, no
transaction is open, and its clock starts again. The two records and the database stay. -/
@[reducible] def serviceExtsCrashInterp : GooseCrashInterp :=
  ⟨(tcp_crash_interp, (kv_crash_interp, (dial_crash_interp, (clock_crash_interp,
    (reflect_crash_interp, ⟨⟩)))))⟩

attribute [local instance] serviceExtsCrashInterp

instance serviceGpreS : GooseGpreS serverGF where
  goose_preG_iris := ⟨⟨⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩⟩, ⟨⟨4, rfl⟩⟩⟩
  goose_preG_heap := ⟨⟨5, rfl⟩⟩
  goose_preG_proph := ⟨⟨⟨6, rfl⟩⟩⟩
  goosePreGExts := (allGOfSlot 0 rfl, (allGOfSlot 0 rfl, (allGOfSlot 0 rfl, (allGOfSlot 0 rfl,
    ((), PUnit.unit)))))
  goose_preG_go_state := ⟨@GhostVarG.mk _ _ ⟨7, rfl⟩⟩
  goosePreGAllG := allGOfSlot 0 rfl

/-! ## Executions -/

/-- A fresh start of the node `node`: one thread, no package initialized, and the models of the
network and of the connections that the node opens name the runs of this node by `node`, so that two
nodes never give one name to two connections. The names are in the models only: this asks nothing of
a real process. The heap may hold anything, and the clocks may show anything. -/
structure ServiceNodeStart [lctx : GoLocalContext] (node : Nat) (σ : state) : Prop where
  goLctx : σ.goState.goLctx = lctx
  threads : σ.threads = 1
  packageState : σ.goState.packageState = ∅
  name : (extLocal tcpExt σ.world).node = node
  dialName : (extLocal dialExt σ.world).node = node

/-- What the nodes share when they start, with the database holding `store`: nothing was received
or sent, no transaction is in doubt, and no node has opened a connection. -/
structure ServiceSharedStart (store : KvStore) (g : GlobalState) : Prop where
  history : extGlobal tcpExt g.globalWorld = []
  database : extGlobal kvExt g.globalWorld = { store := store }
  dialed : extGlobal dialExt g.globalWorld = []

/-- Some nodes can run `program`, each from a fresh start, all with one database, which holds
`store` at first, until the record of the clients' connections of all of them is `history`, the
record of the connections that they opened is `dialed`, and they are at `system`: for each node its
threads and its own state, and the state that they share. A step is a step of one thread of one
node. At any time a node may crash and start again: its threads end, and it runs `program` again.
The other nodes, the two records and the database stay. No node need have ended. -/
def ServiceExecution [GoGlobalContext] [GoLocalContext] (program : Expr) (store : KvStore)
    (history : List NetEvent) (dialed : List DialEvent) (system : DistCfg) : Prop :=
  ∃ (starts : List state) (g : GlobalState) (steps : Nat) (observations : List Observation),
    (∀ (node : Nat) (σ : state), starts[node]? = some σ → ServiceNodeStart node σ) ∧
    ServiceSharedStart store g ∧
    DistCrashNsteps (starts.map fun _ => program) steps
      (distInit (starts.map fun σ => (program, σ)) g) observations system ∧
    extGlobal tcpExt system.global.globalWorld = history ∧
    extGlobal dialExt system.global.globalWorld = dialed

/-- Such executions exist: any number of nodes can start, with any database. -/
example [GoGlobalContext] [lctx : GoLocalContext] (program : Expr) (store : KvStore)
    (count : Nat) :
    ∃ system : DistCfg, ServiceExecution program store [] [] system ∧
      system.nodes.length = count := by
  let first (node : Nat) : state :=
    { heap := ∅, goState := ⟨lctx, ∅⟩,
      world := (⟨node, 0⟩, (∅, (⟨node, 0⟩, (default, (default, ⟨⟩))))), threads := 1 }
  let g : GlobalState :=
    { globalWorld := ([], ({ store := store }, ([], (default, (default, ⟨⟩))))),
      usedProphId := ∅ }
  refine ⟨distInit (((List.range count).map first).map fun σ => (program, σ)) g,
    ⟨(List.range count).map first, g, 0, [], ?_, ⟨rfl, rfl, rfl⟩, .refl _, rfl, rfl⟩,
    by simp [distInit]⟩
  intro node σ h
  simp only [List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨i, hi, rfl⟩ := h
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  exact ⟨rfl, rfl, rfl, List.getElem_range _, List.getElem_range _⟩

/-! ## The shared state, as ghost state -/

/-- What the start gives the nodes together: the two records, and what the database holds. -/
theorem serviceStart {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF]
    (g : ExtsGlobalState exts) :
    extsGlobalStart (GF := GF) g ⊢
      tcpHalf (extGlobalGS tcpExt) (extGlobal tcpExt g) ∗
      kvHalf (extGlobalGS kvExt) (extGlobal kvExt g) ∗
      dialHalf (extGlobalGS dialExt) (extGlobal dialExt g) := by
  show iprop(tcpHalf (extGlobalGS tcpExt) (extGlobal tcpExt g) ∗
    (kvHalf (extGlobalGS kvExt) (extGlobal kvExt g) ∗
      (dialHalf (extGlobalGS dialExt) (extGlobal dialExt g) ∗ (True ∗ (True ∗ emp))))) ⊢ _
  iintro ⟨Hh, Hs, Hd, -⟩
  iframe Hh Hs Hd

/-- The two records, from the interpretation of the shared state. -/
theorem serviceRecords_of_ctx {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF]
    (g : ExtsGlobalState exts) :
    extsGlobalCtx (GF := GF) g ⊢
      tcpHalf (extGlobalGS tcpExt) (extGlobal tcpExt g) ∗
      dialHalf (extGlobalGS dialExt) (extGlobal dialExt g) := by
  show iprop(tcpHalf (extGlobalGS tcpExt) (extGlobal tcpExt g) ∗
    (kvHalf (extGlobalGS kvExt) (extGlobal kvExt g) ∗
      (dialHalf (extGlobalGS dialExt) (extGlobal dialExt g) ∗ _))) ⊢ _
  iintro ⟨Hh, -, Hd, -⟩
  iframe Hh Hd

end Wandler
