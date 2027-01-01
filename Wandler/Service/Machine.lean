/-
The machine of a service, and its executions.

A service runs as several processes, all with one database, and asks other servers. Here each
process is a node. A node has the network for its clients, the database, the connections that it
opens to other servers, the computer's clocks, the settings that it was started with, and the
function that says whether a password is right. It has its own memory, its own threads and its own
connections. The nodes share the database, and each of
the two records is one list for all of them, in the order in which things happened: the record of
the clients' connections, and the record of the connections that the nodes opened. Any node may
crash and start again at any time, while the others go on.

A node runs one program with one table of settings, also when it starts again after a crash. The
nodes of an execution need not run the same program, nor have the same settings:
`ServiceExecutionOf allowed store history dialed system` says that some nodes can run so, each
with a program and settings that `allowed` holds of, each from a fresh start, with the database
holding `store` at first, until the record of the clients' connections is `history`, that of the
connections that the nodes opened is `dialed`, and the nodes are at `system`. It is defined by the
operational semantics alone, that of Perennial for several nodes (`DistCrashNsteps`,
Perennial/GooseLang/DistLang.lean). `ServiceExecution program configured …` is the case of one
program, with settings of which `configured` holds.

A process that is started again with another program or with other settings is another node in
these executions, and the node that it was takes no more steps. This loses nothing: a crash keeps
nothing of a node but its settings and the names of its runs in the models, so that for the other
nodes, the database and the two records, a node that starts again and a new node are the same. So
these executions include the update of a service one process at a time, where processes of the old
and the new program serve together, and a restart with changed settings.

The machine is made of extensions that exist: `tcpExt`, `kvExt`, `dialExt`, `settingsExt`, `secretExt`, and
Perennial's `clockExt` and `reflectExt`. Nothing is added to what is trusted of each.
-/
module

public import Perennial.GooseLang.DistAdequacy
public import Perennial.GooseLang.Ext.Clock.CrashInterp
public import Perennial.GooseLang.Ext.Reflect.CrashInterp
public import Wandler.App.Adequacy
public import Wandler.Dial.Specs
public import Wandler.Kv.Specs
public import Wandler.Secret.Specs
public import Wandler.Settings.Specs

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-! ## The machine -/

@[reducible] def serviceExts : GooseExts :=
  ⟨[tcpExt, kvExt, dialExt, clockExt, reflectExt, settingsExt, secretExt]⟩

attribute [local instance] serviceExts

@[reducible] def serviceExtsSemantics : GooseSemantics :=
  ⟨(tcp_semantics, (kv_semantics, (dial_semantics, (clock_semantics, (reflect_semantics,
    (settings_semantics, (secret_semantics, ⟨⟩)))))))⟩

@[reducible] def serviceExtsInterp : GooseInterp :=
  ⟨(tcp_interp, (kv_interp, (dial_interp, (clock_interp, (reflect_interp,
    (settings_interp, (secret_interp, ⟨⟩)))))))⟩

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

theorem serviceExts_hasSettings : HasExt settingsExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

theorem serviceExts_hasSecret : HasExt secretExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

attribute [local instance] serviceExts_hasTcp serviceExts_hasKv serviceExts_hasDial
  serviceExts_hasClock serviceExts_hasReflect serviceExts_hasSettings serviceExts_hasSecret

/-- What a crash of a node does to each part of the machine: the node is in its next run, no
transaction is open, and its clock starts again. The two records, the database and the settings of
the node stay. -/
@[reducible] def serviceExtsCrashInterp : GooseCrashInterp :=
  ⟨(tcp_crash_interp, (kv_crash_interp, (dial_crash_interp, (clock_crash_interp,
    (reflect_crash_interp, (settings_crash_interp, (secret_crash_interp, ⟨⟩)))))))⟩

attribute [local instance] serviceExtsCrashInterp

instance serviceGpreS : GooseGpreS serverGF where
  goose_preG_iris := ⟨⟨⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩⟩, ⟨⟨4, rfl⟩⟩⟩
  goose_preG_heap := ⟨⟨5, rfl⟩⟩
  goose_preG_proph := ⟨⟨⟨6, rfl⟩⟩⟩
  goosePreGExts := (allGOfSlot 0 rfl, (allGOfSlot 0 rfl, (allGOfSlot 0 rfl, (allGOfSlot 0 rfl,
    ((), ((), ((), PUnit.unit)))))))
  goose_preG_go_state := ⟨@GhostVarG.mk _ _ ⟨7, rfl⟩⟩
  goosePreGAllG := allGOfSlot 0 rfl

/-! ## Executions -/

/-- A fresh start of the node `node`: one thread, no package initialized, and the models of the
network and of the connections that the node opens name the runs of this node by `node`, so that two
nodes never give one name to two connections. The names are in the models only: this asks nothing of
a real process. The heap may hold anything, the clocks may show anything, and the settings may be
any. -/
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

/-- Some nodes can run, each with a program and settings that `allowed` holds of, each from a fresh
start, all with one database, which holds `store` at first, until the record of the clients'
connections of all of them is `history`, the record of the connections that they opened is `dialed`,
and they are at `system`: for each node its threads and its own state, and the state that they
share. `starts` has the program and the first state of each node. A step is a step of one thread of
one node. At any time a node may crash and start again: its threads end, and it runs its program
again, with the same settings. The other nodes, the two records and the database stay. No node need
have ended, or have taken a step. -/
def ServiceExecutionOf [GoGlobalContext] [GoLocalContext] (allowed : Expr → Settings → Prop)
    (store : KvStore) (history : List NetEvent) (dialed : List DialEvent) (system : DistCfg) :
    Prop :=
  ∃ (starts : List (Expr × state)) (g : GlobalState) (steps : Nat)
      (observations : List Observation),
    (∀ (node : Nat) (program : Expr) (σ : state), starts[node]? = some (program, σ) →
      allowed program (extLocal settingsExt σ.world) ∧ ServiceNodeStart node σ) ∧
    ServiceSharedStart store g ∧
    DistCrashNsteps (starts.map Prod.fst) steps (distInit starts g) observations system ∧
    extGlobal tcpExt system.global.globalWorld = history ∧
    extGlobal dialExt system.global.globalWorld = dialed

/-- `ServiceExecutionOf`, where every node runs `program`, with settings of which `configured`
holds. The nodes may differ in the settings that `configured` leaves open. -/
def ServiceExecution [GoGlobalContext] [GoLocalContext] (program : Expr)
    (configured : Settings → Prop) (store : KvStore) (history : List NetEvent)
    (dialed : List DialEvent) (system : DistCfg) : Prop :=
  ServiceExecutionOf (fun other settings => other = program ∧ configured settings)
    store history dialed system

/-- Such executions exist: any number of nodes can start, with any database and any settings. -/
example [GoGlobalContext] [lctx : GoLocalContext] (program : Expr) (settings : Settings)
    (store : KvStore) (count : Nat) :
    ∃ system : DistCfg, ServiceExecution program (· = settings) store [] [] system ∧
      system.nodes.length = count := by
  let first (node : Nat) : state :=
    { heap := ∅, goState := ⟨lctx, ∅⟩,
      world := (⟨node, 0⟩, (⟨∅, ∅⟩, (⟨node, 0⟩, (default, (default, (settings, (default, ⟨⟩))))))),
      threads := 1 }
  let g : GlobalState :=
    { globalWorld := ([], ({ store := store }, ([], (default, (default, ((), (default, ⟨⟩))))))),
      usedProphId := ∅ }
  refine ⟨distInit ((List.range count).map fun node => (program, first node)) g,
    ⟨(List.range count).map fun node => (program, first node), g, 0, [], ?_, ⟨rfl, rfl, rfl⟩,
      .refl _, rfl, rfl⟩,
    by simp [distInit]⟩
  intro node other σ h
  simp only [List.getElem?_map, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨i, hi, rfl, rfl⟩ := h
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  exact ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, List.getElem_range _, List.getElem_range _⟩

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
      (dialHalf (extGlobalGS dialExt) (extGlobal dialExt g) ∗ _))) ⊢ _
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

/-! ## The settings of a node, as what its runs know -/

/-- A run knows the settings that its node started with. -/
theorem serviceSettings_of_start {GF : BundledGFunctors} [GooseGlobalGS .hasLC GF]
    (L : GooseLocalGS GF) (w : ExtsLocalState exts) :
    extsLocalStart (GF := GF) (L := L) w ⊢
      ⌜nodeSettings GF (L := L) = extLocal settingsExt w⌝ := by
  show iprop(_ ∗ (_ ∗ (_ ∗ (_ ∗ (_ ∗
    (⌜nodeSettings GF (L := L) = extLocal settingsExt w⌝ ∗ _)))))) ⊢ _
  iintro ⟨-, -, -, -, -, %known, -⟩
  ipureintro; exact known

/-- The run after a crash has the settings of the run before. -/
theorem serviceSettings_of_crash {GF : BundledGFunctors} [GooseGlobalGS .hasLC GF]
    (L L' : GooseLocalGS GF) :
    extsCrashStart (GF := GF) L L' ⊢
      ⌜nodeSettings GF (L := L') = nodeSettings GF (L := L)⌝ := by
  show iprop(_ ∗ (_ ∗ (_ ∗ (_ ∗ (_ ∗
    (⌜nodeSettings GF (L := L') = nodeSettings GF (L := L)⌝ ∗ _)))))) ⊢ _
  iintro ⟨-, -, -, -, -, %same, -⟩
  ipureintro; exact same

end Wandler
