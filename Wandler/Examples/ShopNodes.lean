/-
Every execution of the shop, on several nodes that may run different versions of the program.

The theorems are about any number of processes, the nodes, which use one database, and each of which
may crash and start again at any time (`ServiceExecutionOf`, Wandler/Service/Machine.lean). They do
not mention Iris. `Version provider lifetime program settings` says which nodes there may be: each
runs `cmd/shop` or its first version, `cmd/shopv1`, with settings that name the payment provider
`provider` and let a session last for `lifetime` seconds. The nodes may differ in all other settings,
such as the address that they listen on.

So these executions include the update of the shop one process at a time. Somebody stops a process
of the old version and starts one of the new version, while the others go on. In an execution, the
process that was stopped is a node that takes no more steps, and the new process is another node.

`history` is the record of the clients' connections of all the nodes and all their runs together,
and `dialed` that of the connections that they opened themselves:

* `nodes_correct`: the HTTP history is well-formed and in the order of HTTP/1.1, and there is one
  run of the model (`Wandler/Examples/Shop.lean`) that has this history and made the calls which the
  network carried. The model is that of one server, and it knows nothing of versions. Its run may
  have jobs, which go on with orders that wait for the provider, next to the requests.
* `nodes_may_differ`: among these executions are some whose nodes run different versions and listen
  on different addresses.
* `nodes_safe`: no thread of any node panics or gets stuck.
* `nodes_serve`: the theorems about the model in `Wandler/Examples/ShopHistory.lean` apply to what
  clients of the nodes see, if the database has no sessions and no orders at first.

What this means for the clients of the shop is in `Wandler/Examples/ShopGuarantees.lean`.

Why the versions may be mixed: both are proved to do what one model says, with the same invariants
of the database and the network (`Version.implements`). `versions_serve` says that this is all that
is needed, for any set of versions. A later version can be added so, by a proof about it alone.
Only `cmd/shop` starts jobs. They go on with the orders of all nodes, since a node that runs
`cmd/shopv1` too writes the orders that wait into the table `unsettled` (`Shop.Stores.listed`).

In these executions both versions use the same code of the libraries (`examples/shop`, `wandler`
and the packages below it). A function has one definition here, so they say nothing about an update
that changes a library. An example is a program that was built before `examples/shop` had the table
`unsettled`: the jobs do not find the orders that it places.
-/
module

public import Wandler.Service.JobsAdequacy
public import Wandler.Examples.ShopHistory
public import Wandler.Examples.ShopServer
public import Wandler.Examples.ShopV1Server

@[expose] public section

noncomputable section

namespace Wandler.Shop

open Perennial

/-- The database has no sessions and no orders: it is that of a new shop. -/
structure OnlyUsers (store : KvStore) : Prop where
  noSessions (digest : Digest) : store !! (ascii "sessions", digest) = none
  noAmounts (tenant : TenantName) (key : OrderKey) :
    store !! (ascii "amounts/" ++ tenant, key) = none
  noStates (tenant : TenantName) (key : OrderKey) :
    store !! (ascii "states/" ++ tenant, key) = none

end Wandler.Shop

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.shop

section executions
attribute [local instance] serviceExts serviceExtsSemantics serviceExtsInterp serviceExts_hasTcp
  serviceExts_hasKv serviceExts_hasDial serviceExts_hasClock serviceExts_hasReflect
  serviceExts_hasSettings serviceExts_hasSecret serviceExtsCrashInterp

variable [GoGlobalContext] [lctx : GoLocalContext]

/-! ## The nodes -/

/-- A node of the shop runs `program` with `settings`. The program is `cmd/shop` or its first
version, `cmd/shopv1`, and with these settings it asks the payment provider `provider`, which is an
address and a key, and lets a session last for `lifetime` seconds. Nothing is said of the other
settings, such as `listen`. -/
inductive Version (provider : Shop.Provider) (lifetime : Shop.Seconds) :
    (program : Expr) → (settings : Settings) → Prop
  | current {settings : Settings} : providerOf settings = provider → lifetimeOf settings = lifetime →
      Version provider lifetime program settings
  | first {settings : Settings} : shopv1.provider = provider → shopv1.lifetime = lifetime →
      Version provider lifetime shopv1.program settings

/-- Some nodes of the shop can run so, all with one database, which holds `store` at first, and with
the payment provider `provider` and sessions that last for `lifetime` seconds. Each runs one of
the versions, and each may crash and start again at any time. Nothing is said of their clocks. -/
def ShopExecution (provider : Shop.Provider) (lifetime : Shop.Seconds) (store : KvStore)
    (history : List NetEvent) (dialed : List DialEvent) (system : DistCfg) : Prop :=
  ServiceExecutionOf (Version provider lifetime) store history dialed system

/-- The executions in which all nodes run `cmd/shop` are among them. -/
theorem ShopExecution.of_current {provider : Shop.Provider} {lifetime : Shop.Seconds} {store : KvStore}
    {history : List NetEvent} {dialed : List DialEvent} {system : DistCfg}
    (execution : ServiceExecution program
      (fun settings => providerOf settings = provider ∧ lifetimeOf settings = lifetime)
      store history dialed system) :
    ShopExecution provider lifetime store history dialed system := by
  obtain ⟨starts, g, steps, observations, nodes, rest⟩ := execution
  refine ⟨starts, g, steps, observations, fun node other σ here => ?_, rest⟩
  obtain ⟨⟨rfl, same⟩, start⟩ := nodes node other σ here
  exact ⟨.current same.1 same.2, start⟩

/-- Any such nodes can start together, with any database: `nodes` has the program and the settings
of each. -/
theorem nodes_start {provider : Shop.Provider} {lifetime : Shop.Seconds} (store : KvStore)
    (nodes : List (Expr × Settings))
    (versions : ∀ node ∈ nodes, Version provider lifetime node.1 node.2) :
    ∃ system : DistCfg, ShopExecution provider lifetime store [] [] system ∧
      system.nodes.map (fun node => (node.1, extLocal settingsExt node.2.world)) =
        nodes.map fun node => ([node.1], node.2) := by
  let first (number : Nat) (settings : Settings) : state :=
    { heap := ∅, goState := ⟨lctx, ∅⟩,
      world := (⟨number, 0⟩, (⟨∅, ∅⟩, (⟨number, 0⟩, (default, (default, (settings, (default, ⟨⟩))))))),
      threads := 1 }
  let g : GlobalState :=
    { globalWorld := ([], ({ store := store }, ([], (default, (default, ((), (default, ⟨⟩))))))),
      usedProphId := ∅ }
  let starts := nodes.mapIdx fun number node => (node.1, first number node.2)
  refine ⟨distInit starts g, ⟨starts, g, 0, [], ?_, ⟨rfl, rfl, rfl⟩, .refl _, rfl, rfl⟩, ?_⟩
  · intro number program σ here
    simp only [starts, List.getElem?_mapIdx, Option.map_eq_some_iff, Prod.mk.injEq] at here
    obtain ⟨node, found, rfl, rfl⟩ := here
    exact ⟨versions node (List.mem_of_getElem? found), rfl, rfl, rfl, rfl, rfl⟩
  · apply List.ext_getElem?
    intro number
    simp only [distInit, starts, List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
    rfl

/-- The settings of a node that is told where to listen, and nothing else. -/
def listenOn (address : Bytes) : Settings := fun name => if name = go!"listen" then address else []

/-- Two nodes may run different versions and listen on different addresses. So all that is said of
the executions of the shop is said of such nodes, too. -/
theorem nodes_may_differ (store : KvStore) (address address' : Bytes) :
    ∃ system : DistCfg, ShopExecution shopv1.provider 43200 store [] [] system ∧
      system.nodes.map (fun node => (node.1, extLocal settingsExt node.2.world)) =
        [([shopv1.program], listenOn address), ([program], listenOn address')] :=
  nodes_start store [(shopv1.program, listenOn address), (program, listenOn address')] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨.first rfl rfl, .current (by simp [providerOf, listenOn, shopv1.provider])
      (by simp [lifetimeOf, listenOn])⟩)

/-! ## What is proved of a version -/

/-- `program`, started with `settings`, is proved to do what the model of the shop says, with the
payment provider `provider` and sessions that last for `lifetime` seconds. The proof uses only
what all nodes share, whatever programs they run: the connections of clients are served as the model
says (`httpInv`, `isApp`), connections to others are opened for calls of the model, of its requests
and of its jobs (`callsMade`), and the database holds the state of the model (`inDatabase`). It is
for any users and any state at first. -/
def Implements (provider : Shop.Provider) (lifetime : Shop.Seconds) (program : Expr)
    (settings : Settings) : Prop :=
  ∀ users : Shop.Settings, users.lifetime = lifetime →
    ∀ (initial : Shop.State) [hG : HeapGS .hasLC serverGF] (names : JobNames),
    hG.goose_localGS.goose_go_local_context = lctx → nodeSettings serverGF = settings →
    ⊢@{IProp serverGF} httpInv Limits.default
        (Contract.ofApp (Shop.app users provider initial) names.calls.app).toOrdered.onWire -∗
      (Shop.app users provider initial).isApp names.calls.app -∗ examples.shop.callsMade names -∗
      examples.shop.inDatabase users provider initial names -∗ ownGoState ∅ -∗
      WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }}

/-- Both versions are proved for the same model. -/
theorem Version.implements [go.Semantics] [shop.Assumptions] [shopv1.Assumptions] {provider : Shop.Provider}
    {lifetime : Shop.Seconds} {program : Expr} {settings : Settings}
    (version : Version provider lifetime program settings) :
    Implements provider lifetime program settings := by
  intro users sameLifetime initial hG names sameContext sameSettings
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  cases version with
  | current asks lasts =>
    exact wp_program users provider initial names (by rw [sameSettings]; exact asks)
      (by rw [sameSettings, sameLifetime]; exact lasts)
  | first same lasts =>
    subst same; exact shopv1.wp_program users initial names (lasts.trans sameLifetime.symm)

/-! ## Every execution -/

section any
variable {provider : Shop.Provider} {lifetime : Shop.Seconds} {versions : Expr → Settings → Prop}
  {users : Shop.Settings} {initial : Shop.State} {store : KvStore} {history : List NetEvent}
  {dialed : List DialEvent} {system : DistCfg}

/-- What follows from the proofs of the versions, for any users and any state at first: one run of
the model has what clients of all the nodes see, and no thread panics or gets stuck. -/
theorem versions_adequate
    (proved : ∀ (program : Expr) (settings : Settings), versions program settings →
      Implements provider users.lifetime program settings)
    (stores : Shop.Stores users store initial)
    (execution : ServiceExecutionOf versions store history dialed system) :
    (Wf (httpOf Limits.default history) ∧
      (Shop.app users provider initial).ProducesWithCalls WithCalls.calls
        (httpOf Limits.default history) (exchanges dialed)) ∧
      ∀ (node : Nat) (threads : List Expr) (σ : state),
        system.nodes[node]? = some (threads, σ) →
        ∀ thread ∈ threads,
          RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  App.adequacy_service_jobs_database_of initial (Shop.Step users)
    (routedProcedure (Shop.routes provider)) (Shop.jobProcedure provider) Limits.default versions
    store (Shop.Stores users) stores
    (fun program {_} names sameContext version =>
      proved program _ version users rfl initial names sameContext rfl) execution

/-- The nodes of a service may run any programs, `versions`, if each is proved for the same model
(`Implements`): then there is one run of the model that has what clients of all of them see. This
is all that the theorems of `Wandler/Examples/ShopGuarantees.lean` use. -/
theorem versions_serve
    (proved : ∀ (program : Expr) (settings : Settings), versions program settings →
      Implements provider lifetime program settings)
    (new : Shop.OnlyUsers store)
    (execution : ServiceExecutionOf versions store history dialed system) :
    Shop.Serves (Shop.settingsOf store lifetime) provider (httpOf Limits.default history)
      (exchanges dialed) :=
  (versions_adequate proved
    (Shop.stores_start store lifetime new.noSessions new.noAmounts new.noStates) execution).1

end any

variable [go.Semantics] [shop.Assumptions] [shopv1.Assumptions] {provider : Shop.Provider}
  {lifetime : Shop.Seconds} {store : KvStore} {history : List NetEvent} {dialed : List DialEvent}
  {system : DistCfg}

/-- What clients see of all the nodes together is what the framework promises to every application
(`Wf`), the order of HTTP/1.1 (`InOrder`) and what the model of the shop allows, in a run whose
calls are the connections that the nodes opened (`App.ProducesWithCalls`). The run starts with the
sessions and the orders that the database holds when the nodes first start (`Shop.Stores`). -/
theorem nodes_correct {users : Shop.Settings} {initial : Shop.State}
    (stores : Shop.Stores users store initial)
    (execution : ShopExecution provider users.lifetime store history dialed system) :
    Wf (httpOf Limits.default history) ∧ InOrder (httpOf Limits.default history) ∧
      (Shop.app users provider initial).ProducesWithCalls WithCalls.calls
        (httpOf Limits.default history) (exchanges dialed) :=
  have correct := (versions_adequate (fun _ _ => Version.implements) stores execution).1
  ⟨correct.1, inOrder_httpOf Limits.default history, correct.2⟩

/-- No thread of any node has panicked, and none is stuck. -/
theorem nodes_safe {users : Shop.Settings} {initial : Shop.State}
    (stores : Shop.Stores users store initial)
    (execution : ShopExecution provider users.lifetime store history dialed system)
    {node : Nat} {threads : List Expr} {σ : state}
    (at_node : system.nodes[node]? = some (threads, σ)) :
    ∀ thread ∈ threads, RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  (versions_adequate (fun _ _ => Version.implements) stores execution).2 node threads σ at_node

/-- If the shop is new, the theorems of `Wandler/Examples/ShopHistory.lean` hold of what clients see
and what goes over the connections to the provider. The passwords and the tenants are those in the
database. -/
theorem nodes_serve (new : Shop.OnlyUsers store)
    (execution : ShopExecution provider lifetime store history dialed system) :
    Shop.Serves (Shop.settingsOf store lifetime) provider (httpOf Limits.default history)
      (exchanges dialed) :=
  versions_serve (fun _ _ => Version.implements) new execution

end executions

end github_com.iasakura.wandler.cmd.shop

end Perennial
