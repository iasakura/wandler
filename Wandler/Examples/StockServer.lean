/-
The program `cmd/stock/main.go`, which serves the stock application, in which requests and responses
are JSON. The last section has theorems about its executions, which the operational semantics of Go
defines (`Execution`, Wandler/Framework/Adequacy.lean). They do not mention Iris:

* `program_correct`: the HTTP history is well-formed, and the model produces it
  (`Wandler/Examples/Stock.lean`).
* `program_safe`: no thread panics or gets stuck.
* `added_item_is_listed`: an item that the server has confirmed is in every later list.
* `listed_items_were_added`: each item of a list is as a client has described it before.

The last two say what the bodies are by RFC 8259 (`Json.IsText`, Wandler/Json/Meaning.lean), for
clients of all versions of HTTP.
-/
module

public import Wandler.App.ServerAll
public import Wandler.Examples.StockProof
public import Wandler.Proof.Json.Init
public import Wandler.Proof.ServeAll
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.stock

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Wandler.Stock Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.stock

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.stock.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.stock :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.stock :=
  build_get_is_pkg_init_wf

variable (names : AppNames)

/-! ## The program -/

omit [HasExt tcpExt] in
theorem wp_fail (message : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! fail)) (Val #message)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

theorem wp_main :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.stock ∗
        httpInvAll Limits.default (Contract.ofApp stockApp names).onWire ∗
        stockApp.isApp names ∗ stockApp.modelState names stockApp.initial }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hhttp, #Happ, Hstate⟩
  wp_apply wandler.wp_Listen as %l %ok _
  cases ok
  · wp_auto
    wp_apply wp_fail
    iapply HΦ; itrivial
  wp_auto
  wp_apply examples.stock.wp_New names $$ [Hstate] as %s #Hstore
  · iframe # ∗
  wp_apply wandler.wp_ServeAll (Contract.ofApp stockApp names) l
    (interface.mk (go.PointerType examples.stock.Store.ty) #s) _ $$ []
  · rw [limitsOf_zero]
    ihave #Hlog := isLog_nil
    iframe #
    iapply examples.stock.isStore_isHandler names s $$ [] Hstore
    iPkgInit
  iapply HΦ; itrivial

/-! ## The whole program: the packages, then `main` -/

theorem examples_stock_initialize' (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.examples.stock table) :
    {{ ownInitializing table }}
      (App (Val examples.stock.initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.stock }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply json.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Hjson⟩
  wp_apply wandler.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hwandler⟩
  wp_apply sync.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hsync⟩
  iframe Hown
  is_pkg_init_finish

theorem wp_initialize' (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.stock table) :
    {{ ownInitializing table }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.stock }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wandler.tcp.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Htcp⟩
  wp_apply examples_stock_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hstock⟩
  wp_apply wandler.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hwandler⟩
  iframe Hown
  is_pkg_init_finish

/-- What each package has after its initialization. -/
def table (package : GoString) : IProp GF :=
  if package = pkg_id.github_com.iasakura.wandler.cmd.stock then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.stock
  else if package = pkg_id.github_com.iasakura.wandler.examples.stock then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.stock
  else if package = pkg_id.github_com.iasakura.wandler.json then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.json
  else if package = pkg_id.github_com.iasakura.wandler then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler
  else if package = pkg_id.github_com.iasakura.wandler.tcp then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.tcp
  else if package = pkg_id.github_com.iasakura.wandler.hpack then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.hpack
  else if package = pkg_id.github_com.iasakura.wandler.h2 then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.h2
  else if package = pkg_id.sync then isPkgInit (PROP := IProp GF) pkg_id.sync
  else if package = pkg_id.sync.atomic then isPkgInit (PROP := IProp GF) pkg_id.sync.atomic
  else if package = pkg_id.internal.gomodel then
    isPkgInit (PROP := IProp GF) pkg_id.internal.gomodel
  else if package = pkg_id.internal.race then isPkgInit (PROP := IProp GF) pkg_id.internal.race
  else if package = pkg_id.internal.sync then isPkgInit (PROP := IProp GF) pkg_id.internal.sync
  else if package = pkg_id.internal.synctest then
    isPkgInit (PROP := IProp GF) pkg_id.internal.synctest
  else if package = pkg_id.unsafe then isPkgInit (PROP := IProp GF) pkg_id.unsafe
  else iprop(True)

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx hG sem package_sem in
theorem table_ok :
    GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.stock (table (GF := GF)) := by
  have h1 : table (GF := GF) pkg_id.github_com.iasakura.wandler.cmd.stock = isPkgInit _ := rfl
  have hstock : table (GF := GF) pkg_id.github_com.iasakura.wandler.examples.stock = isPkgInit _ :=
    rfl
  have hjson : table (GF := GF) pkg_id.github_com.iasakura.wandler.json = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler = isPkgInit _ := rfl
  have h3 : table (GF := GF) pkg_id.github_com.iasakura.wandler.tcp = isPkgInit _ := rfl
  have hpack : table (GF := GF) pkg_id.github_com.iasakura.wandler.hpack = isPkgInit _ := rfl
  have h2' : table (GF := GF) pkg_id.github_com.iasakura.wandler.h2 = isPkgInit _ := rfl
  have h4 : table (GF := GF) pkg_id.sync = isPkgInit _ := rfl
  have h5 : table (GF := GF) pkg_id.sync.atomic = isPkgInit _ := rfl
  have h6 : table (GF := GF) pkg_id.internal.gomodel = isPkgInit _ := rfl
  have h7 : table (GF := GF) pkg_id.internal.race = isPkgInit _ := rfl
  have h8 : table (GF := GF) pkg_id.internal.sync = isPkgInit _ := rfl
  have h9 : table (GF := GF) pkg_id.internal.synctest = isPkgInit _ := rfl
  have h10 : table (GF := GF) pkg_id.unsafe = isPkgInit _ := rfl
  repeat' first | exact trivial | assumption | refine ⟨?_, ?_⟩

/-- What Go runs. -/
def program : Expr :=
  Seq (App (Val initialize') (Val #()))
    (App (App (Val (GoInstruction (FuncResolve main []))) (Val #())) (Val #()))

theorem wp_program :
    ⊢@{IProp GF} httpInvAll Limits.default (Contract.ofApp stockApp names).onWire -∗
      stockApp.isApp names -∗ stockApp.modelState names stockApp.initial -∗ ownGoState ∅ -∗
      WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro #Hhttp #Happ Hstate Hgs
  unfold program
  wp_apply wp_initialize' table table_ok $$ [Hgs] as ⟨_, #Hpkg⟩
  · rw [ownInitializing_unseal]
    unfold ownInitializingDef
    iexists ∅
    iframe Hgs
    iintro !>
    iapply BigSepM.bigSepM_empty.2
    iempintro
  wp_pures
  wp_apply wp_main names $$ [Hstate]
  · iframe # ∗
  ipureintro; rfl

end proof

/-! ## Every execution of the program -/

section executions
attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasTcp

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [Assumptions]
  {history : List NetEvent} {threads : List Expr} {machine : CfgState}

theorem program_adequate (execution : Execution program history threads machine) :
    (Wf (historyOf Limits.default H2.hpack history) ∧
      stockApp.ProducesOnWire (historyOf Limits.default H2.hpack history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread := by
  refine stockApp.adequacy_all Limits.default program (fun {hG} names sameContext => ?_) execution
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  exact wp_program names

/-- What clients see is what the framework promises to every application (`Wf`) and what the model
allows (`App.ProducesOnWire`). The responses need not be in the order of the requests, as they are
in HTTP/1.1 (`InOrder`): in HTTP/2 they may leave in any order. -/
theorem program_correct (execution : Execution program history threads machine) :
    Wf (historyOf Limits.default H2.hpack history) ∧
      stockApp.ProducesOnWire (historyOf Limits.default H2.hpack history) :=
  (program_adequate execution).1

theorem program_safe (execution : Execution program history threads machine) :
    ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  (program_adequate execution).2

/-- `GET /items` -/
def ListsItems (request : Wandler.Request) : Prop :=
  request.method = ascii "GET" ∧ request.target = ascii "/items"

theorem ListsItems.isList {request : Wandler.Request} (lists : ListsItems request) :
    IsList request := by
  rw [IsList, Wandler.Request.match?, lists.2, ite_eq_left ⟨lists.1, List.prefix_refl _⟩]
  rfl

/-- The response to a request that is not a `HEAD` request has the same body on the wire. -/
theorem onWire_body {method : Bytes} (h : method ≠ ascii "HEAD") (response : Response) :
    (response.onWire method).body = response.body := ite_eq_right h

/-- The client that added an item got it in the response with the status 201 (Created). Then it is
in the list that anybody gets for a `GET /items` that arrives later, on any connection: both bodies
are JSON texts, and the value of the first is an element of the array that is the value of the
second. -/
theorem added_item_is_listed (execution : Execution program history threads machine)
    {before between during later : List Event} {addId listId : ReqId} {list : Wandler.Request}
    {added listed : Response}
    (order : historyOf Limits.default H2.hpack history =
      before ++ .resp addId added :: (between ++ .req listId list :: (during ++
        .resp listId listed :: later)))
    (created : added.status = 201) (lists : ListsItems list) :
    ∃ (item : Json) (items : List Json),
      Json.IsText Json.maxDepth added.body item ∧
      Json.IsText Json.maxDepth listed.body (.array items) ∧ item ∈ items := by
  obtain ⟨wf, answers, produces, onWire⟩ := (program_adequate execution).1
  have wf' : Wf answers := (wf_wire answers).1 (by rw [onWire]; exact wf)
  -- the same events, in the history of what the model answered
  rw [order] at onWire
  obtain ⟨before', added', rest, rfl, rfl, addedAs, onWire⟩ := wire_split onWire
  obtain ⟨between', rest, rfl, -, onWire⟩ := wireFrom_eq_append onWire
  obtain ⟨arrival, rest, rfl, isArrival, onWire⟩ := wireFrom_eq_cons onWire
  obtain rfl := wireEvent_eq_req isArrival
  obtain ⟨during', rest, rfl, -, onWire⟩ := wireFrom_eq_append onWire
  obtain ⟨answer, later', rfl, isAnswer, -⟩ := wireFrom_eq_cons onWire
  obtain ⟨listed', rfl, listedAs⟩ := wireEvent_eq_resp isAnswer
  rw [← addedAs, Response.onWire_status] at created
  obtain ⟨add, item, items, arrivedAdd, isAdd, described, rfl, rfl, isIn, utf8⟩ :=
    list_has_added produces wf' rfl created lists.isList
  -- neither is a `HEAD` request, so the clients get the bodies
  have sameAdded : added.body = (addedResponse item).body := by
    rw [← addedAs, methodIn_req ((wf_append _ _).1 wf').1 arrivedAdd]
    exact onWire_body (by rw [isAdd.method]; decide) _
  have sameListed : listed.body = (listResponse items).body := by
    rw [← listedAs, methodIn_req (r := list) ?_ (by simp)]
    · exact onWire_body (by rw [lists.1]; decide) _
    · exact ((wf_append _ (.resp listId (listResponse items) :: later')).1 (by simpa using wf')).1
  refine ⟨item.toJson, items.map Item.toJson, ?_, ?_, List.mem_map_of_mem isIn⟩
  · rw [sameAdded]; exact addedResponse_isText (itemOf_utf8 described)
  · rw [sameListed]; exact listResponse_isText utf8

/-- The response to `GET /items` is a JSON array. Each element is an item that some client has asked
for in a `POST` request before, whose body was a JSON object with this name and this quantity. -/
theorem listed_items_were_added (execution : Execution program history threads machine)
    {before later : List Event} {listId : ReqId} {list : Wandler.Request} {listed : Response}
    (order : historyOf Limits.default H2.hpack history = before ++ .resp listId listed :: later)
    (arrived : .req listId list ∈ before) (lists : ListsItems list) :
    ∃ items : List Json,
      listed.status = 200 ∧ Json.IsText Json.maxDepth listed.body (.array items) ∧
      ∀ item ∈ items, ∃ (addId : ReqId) (add : Wandler.Request) (asked : Json) (name : Bytes)
          (quantity : Int),
        .req addId add ∈ before ∧ add.method = ascii "POST" ∧
        Json.IsText Json.maxDepth add.body asked ∧
        asked.get (ascii "name") = .string name ∧
        (asked.get (ascii "quantity")).int? = some quantity ∧
        item = .object [(ascii "name", .string name), (ascii "quantity", .int quantity)] := by
  obtain ⟨wf, answers, produces, onWire⟩ := (program_adequate execution).1
  have wf' : Wf answers := (wf_wire answers).1 (by rw [onWire]; exact wf)
  rw [order] at onWire
  obtain ⟨before', listed', later', rfl, rfl, listedAs, -⟩ := wire_split onWire
  rw [mem_wire_req] at arrived
  obtain ⟨items, rfl, described⟩ := list_explained produces wf' rfl arrived lists.isList
  have same : listed.body = (listResponse items).body := by
    rw [← listedAs, methodIn_req ((wf_append _ _).1 wf').1 arrived]
    exact onWire_body (by rw [lists.1]; decide) _
  refine ⟨items.map Item.toJson, by rw [← listedAs]; rfl, ?_, fun element helement => ?_⟩
  · rw [same]
    exact listResponse_isText fun item h =>
      let ⟨_, _, _, _, described⟩ := described item h
      itemOf_utf8 described
  · obtain ⟨item, h, rfl⟩ := List.mem_map.1 helement
    obtain ⟨addId, add, arrived, isAdd, described⟩ := described item h
    obtain ⟨asked, body, described⟩ := Option.bind_eq_some_iff.1 described
    obtain ⟨name, quantity⟩ := itemOf_eq_some described
    exact ⟨addId, add, asked, item.name, item.quantity, mem_wire_req.2 arrived, isAdd.method,
      (Request.json_eq_some.1 body).2, name, quantity, rfl⟩

end executions

end github_com.iasakura.wandler.cmd.stock

end Perennial
