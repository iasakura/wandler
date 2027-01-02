/-
The handlers of examples/ledger/ledger.go follow the model of `Wandler/Examples/Ledger.lean`.

The server keeps nothing in memory. The state of the model, the list of transfers, is in an invariant
with what the database holds (`App.inDatabase`), and `Ledger.Stores` says how the two agree.

* A request that reads takes its action when its view begins (`wp_BeginView_look`). Its result is the
  one that the model gives for what the view sees (`Ledger.look`).
* A `PUT` takes its action when its transaction commits. `wp_move` says what the transaction has found
  out, and that it does what the model allows (`App.Commits`).
* If the database fails, the request takes the action `unavailable` (`unavailable_after`).

`isServer_isHandler` says that the server is a handler for the contract of the model, and `wp_New`
that `New` makes such a server.
-/
module

public import Wandler.App.Mux
public import Wandler.Examples.LedgerHistory
public import Wandler.Examples.LedgerRowsProof
public import Wandler.Proof.Health
public import Wandler.Proof.KvView
public import Wandler.Proof.Retry

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Wandler.Ledger

open Perennial

instance : Pos.Countable Transfer :=
  .ofInjective (fun x => Pos.Countable.encode (x.id, x.source, x.target, x.amount)) fun s t h => by
    have h := Pos.encode_inj h
    cases s; cases t; simpa using h

instance : Pos.Countable Entry :=
  .ofInjective (fun x => Pos.Countable.encode (x.number, x.transfer)) fun s t h => by
    have h := Pos.encode_inj h
    cases s; cases t; simpa using h

/-- A result as numbers, to show that there are countably many. -/
def Result.code : Result → Nat × Option Transfer × Int × List Entry
  | .done transfer => (0, some transfer, 0, [])
  | .conflict => (1, none, 0, [])
  | .missing => (2, none, 0, [])
  | .insufficient => (3, none, 0, [])
  | .balance has => (4, none, has, [])
  | .entries has listed => (5, none, has, listed)
  | .total sum => (6, none, sum, [])
  | .healthy => (7, none, 0, [])
  | .unavailable => (8, none, 0, [])

instance : Pos.Countable Result :=
  .ofInjective (fun result => Pos.Countable.encode result.code) fun s t h => by
    have h := Pos.encode_inj h
    cases s <;> cases t <;> simp_all [Result.code]

instance (accounts : Accounts) : Pos.Countable (app accounts).State :=
  inferInstanceAs (Pos.Countable (List Transfer))
instance (accounts : Accounts) : Pos.Countable (app accounts).Result :=
  inferInstanceAs (Pos.Countable Result)

theorem response_valid (result : Result) : result.response.Valid := by
  cases result <;> exact Response.json_valid (by omega) (by omega)

end Wandler.Ledger

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.examples.ledger

open json (isValue areElements areMembers Value)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.ledger.Assumptions]

/-! ## What a `Server` is -/

variable (accounts : Ledger.Accounts) (names : AppNames)

/-- The application that the server follows. -/
abbrev app : Wandler.App := Ledger.app accounts

/-- The state of the ledger is in the database. -/
abbrev inDatabase : IProp GF := (app accounts).inDatabase names (Ledger.Stores accounts)

/-- `f()` does not return. -/
def isStop (f : GoFunc) : IProp GF :=
  iprop(□ {{ True }} (App (Val #f) (Val #())) {{ RET #(); False }})

instance isStop_persistent (f : GoFunc) : Persistent (isStop (GF := GF) f) := by
  unfold isStop; infer_instance

/-- The functions of the routes that `New` adds, with what they do in the model. -/
def serverRoutes (s : Loc) : List (Route (GoFunc × RouteProcedure Ledger.Action Ledger.Result)) :=
  let method (name : GoString) : GoFunc := methods (go.GoType.PointerType Server.ty) name #s
  List.zipWith (fun f route => route.map (f, ·))
    [method go!"serveTransfer", method go!"serveBalance", method go!"serveEntries",
      method go!"serveTotal", method go!"serveHealth"]
    Ledger.routes

def isServer (s : Loc) : IProp GF :=
  iprop(∃ (server : Server),
    "#Hs" ∷ s ↦□ server ∗
    "#Hstop" ∷ isStop server.stop' ∗
    "#Hhealth" ∷ wandler.isHealth server.health' ∗
    "#Hmux" ∷ wandler.isMux server.mux' ((serverRoutes (GF := GF) s).map (Route.map (·.1))) ∗
    "#Happ" ∷ (app accounts).isApp names ∗
    "#Hdb" ∷ inDatabase accounts names)

instance isServer_persistent (s : Loc) : Persistent (isServer (GF := GF) accounts names s) := by
  unfold isServer named; infer_instance

theorem isServer_db (s : Loc) :
    ⊢ isServer (GF := GF) accounts names s -∗
      (app accounts).isApp names ∗ inDatabase accounts names := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iframe #

theorem isServer_stop (s : Loc) :
    ⊢ isServer (GF := GF) accounts names s -∗
      ∃ server : Server, s ↦□ server ∗ isStop server.stop' := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iexists server
  iframe #

theorem isServer_health (s : Loc) :
    ⊢ isServer (GF := GF) accounts names s -∗
      ∃ server : Server, s ↦□ server ∗ wandler.isHealth server.health' := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iexists server
  iframe #

/-- `call` answers the request `requestId` on `w` after the action `action`. -/
abbrev Answers (w : Loc) (action : Ledger.Action) (call : Expr) : Prop :=
  ∀ requestId : ReqId,
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.ledger ∗
        (app accounts).isApp names ∗ inDatabase accounts names ∗ ownWriter w .initial ∗
        (app accounts).remaining names requestId (Ledger.act action) }}
      call
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        (app accounts).remaining names requestId (.respond response) }}

/-! ## Errors -/

theorem wp_respondError (w : Loc) (status : Nat) (message : GoString)
    (hstatus : 200 ≤ status ∧ status ≤ 599) :
    {{ (ownWriter w .initial : IProp GF) }}
      (App (App (App (Val (@! respondError)) (Val #w)) (Val #(W64 (status : Int)))) (Val #message))
    {{ RET #(); ownWriter w (Ledger.errorResponse status message) }} := by
  wp_start as Hw
  wp_auto
  wp_apply json.wp_String as %text #Htext
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply json.wp_Object _ _ _ [(go!"error", .string message)] $$ [$Hsl] as %v #Hv
  · iapply json.areMembers_cons
    iframe Htext
    iapply json.areMembers_nil
  wp_apply json.wp_Respond w status v _ hstatus $$ [$Hw $Hv] as Hw
  iapply HΦ
  rw [Ledger.errorResponse, show ascii "error" = go!"error" from rfl]
  iframe Hw

theorem wp_unavailable (w : Loc) :
    {{ (ownWriter w .initial : IProp GF) }} (App (Val (@! unavailable)) (Val #w))
    {{ RET #(); ownWriter w Ledger.Result.unavailable.response }} := by
  wp_start as Hw
  wp_auto
  wp_apply wp_respondError w 503 _ (by omega) $$ [$Hw] as Hw
  iapply HΦ
  rw [show Ledger.Result.unavailable.response = Ledger.errorResponse 503 go!"try again" from rfl]
  iexact Hw

/-- A request may find that nothing has happened. -/
theorem unavailable_after (requestId : ReqId) (action : Ledger.Action) :
    ⊢ inDatabase (GF := GF) accounts names -∗ (app accounts).isApp names -∗
      (app accounts).remaining names requestId (Ledger.act action) ={⊤}=∗
      (app accounts).remaining names requestId (.respond Ledger.Result.unavailable.response) := by
  iintro #Hdb #Happ Hleft
  unfold Ledger.act
  iapply (app accounts).refuse names (Ledger.Stores accounts) requestId action
    (fun result => .respond result.response) .unavailable (fun _ => .unavailable) $$ Hdb Happ Hleft

/-! ## Requests that read -/

/-- What is left of a request that reads, when its view `sees` the database or will fail. -/
def leftInView (sees : Option KvStore) (requestId : ReqId) (action : Ledger.Action) : IProp GF :=
  match sees with
  | none => (app accounts).remaining names requestId (Ledger.act action)
  | some store => iprop(∃ done : Ledger.Done, ⌜Ledger.Stores accounts store done⌝ ∗
      (app accounts).remaining names requestId
        (.respond (Ledger.look accounts done action).response))

/-- `BeginView` takes the action of a request that reads. -/
theorem wp_BeginView_look (requestId : ReqId) (action : Ledger.Action) (begins : action.Begins) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv ∗
        (app accounts).isApp names ∗ inDatabase accounts names ∗
        (app accounts).remaining names requestId (Ledger.act action) }}
      (App (Val (@! kv.BeginView)) (Val #()))
    {{ (v : kv.View) (sees : Option KvStore), RET #v; kv.ownView v sees ∗
        leftInView accounts names sees requestId action }} := by
  iintro %Φ ⟨#Hpkg, #Happ, #Hdb, Hleft⟩ HΦ
  unfold Ledger.act
  wp_apply kv.wp_BeginView (app accounts) names (Ledger.Stores accounts) requestId action
    (fun result => .respond result.response) (Ledger.lookIn accounts action)
    (fun store done result stores isResult => by
      rw [stores.lookIn begins] at isResult
      cases isResult
      exact Ledger.step_look accounts done action)
    $$ [$Hpkg $Hdb $Happ $Hleft] as %v %sees ⟨Hv, %seen, Hleft⟩
  iapply HΦ $$ %v %sees
  iframe Hv
  unfold leftInView
  cases sees with
  | none => rw [Option.bind_none]; unfold Ledger.act; dsimp only; iexact Hleft
  | some store =>
    obtain ⟨done, stores⟩ := seen store rfl
    rw [Option.bind_some, stores.lookIn begins]
    dsimp only
    iexists done
    iframe Hleft
    ipureintro; exact stores

/-- A view that has failed: the request answers 503. -/
theorem wp_unavailable_after (w : Loc) (requestId : ReqId) (action : Ledger.Action) :
    {{ (app accounts).isApp names ∗ inDatabase (GF := GF) accounts names ∗ ownWriter w .initial ∗
        (app accounts).remaining names requestId (Ledger.act action) }}
      (App (Val (@! unavailable)) (Val #w))
    {{ RET #(); ownWriter w Ledger.Result.unavailable.response ∗
        (app accounts).remaining names requestId
          (.respond Ledger.Result.unavailable.response) }} := by
  iintro %Φ ⟨#Happ, #Hdb, Hw, Hleft⟩ HΦ
  iapply wp_fupd
  wp_apply wp_unavailable $$ [$Hw] as Hw
  imod unavailable_after accounts names requestId action $$ Hdb Happ Hleft with Hleft
  imodintro
  iapply HΦ
  iframe

/-- `GET /accounts/NAME` -/
theorem wp_balance (w : Loc) (name : GoString) :
    Answers (GF := GF) accounts names w (.balance name)
      (App (App (Val (@! balance)) (Val #w)) (Val #name)) := by
  intro requestId
  wp_start as ⟨#Happ, #Hdb, Hw, Hleft⟩
  wp_auto
  wp_apply wp_BeginView_look accounts names requestId (.balance name) trivial
    $$ [$Happ $Hdb $Hleft] as %v %sees ⟨Hv, Hleft⟩
  wp_apply kv.wp_View_Get $$ [$Hv] as %row ⟨Hv, %isRow⟩
  wp_apply kv.wp_View_End $$ [$Hv]
  unfold leftInView
  cases sees with
  | none =>
    rw [Option.isSome_none]
    wp_auto
    wp_apply wp_unavailable_after $$ [$Happ $Hdb $Hw $Hleft] as ⟨Hw, Hleft⟩
    iapply HΦ $$ %Ledger.Result.unavailable.response
    iframe
    ipureintro; exact Ledger.response_valid _
  | some store =>
  icases Hleft with ⟨%done, %stores, Hleft⟩
  have isRow := isRow store rfl
  rw [Option.isSome_some]
  wp_auto
  cases row with
  | none =>
    have missing := stores.account_none.1 isRow.symm
    rw [Option.isSome_none]
    wp_auto
    wp_apply wp_respondError w 404 _ (by omega) $$ [$Hw] as Hw
    rw [show Ledger.look accounts done (.balance name) = .missing by simp only [Ledger.look, missing]]
    iapply HΦ $$ %Ledger.Result.missing.response
    iframe
    ipureintro; exact Ledger.response_valid _
  | some row =>
    obtain ⟨has, found, same, most⟩ := stores.account_some isRow.symm
    have fits := stores.fits
    have few := stores.few name
    rw [Option.isSome_some, Option.getD_some]
    wp_auto
    wp_apply wp_accountIn as %has' %count %read
    have read := (read _ _ same (by omega) (by unfold Ledger.maxEntries at few; omega)).1
    wp_apply json.wp_Int as %number #Hnumber
    rw [show sint.Z has' = (has : Int) by word]
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply json.wp_Object _ _ _ [(go!"balance", .int has)] $$ [$Hsl] as %object #Hobject
    · iapply json.areMembers_cons
      iframe Hnumber
      iapply json.areMembers_nil
    wp_apply json.wp_Respond w 200 object _ (by omega) $$ [$Hw $Hobject] as Hw
    rw [show Ledger.look accounts done (.balance name) = .balance has by simp only [Ledger.look, found]]
    iapply HΦ $$ %(Ledger.Result.balance has).response
    iframe
    ipureintro; exact Ledger.response_valid _

/-- `GET /accounts/NAME/entries` -/
theorem wp_entries (w : Loc) (name : GoString) (after limit : w64)
    (begins : uint.nat after ≤ Ledger.maxEntries) :
    Answers (GF := GF) accounts names w (.entries name ⟨uint.nat after, uint.nat limit⟩)
      (App (App (App (App (Val (@! entries)) (Val #w)) (Val #name)) (Val #after)) (Val #limit)) := by
  intro requestId
  wp_start as ⟨#Happ, #Hdb, Hw, Hleft⟩
  wp_auto
  wp_apply wp_BeginView_look accounts names requestId
    (.entries name ⟨uint.nat after, uint.nat limit⟩) begins
    $$ [$Happ $Hdb $Hleft] as %v %sees ⟨Hv, Hleft⟩
  wp_apply kv.wp_View_Get $$ [$Hv] as %row ⟨Hv, %isRow⟩
  wp_apply wp_entryKey after (by omega)
  wp_apply kv.wp_View_List $$ [$Hv] as %rows %slice ⟨Hrows, Hv, -, %isPage⟩
  wp_apply kv.wp_View_End $$ [$Hv]
  unfold leftInView
  cases sees with
  | none =>
    rw [Option.isSome_none]
    wp_auto
    wp_apply wp_unavailable_after $$ [$Happ $Hdb $Hw $Hleft] as ⟨Hw, Hleft⟩
    iapply HΦ $$ %Ledger.Result.unavailable.response
    iframe
    ipureintro; exact Ledger.response_valid _
  | some store =>
  icases Hleft with ⟨%done, %stores, Hleft⟩
  have isRow := isRow store rfl
  have listed := stores.page (page := ⟨uint.nat after, uint.nat limit⟩) begins (isPage store rfl)
  rw [Option.isSome_some]
  wp_auto
  cases row with
  | none =>
    have missing := stores.account_none.1 isRow.symm
    rw [Option.isSome_none]
    wp_auto
    wp_apply wp_respondError w 404 _ (by omega) $$ [$Hw] as Hw
    rw [show Ledger.look accounts done (.entries name ⟨uint.nat after, uint.nat limit⟩) = .missing by
      simp only [Ledger.look, missing]]
    iapply HΦ $$ %Ledger.Result.missing.response
    iframe
    ipureintro; exact Ledger.response_valid _
  | some row =>
    obtain ⟨has, found, same, most⟩ := stores.account_some isRow.symm
    have fits := stores.fits
    have few := stores.few name
    rw [Option.isSome_some, Option.getD_some]
    wp_auto
    wp_apply wp_accountIn as %has' %count %read
    have read := (read _ _ same (by omega) (by unfold Ledger.maxEntries at few; omega)).1
    wp_apply json.wp_Int as %number #Hnumber
    rw [show sint.Z has' = (has : Int) by word]
    subst listed
    rw [show Ledger.look accounts done (.entries name ⟨uint.nat after, uint.nat limit⟩) =
      .entries has (Ledger.Page.of ⟨uint.nat after, uint.nat limit⟩ (Ledger.entries done name)) by
        simp only [Ledger.look, found]]
    have isListed := Ledger.page_of_entries ⟨uint.nat after, uint.nat limit⟩ done name
    generalize Ledger.Page.of ⟨uint.nat after, uint.nat limit⟩ (Ledger.entries done name) = listed
      at isListed ⊢
    rw [show (listed.map fun entry => (Ledger.entryKey entry.number, entry.transfer.row)).map
      KvRow.toGo = listed.map fun entry => KvRow.toGo (Ledger.entryKey entry.number,
        entry.transfer.row) by rw [List.map_map]; rfl]
    wp_apply wp_entryValues slice listed after (fun i entry here => ?numbered) (fun entry mem => ?valid)
      ?few $$ [$Hrows] as %values %vs ⟨Hvalues, #Hvs⟩
    case numbered =>
      subst isListed
      have inside := (List.getElem?_eq_some_iff.1 here).1
      rw [List.length_take] at inside
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Ledger.getElem?_entries,
        Option.map_eq_some_iff] at here
      obtain ⟨_, -, rfl⟩ := here
      rfl
    case valid =>
      subst isListed
      have inDone := (Ledger.mem_entries (List.mem_of_mem_drop (List.mem_of_mem_take mem))).1
      have := stores.sound.small _ inDone
      exact ⟨stores.sound.valid _ inDone, by omega⟩
    case few =>
      subst isListed
      rw [List.length_take, List.length_drop]
      dsimp only
      unfold Ledger.maxEntries at few begins; omega
    wp_apply json.wp_Array $$ [$Hvalues $Hvs] as %array #Harray
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply json.wp_Object _ _ _ [(go!"balance", .int has),
      (go!"entries", .array (listed.map Ledger.Entry.toJson))] $$ [$Hsl] as %object #Hobject
    · rw [show ∀ a b z : json.Member, [a, z].set (sint.nat (W64 (0 + 1))) b = [a, b] from
        fun _ _ _ => rfl]
      iapply json.areMembers_cons
      iframe Hnumber
      iapply json.areMembers_cons
      iframe Harray
      iapply json.areMembers_nil
    wp_apply json.wp_Respond w 200 object _ (by omega) $$ [$Hw $Hobject] as Hw
    iapply HΦ $$ %(Ledger.Result.entries has listed).response
    iframe
    ipureintro; exact Ledger.response_valid _

/-- `GET /total` -/
theorem wp_total (w : Loc) :
    Answers (GF := GF) accounts names w .total (App (Val (@! total)) (Val #w)) := by
  intro requestId
  wp_start as ⟨#Happ, #Hdb, Hw, Hleft⟩
  wp_auto
  wp_apply wp_BeginView_look accounts names requestId .total trivial
    $$ [$Happ $Hdb $Hleft] as %v %sees ⟨Hv, Hleft⟩
  -- what the rows that were read say, if the view sees the database
  let Read (sum : w64) (rows : List KvRow) : Prop := ∀ store done, sees = some store →
    Ledger.Stores accounts store done →
      sum = W64 (rows.map fun row => (Ledger.balance accounts done row.1).getD 0).sum
  have further {sum more : w64} {rows seen : List KvRow} {after : GoString} {limit : Nat}
      (read : Read sum rows)
      (isPage : ∀ store, sees = some store → store.IsPage ⟨ascii "accounts", after, limit⟩ seen)
      (isSum : ∀ has : KvRow → Nat, (∀ row ∈ seen, ∃ count : Nat,
        row.2 = Ledger.accountRow (has row) count ∧ has row < 2 ^ 64 ∧ count < 2 ^ 64) →
          more = W64 (seen.map fun row => (has row : Int)).sum) :
      Read (sum + more) (rows ++ seen) := by
    intro store done same stores
    rw [read store done same stores, isSum
      (fun row => ((Ledger.balance accounts done row.1).getD 0).toNat) fun row mem => ?_]
    · rw [List.map_append, List.sum_append, List.map_congr_left (l := seen)
        (g := fun row => (Ledger.balance accounts done row.1).getD 0) fun row mem => ?_]
      · word
      · obtain ⟨has, found, -⟩ := stores.account_some ((isPage store same).isHere _ _ mem).1
        rw [found]; rfl
    · obtain ⟨has, found, isRow, most⟩ :=
        stores.account_some ((isPage store same).isHere _ _ mem).1
      have fits := stores.fits
      have few := stores.few row.1
      refine ⟨_, by rw [found]; exact isRow, ?_, by unfold Ledger.maxEntries at few; omega⟩
      rw [found]; show has < 2 ^ 64; omega
  ihave HI : (∃ (rows : List KvRow) (sum : w64) (after : GoString),
      "sum" ∷ sum_ptr ↦ sum ∗ "after" ∷ after_ptr ↦ after ∗ "v" ∷ v_ptr ↦ v ∗
      "Hv" ∷ kv.ownView v sees ∗ "%read" ∷ ⌜Read sum rows⌝ ∗
      "%pages" ∷ ⌜∀ store, sees = some store → rows = [] ∧ after = [] ∨
        (∃ value, rows.getLast? = some (after, value)) ∧
          store.IsPage ⟨ascii "accounts", [], rows.length⟩ rows⌝ : IProp GF)
    $$ [sum after v Hv]
  · iexists [], _, _
    iframe
    ipureintro
    exact ⟨fun _ _ _ _ => rfl, fun _ _ => .inl ⟨rfl, rfl⟩⟩
  wp_for HI
  wp_apply kv.wp_View_List $$ [$Hv] as %seen %slice ⟨Hrows, Hv, %most, %isPage⟩
  wp_apply wp_sumOf $$ [$Hrows] as %more ⟨Hrows, %isSum⟩
  ihave %rowsLen := ownSlice_len $$ Hrows
  simp only [List.length_map] at rowsLen
  have limit : (W64 500).toNat = 500 := by decide
  rw [limit] at most isPage
  have read := further read isPage isSum
  have isWhole (store : KvStore) (same : sees = some store) :
      store.IsPage ⟨ascii "accounts", [], rows.length + 500⟩ (rows ++ seen) := by
    rcases pages store same with ⟨rfl, rfl⟩ | ⟨⟨value, last⟩, page⟩
    · rw [List.length_nil, Nat.zero_add, List.nil_append]; exact isPage store same
    · exact page.append rfl last (isPage store same)
  clear further isSum pages isPage
  wp_if_destruct
  · -- the last page
    have short : (rows ++ seen).length < rows.length + 500 := by rw [List.length_append]; word
    wp_for_post
    wp_apply kv.wp_View_End $$ [$Hv]
    unfold leftInView
    cases sees with
    | none =>
      rw [Option.isSome_none]
      wp_auto
      wp_apply wp_unavailable_after $$ [$Happ $Hdb $Hw $Hleft] as ⟨Hw, Hleft⟩
      iapply HΦ $$ %Ledger.Result.unavailable.response
      iframe
      ipureintro; exact Ledger.response_valid _
    | some store =>
    icases Hleft with ⟨%done, %stores, Hleft⟩
    have isTotal := (read store done rfl stores).trans
      (congrArg W64 (stores.total_of_page (isWhole store rfl) short))
    have isMoney := stores.sound.total
    have nonneg := Ledger.allMoney_nonneg accounts
    have fits := stores.fits
    rw [isTotal, Option.isSome_some]
    wp_auto
    wp_apply json.wp_Int as %number #Hnumber
    rw [show sint.Z (W64 (Ledger.total accounts done)) = Ledger.total accounts done by word]
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply json.wp_Object _ _ _ [(go!"total", .int (Ledger.total accounts done))] $$ [$Hsl]
      as %object #Hobject
    · iapply json.areMembers_cons
      iframe Hnumber
      iapply json.areMembers_nil
    wp_apply json.wp_Respond w 200 object _ (by omega) $$ [$Hw $Hobject] as Hw
    iapply HΦ $$ %(Ledger.Result.total (Ledger.total accounts done)).response
    iframe
    ipureintro; exact Ledger.response_valid _
  · have full : seen.length = 500 := by word
    obtain ⟨last, isLast⟩ : ∃ last, seen[499]? = some last :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index slice _ _ _ last.toGo (by decide) $$ [Hrows] as Hrows
    · iframe Hrows
      ipureintro
      rw [show (sint.Z (W64 500 - W64 1)).toNat = 499 by decide, List.getElem?_map, isLast]
      rfl
    wp_for_post
    iframe
    iexists rows ++ seen, _, _
    iframe
    ipureintro
    refine ⟨read, fun store same => .inr ⟨⟨last.2, ?_⟩, ?_⟩⟩
    · rw [List.getLast?_append, List.getLast?_eq_getElem?, full, isLast]; rfl
    · rw [List.length_append, full]; exact isWhole store same

/-! ## Transfers -/

/-- What the program has read of the account `name` is what it has after the transfers `done`. -/
def Says (done : Ledger.Done) (name : Ledger.AccountName) (read : account) : Prop :=
  match Ledger.balance accounts done name with
  | none => read.found' = false
  | some has => read.found' = true ∧ (uint.nat read.balance' : Int) = has ∧
      uint.nat read.entries' = (Ledger.entries done name).length

/-- `lock` reads an account. If the transaction commits, the account still has what was read. -/
theorem wp_lock (t : w64) (name : GoString) (txn : KvTxn) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.ledger ∗
        inDatabase accounts names ∗ (app accounts).isApp names ∗ kvTxn t txn }}
      (App (App (Val (@! lock)) (Val #t)) (Val #name))
    {{ (read : account) (txn' : KvTxn), RET #read; kvTxn t txn' ∗
        ⌜txn'.writes = txn.writes ∧ ∀ store done, Ledger.Stores accounts store done →
          txn'.Current store → txn.Current store ∧ Says accounts done name read⌝ }} := by
  wp_start as ⟨#Hdb, #Happ, Ht⟩
  wp_auto
  wp_apply kv.wp_GetForUpdate (app accounts) names (Ledger.Stores accounts) t _ name txn
    $$ [$Hdb $Happ $Ht] as %seen Ht
  wp_apply wp_accountIn as %has %count %read
  iapply HΦ $$ %(account.mk has count seen.join.isSome)
  iframe
  ipureintro
  refine ⟨rfl, fun store done stores isCurrent => ?_⟩
  obtain ⟨current, rfl⟩ := (KvTxn.current_read _ _ _ _).1 isCurrent
  refine ⟨current, ?_⟩
  unfold Says
  cases row : store !! (ascii "accounts", name) with
  | none => 
    rw [stores.account_none.1 row]
    show (store !! (ascii "accounts", name)).isSome = false
    rw [row]; rfl
  | some value =>
    obtain ⟨money, found, same, most⟩ := stores.account_some row
    have fits := stores.fits
    have few := stores.few name
    have read := read money _ (by
      show (some (store !! (ascii "accounts", name))).join.getD _ = _
      rw [row]; exact same) (by omega) (by unfold Ledger.maxEntries at few; omega)
    rw [found]
    refine ⟨?_, by rw [read.1], read.2⟩
    show (store !! (ascii "accounts", name)).isSome = true
    rw [row]; rfl

/-- `lockBoth` reads two accounts, in the order of their names. -/
theorem wp_lockBoth (t : w64) (source target : GoString) (txn : KvTxn) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.ledger ∗
        inDatabase accounts names ∗ (app accounts).isApp names ∗ kvTxn t txn }}
      (App (App (App (Val (@! lockBoth)) (Val #t)) (Val #source)) (Val #target))
    {{ (from' to' : account) (txn' : KvTxn), RET (PairV #from' #to'); kvTxn t txn' ∗
        ⌜txn'.writes = txn.writes ∧ ∀ store done, Ledger.Stores accounts store done →
          txn'.Current store → txn.Current store ∧ Says accounts done source from' ∧
            Says accounts done target to'⌝ }} := by
  wp_start as ⟨#Hdb, #Happ, Ht⟩
  wp_auto
  wp_if_destruct
  · wp_apply wp_lock accounts names t source txn $$ [$Hdb $Happ $Ht] as %first %txn1 ⟨Ht, %one⟩
    wp_apply wp_lock accounts names t target txn1 $$ [$Hdb $Happ $Ht] as %second %txn2 ⟨Ht, %two⟩
    iapply HΦ $$ %first %second
    iframe
    ipureintro
    refine ⟨two.1.trans one.1, fun store done stores current => ?_⟩
    obtain ⟨current, second⟩ := two.2 store done stores current
    obtain ⟨current, first⟩ := one.2 store done stores current
    exact ⟨current, first, second⟩
  · wp_apply wp_lock accounts names t target txn $$ [$Hdb $Happ $Ht] as %first %txn1 ⟨Ht, %one⟩
    wp_apply wp_lock accounts names t source txn1 $$ [$Hdb $Happ $Ht] as %second %txn2 ⟨Ht, %two⟩
    iapply HΦ $$ %second %first
    iframe
    ipureintro
    refine ⟨two.1.trans one.1, fun store done stores current => ?_⟩
    obtain ⟨current, second⟩ := two.2 store done stores current
    obtain ⟨current, first⟩ := one.2 store done stores current
    exact ⟨current, second, first⟩

/-- The result that a number of `move` stands for. `resultFailed` stands for none. -/
def resultOf (x : Ledger.Transfer) (code : w64) : Option Ledger.Result :=
  if code = W64 1 then some (.done x)
  else if code = W64 2 then some .conflict
  else if code = W64 3 then some .missing
  else if code = W64 4 then some .insufficient
  else none

omit [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] sem package_sem in
/-- The ID is used: a transaction that only reads finds out whether the transfer is the same. -/
theorem commits_used {x : Ledger.Transfer} (valid : x.Valid) {row : Bytes} {txn : KvTxn}
    (reads : ∀ store, txn.Current store → store !! (ascii "transfers", x.id) = some row)
    (writes : txn.writes = []) :
    (app accounts).Commits (Ledger.Stores accounts) txn (.transfer x)
      (if row = x.row then .done x else .conflict) := by
  intro store done stores current
  obtain ⟨other, mem, sameId, rfl⟩ := (stores.transfer _ _).1 (reads store current)
  refine ⟨done, ?_, by rw [KvTxn.apply_of_writes_nil writes]; exact stores⟩
  split
  · rename_i same
    rw [(stores.sound.valid _ mem).row_injective valid same] at mem
    exact .transferAgain mem
  · rename_i differs
    exact .transferConflict mem sameId fun same => differs (by rw [same])

/-- `move` builds the transaction of a transfer. If it commits, the model takes the action with the
result that the number stands for. -/
theorem wp_move (t : w64) (x : Ledger.Transfer) (valid : x.Valid) (small : x.amount < 2 ^ 63) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.ledger ∗
        inDatabase accounts names ∗ (app accounts).isApp names ∗ kvTxn t {} }}
      (App (App (Val (@! move)) (Val #t)) (Val #(goTransfer x)))
    {{ (code : w64) (txn : KvTxn), RET #code; kvTxn t txn ∗
        ⌜code = W64 0 ∨ ∃ result, resultOf x code = some result ∧
          (app accounts).Commits (Ledger.Stores accounts) txn (.transfer x) result⌝ }} := by
  wp_start as ⟨#Hdb, #Happ, Ht⟩
  wp_auto
  wp_apply kv.wp_Get (app accounts) names (Ledger.Stores accounts) t _ x.id {}
    $$ [$Hdb $Happ $Ht] as %seen Ht
  have codes : resultOf x (W64 1) = some (.done x) ∧ resultOf x (W64 2) = some .conflict ∧
      resultOf x (W64 3) = some .missing ∧ resultOf x (W64 4) = some .insufficient :=
    ⟨rfl, rfl, rfl, rfl⟩
  cases isUsed : seen.join with
  | some row =>
    rw [Option.isSome_some, Option.getD_some]
    have used := commits_used accounts valid (row := row)
      (txn := ({} : KvTxn).read (ascii "transfers", x.id) seen) (fun store current => by
        obtain ⟨-, rfl⟩ := (KvTxn.current_read _ _ _ _).1 current
        exact isUsed) rfl
    wp_auto
    wp_apply wp_transfer_row x (by omega)
    wp_if_destruct
    · rw [ite_eq_left rfl] at used
      unfold resultDone
      wp_auto
      iapply HΦ $$ %(W64 1)
      iframe Ht
      ipureintro; exact .inr ⟨_, codes.1, used⟩
    · rw [ite_eq_right Hif] at used
      unfold resultConflict
      wp_auto
      iapply HΦ $$ %(W64 2)
      iframe Ht
      ipureintro; exact .inr ⟨_, codes.2.1, used⟩
  | none =>
  rw [Option.isSome_none]
  have new (store : KvStore) (done : Ledger.Done) (stores : Ledger.Stores accounts store done)
      (current : (({} : KvTxn).read (ascii "transfers", x.id) seen).Current store) :
      ∀ other ∈ done, other.id ≠ x.id := by
    intro other mem same
    obtain ⟨-, rfl⟩ := (KvTxn.current_read _ _ _ _).1 current
    have := (stores.transfer x.id other.row).2 ⟨other, mem, same, rfl⟩
    rw [Option.join_some, this] at isUsed
    cases isUsed
  wp_auto
  wp_apply wp_lockBoth accounts names t x.source x.target _ $$ [$Hdb $Happ $Ht]
    as %source %target %txn ⟨Ht, %writes, %reads⟩
  replace writes : txn.writes = [] := writes
  have reads (store : KvStore) (done : Ledger.Done) (stores : Ledger.Stores accounts store done)
      (current : txn.Current store) := And.intro
    (new store done stores (reads store done stores current).1) (reads store done stores current).2
  clear new
  -- a transaction that only reads leaves the state as it is
  have only {result : Ledger.Result} (may : ∀ store done, Ledger.Stores accounts store done →
      Says accounts done x.source source → Says accounts done x.target target →
      Ledger.Step accounts done (.transfer x) result done) :
      (app accounts).Commits (Ledger.Stores accounts) txn (.transfer x) result :=
    fun store done stores current =>
      have reads := reads store done stores current
      ⟨done, may store done stores reads.2.1 reads.2.2, by
        rw [KvTxn.apply_of_writes_nil writes]; exact stores⟩
  obtain ⟨has, count, found⟩ := source
  obtain ⟨has', count', found'⟩ := target
  cases found with
  | false =>
    have missing := only (result := .missing) fun store done _ source _ => .transferMissing (.inl (by
      unfold Says at source
      cases balance : Ledger.balance accounts done x.source with
      | none => rfl
      | some _ => rw [balance] at source; exact absurd source.1 Bool.false_ne_true))
    unfold resultMissing
    wp_auto
    iapply HΦ $$ %(W64 3)
    iframe Ht
    ipureintro; exact .inr ⟨_, codes.2.2.1, missing⟩
  | true =>
  cases found' with
  | false =>
    have missing := only (result := .missing) fun store done _ _ target => .transferMissing (.inr (by
      unfold Says at target
      cases balance : Ledger.balance accounts done x.target with
      | none => rfl
      | some _ => rw [balance] at target; exact absurd target.1 Bool.false_ne_true))
    unfold resultMissing
    wp_auto
    iapply HΦ $$ %(W64 3)
    iframe Ht
    ipureintro; exact .inr ⟨_, codes.2.2.1, missing⟩
  | true =>
  -- both accounts exist, with what was read
  have both {done : Ledger.Done} {name : Ledger.AccountName} {has count : w64}
      (says : Says accounts done name ⟨has, count, true⟩) :
      Ledger.balance accounts done name = some ((uint.nat has : Nat) : Int) ∧
        uint.nat count = (Ledger.entries done name).length := by
    unfold Says at says
    cases balance : Ledger.balance accounts done name with
    | none => rw [balance] at says; cases says
    | some _ => rw [balance] at says; exact ⟨by rw [← says.2.1], says.2.2⟩
  have amount : uint.nat (W64 (x.amount : Int)) = x.amount := by word
  wp_auto
  wp_if_destruct
  · have insufficient := only (result := .insufficient) fun store done _ source _ =>
      .transferInsufficient (both source).1 (by word)
    unfold resultInsufficient
    wp_auto
    iapply HΦ $$ %(W64 4)
    iframe Ht
    ipureintro; exact .inr ⟨_, codes.2.2.2, insufficient⟩
  by_cases many : (10000000000000000 : Int) ≤ uint.Z count ∨
      (10000000000000000 : Int) ≤ uint.Z count'
  · -- an account with as many entries as the keys have room for
    by_cases first : (10000000000000000 : Int) ≤ uint.Z count
    · rw [decide_true_of (by word)]
      unfold resultFailed
      wp_auto
      iapply HΦ $$ %(W64 0)
      iframe Ht
      ipureintro; exact .inl rfl
    · rw [decide_false_of (by word)]
      wp_auto
      rw [decide_true_of (by word)]
      unfold resultFailed
      wp_auto
      iapply HΦ $$ %(W64 0)
      iframe Ht
      ipureintro; exact .inl rfl
  rw [decide_false_of (by word)]
  wp_auto
  rw [decide_false_of (by word)]
  wp_auto
  wp_apply wp_transfer_row x (by omega)
  wp_apply kv.wp_Put $$ [$Ht] as Ht
  wp_apply wp_accountRow
  wp_apply kv.wp_Put $$ [$Ht] as Ht
  wp_apply wp_accountRow
  wp_apply kv.wp_Put $$ [$Ht] as Ht
  wp_apply wp_entryKey _ (by unfold Ledger.maxEntries; word)
  wp_apply wp_transfer_row x (by omega)
  wp_apply kv.wp_Put $$ [$Ht] as Ht
  wp_apply wp_entryKey _ (by unfold Ledger.maxEntries; word)
  wp_apply wp_transfer_row x (by omega)
  wp_apply kv.wp_Put $$ [$Ht] as Ht
  unfold resultDone
  wp_auto
  iapply HΦ $$ %(W64 1)
  iframe Ht
  ipureintro
  refine .inr ⟨_, codes.1, fun store done stores current => ?_⟩
  simp only [KvTxn.current_write] at current
  obtain ⟨new, source, target⟩ := reads store done stores current
  have source := both source
  have target := both target
  refine ⟨done ++ [x], .transfer new source.1 (by rw [target.1]; rfl) (by word), ?_⟩
  have most := stores.sound.le_total target.1
  have mostSource := stores.sound.le_total source.1
  have fits := stores.fits
  have after := stores.transfer_done valid new source.1 target.1 (by word)
    (by unfold Ledger.maxEntries; word) (by unfold Ledger.maxEntries; word)
  simp only [KvTxn.apply_put]
  rw [KvTxn.apply_of_writes_nil writes]
  rw [← source.2, ← target.2] at after
  unfold Ledger.doTransfer at after
  rw [show uint.nat (has - W64 (x.amount : Int)) = uint.nat has - x.amount by word,
    show uint.nat (has' + W64 (x.amount : Int)) = uint.nat has' + x.amount by word,
    show uint.nat (count + W64 1) = uint.nat count + 1 by word,
    show uint.nat (count' + W64 1) = uint.nat count' + 1 by word]
  exact after

/-- `PUT /transfers/ID`, with a transfer that the body says. -/
theorem wp_transfer (s w : Loc) (x : Ledger.Transfer) (valid : x.Valid)
    (small : x.amount < 2 ^ 63) (requestId : ReqId) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.ledger ∗
        isServer accounts names s ∗ ownWriter w .initial ∗
        (app accounts).remaining names requestId (Ledger.act (.transfer x)) }}
      (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"transfer")) (Val #w))
        (Val #(goTransfer x)))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        (app accounts).remaining names requestId (.respond response) }} := by
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  icases isServer_db accounts names s $$ Hserver with ⟨#Happ, #Hdb⟩
  icases isServer_stop accounts names s $$ Hserver with ⟨%server, #Hs, #Hstop⟩
  ihave #Hfields := Hs
  iStructNamed Hfields
  unfold Ledger.act
  unfold resultFailed
  wp_auto
  ipersist x
  ihave Hresult : (∃ code : w64, result_ptr ↦ code : IProp GF) $$ [result]
  · iexists _
    iframe
  wp_apply kv.retry.wp_Do (app accounts) names (Ledger.Stores accounts) requestId (.transfer x) _ _ _
    iprop(∃ code : w64, result_ptr ↦ code)
    (fun result => iprop(∃ code : w64, result_ptr ↦ code ∗ ⌜resultOf x code = some result⌝))
    (fun result => by iintro ⟨%code, result, -⟩; iexists code; iframe)
    $$ [$Hdb $Happ $Hleft $Hresult] as %outcome Hout
  · iintro !> %t %Ψ !> ⟨⟨%before, result⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply wp_move accounts names t x valid small $$ [$Hdb $Happ $Ht]
      as %code %txn ⟨Ht, %isResult⟩
    rcases isResult with rfl | ⟨result, isResult, commits⟩
    · rw [decide_true_of rfl, Bool.not_true]
      iapply HΨ $$ %false %txn
      iframe Ht
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexists _
      iframe
    · have some' : code ≠ W64 0 := by rintro rfl; cases isResult
      rw [decide_false_of some', Bool.not_false]
      iapply HΨ $$ %true %txn
      iframe Ht
      simp only [↓reduceIte]
      iexists result
      isplitr
      · ipureintro; exact commits
      iexists code
      iframe
      ipureintro; exact isResult
  have notUnknown : decide (kvCommitted = W64 2) = false ∧ decide (kvFailed = W64 2) = false ∧
      decide (retryRefused = W64 2) = false ∧ decide (kvUnknown = W64 2) = true := by decide
  have notCommitted : decide (kvFailed = W64 1) = false ∧
      decide (retryRefused = W64 1) = false := by decide
  icases Hout with (⟨%committed, %result, Hleft, %code, result, %isResult⟩ |
    ⟨%failed, Hleft, %code, result⟩ | %unknown)
  · subst committed
    rw [notUnknown.1]
    wp_auto
    have known : code = W64 1 ∧ result = .done x ∨ code = W64 2 ∧ result = .conflict ∨
        code = W64 3 ∧ result = .missing ∨ code = W64 4 ∧ result = .insufficient := by
      unfold resultOf at isResult
      split at isResult
      · cases isResult; exact .inl ⟨‹_›, rfl⟩
      split at isResult
      · cases isResult; exact .inr (.inl ⟨‹_›, rfl⟩)
      split at isResult
      · cases isResult; exact .inr (.inr (.inl ⟨‹_›, rfl⟩))
      split at isResult
      · cases isResult; exact .inr (.inr (.inr ⟨‹_›, rfl⟩))
      · cases isResult
    unfold resultConflict resultMissing
    rcases known with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · wp_auto
      wp_apply wp_transfer_value x small as %v #Hv
      wp_apply json.wp_Respond w 200 v _ (by omega) $$ [$Hw $Hv] as Hw
      iapply HΦ $$ %(Ledger.Result.done x).response
      iframe
      ipureintro; exact Ledger.response_valid _
    · wp_auto
      wp_apply wp_respondError w 409 _ (by omega) $$ [$Hw] as Hw
      iapply HΦ $$ %Ledger.Result.conflict.response
      iframe
      ipureintro; exact Ledger.response_valid _
    · wp_auto
      wp_apply wp_respondError w 404 _ (by omega) $$ [$Hw] as Hw
      iapply HΦ $$ %Ledger.Result.missing.response
      iframe
      ipureintro; exact Ledger.response_valid _
    · wp_auto
      wp_apply wp_respondError w 402 _ (by omega) $$ [$Hw] as Hw
      iapply HΦ $$ %Ledger.Result.insufficient.response
      iframe
      ipureintro; exact Ledger.response_valid _
  · have other : decide (outcome = W64 2) = false ∧ decide (outcome = W64 1) = false := by
      rcases failed with rfl | rfl
      · exact ⟨notUnknown.2.1, notCommitted.1⟩
      · exact ⟨notUnknown.2.2.1, notCommitted.2⟩
    rw [other.1]
    wp_auto
    rw [other.2]
    wp_auto
    wp_apply wp_unavailable_after accounts names w requestId (.transfer x)
      $$ [$Happ $Hdb $Hw Hleft] as ⟨Hw, Hleft⟩
    · unfold Ledger.act; iexact Hleft
    iapply HΦ $$ %Ledger.Result.unavailable.response
    iframe
    ipureintro; exact Ledger.response_valid _
  · subst unknown
    rw [notUnknown.2.2.2]
    wp_auto
    unfold isStop
    wp_apply Hstop as %Hfalse
    exact Hfalse.elim

/-! ## The functions of the routes -/

theorem serveTransfer_does (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.ledger -∗
      isServer accounts names s -∗
      (app accounts).does names (methods (go.GoType.PointerType Server.ty) go!"serveTransfer" #s)
        fun request values => match Ledger.transferOf? (segmentOf values (ascii "id")) request with
          | some transfer => Ledger.act (.transfer transfer)
          | none => .respond Ledger.badTransfer := by
  iintro #Hpkg #Hserver
  unfold App.does
  iintro !> %w %r %requestId %request %vs %values %Φ !> ⟨Hr, Hw, Hvalues, Hleft⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
  rw [show (Param.values values go!"id").headD [] = segmentOf values (ascii "id") from rfl]
  wp_apply wp_readTransfer $$ [$Hr] as %x %ok %isRead
  cases described : Ledger.transferOf? (segmentOf values (ascii "id")) request with
  | none =>
    rw [described] at isRead
    subst isRead
    dsimp only
    rw [described]
    dsimp only
    wp_auto
    wp_apply wp_respondError w 400 _ (by omega) $$ [$Hw] as Hw
    iapply HΦ $$ %Ledger.badTransfer
    iframe
    ipureintro; exact Response.json_valid (by omega) (by omega)
  | some transfer =>
    rw [described] at isRead
    obtain ⟨rfl, rfl⟩ := isRead
    obtain ⟨valid, -, small⟩ := Ledger.valid_of_transferOf described
    dsimp only
    rw [described]
    dsimp only
    wp_auto
    wp_apply wp_transfer accounts names s w transfer valid small requestId
      $$ [$Hpkg $Hserver $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer

theorem serveBalance_does (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.ledger -∗
      isServer accounts names s -∗
      (app accounts).does names (methods (go.GoType.PointerType Server.ty) go!"serveBalance" #s)
        fun _ values => Ledger.act (.balance (segmentOf values (ascii "name"))) := by
  iintro #Hpkg #Hserver
  icases isServer_db accounts names s $$ Hserver with ⟨#Happ, #Hdb⟩
  unfold App.does
  iintro !> %w %r %requestId %request %vs %values %Φ !> ⟨Hr, Hw, Hvalues, Hleft⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
  rw [show (Param.values values go!"name").headD [] = segmentOf values (ascii "name") from rfl]
  wp_apply wp_balance $$ [$Hpkg $Happ $Hdb $Hw $Hleft] as %response Hanswer
  iapply HΦ $$ Hanswer

theorem serveEntries_does (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.ledger -∗
      isServer accounts names s -∗
      (app accounts).does names (methods (go.GoType.PointerType Server.ty) go!"serveEntries" #s)
        fun request values => match Ledger.pageOf request with
          | some page => Ledger.act (.entries (segmentOf values (ascii "name")) page)
          | none => .respond Ledger.badPage := by
  iintro #Hpkg #Hserver
  icases isServer_db accounts names s $$ Hserver with ⟨#Happ, #Hdb⟩
  unfold App.does
  iintro !> %w %r %requestId %request %vs %values %Φ !> ⟨Hr, Hw, Hvalues, Hleft⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
  rw [show (Param.values values go!"name").headD [] = segmentOf values (ascii "name") from rfl]
  wp_apply wp_pageOf $$ [$Hr] as %after %limit %ok ⟨%isPage, %begins⟩
  dsimp only
  rw [isPage]
  cases ok with
  | false =>
    wp_auto
    wp_apply wp_respondError w 400 _ (by omega) $$ [$Hw] as Hw
    iapply HΦ $$ %Ledger.badPage
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe
    ipureintro; exact Response.json_valid (by omega) (by omega)
  | true =>
    wp_auto
    simp only [↓reduceIte]
    wp_apply wp_entries accounts names w _ after limit (begins rfl)
      $$ [$Hpkg $Happ $Hdb $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer

theorem serveTotal_does (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.ledger -∗
      isServer accounts names s -∗
      (app accounts).does names (methods (go.GoType.PointerType Server.ty) go!"serveTotal" #s)
        fun _ _ => Ledger.act .total := by
  iintro #Hpkg #Hserver
  icases isServer_db accounts names s $$ Hserver with ⟨#Happ, #Hdb⟩
  unfold App.does
  iintro !> %w %r %requestId %request %vs %values %Φ !> ⟨Hr, Hw, Hvalues, Hleft⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_total $$ [$Hpkg $Happ $Hdb $Hw $Hleft] as %response Hanswer
  iapply HΦ $$ Hanswer

/-- `serveHealth` answers 200 or 503, as `Serving` says. The model allows both. -/
theorem serveHealth_does (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.ledger -∗
      isServer accounts names s -∗
      (app accounts).does names (methods (go.GoType.PointerType Server.ty) go!"serveHealth" #s)
        fun _ _ => Ledger.act .health := by
  iintro #Hpkg #Hserver
  icases isServer_db accounts names s $$ Hserver with ⟨#Happ, #Hdb⟩
  icases isServer_health accounts names s $$ Hserver with ⟨%server, #Hs, #Hhealth⟩
  iStructNamed Hs
  unfold App.does
  iintro !> %w %r %requestId %request %vs %values %Φ !> ⟨Hr, Hw, Hvalues, Hleft⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wandler.wp_Health_Serving $$ [$Hhealth] as %serving _
  cases serving with
  | false =>
    wp_auto
    wp_apply wp_unavailable_after $$ [$Happ $Hdb $Hw $Hleft] as ⟨Hw, Hleft⟩
    iapply HΦ $$ %Ledger.Result.unavailable.response
    iframe
    ipureintro; exact Ledger.response_valid _
  | true =>
    wp_auto
    wp_apply json.wp_Bool as %yes #Hyes
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply json.wp_Object _ _ _ [(go!"healthy", .bool true)] $$ [$Hsl] as %object #Hobject
    · iapply json.areMembers_cons
      iframe Hyes
      iapply json.areMembers_nil
    iapply wp_fupd
    wp_apply json.wp_Respond w 200 object _ (by omega) $$ [$Hw $Hobject] as Hw
    unfold Ledger.act
    imod (app accounts).refuse names (Ledger.Stores accounts) requestId .health _ .healthy
      (fun _ => .health) $$ Hdb Happ Hleft with Hleft
    imodintro
    iapply HΦ $$ %Ledger.Result.healthy.response
    iframe
    ipureintro; exact Ledger.response_valid _

/-- Each function does what the model says of its route. -/
theorem serverRoutes_do (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.ledger -∗
      isServer accounts names s -∗
      [∗list] route ∈ serverRoutes (GF := GF) s,
        (app accounts).does names route.handler.1 route.handler.2 := by
  iintro #Hpkg #Hserver
  unfold serverRoutes Ledger.routes
  simp only [List.zipWith, Route.map]
  iapply BigSepL.bigSepL_cons.2
  isplitl []
  · iapply serveTransfer_does accounts names s $$ Hpkg Hserver
  iapply BigSepL.bigSepL_cons.2
  isplitl []
  · iapply serveBalance_does accounts names s $$ Hpkg Hserver
  iapply BigSepL.bigSepL_cons.2
  isplitl []
  · iapply serveEntries_does accounts names s $$ Hpkg Hserver
  iapply BigSepL.bigSepL_cons.2
  isplitl []
  · iapply serveTotal_does accounts names s $$ Hpkg Hserver
  iapply BigSepL.bigSepL_cons.2
  isplitl []
  · iapply serveHealth_does accounts names s $$ Hpkg Hserver
  iapply BigSepL.bigSepL_nil.2
  iempintro

/-! ## The server -/

theorem wp_ServeHTTP (s w r : Loc) (request : Wandler.Request) (requestId : ReqId) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.ledger ∗
        isServer accounts names s ∗ ownRequest r request ∗ ownWriter w .initial ∗
        (app accounts).remaining names requestId ((app accounts).procedure request) }}
      (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"ServeHTTP")) (Val #w)) (Val #r))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        (app accounts).remaining names requestId (.respond response) }} := by
  wp_start as ⟨#Hserver, Hr, Hw, Hleft⟩
  ihave #Hroutes := serverRoutes_do accounts names s $$ Hpkg Hserver
  unfold isServer
  iNamed Hserver
  ihave #Hhandler := (app accounts).mux_isHandler names server.mux' (serverRoutes s) rfl
    $$ Hmux Hroutes
  iStructNamed Hs
  wp_auto
  unfold isHandler
  rw [show (Contract.ofApp (GF := GF) (app accounts) names).pre = fun requestId request =>
      (app accounts).remaining names requestId ((app accounts).procedure request) from rfl,
    show (Contract.ofApp (GF := GF) (app accounts) names).post = fun requestId _ response =>
      (app accounts).remaining names requestId (.respond response) from rfl]
  wp_apply Hhandler $$ [$Hr $Hw $Hleft] as %response Hanswer
  iapply HΦ $$ Hanswer

/-- `New` makes a server for a database that holds the state of the model. -/
theorem wp_New (stop : GoFunc) (health : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.ledger ∗
        isStop stop ∗ wandler.isHealth health ∗ (app accounts).isApp names ∗
        inDatabase accounts names }}
      (App (App (Val (@! New)) (Val #stop)) (Val #health))
    {{ (s : Loc), RET #s; isServer accounts names s }} := by
  wp_start as ⟨#Hstop, #Hhealth, #Happ, #Hdb⟩
  wp_auto
  iapply wp_fupd
  wp_apply wandler.wp_NewMux as %m Hmux
  irename «$r0» => Hs
  generalize «$r0_ptr» = server at *
  wp_apply wandler.wp_Mux_Handle m _ go!"/transfers/{id}"
    ⟨go!"PUT", [.constant go!"transfers", .named go!"id"],
      methods (go.GoType.PointerType Server.ty) go!"serveTransfer" #server⟩
    rfl (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  wp_apply wandler.wp_Mux_Handle m _ go!"/accounts/{name}"
    ⟨go!"GET", [.constant go!"accounts", .named go!"name"],
      methods (go.GoType.PointerType Server.ty) go!"serveBalance" #server⟩
    rfl (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  wp_apply wandler.wp_Mux_Handle m _ go!"/accounts/{name}/entries"
    ⟨go!"GET", [.constant go!"accounts", .named go!"name", .constant go!"entries"],
      methods (go.GoType.PointerType Server.ty) go!"serveEntries" #server⟩
    rfl (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  wp_apply wandler.wp_Mux_Handle m _ go!"/total"
    ⟨go!"GET", [.constant go!"total"],
      methods (go.GoType.PointerType Server.ty) go!"serveTotal" #server⟩
    rfl (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  wp_apply wandler.wp_Mux_Handle m _ go!"/health"
    ⟨go!"GET", [.constant go!"health"],
      methods (go.GoType.PointerType Server.ty) go!"serveHealth" #server⟩
    rfl (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  have fold {routes : List (Route GoFunc)}
      (h : routes = (serverRoutes (GF := GF) server).map (Route.map (·.1))) :
      wandler.ownMux (GF := GF) m routes ⊢
        wandler.ownMux m ((serverRoutes (GF := GF) server).map (Route.map (·.1))) := h ▸ .rfl
  ihave Hmux : wandler.ownMux m ((serverRoutes (GF := GF) server).map (Route.map (·.1))) $$ [Hmux]
  · iapply fold ?_ $$ Hmux
    rfl
  imod wandler.ownMux_isMux $$ Hmux with #Hmux
  ipersist Hs
  imodintro
  iapply HΦ
  unfold isServer
  iexists _
  iframe #

/-- The server is a handler for the contract of the model. -/
theorem isServer_isHandler (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.ledger -∗
      isServer accounts names s -∗
      isHandler (Contract.ofApp (GF := GF) (app accounts) names).pre
        (Contract.ofApp (GF := GF) (app accounts) names).post
        (interface.mk (go.PointerType Server.ty) #s) := by
  iintro #Hpkg #Hserver
  unfold isHandler
  rw [show (Contract.ofApp (GF := GF) (app accounts) names).pre = fun requestId request =>
      (app accounts).remaining names requestId ((app accounts).procedure request) from rfl,
    show (Contract.ofApp (GF := GF) (app accounts) names).post = fun requestId _ response =>
      (app accounts).remaining names requestId (.respond response) from rfl]
  iintro !> %w %r %requestId %request %Φ !> ⟨Hr, Hw, Hleft⟩ HΦ
  wp_apply wp_ServeHTTP accounts names s w r request requestId $$ [$Hpkg $Hserver $Hr $Hw $Hleft]
    as %response Hanswer
  iapply HΦ $$ Hanswer

end proof

end github_com.iasakura.wandler.examples.ledger

end Perennial
