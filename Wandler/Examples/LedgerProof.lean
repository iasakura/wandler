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

end proof

end github_com.iasakura.wandler.examples.ledger

end Perennial
