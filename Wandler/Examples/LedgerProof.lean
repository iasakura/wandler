/-
The handlers of examples/ledger/ledger.go follow the model of `Wandler/Examples/Ledger.lean`.

The server keeps nothing in memory. The state of the model, the list of transfers, is in an invariant
with what the database holds, and `Ledger.Stores` says how the two agree (`Ledger.stored`, a `StoredApp` of
`Wandler/App/Stored.lean`).

* A request that reads takes its action when its view begins. Its result is the one that the model gives
  for the state that the view sees (`Ledger.look`).
* A `PUT` takes its action when its transaction commits. `wp_move` says what the transaction has found
  out, and that it does what the model allows (`StoredApp.Commits`).
* If the database fails, the request takes the action with the result `unavailable`.

`serveX_does` says for each route that its function does what the model says, and `wp_New` that the handler
that `New` makes follows the model.
-/
module

public import Wandler.App.Stored
public import Wandler.Examples.LedgerHistory
public import Wandler.Examples.LedgerRowsProof
public import Wandler.Proof.Health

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

/-- The ledger, with its state in the database. -/
abbrev stored (accounts : Accounts) : StoredApp where
  app := app accounts
  Stores := Stores accounts
  response _ result := result.response
  response_valid _ result := by cases result <;> exact Response.json_valid (by omega) (by omega)
  unavailable := .unavailable
  refuses _ _ := .unavailable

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

variable (accounts : Ledger.Accounts) (names : AppNames)

/-- The functions of the server at `s` may be called. -/
def isServer (s : Loc) : IProp GF :=
  iprop(∃ (server : server),
    "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.ledger ∗
    "#Hs" ∷ s ↦□ server ∗
    "#Hstop" ∷ isStop server.stop' ∗
    "#Hhealth" ∷ wandler.isHealth server.health' ∗
    "#Hdb" ∷ (Ledger.stored accounts).inDatabase names)

instance isServer_persistent (s : Loc) : Persistent (isServer (GF := GF) accounts names s) := by
  unfold isServer named; infer_instance

/-- `call` answers a request on `w` after the action `action`. -/
abbrev Answers (w : Loc) (action : Ledger.Action) (call : Expr) : Prop :=
  (Ledger.stored accounts).Answers (GF := GF) names
    pkg_id.github_com.iasakura.wandler.examples.ledger w action call

/-! ## Errors -/

theorem wp_unavailable (w : Loc) :
    {{ (ownWriter w .initial : IProp GF) }} (App (Val (@! unavailable)) (Val #w))
    {{ RET #(); ownWriter w Ledger.Result.unavailable.response }} := by
  wp_start as Hw
  wp_auto
  wp_apply json.wp_RespondError w 503 _ (by omega) $$ [$Hw] as Hw
  iapply HΦ
  rw [show Ledger.Result.unavailable.response = Wandler.errorResponse 503 go!"try again" from rfl]
  iexact Hw

/-! ## Requests that read -/

/-- `GET /accounts/NAME` -/
theorem wp_balance (w : Loc) (name : GoString) :
    Answers (GF := GF) accounts names w (.balance name)
      (App (App (Val (@! balance)) (Val #w)) (Val #name)) := by
  intro requestId
  wp_start as ⟨#Hdb, Hw, Hleft⟩
  wp_auto
  wp_apply (Ledger.stored accounts).wp_BeginView names requestId _ (Ledger.look accounts · (.balance name))
    (fun done => Ledger.step_look accounts done _) $$ [$Hdb $Hleft] as %v %sees ⟨Hv, Hleft⟩
  wp_apply kv.wp_View_Get $$ [$Hv] as %row ⟨Hv, %isRow⟩
  wp_apply kv.wp_View_End $$ [$Hv]
  cases sees with
  | none =>
    rw [Option.isSome_none]
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    stored_answer (Ledger.stored accounts) (.balance name) .unavailable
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
    wp_apply json.wp_RespondError w 404 _ (by omega) $$ [$Hw] as Hw
    rw [show Ledger.look accounts done (.balance name) = .missing by simp only [Ledger.look, missing]]
    stored_answer (Ledger.stored accounts) (.balance name) .missing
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
    stored_answer (Ledger.stored accounts) (.balance name) (.balance has)

/-- `GET /accounts/NAME/entries` -/
theorem wp_entries (w : Loc) (name : GoString) (after limit : w64)
    (begins : uint.nat after ≤ Ledger.maxEntries) :
    Answers (GF := GF) accounts names w (.entries name ⟨uint.nat after, uint.nat limit⟩)
      (App (App (App (App (Val (@! entries)) (Val #w)) (Val #name)) (Val #after)) (Val #limit)) := by
  intro requestId
  wp_start as ⟨#Hdb, Hw, Hleft⟩
  wp_auto
  wp_apply (Ledger.stored accounts).wp_BeginView names requestId _ (Ledger.look accounts · (.entries name ⟨uint.nat after, uint.nat limit⟩))
    (fun done => Ledger.step_look accounts done _) $$ [$Hdb $Hleft] as %v %sees ⟨Hv, Hleft⟩
  wp_apply kv.wp_View_Get $$ [$Hv] as %row ⟨Hv, %isRow⟩
  wp_apply wp_entryKey after (by omega)
  wp_apply kv.wp_View_List $$ [$Hv] as %rows %slice ⟨Hrows, Hv, -, %isPage⟩
  wp_apply kv.wp_View_End $$ [$Hv]
  cases sees with
  | none =>
    rw [Option.isSome_none]
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    stored_answer (Ledger.stored accounts) (.entries name ⟨uint.nat after, uint.nat limit⟩) .unavailable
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
    wp_apply json.wp_RespondError w 404 _ (by omega) $$ [$Hw] as Hw
    rw [show Ledger.look accounts done (.entries name ⟨uint.nat after, uint.nat limit⟩) = .missing by
      simp only [Ledger.look, missing]]
    stored_answer (Ledger.stored accounts) (.entries name ⟨uint.nat after, uint.nat limit⟩) .missing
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
      .entries has (Page.of ⟨uint.nat after, uint.nat limit⟩ Ledger.Entry.number (Ledger.entries done name)) by
        simp only [Ledger.look, found]]
    have isListed := Ledger.page_of_entries ⟨uint.nat after, uint.nat limit⟩ done name
    generalize isPageOf : Page.of ⟨uint.nat after, uint.nat limit⟩ Ledger.Entry.number (Ledger.entries done name) =
      listed at isListed ⊢
    ihave %rowsLen := ownSlice_len $$ Hrows
    simp only [List.length_map] at rowsLen
    wp_apply json.wp_ArrayOf _ _ (listed.map Ledger.Entry.toJson)
      iprop(after_ptr ↦ after ∗ rows_ptr ↦ slice ∗ slice ↦* (listed.map fun entry =>
        (Ledger.entryKey entry.number, entry.transfer.row)).map KvRow.toGo)
      (by rw [List.length_map]; word) $$ [$after $rows $Hrows] as %array ⟨-, #Harray⟩
    · iintro !> %i %json %isJson %Ψ !> ⟨after, rows, Hrows⟩ HΨ
      rw [← recv_eq_func_mk BAnon (BNamed "i")]
      wp_call
      wp_auto
      rw [List.getElem?_map, Option.map_eq_some_iff] at isJson
      obtain ⟨entry, here, rfl⟩ := isJson
      have inside := (List.getElem?_eq_some_iff.1 here).1
      -- the entry at the position `i` of the page
      have isNumber : entry.number = uint.nat after + uint.nat i + 1 := by
        rw [isListed] at here inside
        rw [List.length_take] at inside
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Ledger.getElem?_entries,
          Option.map_eq_some_iff] at here
        obtain ⟨_, -, rfl⟩ := here
        rfl
      have mem := Page.mem_of (isPageOf ▸ List.mem_of_getElem? here)
      have inDone := (Ledger.mem_entries mem.1).1
      have small := stores.sound.small _ inDone
      have most := Ledger.number_le mem.1
      unfold Ledger.maxEntries at few
      wp_apply json.wp_Int as %number' #Hnumber'
      rw [show sint.Z (after + i + W64 1) = (entry.number : Int) by word, ite_eq_left (by word)]
      wp_apply kv.wp_rows_value slice _ _ _ (Ledger.entryKey entry.number, entry.transfer.row) (by word)
        $$ [$Hrows] as Hrows
      · ipureintro
        rw [show (sint.Z i).toNat = uint.nat i by word, List.getElem?_map, here]; rfl
      wp_apply wp_transferIn entry.transfer (stores.sound.valid _ inDone) (by omega)
      wp_apply wp_transfer_value entry.transfer (by omega) as %v #Hv
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %members ⟨Hmembers, -⟩
      wp_auto
      wp_apply json.wp_Object _ _ _ [(go!"number", .int entry.number),
        (go!"transfer", entry.transfer.toJson)] $$ [$Hmembers] as %object #Hobject
      · rw [show ∀ a b z : json.Member, [a, z].set (sint.nat (W64 (0 + 1))) b = [a, b] from
          fun _ _ _ => rfl]
        iapply json.areMembers_cons
        iframe Hnumber'
        iapply json.areMembers_cons
        iframe Hv
        iapply json.areMembers_nil
      iapply HΨ
      rw [show entry.toJson = .object [(go!"number", .int entry.number), (go!"transfer", entry.transfer.toJson)]
        from rfl]
      iframe after rows Hrows Hobject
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
    stored_answer (Ledger.stored accounts) (.entries name ⟨uint.nat after, uint.nat limit⟩) (.entries has listed)

/-- `GET /total` -/
theorem wp_total (w : Loc) :
    Answers (GF := GF) accounts names w .total (App (Val (@! total)) (Val #w)) := by
  intro requestId
  wp_start as ⟨#Hdb, Hw, Hleft⟩
  wp_auto
  wp_apply (Ledger.stored accounts).wp_BeginView names requestId _ (Ledger.look accounts · .total)
    (fun done => Ledger.step_look accounts done _) $$ [$Hdb $Hleft] as %v %sees ⟨Hv, Hleft⟩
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
    cases sees with
    | none =>
      rw [Option.isSome_none]
      wp_auto
      wp_apply wp_unavailable $$ [$Hw] as Hw
      stored_answer (Ledger.stored accounts) .total .unavailable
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
    stored_answer (Ledger.stored accounts) .total (Ledger.look accounts done .total)
  · have full : seen.length = 500 := by word
    obtain ⟨last, isLast⟩ : ∃ last, seen[499]? = some last :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [ite_eq_left (by word)]
    wp_apply kv.wp_rows_key slice _ _ _ last (by decide) $$ [$Hrows] as Hrows
    · ipureintro; exact isLast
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
        (Ledger.stored accounts).inDatabase names ∗ kvTxn t txn }}
      (App (App (Val (@! lock)) (Val #t)) (Val #name))
    {{ (read : account) (txn' : KvTxn), RET #read; kvTxn t txn' ∗
        ⌜txn'.writes = txn.writes ∧ ∀ store done, Ledger.Stores accounts store done →
          txn'.Current store → txn.Current store ∧ Says accounts done name read⌝ }} := by
  wp_start as ⟨#Hdb, Ht⟩
  wp_auto
  wp_apply (Ledger.stored accounts).wp_GetForUpdate names t _ name txn
    $$ [$Hdb $Ht] as %seen Ht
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
        (Ledger.stored accounts).inDatabase names ∗ kvTxn t txn }}
      (App (App (App (Val (@! lockBoth)) (Val #t)) (Val #source)) (Val #target))
    {{ (from' to' : account) (txn' : KvTxn), RET (PairV #from' #to'); kvTxn t txn' ∗
        ⌜txn'.writes = txn.writes ∧ ∀ store done, Ledger.Stores accounts store done →
          txn'.Current store → txn.Current store ∧ Says accounts done source from' ∧
            Says accounts done target to'⌝ }} := by
  wp_start as ⟨#Hdb, Ht⟩
  wp_auto
  wp_if_destruct
  · wp_apply wp_lock accounts names t source txn $$ [$Hdb $Ht] as %first %txn1 ⟨Ht, %one⟩
    wp_apply wp_lock accounts names t target txn1 $$ [$Hdb $Ht] as %second %txn2 ⟨Ht, %two⟩
    iapply HΦ $$ %first %second
    iframe
    ipureintro
    refine ⟨two.1.trans one.1, fun store done stores current => ?_⟩
    obtain ⟨current, second⟩ := two.2 store done stores current
    obtain ⟨current, first⟩ := one.2 store done stores current
    exact ⟨current, first, second⟩
  · wp_apply wp_lock accounts names t target txn $$ [$Hdb $Ht] as %first %txn1 ⟨Ht, %one⟩
    wp_apply wp_lock accounts names t source txn1 $$ [$Hdb $Ht] as %second %txn2 ⟨Ht, %two⟩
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
    (Ledger.stored accounts).Commits txn (.transfer x)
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
        (Ledger.stored accounts).inDatabase names ∗ kvTxn t {} }}
      (App (App (Val (@! move)) (Val #t)) (Val #(goTransfer x)))
    {{ (code : w64) (txn : KvTxn), RET #code; kvTxn t txn ∗
        ⌜code = W64 0 ∨ ∃ result, resultOf x code = some result ∧
          (Ledger.stored accounts).Commits txn (.transfer x) result⌝ }} := by
  wp_start as ⟨#Hdb, Ht⟩
  wp_auto
  wp_apply (Ledger.stored accounts).wp_Get names t _ x.id {}
    $$ [$Hdb $Ht] as %seen Ht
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
      iapply HΦ $$ %(W64 1)
      iframe Ht
      ipureintro; exact .inr ⟨_, codes.1, used⟩
    · rw [ite_eq_right Hif] at used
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
  wp_apply wp_lockBoth accounts names t x.source x.target _ $$ [$Hdb $Ht]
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
      (Ledger.stored accounts).Commits txn (.transfer x) result :=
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
    iapply HΦ $$ %(W64 4)
    iframe Ht
    ipureintro; exact .inr ⟨_, codes.2.2.2, insufficient⟩
  by_cases many : (10000000000000000 : Int) ≤ uint.Z count ∨
      (10000000000000000 : Int) ≤ uint.Z count'
  · -- an account with as many entries as the keys have room for
    by_cases first : (10000000000000000 : Int) ≤ uint.Z count
    · wp_if
      iapply HΦ $$ %(W64 0)
      iframe Ht
      ipureintro; exact .inl rfl
    · wp_if
      wp_if
      iapply HΦ $$ %(W64 0)
      iframe Ht
      ipureintro; exact .inl rfl
  wp_if
  wp_if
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
    {{ isServer (GF := GF) accounts names s ∗ ownWriter w .initial ∗
        (Ledger.stored accounts).left names requestId (.transfer x) }}
      (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"transfer")) (Val #w))
        (Val #(goTransfer x)))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        (Ledger.stored accounts).app.remaining names requestId (.respond response) }} := by
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  unfold isServer
  iNamed Hserver
  iStructNamed Hs
  wp_auto
  ipersist x
  ihave Hresult : (∃ code : w64, result_ptr ↦ code : IProp GF) $$ [result]
  · iexists _
    iframe
  wp_apply (Ledger.stored accounts).wp_Do names requestId (.transfer x) _ _
    iprop(∃ code : w64, result_ptr ↦ code)
    (fun result => iprop(∃ code : w64, result_ptr ↦ code ∗ ⌜resultOf x code = some result⌝))
    (fun result => by iintro ⟨%code, result, -⟩; iexists code; iframe)
    $$ [$Hdb $Hleft $Hresult] as %outcome Hout
  · iintro !> %t %Ψ !> ⟨⟨%before, result⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply wp_move accounts names t x valid small $$ [$Hdb $Ht]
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
    rcases known with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · wp_auto
      wp_apply wp_transfer_value x small as %v #Hv
      wp_apply json.wp_Respond w 200 v _ (by omega) $$ [$Hw $Hv] as Hw
      stored_answer (Ledger.stored accounts) (.transfer x) (.done x)
    · wp_auto
      wp_apply json.wp_RespondError w 409 _ (by omega) $$ [$Hw] as Hw
      stored_answer (Ledger.stored accounts) (.transfer x) .conflict
    · wp_auto
      wp_apply json.wp_RespondError w 404 _ (by omega) $$ [$Hw] as Hw
      stored_answer (Ledger.stored accounts) (.transfer x) .missing
    · wp_auto
      wp_apply json.wp_RespondError w 402 _ (by omega) $$ [$Hw] as Hw
      stored_answer (Ledger.stored accounts) (.transfer x) .insufficient
  · have other : decide (outcome = W64 2) = false ∧ decide (outcome = W64 1) = false := by
      rcases failed with rfl | rfl
      · exact ⟨notUnknown.2.1, notCommitted.1⟩
      · exact ⟨notUnknown.2.2.1, notCommitted.2⟩
    rw [other.1]
    wp_auto
    rw [other.2]
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    stored_answer (Ledger.stored accounts) (.transfer x) .unavailable
  · subst unknown
    rw [notUnknown.2.2.2]
    wp_auto
    unfold isStop
    wp_apply Hstop as %Hfalse
    exact Hfalse.elim

/-! ## The functions of the routes -/

theorem serveTransfer_does (s : Loc) :
    isServer (GF := GF) accounts names s ⊢
      (Ledger.app accounts).does names (methods (go.GoType.PointerType server.ty) go!"serveTransfer" #s)
        fun request values => match Ledger.transferOf? (segmentOf values (ascii "id")) request with
          | some transfer => Ledger.act (.transfer transfer)
          | none => .respond Ledger.badTransfer := by
  iintro #Hserver
  wp_route
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
  rw [show (Param.values values go!"id").headD [] = segmentOf values (ascii "id") from rfl]
  wp_apply wp_readTransfer $$ [$Hr] as %x %ok %isRead
  cases described : Ledger.transferOf? (segmentOf values (ascii "id")) request with
  | none =>
    rw [described] at isRead
    subst isRead
    wp_auto
    wp_apply json.wp_RespondError w 400 _ (by omega) $$ [$Hw] as Hw
    iapply HΦ $$ %Ledger.badTransfer
    iframe
    ipureintro; exact Response.json_valid (by omega) (by omega)
  | some transfer =>
    rw [described] at isRead
    obtain ⟨rfl, rfl⟩ := isRead
    obtain ⟨valid, -, small⟩ := Ledger.valid_of_transferOf described
    wp_auto
    wp_apply wp_transfer accounts names s w transfer valid small requestId
      $$ [$Hserver $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer

theorem serveBalance_does (s : Loc) :
    isServer (GF := GF) accounts names s ⊢
      (Ledger.app accounts).does names (methods (go.GoType.PointerType server.ty) go!"serveBalance" #s)
        fun _ values => Ledger.act (.balance (segmentOf values (ascii "name"))) := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  wp_route
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
  rw [show (Param.values values go!"name").headD [] = segmentOf values (ascii "name") from rfl]
  wp_apply wp_balance $$ [$Hpkg $Hdb $Hw $Hleft] as %response Hanswer
  iapply HΦ $$ Hanswer

theorem serveEntries_does (s : Loc) :
    isServer (GF := GF) accounts names s ⊢
      (Ledger.app accounts).does names (methods (go.GoType.PointerType server.ty) go!"serveEntries" #s)
        fun request values => match Ledger.pageOf request with
          | some page => Ledger.act (.entries (segmentOf values (ascii "name")) page)
          | none => .respond Ledger.badPage := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  wp_route
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
  rw [show (Param.values values go!"name").headD [] = segmentOf values (ascii "name") from rfl]
  wp_apply input.wp_Page $$ [$Hr] as %after %limit %ok ⟨-, %isPage, %begins⟩
  rw [show Ledger.pageOf request = request.page (uint.nat (W64 10000000000000000)) from
    congrArg request.page (by decide), isPage]
  cases ok with
  | false =>
    wp_auto
    wp_apply json.wp_RespondError w 400 _ (by omega) $$ [$Hw] as Hw
    iapply HΦ $$ %Ledger.badPage
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe
    ipureintro; exact Response.json_valid (by omega) (by omega)
  | true =>
    wp_auto
    simp only [↓reduceIte]
    wp_apply wp_entries accounts names w _ after limit (begins rfl)
      $$ [$Hpkg $Hdb $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer

theorem serveTotal_does (s : Loc) :
    isServer (GF := GF) accounts names s ⊢
      (Ledger.app accounts).does names (methods (go.GoType.PointerType server.ty) go!"serveTotal" #s)
        fun _ _ => Ledger.act .total := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  wp_route
  wp_apply wp_total $$ [$Hpkg $Hdb $Hw $Hleft] as %response Hanswer
  iapply HΦ $$ Hanswer

/-- `serveHealth` answers 200 or 503, as `Serving` says. The model allows both. -/
theorem serveHealth_does (s : Loc) :
    isServer (GF := GF) accounts names s ⊢
      (Ledger.app accounts).does names (methods (go.GoType.PointerType server.ty) go!"serveHealth" #s)
        fun _ _ => Ledger.act .health := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iStructNamed Hs
  wp_route
  wp_apply wandler.wp_Health_Serving $$ [$Hhealth] as %serving _
  cases serving with
  | false =>
    wp_auto
    iapply wp_fupd
    wp_apply wp_unavailable $$ [$Hw] as Hw
    imod (Ledger.stored accounts).take names requestId .health .unavailable (fun _ => .unavailable)
      $$ Hdb Hleft with Hleft
    imodintro
    stored_answer (Ledger.stored accounts) .health .unavailable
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
    imod (Ledger.stored accounts).take names requestId .health .healthy (fun _ => .health)
      $$ Hdb Hleft with Hleft
    imodintro
    stored_answer (Ledger.stored accounts) .health .healthy

/-! ## The handler -/

/-- `New` makes a handler that follows the model, if the database holds its state. -/
theorem wp_New (stop : GoFunc) (health : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.ledger ∗
        isStop stop ∗ wandler.isHealth health ∗ (Ledger.stored accounts).inDatabase names }}
      (App (App (Val (@! New)) (Val #stop)) (Val #health))
    {{ (m : Loc), RET #m; (Ledger.app accounts).serves names m }} := by
  wp_start as ⟨#Hstop, #Hhealth, #Hdb⟩
  wp_auto
  irename «$r0» => Hs
  generalize «$r0_ptr» = s at *
  ipersist Hs
  iapply wp_fupd
  wp_apply wandler.wp_NewMux as %m Hmux
  let method (name : GoString) : GoFunc := methods (go.GoType.PointerType server.ty) name #s
  let functions := [method go!"serveTransfer", method go!"serveBalance", method go!"serveEntries",
    method go!"serveTotal", method go!"serveHealth"]
  wp_add_routes m functions Ledger.routes
  imod (Ledger.app accounts).serves_of_routes names m functions Ledger.routes rfl
    (isServer accounts names s) (each_does [serveTransfer_does accounts names s,
      serveBalance_does accounts names s, serveEntries_does accounts names s,
      serveTotal_does accounts names s, serveHealth_does accounts names s]) $$ Hmux [] with #Hserves
  · unfold isServer
    iexists _
    iframe #
  imodintro
  iapply HΦ $$ Hserves

end proof

end github_com.iasakura.wandler.examples.ledger

end Perennial
