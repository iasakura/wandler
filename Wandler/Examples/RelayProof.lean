/-
The handlers and the deliveries of examples/relay/relay.go follow the model of `Wandler/Examples/Relay.lean`.

The server keeps nothing in memory. `Relay.stored target` says what the library has to know of the application
(a `ServiceApp` of `Wandler/App/Service.lean`): the model, how the database holds its state (`Relay.Stores`), and
that the setting `target` gives the server that it delivers to.

* A `GET` takes its action when its view begins. Its result is a function of what the view sees (`Relay.look`).
* A `PUT` takes its action when its transaction commits, and then begins a delivery, in a thread of its own.
* A delivery is a job: a transaction that looks for the value, a question to the other server, and a second
  transaction if the answer is 200. `wp_deliver` follows its three steps.
* If the database fails, the action has the result `unavailable`.
* `redeliver` begins a delivery for each row of the table `waiting`, again and again (`wp_redeliver`). The model lets
  the server begin any delivery at any time, so the proof needs to know nothing of when that is, or of what the table
  has. That it has each item that is not noted as delivered is in `Relay.Stores`.

`serveX_does` says for each route that its function does what the model says, and `wp_New` that the handler that
`New` makes follows the model.
-/
module

public import Wandler.App.Service
public import Wandler.Examples.RelayStores
public import Wandler.Proof.AppSteps
public import Wandler.Proof.Clock
public import Wandler.Proof.Health
public import Wandler.Proof.Input
public import Wandler.Proof.Json.Access
public import Wandler.Proof.Json.Http
public import Wandler.Proof.Json.Init
public import Wandler.Proof.Json.Lists
public import Wandler.Proof.Kv
public import Wandler.Proof.Program
public import Wandler.Proof.Request
public import Wandler.Proof.Retry
public import Wandler.Proof.Url
public import Wandler.GeneratedProof.github_com.iasakura.wandler.examples.relay

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Wandler.Relay

open Perennial

/-! ## The application with its state in the database -/

instance : Pos.Countable Item :=
  .ofInjective (fun x => Pos.Countable.encode (x.name, x.value)) fun s t h => by
    have h := Pos.encode_inj h
    cases s; cases t; simpa using h

instance : Pos.Countable State :=
  .ofInjective (fun x => Pos.Countable.encode (x.items, x.delivered)) fun s t h => by
    have h := Pos.encode_inj h
    cases s; cases t; simpa using h

/-- A result as numbers, to show that there are countably many. -/
def Result.code : Result → Nat × Bytes
  | .accepted => (0, [])
  | .conflict => (1, [])
  | .pending => (2, [])
  | .delivered => (3, [])
  | .missing => (4, [])
  | .picked value => (5, value)
  | .marked => (6, [])
  | .healthy => (7, [])
  | .unavailable => (8, [])

instance : Pos.Countable Result :=
  .ofInjective (fun result => Pos.Countable.encode result.code) fun s t h => by
    have h := Pos.encode_inj h
    cases s <;> cases t <;> simp_all [Result.code]

/-- The server that a process with these settings delivers to: the setting `target`, or `localhost:8081` if
that is not set. -/
def targetOf (settings : Settings) : Bytes :=
  if settings (go!"target") = [] then ascii "localhost:8081" else settings (go!"target")

/-- The application that delivers to the server at `target`, with its state in the database. -/
abbrev stored (target : Bytes) : ServiceApp where
  State := State
  Action := Action
  Result := Result
  Job := Bytes
  initial := ⟨[], []⟩
  step := Step
  procedure := routedProcedure routes
  work := deliver target
  Stores := Stores
  unavailable := .unavailable
  refuses _ _ := .unavailable
  configured settings := targetOf settings = target

theorem Result.response_valid (result : Result) : result.response.Valid := by
  cases result <;> exact Response.json_valid (by omega) (by omega)

/-- What a `GET` finds, as a function of what its view sees. -/
def look (store : KvStore) (name : Bytes) : Result :=
  match store !! (ascii "items", name) with
  | none => .missing
  | some _ => if (store !! (ascii "delivered", name)).isSome then .delivered else .pending

theorem step_look {store : KvStore} {state : State} (stores : Stores store state) (name : Bytes) :
    Step state (.get name) (look store name) state := by
  unfold look
  split
  · next none => exact .getMissing (stores.noItem none)
  · next value some =>
    have mem := stores.item.1 some
    split
    · next isDelivered => exact .getDelivered (item := ⟨name, value⟩) mem (stores.isDelivered.1 isDelivered)
    · next notDelivered =>
      exact .getPending (item := ⟨name, value⟩) mem fun h => notDelivered (stores.isDelivered.2 h)

end Wandler.Relay

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.examples.relay

section initialization
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.relay.Assumptions]

package_initialization pkg_id.github_com.iasakura.wandler.examples.relay

end initialization

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.relay.Assumptions]

variable (names : JobNames) (target : Bytes)

/-! ## The line: how many deliveries requests may begin, and whether the other server takes items

The proofs need to know nothing of these numbers: any thread may use the line at any time. -/

/-- What the lock of the line at `l` protects. -/
def lineInv (l : Loc) : IProp GF :=
  iprop(∃ (free : w64) (took : Bool),
    "free" ∷ structFieldRef line go!"free" l ↦ free ∗ "took" ∷ structFieldRef line go!"took" l ↦ took)

/-- `l` is a line. Any number of threads may use it. -/
def isLine (l : Loc) : IProp GF :=
  iprop(∃ lock : internal.sync.LockNames,
    sync.isMutex lock (structFieldRef line go!"mu" l) (lineInv l))

instance isLine_persistent (l : Loc) : Persistent (isLine (GF := GF) l) := by
  unfold isLine; infer_instance

theorem wp_line_begin (l : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.relay ∗ isLine l }}
      (App (Val (l @!! go.GoType.PointerType line.ty @!! go!"begin")) (Val #()))
    {{ (may : Bool), RET #may; True }} := by
  wp_start as #Hline
  unfold isLine
  icases Hline with ⟨%lock, #Hlock⟩
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hlock] as ⟨Hlocked, Hinv⟩
  unfold lineInv
  iNamed Hinv
  wp_auto
  wp_if_destruct
  all_goals
    wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked free took]
    · inext
      iexists _, _
      iframe
    iapply HΦ; itrivial

theorem wp_line_end (l : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.relay ∗ isLine l }}
      (App (Val (l @!! go.GoType.PointerType line.ty @!! go!"end")) (Val #()))
    {{ RET #(); True }} := by
  wp_start as #Hline
  unfold isLine
  icases Hline with ⟨%lock, #Hlock⟩
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hlock] as ⟨Hlocked, Hinv⟩
  unfold lineInv
  iNamed Hinv
  wp_auto
  wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked free took]
  · inext
    iexists _, _
    iframe
  iapply HΦ; itrivial

theorem wp_line_taken (l : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.relay ∗ isLine l }}
      (App (Val (l @!! go.GoType.PointerType line.ty @!! go!"taken")) (Val #()))
    {{ RET #(); True }} := by
  wp_start as #Hline
  unfold isLine
  icases Hline with ⟨%lock, #Hlock⟩
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hlock] as ⟨Hlocked, Hinv⟩
  unfold lineInv
  iNamed Hinv
  wp_auto
  wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked free took]
  · inext
    iexists _, _
    iframe
  iapply HΦ; itrivial

theorem wp_line_hasTaken (l : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.relay ∗ isLine l }}
      (App (Val (l @!! go.GoType.PointerType line.ty @!! go!"hasTaken")) (Val #()))
    {{ (took : Bool), RET #took; True }} := by
  wp_start as #Hline
  unfold isLine
  icases Hline with ⟨%lock, #Hlock⟩
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hlock] as ⟨Hlocked, Hinv⟩
  unfold lineInv
  iNamed Hinv
  wp_auto
  wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked free took]
  · inext
    iexists _, _
    iframe
  iapply HΦ; itrivial

/-! ## The server -/

/-- The functions of the server at `s`, which delivers to `target`, may be called. -/
def isServer (s : Loc) : IProp GF :=
  iprop(∃ (server : server),
    "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.relay ∗
    "#Hs" ∷ s ↦□ server ∗
    "#Hstop" ∷ isStop server.stop' ∗
    "#Hhealth" ∷ wandler.isHealth server.health' ∗
    "#Hline" ∷ isLine server.line' ∗
    "%Htarget" ∷ ⌜server.target' = target⌝ ∗
    "%Hfew" ∷ ⌜uint.nat server.atOnce' < 2 ^ 31 - 1⌝ ∗
    "#Hshared" ∷ (Relay.stored target).shared names)

instance isServer_persistent (s : Loc) : Persistent (isServer (GF := GF) names target s) := by
  unfold isServer named; infer_instance

/-! ## Reading and answering -/

/-- `readValue` returns what `valueOf?` is. -/
theorem wp_readValue (r : Loc) (request : Wandler.Request) :
    {{ (ownRequest r request : IProp GF) }} (App (Val (@! readValue)) (Val #r))
    {{ (value : GoString) (ok : Bool), RET (PairV #value #ok);
        ⌜Relay.valueOf? request = if ok then some value else none⌝ }} := by
  wp_start as Hr
  wp_auto
  wp_apply json.wp_Body $$ [$Hr] as %body %isJson ⟨-, Hbody⟩
  cases Hjson : request.json with
  | none =>
    icases Hbody with %Hbody
    subst Hbody
    wp_auto
    iapply HΦ $$ %([]) %false
    ipureintro
    unfold Relay.valueOf?; rw [Hjson]; rfl
  | some value =>
    icases Hbody with ⟨%Hok, #Hbody⟩
    subst Hok
    wp_auto
    wp_apply json.wp_Value_Get $$ [$Hbody] as %member #Hmember
    wp_apply json.wp_Value_AsString $$ [$Hmember] as %text %isText %same
    iapply HΦ $$ %text %isText
    ipureintro
    unfold Relay.valueOf?; rw [Hjson]; exact same

theorem wp_respondValue (w : Loc) (status : Nat) (value : GoString)
    (valid : 200 ≤ status ∧ status ≤ 599) :
    {{ (ownWriter w .initial : IProp GF) }}
      (App (App (App (Val (@! respondValue)) (Val #w)) (Val #(W64 (status : Int)))) (Val #value))
    {{ RET #(); ownWriter w (.json status (Relay.valueJson value)) }} := by
  wp_start as Hw
  wp_auto
  wp_apply json.wp_String as %text #Htext
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply json.wp_Object _ _ _ [(go!"value", .string value)] $$ [$Hsl] as %object #Hobject
  · iapply json.areMembers_cons
    iframe Htext
    iapply json.areMembers_nil
  wp_apply json.wp_Respond w status object _ valid $$ [$Hw $Hobject] as Hw
  iapply HΦ
  rw [show Relay.valueJson value = .object [(go!"value", .string value)] from rfl]
  iexact Hw

theorem wp_unavailable (w : Loc) :
    {{ (ownWriter w .initial : IProp GF) }} (App (Val (@! unavailable)) (Val #w))
    {{ RET #(); ownWriter w Relay.Result.unavailable.response }} := by
  wp_start as Hw
  wp_auto
  wp_apply json.wp_RespondError w 503 _ (by omega) $$ [$Hw] as Hw
  iapply HΦ
  rw [show Relay.Result.unavailable.response = Wandler.errorResponse 503 go!"try again" from rfl]
  iexact Hw

/-! ## The requests -/

/-- `GET /items/NAME` -/
theorem wp_get (w : Loc) (name : GoString) :
    (Relay.stored target).Answers (GF := GF) names pkg_id.github_com.iasakura.wandler.examples.relay w
      (Relay.act (.get name)) (App (App (Val (@! get)) (Val #w)) (Val #name)) := by
  intro requestId
  wp_start as ⟨#Hshared, Hw, Hleft⟩
  wp_auto
  wp_apply (Relay.stored target).wp_BeginView names (.request requestId) (.get name) _
    (Relay.look · name) (fun store state stores => Relay.step_look stores name)
    $$ [$Hshared $Hleft] as %v %sees ⟨Hv, Hleft⟩
  wp_apply kv.wp_View_Get $$ [$Hv] as %item ⟨Hv, %isItem⟩
  wp_apply kv.wp_View_Get $$ [$Hv] as %noted ⟨Hv, %isNoted⟩
  wp_apply kv.wp_View_End $$ [$Hv]
  cases sees with
  | none =>
    rw [Option.isSome_none]
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    service_answer (Relay.stored target) (Relay.Result.response_valid .unavailable)
  | some store =>
  obtain rfl : item = store !! (go!"items", name) := isItem store rfl
  obtain rfl : noted = store !! (go!"delivered", name) := isNoted store rfl
  clear isItem isNoted
  dsimp only
  rw [Option.isSome_some]
  wp_auto
  cases isItem : store !! (go!"items", name) with
  | none =>
    rw [show Relay.look store name = .missing by unfold Relay.look; rw [show store !! (ascii "items", name) = none from isItem]]
    rw [Option.isSome_none]
    wp_auto
    wp_apply json.wp_RespondError w 404 _ (by omega) $$ [$Hw] as Hw
    service_answer (Relay.stored target) (Relay.Result.response_valid .missing)
  | some value =>
    rw [Option.isSome_some]
    wp_auto
    cases isDelivered : (store !! (go!"delivered", name)).isSome with
    | true =>
      rw [show Relay.look store name = .delivered by
        unfold Relay.look; rw [show store !! (ascii "items", name) = some value from isItem]
        exact ite_eq_left isDelivered]
      wp_auto
      wp_apply wp_respondValue w 200 _ (by omega) $$ [$Hw] as Hw
      service_answer (Relay.stored target) (Relay.Result.response_valid .delivered)
    | false =>
      rw [show Relay.look store name = .pending by
        unfold Relay.look; rw [show store !! (ascii "items", name) = some value from isItem]
        exact ite_eq_right (by rw [show (store !! (ascii "delivered", name)).isSome = false from isDelivered]; decide)]
      wp_auto
      wp_apply wp_respondValue w 200 _ (by omega) $$ [$Hw] as Hw
      service_answer (Relay.stored target) (Relay.Result.response_valid .pending)

/-! ## A delivery -/

/-- `question` makes the request that delivers the item. -/
theorem wp_question (name value : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.relay }}
      (App (App (Val (@! question)) (Val #name)) (Val #value))
    {{ (r : Loc), RET #r; ownRequest r { Relay.question ⟨name, value⟩ with proto := go!"" } }} := by
  wp_start
  wp_auto
  iapply HΦ
  unfold ownRequest
  iexists slice.nil, go!""
  ihave Hnil : (slice.nil ↦* ([] : List Wandler.Field).map Wandler.Field.toGo : IProp GF) $$ []
  · rw [List.map_nil]; iapply ownSlice_nil
  rw [show ({ Relay.question ⟨name, value⟩ with proto := go!"" } : Wandler.Request) =
    Wandler.Request.mk go!"POST" (go!"/items/" ++ name) [] value go!"" from rfl]
  iframe

/-- A delivery of the item `name`: the three steps of `Relay.deliver`. It ends where the database fails, the
item is noted as delivered already, the other server does not answer, or its answer is not 200. Where the
item is noted as delivered, the first transaction is given up, which is the result `unavailable` in the
model. -/
theorem wp_deliver (s : Loc) (name : GoString) :
    (Relay.stored target).Works (GF := GF) names (isServer names target s) name
      (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"deliver")) (Val #name)) := by
  intro number
  wp_start as ⟨#Hserver, Hleft⟩
  rw [show (Relay.stored target).work name = Relay.deliver target name from rfl]
  unfold isServer Relay.deliver
  iNamed Hserver
  iStructNamed Hs
  wp_auto
  ipersist name
  irename value => Hvalue
  -- the first transaction: look for the value of the item
  wp_apply (Relay.stored target).wp_DoOrStop names (.job number) (.pick name) _ _ _ _
    iprop(∃ old : GoString, value_ptr ↦ old)
    (fun result => iprop(∃ found : GoString, ⌜result = .picked found⌝ ∗ value_ptr ↦ found))
    (fun _ => by iintro ⟨%found, -, Hvalue⟩; iexists found; iexact Hvalue)
    $$ [$Hshared $Hstop $Hleft Hvalue] as %found Hout
  · isplitl [Hvalue]
    · iexists _; iexact Hvalue
    iintro !> %t %Ψ !> ⟨⟨%old, Hvalue⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply (Relay.stored target).wp_Get names t _ _ _ $$ [$Hshared $Ht] as %seen Ht
    cases isSeen : seen.join with
    | none =>
      simp only [Option.isSome_none, Option.getD_none]
      wp_auto
      iapply HΨ $$ %false
      iframe Ht
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexists _; iframe
    | some stored =>
      simp only [Option.isSome_some, Option.getD_some]
      wp_auto
      -- an item that is noted as delivered is not delivered again
      wp_apply (Relay.stored target).wp_Get names t _ _ _ $$ [$Hshared $Ht] as %noted Ht
      iapply HΨ $$ %(!noted.join.isSome)
      iframe Ht
      cases noted.join.isSome with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        iexists _; iframe
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        iexists .picked stored
        isplitr
        · ipureintro
          intro store state stores current
          rw [KvTxn.current_read, KvTxn.current_read] at current
          obtain ⟨⟨-, rfl⟩, -⟩ := current
          have here : store !! (ascii "items", name) = some stored := isSeen
          exact ⟨state, .pick (item := ⟨name, stored⟩) (stores.item.1 here), stores⟩
        · iexists stored
          iframe
          ipureintro; rfl
  cases found with
  | false =>
    wp_auto
    iapply HΦ; itrivial
  | true =>
  simp only [↓reduceIte]
  icases Hout with ⟨%result, Hleft, %value, %isPicked, Hvalue⟩
  subst isPicked
  wp_auto
  -- the question to the other server
  wp_apply wp_question name value $$ [$Hpkg] as %r Hr
  rw [Htarget]
  wp_apply (Relay.stored target).wp_Ask names (.job number) target r
    (Relay.question ⟨name, value⟩) go!"" _ _ $$ [$Hshared $Hr $Hleft] as %answer %ok ⟨-, Hanswer⟩
  cases ok with
  | false =>
    wp_auto
    iapply HΦ; itrivial
  | true =>
  simp only [↓reduceIte]
  icases Hanswer with ⟨%response, Hanswer, Hleft⟩
  unfold ownAnswer
  icases Hanswer with ⟨%fields, Hanswer, -, %small⟩
  wp_auto
  by_cases is200 : response.status = 200
  rotate_left
  · rw [decide_false_of (show ¬ W64 (response.status : Int) = W64 200 by word)]
    wp_auto
    iapply HΦ; itrivial
  rw [decide_true_of (show W64 (response.status : Int) = W64 200 by rw [is200]; rfl)]
  wp_auto
  rw [ite_eq_left is200]
  wp_apply wp_line_taken $$ [$Hpkg $Hline]
  -- the second transaction: note that the item is delivered, and that it does not wait
  wp_apply (Relay.stored target).wp_DoOrStop names (.job number) (.mark name) _ _ _ _
    iprop(True) (fun _ => iprop(True)) (fun _ => by iintro -; itrivial)
    $$ [$Hshared $Hstop $Hleft] as %marked -
  · isplitr
    · itrivial
    iintro !> %t %Ψ !> ⟨-, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply kv.wp_Put $$ [$Ht] as Ht
    wp_apply kv.wp_Delete $$ [$Ht] as Ht
    iapply HΨ $$ %true
    iframe Ht
    simp only [↓reduceIte]
    iexists .marked
    isplitl []
    · ipureintro
      intro store state stores current
      refine ⟨_, .mark, ?_⟩
      simp only [KvTxn.apply_put, KvTxn.apply_delete]
      exact stores.mark name
    · itrivial
  iapply HΦ; itrivial

/-- `deliverNext` begins a delivery for each item that it finds in the table `waiting`, each in a thread of its own,
and waits for them. What it finds does not matter: a delivery reads its item itself. -/
theorem wp_deliverNext (s : Loc) (after : GoString) :
    {{ isServer (GF := GF) names target s }}
      (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"deliverNext")) (Val #after))
    {{ (last : GoString), RET #last; True }} := by
  wp_start as #Hserver
  unfold isServer
  iNamed Hserver
  iStructNamed Hs
  wp_auto
  ipersist s
  wp_apply kv.wp_Begin as %t Ht
  wp_apply (Relay.stored target).wp_List names t _ _ _ _ $$ [$Hshared $Ht]
    as %seen %rows ⟨%fits, Hrows, Ht⟩
  wp_apply kv.wp_Abort $$ [$Ht]
  generalize seen.getD [] = found at fits ⊢
  ihave %Hlen := ownSlice_len $$ Hrows
  simp only [List.length_map] at Hlen
  have few : found.length < 2 ^ 31 - 1 := Nat.lt_of_le_of_lt fits Hfew
  clear fits
  wp_if_destruct
  · iapply HΦ; itrivial
  have isSome : found ≠ [] := fun h => by
    subst h
    exact Hif (by simp only [List.length_nil] at Hlen; word)
  imod sync.init_WaitGroup (sync.join.wgjN.@"wg") deliveries_ptr $$ deliveries with ⟨%groupNames, Hgroup⟩
  imod sync.join.init deliveries_ptr groupNames $$ Hgroup with Hgroup
  ihave HJ : (∃ (begun : Nat) (P : IProp GF), "i" ∷ i_ptr ↦ W64 (begun : Int) ∗
      "Hrows" ∷ rows ↦* found.map KvRow.toGo ∗
      "Hgroup" ∷ sync.join.ownAdder deliveries_ptr (W32 (begun : Int)) P ∗
      "%Hbegun" ∷ ⌜begun ≤ found.length⌝ : IProp GF) $$ [i Hrows Hgroup]
  · iexists 0, iprop(True)
    iframe
    ipureintro; exact Nat.zero_le _
  wp_for HJ
  by_cases more : begun < found.length
  · rw [loop_on (by word)]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index rows _ _ _ found[begun].toGo (by word) $$ [Hrows] as Hrows
    · iframe Hrows
      ipureintro
      rw [show (sint.Z (W64 (begun : Int))).toNat = begun by word, List.getElem?_map,
        List.getElem?_eq_getElem more]
      rfl
    iStructNamed row
    ipersist Key
    wp_apply sync.join.WaitGroup.wp_Add iprop(True) deliveries_ptr P (W32 (begun : Int))
      $$ [$Hgroup] as ⟨Hgroup, Hdone⟩
    · ipureintro; word
    wp_apply wp_fork $$ [Hdone]
    · wp_auto
      -- a delivery of this item: a job, which begins here
      wp_apply (Relay.stored target).works_any names (isServer names target s) found[begun].1 _
        (wp_deliver names target s found[begun].1) $$ []
      · iframe Hshared
        unfold isServer
        iexists _
        iframe #
        ipureintro; exact ⟨Htarget, Hfew⟩
      wp_apply sync.join.WaitGroup.wp_Done iprop(True) deliveries_ptr $$ [$Hdone]
      itrivial
    wp_for_post
    iframe
    iexists begun + 1, _
    rw [show W64 ((begun + 1 : Nat) : Int) = W64 (begun : Int) + W64 1 by word,
      show W32 ((begun + 1 : Nat) : Int) = W32 (begun : Int) + W32 1 by word]
    iframe
    ipureintro; exact more
  · obtain rfl : begun = found.length := by omega
    rw [loop_off (by word)]
    wp_auto
    wp_apply sync.join.WaitGroup.wp_Wait P _ deliveries_ptr $$ [$Hgroup] as -
    rw [ite_eq_left (by word)]
    have isLast : (found.map KvRow.toGo)[(sint.Z (rows.len - W64 1)).toNat]? =
        some (found.getLast isSome).toGo := by
      rw [show (sint.Z (rows.len - W64 1)).toNat = found.length - 1 by word, List.getElem?_map,
        List.getLast_eq_getElem, List.getElem?_eq_getElem]
      rfl
    icases ownSlice_elem_acc _ _ rows _ _ (by word) isLast $$ Hrows with ⟨Hlast, -⟩
    iStructNamed Hlast
    wp_auto
    iapply HΦ; itrivial

/-- `redeliver` calls `deliverNext` again and again, whatever it finds and however long it waits between. -/
theorem wp_redeliver (s : Loc) :
    {{ isServer (GF := GF) names target s }}
      (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"redeliver")) (Val #()))
    {{ RET #(); True }} := by
  wp_start as #Hserver
  unfold isServer
  iNamed Hserver
  iStructNamed Hs
  wp_auto
  ipersist s
  ihave HI : (∃ (after : GoString) (wait : w64), "after" ∷ after_ptr ↦ after ∗
      "wait" ∷ wait_ptr ↦ wait : IProp GF) $$ [after wait]
  · iexists _, _
    iframe
  wp_for HI
  wp_apply wandler.wp_Health_Serving $$ [$Hhealth] as %serving -
  cases serving with
  | false =>
    rw [loop_false]
    wp_auto
    iapply HΦ; itrivial
  | true =>
  rw [loop_true]
  wp_auto
  wp_apply wp_deliverNext names target s $$ [] as %last -
  · unfold isServer
    iexists _
    iframe #
    ipureintro; exact ⟨Htarget, Hfew⟩
  wp_if_destruct
  · wp_apply clock.wp_Sleep
    wp_for_post
    iframe
    iexists _, _
    iframe
  wp_apply wp_line_hasTaken $$ [$Hpkg $Hline] as %took -
  cases took with
  | true =>
    wp_auto
    wp_for_post
    iframe
    iexists _, _
    iframe
  | false =>
    wp_auto
    wp_apply clock.wp_Sleep
    wp_if_destruct
    all_goals
      wp_for_post
      iframe
      iexists _, _
      iframe

/-! ## Taking an item -/

/-- `PUT /items/NAME`, when the request is as it has to be: the item is taken when the transaction commits,
and then a delivery may begin, in a thread of its own. -/
theorem wp_put (s w : Loc) (name value : GoString) (requestId : ReqId) :
    {{ isServer (GF := GF) names target s ∗ ownWriter w .initial ∗
        (Relay.stored target).left names (.request requestId) (Relay.act (.put ⟨name, value⟩)) }}
      (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"put")) (Val #w)) (Val #name))
        (Val #value))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        (Relay.stored target).left names (.request requestId) (.respond response) }} := by
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  unfold isServer
  iNamed Hserver
  iStructNamed Hs
  wp_auto
  ipersist s
  ipersist name
  ipersist value
  irename same => Hsame
  wp_apply (Relay.stored target).wp_DoOrStop names (.request requestId) (.put ⟨name, value⟩) _ _ _ _
    iprop(∃ old : Bool, same_ptr ↦ old)
    (fun result => iprop(∃ isSame : Bool,
      ⌜result = if isSame then Relay.Result.accepted else .conflict⌝ ∗ same_ptr ↦ isSame))
    (fun _ => by iintro ⟨%isSame, -, Hsame⟩; iexists isSame; iexact Hsame)
    $$ [$Hshared $Hstop $Hleft Hsame] as %committed Hout
  · isplitl [Hsame]
    · iexists _; iexact Hsame
    -- The transaction looks for the name, and writes the item if there is none.
    iintro !> %t %Ψ !> ⟨⟨%old, Hsame⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply (Relay.stored target).wp_Get names t _ _ _ $$ [$Hshared $Ht] as %seen Ht
    cases isSeen : seen.join with
    | some kept =>
      simp only [Option.isSome_some, Option.getD_some]
      wp_auto
      iapply HΨ $$ %true
      iframe Ht
      simp only [↓reduceIte]
      iexists (if decide (kept = value) then .accepted else .conflict)
      isplitr
      · ipureintro
        intro store state stores current
        rw [KvTxn.current_read] at current
        obtain ⟨-, rfl⟩ := current
        have mem := stores.item.1 (show store !! (ascii "items", name) = some kept from isSeen)
        by_cases isSame : kept = value
        · subst isSame
          rw [decide_true_of rfl]
          exact ⟨state, .putAgain mem, stores⟩
        · rw [decide_false_of isSame]
          exact ⟨state, .putOther (item := ⟨name, value⟩) (other := ⟨name, kept⟩) mem rfl isSame, stores⟩
      · iexists decide (kept = value)
        iframe
        ipureintro; rfl
    | none =>
      simp only [Option.isSome_none, Option.getD_none]
      wp_auto
      wp_apply kv.wp_Put $$ [$Ht] as Ht
      wp_apply kv.wp_Put $$ [$Ht] as Ht
      iapply HΨ $$ %true
      iframe Ht
      simp only [↓reduceIte]
      iexists .accepted
      isplitr
      · ipureintro
        intro store state stores current
        rw [KvTxn.current_write, KvTxn.current_write, KvTxn.current_read] at current
        obtain ⟨-, rfl⟩ := current
        have isNew := stores.noItem (show store !! (ascii "items", name) = none from isSeen)
        refine ⟨_, .put (item := ⟨name, value⟩) isNew, ?_⟩
        simp only [KvTxn.apply_put, KvTxn.apply_read, KvTxn.apply_empty]
        exact stores.put ⟨name, value⟩ isNew
      · iexists true
        iframe
        ipureintro; rfl
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hout with ⟨Hleft, -⟩
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    service_answer (Relay.stored target) (Relay.Result.response_valid .unavailable)
  | true =>
  simp only [↓reduceIte]
  icases Hout with ⟨%result, Hleft, %isSame, %isResult, Hsame⟩
  subst isResult
  wp_auto
  cases isSame with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply json.wp_RespondError w 409 _ (by omega) $$ [$Hw] as Hw
    service_answer (Relay.stored target) (Relay.Result.response_valid .conflict)
  | true =>
    simp only [↓reduceIte]
    wp_auto
    wp_apply wp_line_begin $$ [$Hpkg $Hline] as %may -
    cases may with
    | false =>
      wp_auto
      wp_apply wp_respondValue w 202 _ (by omega) $$ [$Hw] as Hw
      service_answer (Relay.stored target) (Relay.Result.response_valid .accepted)
    | true =>
      wp_auto
      -- the delivery: a job, which begins here
      wp_apply wp_fork
      · wp_auto
        wp_apply (Relay.stored target).works_any names (isServer names target s) name _
          (wp_deliver names target s name) $$ []
        · iframe Hshared
          unfold isServer
          iexists _
          iframe #
          ipureintro; exact ⟨Htarget, Hfew⟩
        wp_apply wp_line_end $$ [$Hpkg $Hline]
        itrivial
      wp_apply wp_respondValue w 202 _ (by omega) $$ [$Hw] as Hw
      service_answer (Relay.stored target) (Relay.Result.response_valid .accepted)

/-! ## The functions of the routes -/

theorem servePut_does (s : Loc) :
    isServer (GF := GF) names target s ⊢
      (Relay.app target).does names.calls.app
        (methods (go.GoType.PointerType server.ty) go!"servePut" #s)
        fun request values => match Relay.valueOf? request with
          | some value =>
            if IsName (segmentOf values (ascii "name")) then
              Relay.act (.put ⟨segmentOf values (ascii "name"), value⟩)
            else .respond Relay.badItem
          | none => .respond Relay.badItem := by
  iintro #Hserver
  wp_route
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
  rw [show (Param.values values go!"name").headD [] = segmentOf values (ascii "name") from rfl]
  generalize segmentOf values (ascii "name") = name
  wp_apply wp_readValue $$ [$Hr] as %value %ok %isValue
  rw [isValue]
  cases ok with
  | false =>
    wp_auto
    wp_apply json.wp_RespondError w 400 _ (by omega) $$ [$Hw] as Hw
    iapply HΦ $$ %Relay.badItem
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe
    ipureintro; exact Response.json_valid (by omega) (by omega)
  | true =>
    wp_auto
    wp_apply input.wp_IsName
    simp only [↓reduceIte]
    by_cases isName : IsName name
    · rw [decide_true_of isName, ite_eq_left isName]
      wp_auto
      wp_apply wp_put names target s w name value requestId $$ [$Hserver $Hw $Hleft]
        as %response Hanswer
      iapply HΦ $$ Hanswer
    · rw [decide_false_of isName, ite_eq_right isName]
      wp_auto
      wp_apply json.wp_RespondError w 400 _ (by omega) $$ [$Hw] as Hw
      iapply HΦ $$ %Relay.badItem
      iframe
      ipureintro; exact Response.json_valid (by omega) (by omega)

theorem serveGet_does (s : Loc) :
    isServer (GF := GF) names target s ⊢
      (Relay.app target).does names.calls.app
        (methods (go.GoType.PointerType server.ty) go!"serveGet" #s)
        fun _ values => Relay.act (.get (segmentOf values (ascii "name"))) := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  wp_route
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
  rw [show (Param.values values go!"name").headD [] = segmentOf values (ascii "name") from rfl]
  wp_apply wp_get names target w _ requestId $$ [$Hpkg $Hshared $Hw $Hleft] as %response Hanswer
  iapply HΦ $$ Hanswer

/-- `serveHealth` answers 200 or 503, as `Serving` says. The model allows both. -/
theorem serveHealth_does (s : Loc) :
    isServer (GF := GF) names target s ⊢
      (Relay.app target).does names.calls.app
        (methods (go.GoType.PointerType server.ty) go!"serveHealth" #s)
        fun _ _ => Relay.act .health := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iStructNamed Hs
  wp_route
  iapply wp_fupd
  wp_apply json.wp_RespondHealth $$ [$Hhealth $Hw] as %serving Hw
  let result : Relay.Result := if serving then .healthy else .unavailable
  imod (Relay.stored target).take names (.request requestId) .health _ result
    (fun _ => by cases serving <;> constructor) $$ Hshared Hleft with Hleft
  imodintro
  rw [show healthResponse serving = result.response by cases serving <;> rfl]
  service_answer (Relay.stored target) (Relay.Result.response_valid result)

/-! ## The handler -/

/-- `New` makes a handler that follows the model, if the database holds its state. -/
theorem wp_New (interval atOnce : w64) (stop : GoFunc) (health : Loc)
    (few : uint.nat atOnce < 2 ^ 31 - 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.relay ∗
        isStop stop ∗ wandler.isHealth health ∗ (Relay.stored target).shared names }}
      (App (App (App (App (App (Val (@! New)) (Val #(target : GoString))) (Val #interval)) (Val #atOnce))
        (Val #stop)) (Val #health))
    {{ (m : Loc), RET #m; (Relay.app target).serves names.calls.app m }} := by
  wp_start as ⟨#Hstop, #Hhealth, #Hshared⟩
  wp_auto
  irename «$r0» => Hs
  generalize «$r0_ptr» = s at *
  ipersist Hs
  ipersist s
  iapply wp_fupd
  -- the line
  irename «$v5» => Hl
  generalize «$v5_ptr» = l at *
  iStructNamed Hl
  imod sync.init_Mutex (lineInv l) ⊤ (structFieldRef line go!"mu" l) $$ mu [free took] with ⟨%lock, #Hlock⟩
  · inext
    unfold lineInv
    iexists _, _
    iframe
  ihave #Hline : (isLine l : IProp GF) $$ []
  · unfold isLine
    iexists lock
    iframe #
  -- the server goes on with the deliveries that are left, and tries them again and again
  wp_apply wp_fork
  · wp_auto
    wp_apply wp_redeliver names target s $$ []
    · unfold isServer
      iexists _
      iframe #
      isplitr
      · iexact Hline
      ipureintro; exact ⟨rfl, few⟩
    itrivial
  wp_apply wandler.wp_NewMux as %m Hmux
  let method (name : GoString) : GoFunc := methods (go.GoType.PointerType server.ty) name #s
  let functions := [method go!"servePut", method go!"serveGet", method go!"serveHealth"]
  wp_add_routes m functions Relay.routes
  imod (Relay.app target).serves_of_routes names.calls.app m functions Relay.routes rfl
    (isServer names target s)
    (each_does [servePut_does names target s, serveGet_does names target s,
      serveHealth_does names target s]) $$ Hmux [] with #Hserves
  · unfold isServer
    iexists _
    iframe #
    isplitr
    · iexact Hline
    ipureintro; exact ⟨rfl, few⟩
  imodintro
  iapply HΦ $$ Hserves

end proof

end github_com.iasakura.wandler.examples.relay

end Perennial
