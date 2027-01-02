/-
The handlers of examples/booking/booking.go follow the model of `Wandler/Examples/Booking.lean`.

The server keeps nothing in memory. The state of the model, the lists of what was made and what was cancelled, is in
an invariant with what the database holds, and `Rooms.Stores` says how the two agree (`Rooms.stored`, a `StoredApp`
of `Wandler/App/Stored.lean`).

* A list takes its action when its view begins, and has the calendar of that moment (`Rooms.look`).
* A `PUT` or a `DELETE` takes its action when its transaction commits. `wp_enter` and `wp_remove` say what the
  transaction has found out, and that it does what the model allows (`StoredApp.Commits`). That no row of the calendar
  is in the way is part of what the transaction has read: if another has put one there, it does not commit
  (`KvTxn.Current`).
* If the database fails, the request takes the action with the result `unavailable`.

`serveX_does` says for each route that its function does what the model says, and `wp_New` that the handler that `New`
makes follows the model.
-/
module

public import Wandler.App.Stored
public import Wandler.Examples.BookingHistory
public import Wandler.Examples.BookingRowsProof
public import Wandler.Proof.Health

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Wandler.Rooms

open Perennial

instance : Inhabited Booking := ⟨⟨[], 0, 0, []⟩⟩

instance : Pos.Countable Booking :=
  .ofInjective (fun x => Pos.Countable.encode (x.id, x.start, x.stop, x.name)) fun s t h => by
    have h := Pos.encode_inj h
    cases s; cases t; simpa using h

instance : Pos.Countable Made :=
  .ofInjective (fun x => Pos.Countable.encode (x.room, x.booking, x.digest)) fun s t h => by
    have h := Pos.encode_inj h
    cases s; cases t; simpa using h

instance : Pos.Countable State :=
  .ofInjective (fun x => Pos.Countable.encode (x.made, x.cancelled)) fun s t h => by
    have h := Pos.encode_inj h
    cases s; cases t; simpa using h

/-- A result as numbers, to show that there are countably many. -/
def Result.code : Result → Nat × List Booking
  | .booked booking => (0, [booking])
  | .used => (1, [])
  | .gone => (2, [])
  | .taken => (3, [])
  | .cancelled => (4, [])
  | .missing => (5, [])
  | .refused => (6, [])
  | .listed bookings => (7, bookings)
  | .healthy => (8, [])
  | .unavailable => (9, [])

instance : Pos.Countable Result :=
  .ofInjective (fun result => Pos.Countable.encode result.code) fun s t h => by
    have h := Pos.encode_inj h
    cases s <;> cases t <;> simp_all [Result.code]

instance : Pos.Countable app.State := inferInstanceAs (Pos.Countable State)
instance : Pos.Countable app.Result := inferInstanceAs (Pos.Countable Result)

/-- The bookings, with their state in the database. -/
abbrev stored : StoredApp where
  app := app
  Stores := Stores
  response _ result := result.response
  response_valid _ result := by cases result <;> exact Response.json_valid (by omega) (by omega)
  unavailable := .unavailable
  refuses _ _ := .unavailable

/-! ## What the transactions have found out -/

/-- The ID is used: a transaction that only reads finds out what has become of the booking. -/
theorem commits_used {wanted : Made} (valid : wanted.Valid) {row old : Bytes} {isCancelled : Bool}
    {txn : KvTxn} (reads : ∀ store, txn.Current store →
      store !! ((Table.bookings wanted.room).name, wanted.booking.id) = some row ∧
      (store !! ((Table.digests wanted.room).name, wanted.booking.id)).getD [] = old ∧
      (store !! ((Table.cancelled wanted.room).name, wanted.booking.id)).isSome = isCancelled)
    (writes : txn.writes = []) :
    stored.Commits txn (.book wanted)
      (if row = wanted.booking.row ∧ old = wanted.digest then
        if isCancelled then .gone else .booked wanted.booking else .used) := by
  intro store state stores current
  obtain ⟨isRow, isDigest, isCancelled⟩ := reads store current
  refine ⟨state, ?_, by rw [KvTxn.apply_of_writes_nil writes]; exact stores⟩
  obtain ⟨other, mem, same, rfl⟩ := (stores.bookings _ _ _).1 isRow
  have found := (stores.digests wanted.room wanted.booking.id other.digest).2 ⟨other, mem, same, rfl⟩
  rw [found, Option.getD_some] at isDigest
  subst isDigest isCancelled
  split
  · rename_i equal
    have isBooking := Booking.row_injective (stores.sound.valid _ mem).id valid.id equal.1
    obtain rfl : other = wanted := by
      cases other; cases wanted; cases isBooking; cases same.1; cases equal.2; rfl
    split
    · rename_i gone; exact .bookGone mem ((stores.cancelled _ _).1 gone)
    · rename_i stands; exact .bookAgain mem fun gone => stands ((stores.cancelled _ _).2 gone)
  · rename_i differs
    exact .bookUsed mem same.1 same.2 fun same => differs (by rw [same]; exact ⟨rfl, rfl⟩)

/-- No booking has the ID. -/
theorem Stores.none_made {store : KvStore} {state : State} (stores : Stores store state) {room : RoomName}
    {id : BookingId} (none : store !! ((Table.bookings room).name, id) = none) :
    ∀ made ∈ state.made, made.room = room → made.booking.id ≠ id := by
  intro made mem isRoom isId
  rw [(stores.bookings room id _).2 ⟨made, mem, ⟨isRoom, isId⟩, rfl⟩] at none
  cases none

end Wandler.Rooms

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.examples.booking

open json (isValue areElements areMembers Value)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt secretExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.booking.Assumptions]

variable (names : AppNames)

/-- The functions of the server at `s` may be called. -/
def isServer (s : Loc) : IProp GF :=
  iprop(∃ (server : server),
    "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.booking ∗
    "#Hs" ∷ s ↦□ server ∗
    "#Hstop" ∷ isStop server.stop' ∗
    "#Hhealth" ∷ wandler.isHealth server.health' ∗
    "#Hdb" ∷ Rooms.stored.inDatabase names)

instance isServer_persistent (s : Loc) : Persistent (isServer (GF := GF) names s) := by
  unfold isServer named; infer_instance

/-- `call` answers a request on `w` after the action `action`. -/
abbrev Answers (w : Loc) (action : Rooms.Action) (call : Expr) : Prop :=
  Rooms.stored.Answers (GF := GF) names
    pkg_id.github_com.iasakura.wandler.examples.booking w action call

/-! ## Errors -/

theorem wp_unavailable (w : Loc) :
    {{ (ownWriter w .initial : IProp GF) }} (App (Val (@! unavailable)) (Val #w))
    {{ RET #(); ownWriter w Rooms.Result.unavailable.response }} := by
  wp_start as Hw
  wp_auto
  wp_apply json.wp_RespondError w 503 _ (by omega) $$ [$Hw] as Hw
  iapply HΦ
  rw [show Rooms.Result.unavailable.response = Wandler.errorResponse 503 go!"try again" from rfl]
  iexact Hw

/-! ## Requests that read -/

/-- `GET /rooms/ROOM/bookings` -/
theorem wp_list (w : Loc) (room : GoString) (after limit : w64)
    (begins : uint.nat after ≤ Rooms.maxTime) :
    Answers (GF := GF) names w (.list room ⟨uint.nat after, uint.nat limit⟩)
      (App (App (App (App (Val (@! list')) (Val #w)) (Val #room)) (Val #after)) (Val #limit)) := by
  intro requestId
  wp_start as ⟨#Hdb, Hw, Hleft⟩
  wp_auto
  wp_apply Rooms.stored.wp_BeginView names requestId _ (Rooms.look room ⟨uint.nat after, uint.nat limit⟩)
    (Rooms.step_look room _) $$ [$Hdb $Hleft] as %v %sees ⟨Hv, Hleft⟩
  wp_apply wp_timeKey after begins
  wp_apply kv.wp_View_List $$ [$Hv] as %rows %slice ⟨Hrows, Hv, -, %isPage⟩
  wp_apply kv.wp_View_End $$ [$Hv]
  cases sees with
  | none =>
    rw [Option.isSome_none]
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    stored_answer Rooms.stored (.list room ⟨uint.nat after, uint.nat limit⟩) .unavailable
  | some store =>
  icases Hleft with ⟨%state, %stores, Hleft⟩
  have listed := stores.page (page := ⟨uint.nat after, uint.nat limit⟩) begins (isPage store rfl)
  rw [Option.isSome_some]
  wp_auto
  rw [listed, show Rooms.look room ⟨uint.nat after, uint.nat limit⟩ state =
    .listed (Page.of ⟨uint.nat after, uint.nat limit⟩ Rooms.Booking.stop (state.calendar room)) from rfl]
  have valid (b : Rooms.Booking)
      (mem : b ∈ Page.of ⟨uint.nat after, uint.nat limit⟩ Rooms.Booking.stop (state.calendar room)) :=
    stores.sound.standing_valid (Rooms.mem_calendar.1 (Page.mem_of mem).1)
  generalize Page.of ⟨uint.nat after, uint.nat limit⟩ Rooms.Booking.stop (state.calendar room) = bookings
    at valid ⊢
  ihave %rowsLen := ownSlice_len $$ Hrows
  simp only [List.length_map] at rowsLen
  wp_apply json.wp_ArrayOf _ _ (bookings.map Rooms.Booking.toJson)
    iprop(rows_ptr ↦ slice ∗ slice ↦* (bookings.map fun b => (Rooms.timeKey b.stop, b.row)).map KvRow.toGo)
    (by rw [List.length_map]; word) $$ [$rows $Hrows] as %array ⟨-, #Harray⟩
  · iintro !> %i %json %isJson %Ψ !> ⟨rows, Hrows⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "i")]
    wp_call
    wp_auto
    rw [List.getElem?_map, Option.map_eq_some_iff] at isJson
    obtain ⟨b, here, rfl⟩ := isJson
    obtain ⟨length, most, isId, -⟩ := valid b (List.mem_of_getElem? here)
    unfold Rooms.maxTime at most
    have inside := (List.getElem?_eq_some_iff.1 here).1
    rw [ite_eq_left (by word)]
    wp_apply kv.wp_rows_value slice _ _ _ (Rooms.timeKey b.stop, b.row) (by word) $$ [$Hrows] as Hrows
    · ipureintro
      rw [show (sint.Z i).toNat = uint.nat i by word, List.getElem?_map, here]; rfl
    wp_apply wp_bookingIn as %read %isRead
    rw [isRead b rfl isId (by omega) (by omega)]
    wp_apply wp_booking_value b (by omega) (by omega) as %v #Hv
    iapply HΨ
    iframe rows Hrows Hv
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply json.wp_Object _ _ _ [(go!"bookings", .array (bookings.map Rooms.Booking.toJson))] $$ [$Hsl]
    as %object #Hobject
  · iapply json.areMembers_cons
    iframe Harray
    iapply json.areMembers_nil
  wp_apply json.wp_Respond w 200 object _ (by omega) $$ [$Hw $Hobject] as Hw
  stored_answer Rooms.stored (.list room ⟨uint.nat after, uint.nat limit⟩) (.listed bookings)

/-! ## Booking and cancelling -/

/-- The result that a number of `enter` or `remove` stands for. `booking` is the one that is wanted. -/
def resultOf (booking : Rooms.Booking) (code : w64) : Option Rooms.Result :=
  if code = W64 1 then some (.booked booking)
  else if code = W64 2 then some .used
  else if code = W64 3 then some .gone
  else if code = W64 4 then some .taken
  else if code = W64 5 then some .cancelled
  else if code = W64 6 then some .missing
  else if code = W64 7 then some .refused
  else none

/-- `enter` builds the transaction of a booking. If it commits, the model takes the action with the result that
the number stands for. -/
theorem wp_enter (t : w64) (wanted : Rooms.Made) (valid : wanted.Valid) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.booking ∗
        Rooms.stored.inDatabase names ∗ kvTxn t {} }}
      (App (App (App (App (Val (@! enter)) (Val #t)) (Val #wanted.room)) (Val #(goBooking wanted.booking)))
        (Val #wanted.digest))
    {{ (code : w64) (txn : KvTxn), RET #code; kvTxn t txn ∗
        ⌜∃ result, resultOf wanted.booking code = some result ∧
          (code = W64 1 ∨ code = W64 2 ∨ code = W64 3 ∨ code = W64 4) ∧
          Rooms.stored.Commits txn (.book wanted) result⌝ }} := by
  have most := valid.most
  have length := valid.length
  unfold Rooms.maxTime at most
  wp_start as ⟨#Hdb, Ht⟩
  wp_auto
  wp_apply Rooms.stored.wp_GetForUpdate names t _ wanted.room {} $$ [$Hdb $Ht] as %locked Ht
  wp_apply Rooms.stored.wp_Get names t _ wanted.booking.id _ $$ [$Hdb $Ht] as %seen Ht
  cases isUsed : seen.join with
  | some row =>
    rw [Option.isSome_some, Option.getD_some]
    wp_auto
    wp_apply Rooms.stored.wp_Get names t _ wanted.booking.id _ $$ [$Hdb $Ht] as %digest Ht
    wp_apply Rooms.stored.wp_Get names t _ wanted.booking.id _ $$ [$Hdb $Ht] as %gone Ht
    wp_apply wp_booking_row wanted.booking (by omega) (by omega)
    have used := Rooms.commits_used valid (row := row) (old := digest.join.getD [])
      (isCancelled := gone.join.isSome)
      (txn := ((((({} : KvTxn).read (ascii "rooms", wanted.room) locked).read
        ((Rooms.Table.bookings wanted.room).name, wanted.booking.id) seen).read
        ((Rooms.Table.digests wanted.room).name, wanted.booking.id) digest).read
        ((Rooms.Table.cancelled wanted.room).name, wanted.booking.id) gone)) (fun store current => by
          simp only [KvTxn.current_read] at current
          obtain ⟨⟨⟨-, rfl⟩, rfl⟩, rfl⟩ := current
          exact ⟨isUsed, rfl, rfl⟩) rfl
    by_cases sameRow : row = wanted.booking.row
    case neg =>
      rw [ite_eq_right fun h => sameRow h.1] at used
      wp_if sameRow
      iapply HΦ $$ %(W64 2)
      iframe Ht
      ipureintro; exact ⟨_, rfl, by simp, used⟩
    wp_if sameRow
    by_cases sameDigest : digest.join.getD [] = wanted.digest
    case neg =>
      rw [ite_eq_right fun h => sameDigest h.2] at used
      wp_if sameDigest
      iapply HΦ $$ %(W64 2)
      iframe Ht
      ipureintro; exact ⟨_, rfl, by simp, used⟩
    wp_if sameDigest
    rw [ite_eq_left ⟨sameRow, sameDigest⟩] at used
    cases isGone : gone.join.isSome with
    | true =>
      rw [isGone] at used
      wp_auto
      iapply HΦ $$ %(W64 3)
      iframe Ht
      ipureintro; exact ⟨_, rfl, by simp, used⟩
    | false =>
      rw [isGone] at used
      wp_auto
      iapply HΦ $$ %(W64 1)
      iframe Ht
      ipureintro; exact ⟨_, rfl, by simp, used⟩
  | none =>
  rw [Option.isSome_none]
  wp_auto
  wp_apply wp_timeKey (W64 (wanted.booking.start : Int)) (by unfold Rooms.maxTime; word)
  rw [show uint.nat (W64 (wanted.booking.start : Int)) = wanted.booking.start by word]
  wp_apply Rooms.stored.wp_List names t _ _ (W64 1) _ $$ [$Hdb $Ht] as %next %rows ⟨%atMost, Hrows, Ht⟩
  wp_apply wp_isFree $$ [$Hrows] as %free %isFree
  -- what the transaction has read, when it commits
  have reads (store : KvStore) (state : Rooms.State) (stores : Rooms.Stores store state)
      (current : ((({} : KvTxn).read (ascii "rooms", wanted.room) locked).read
        ((Rooms.Table.bookings wanted.room).name, wanted.booking.id) seen).list
        ⟨(Rooms.Table.calendar wanted.room).name, Rooms.timeKey wanted.booking.start, 1⟩ next |>.Current store) :
      (∀ other ∈ state.made, other.room = wanted.room → other.booking.id ≠ wanted.booking.id) ∧
        if free then ∀ other ∈ state.standing wanted.room, ¬ wanted.booking.Overlaps other
        else ∃ other ∈ state.standing wanted.room, wanted.booking.Overlaps other := by
    simp only [KvTxn.current_list, KvTxn.current_read] at current
    obtain ⟨⟨-, rfl⟩, rows, rfl, isPage⟩ := current
    refine ⟨stores.none_made isUsed, ?_⟩
    have begins : wanted.booking.start ≤ Rooms.maxTime := by unfold Rooms.maxTime; omega
    simp only [Option.getD_some] at isFree atMost
    match rows, isFree, isPage, atMost with
    | [], isFree, isPage, _ =>
      subst isFree
      exact stores.free_of_none length begins isPage
    | [row], isFree, isPage, _ =>
      obtain ⟨first, mem, isRow, before, after⟩ := stores.first length begins isPage
      obtain ⟨length', most', isId, -⟩ := stores.sound.standing_valid mem
      unfold Rooms.maxTime at most'
      have isFree := isFree first isRow isId (by omega) (by omega)
      rw [show uint.nat (W64 (wanted.booking.stop : Int)) = wanted.booking.stop by word] at isFree
      by_cases free' : wanted.booking.stop ≤ first.start
      · rw [decide_eq_true free'] at isFree; subst isFree; exact after free'
      · rw [decide_eq_false free'] at isFree; subst isFree; exact ⟨first, mem, before (by omega)⟩
    | _ :: _ :: _, _, _, atMost =>
      have : (W64 1).toNat = 1 := by decide
      rw [this] at atMost; simp at atMost
  cases free with
  | false =>
    wp_auto
    iapply HΦ $$ %(W64 4)
    iframe Ht
    ipureintro
    refine ⟨_, rfl, by simp, fun store state stores current => ?_⟩
    obtain ⟨-, other, mem, overlaps⟩ := reads store state stores current
    exact ⟨state, .bookTaken mem overlaps, stores⟩
  | true =>
  wp_auto
  wp_apply wp_booking_row wanted.booking (by omega) (by omega)
  wp_apply kv.wp_Put $$ [$Ht] as Ht
  wp_apply kv.wp_Put $$ [$Ht] as Ht
  wp_apply wp_timeKey (W64 (wanted.booking.stop : Int)) (by unfold Rooms.maxTime; word)
  wp_apply wp_booking_row wanted.booking (by omega) (by omega)
  wp_apply kv.wp_Put $$ [$Ht] as Ht
  iapply HΦ $$ %(W64 1)
  iframe Ht
  ipureintro
  refine ⟨_, rfl, by simp, fun store state stores current => ?_⟩
  simp only [KvTxn.current_write] at current
  obtain ⟨new, free⟩ := reads store state stores current
  refine ⟨_, .book new free, ?_⟩
  simp only [KvTxn.apply_put, KvTxn.apply_list, KvTxn.apply_read, KvTxn.apply_empty]
  rw [show uint.nat (W64 (wanted.booking.stop : Int)) = wanted.booking.stop by word]
  exact stores.booked valid new free

/-- `remove` builds the transaction of a cancellation. If it commits, the model takes the action with the result
that the number stands for. -/
theorem wp_remove (t : w64) (room id digest : GoString) (b : Rooms.Booking) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.booking ∗
        Rooms.stored.inDatabase names ∗ kvTxn t {} }}
      (App (App (App (App (Val (@! remove)) (Val #t)) (Val #room)) (Val #id)) (Val #digest))
    {{ (code : w64) (txn : KvTxn), RET #code; kvTxn t txn ∗
        ⌜∃ result, resultOf b code = some result ∧
          (code = W64 5 ∨ code = W64 6 ∨ code = W64 7) ∧
          Rooms.stored.Commits txn (.cancel room id digest) result⌝ }} := by
  wp_start as ⟨#Hdb, Ht⟩
  wp_auto
  wp_apply Rooms.stored.wp_GetForUpdate names t _ room {} $$ [$Hdb $Ht] as %locked Ht
  wp_apply Rooms.stored.wp_Get names t _ id _ $$ [$Hdb $Ht] as %seen Ht
  cases isMade : seen.join with
  | none =>
    rw [Option.isSome_none]
    wp_auto
    iapply HΦ $$ %(W64 6)
    iframe Ht
    ipureintro
    refine ⟨_, rfl, by simp, fun store state stores current => ⟨state, .cancelMissing ?_, stores⟩⟩
    simp only [KvTxn.current_read] at current
    obtain ⟨-, rfl⟩ := current
    exact stores.none_made isMade
  | some row =>
  rw [Option.isSome_some, Option.getD_some]
  wp_auto
  wp_apply Rooms.stored.wp_Get names t _ id _ $$ [$Hdb $Ht] as %digest' Ht
  have reads (store : KvStore) (state : Rooms.State) (stores : Rooms.Stores store state)
      (current : ((({} : KvTxn).read (ascii "rooms", room) locked).read ((Rooms.Table.bookings room).name, id) seen).read
        ((Rooms.Table.digests room).name, id) digest' |>.Current store) :
      ∃ made ∈ state.made, (made.room = room ∧ made.booking.id = id) ∧ row = made.booking.row ∧
        digest'.join.getD [] = made.digest := by
    simp only [KvTxn.current_read] at current
    obtain ⟨⟨-, rfl⟩, rfl⟩ := current
    obtain ⟨made, mem, same, rfl⟩ := (stores.bookings _ _ _).1 isMade
    refine ⟨made, mem, same, rfl, ?_⟩
    rw [Option.join_some, (stores.digests room id _).2 ⟨made, mem, same, rfl⟩]; rfl
  by_cases fits : digest'.join.getD [] = digest
  case neg =>
    wp_if fits
    iapply HΦ $$ %(W64 7)
    iframe Ht
    ipureintro
    refine ⟨_, rfl, by simp, fun store state stores current => ⟨state, ?_, stores⟩⟩
    obtain ⟨made, mem, ⟨rfl, rfl⟩, -, isDigest⟩ := reads store state stores current
    exact .cancelRefused mem fun same => fits (isDigest.trans same.symm)
  wp_if fits
  wp_apply Rooms.stored.wp_Get names t _ id _ $$ [$Hdb $Ht] as %gone Ht
  cases isGone : gone.join.isSome with
  | true =>
    wp_auto
    iapply HΦ $$ %(W64 5)
    iframe Ht
    ipureintro
    refine ⟨_, rfl, by simp, fun store state stores current => ⟨state, ?_, stores⟩⟩
    rw [KvTxn.current_read] at current
    obtain ⟨current, rfl⟩ := current
    obtain ⟨made, mem, ⟨rfl, rfl⟩, -, isDigest⟩ := reads store state stores current
    obtain rfl := isDigest.symm.trans fits
    exact .cancelAgain mem ((stores.cancelled _ _).1 isGone)
  | false =>
  wp_auto
  wp_apply kv.wp_Put $$ [$Ht] as Ht
  wp_apply wp_bookingIn as %read %isRead
  wp_apply wp_timeKey_of_any as %key %isKey
  wp_apply kv.wp_Delete $$ [$Ht] as Ht
  iapply HΦ $$ %(W64 5)
  iframe Ht
  ipureintro
  refine ⟨_, rfl, by simp, fun store state stores current => ?_⟩
  simp only [KvTxn.current_write] at current
  rw [KvTxn.current_read] at current
  obtain ⟨current, rfl⟩ := current
  obtain ⟨made, mem, ⟨rfl, rfl⟩, isRow, isDigest⟩ := reads store state stores current
  obtain rfl := isDigest.symm.trans fits
  have stands : (made.room, made.booking.id) ∉ state.cancelled := fun mem => by
    have := (stores.cancelled _ _).2 mem
    rw [show (store !! ((Rooms.Table.cancelled made.room).name, made.booking.id)).isSome = false from isGone] at this
    cases this
  have valid := stores.sound.valid _ mem
  have length := valid.length
  have most := valid.most
  unfold Rooms.maxTime at most
  have isStop : uint.nat read.stop' = made.booking.stop := by
    rw [isRead made.booking isRow valid.id (by omega) (by omega)]; unfold goBooking; word
  refine ⟨_, .cancel mem stands, ?_⟩
  simp only [KvTxn.apply_put, KvTxn.apply_delete, KvTxn.apply_read, KvTxn.apply_empty]
  rw [isKey (by rw [isStop]; exact valid.most), isStop]
  exact stores.cancel mem stands

/-- `PUT /rooms/ROOM/bookings/ID`, with a booking that the body describes. -/
theorem wp_book (s w : Loc) (wanted : Rooms.Made) (valid : wanted.Valid) (requestId : ReqId) :
    {{ isServer (GF := GF) names s ∗ ownWriter w .initial ∗
        Rooms.stored.left names requestId (.book wanted) }}
      (App (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"book")) (Val #w))
        (Val #wanted.room)) (Val #(goBooking wanted.booking))) (Val #wanted.digest))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        Rooms.stored.app.remaining names requestId (.respond response) }} := by
  have most := valid.most
  have length := valid.length
  unfold Rooms.maxTime at most
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  unfold isServer
  iNamed Hserver
  iStructNamed Hs
  wp_auto
  ipersist room
  ipersist b
  ipersist digest
  ihave Hresult : (∃ code : w64, result_ptr ↦ code : IProp GF) $$ [result]
  · iexists _
    iframe
  wp_apply Rooms.stored.wp_Do names requestId (.book wanted) _ _
    iprop(∃ code : w64, result_ptr ↦ code)
    (fun result => iprop(∃ code : w64, result_ptr ↦ code ∗
      ⌜resultOf wanted.booking code = some result ∧ (code = W64 1 ∨ code = W64 2 ∨ code = W64 3 ∨ code = W64 4)⌝))
    (fun result => by iintro ⟨%code, result, -⟩; iexists code; iframe)
    $$ [$Hdb $Hleft $Hresult] as %outcome Hout
  · iintro !> %t %Ψ !> ⟨⟨%before, result⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply wp_enter names t wanted valid $$ [$Hdb $Ht]
      as %code %txn ⟨Ht, %result, %isResult, %known, %commits⟩
    iapply HΨ $$ %true %txn
    iframe Ht
    simp only [↓reduceIte]
    iexists result
    isplitr
    · ipureintro; exact commits
    iexists code
    iframe
    ipureintro; exact ⟨isResult, known⟩
  have notUnknown : decide (kvCommitted = W64 2) = false ∧ decide (kvFailed = W64 2) = false ∧
      decide (retryRefused = W64 2) = false ∧ decide (kvUnknown = W64 2) = true := by decide
  have notCommitted : decide (kvFailed = W64 1) = false ∧
      decide (retryRefused = W64 1) = false := by decide
  icases Hout with (⟨%committed, %result, Hleft, %code, result, %isResult, %known⟩ |
    ⟨%failed, Hleft, %code, result⟩ | %unknown)
  · subst committed
    rw [notUnknown.1]
    wp_auto
    rcases known with rfl | rfl | rfl | rfl <;> cases isResult
    · wp_auto
      wp_apply wp_booking_value wanted.booking (by omega) (by omega) as %v #Hv
      wp_apply json.wp_Respond w 200 v _ (by omega) $$ [$Hw $Hv] as Hw
      stored_answer Rooms.stored (.book wanted) (.booked wanted.booking)
    · wp_auto
      wp_apply json.wp_RespondError w 409 _ (by omega) $$ [$Hw] as Hw
      stored_answer Rooms.stored (.book wanted) .used
    · wp_auto
      wp_apply json.wp_RespondError w 410 _ (by omega) $$ [$Hw] as Hw
      stored_answer Rooms.stored (.book wanted) .gone
    · wp_auto
      wp_apply json.wp_RespondError w 409 _ (by omega) $$ [$Hw] as Hw
      stored_answer Rooms.stored (.book wanted) .taken
  · have other : decide (outcome = W64 2) = false ∧ decide (outcome = W64 1) = false := by
      rcases failed with rfl | rfl
      · exact ⟨notUnknown.2.1, notCommitted.1⟩
      · exact ⟨notUnknown.2.2.1, notCommitted.2⟩
    rw [other.1]
    wp_auto
    rw [other.2]
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    stored_answer Rooms.stored (.book wanted) .unavailable
  · subst unknown
    rw [notUnknown.2.2.2]
    wp_auto
    unfold isStop
    wp_apply Hstop as %Hfalse
    exact Hfalse.elim

/-- `DELETE /rooms/ROOM/bookings/ID`, with a secret of this digest. -/
theorem wp_cancel (s w : Loc) (room id digest : GoString) (requestId : ReqId) :
    {{ isServer (GF := GF) names s ∗ ownWriter w .initial ∗
        Rooms.stored.left names requestId (.cancel room id digest) }}
      (App (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"cancel")) (Val #w))
        (Val #room)) (Val #id)) (Val #digest))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        Rooms.stored.app.remaining names requestId (.respond response) }} := by
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  unfold isServer
  iNamed Hserver
  iStructNamed Hs
  wp_auto
  ipersist room
  ipersist id
  ipersist digest
  ihave Hresult : (∃ code : w64, result_ptr ↦ code : IProp GF) $$ [result]
  · iexists _
    iframe
  wp_apply Rooms.stored.wp_Do names requestId (.cancel room id digest) _ _
    iprop(∃ code : w64, result_ptr ↦ code)
    (fun result => iprop(∃ code : w64, result_ptr ↦ code ∗
      ⌜resultOf default code = some result ∧ (code = W64 5 ∨ code = W64 6 ∨ code = W64 7)⌝))
    (fun result => by iintro ⟨%code, result, -⟩; iexists code; iframe)
    $$ [$Hdb $Hleft $Hresult] as %outcome Hout
  · iintro !> %t %Ψ !> ⟨⟨%before, result⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply wp_remove names t room id digest default $$ [$Hdb $Ht]
      as %code %txn ⟨Ht, %result, %isResult, %known, %commits⟩
    iapply HΨ $$ %true %txn
    iframe Ht
    simp only [↓reduceIte]
    iexists result
    isplitr
    · ipureintro; exact commits
    iexists code
    iframe
    ipureintro; exact ⟨isResult, known⟩
  have notUnknown : decide (kvCommitted = W64 2) = false ∧ decide (kvFailed = W64 2) = false ∧
      decide (retryRefused = W64 2) = false ∧ decide (kvUnknown = W64 2) = true := by decide
  have notCommitted : decide (kvFailed = W64 1) = false ∧
      decide (retryRefused = W64 1) = false := by decide
  icases Hout with (⟨%committed, %result, Hleft, %code, result, %isResult, %known⟩ |
    ⟨%failed, Hleft, %code, result⟩ | %unknown)
  · subst committed
    rw [notUnknown.1]
    wp_auto
    rcases known with rfl | rfl | rfl <;> cases isResult
    · wp_auto
      wp_apply json.wp_Bool as %yes #Hyes
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %sl ⟨Hsl, -⟩
      wp_auto
      wp_apply json.wp_Object _ _ _ [(go!"cancelled", .bool true)] $$ [$Hsl] as %object #Hobject
      · iapply json.areMembers_cons
        iframe Hyes
        iapply json.areMembers_nil
      wp_apply json.wp_Respond w 200 object _ (by omega) $$ [$Hw $Hobject] as Hw
      stored_answer Rooms.stored (.cancel room id digest) .cancelled
    · wp_auto
      wp_apply json.wp_RespondError w 404 _ (by omega) $$ [$Hw] as Hw
      stored_answer Rooms.stored (.cancel room id digest) .missing
    · wp_auto
      wp_apply json.wp_RespondError w 403 _ (by omega) $$ [$Hw] as Hw
      stored_answer Rooms.stored (.cancel room id digest) .refused
  · have other : decide (outcome = W64 2) = false ∧ decide (outcome = W64 1) = false := by
      rcases failed with rfl | rfl
      · exact ⟨notUnknown.2.1, notCommitted.1⟩
      · exact ⟨notUnknown.2.2.1, notCommitted.2⟩
    rw [other.1]
    wp_auto
    rw [other.2]
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    stored_answer Rooms.stored (.cancel room id digest) .unavailable
  · subst unknown
    rw [notUnknown.2.2.2]
    wp_auto
    unfold isStop
    wp_apply Hstop as %Hfalse
    exact Hfalse.elim

/-! ## The functions of the routes -/

theorem serveBook_does (s : Loc) :
    isServer (GF := GF) names s ⊢
      Rooms.app.does names (methods (go.GoType.PointerType server.ty) go!"serveBook" #s)
        fun request values =>
          match Rooms.bookingOf? (segmentOf values (ascii "room")) (segmentOf values (ascii "id")) request with
          | some (booking, secret) =>
            Rooms.act (.book ⟨segmentOf values (ascii "room"), booking, Secret.digest secret⟩)
          | none => .respond Rooms.badBooking := by
  iintro #Hserver
  wp_route
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as ⟨Hvalues, -⟩
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
  rw [show (Param.values values go!"room").headD [] = segmentOf values (ascii "room") from rfl,
    show (Param.values values go!"id").headD [] = segmentOf values (ascii "id") from rfl]
  wp_apply wp_readBooking $$ [$Hr] as %b %code %ok %isRead
  cases described : Rooms.bookingOf? (segmentOf values (ascii "room")) (segmentOf values (ascii "id")) request with
  | none =>
    rw [described] at isRead
    subst isRead
    wp_auto
    wp_apply json.wp_RespondError w 400 _ (by omega) $$ [$Hw] as Hw
    iapply HΦ $$ %Rooms.badBooking
    iframe
    ipureintro; exact Response.json_valid (by omega) (by omega)
  | some both =>
    obtain ⟨booking, its⟩ := both
    rw [described] at isRead
    obtain ⟨rfl, rfl, rfl⟩ := isRead
    wp_auto
    wp_apply secret.wp_Digest
    wp_apply wp_book names s w ⟨_, booking, Secret.digest code⟩ (Rooms.valid_of_bookingOf described).1 requestId
      $$ [$Hserver $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer

theorem serveCancel_does (s : Loc) :
    isServer (GF := GF) names s ⊢
      Rooms.app.does names (methods (go.GoType.PointerType server.ty) go!"serveCancel" #s)
        fun request values => match Rooms.secretOf? request with
          | some secret => Rooms.act (.cancel (segmentOf values (ascii "room")) (segmentOf values (ascii "id"))
              (Secret.digest secret))
          | none => .respond Rooms.badSecret := by
  iintro #Hserver
  wp_route
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as ⟨Hvalues, -⟩
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
  rw [show (Param.values values go!"room").headD [] = segmentOf values (ascii "room") from rfl,
    show (Param.values values go!"id").headD [] = segmentOf values (ascii "id") from rfl]
  wp_apply wp_readSecret $$ [$Hr] as %code %ok %isRead
  rw [isRead]
  cases ok with
  | false =>
    wp_auto
    wp_apply json.wp_RespondError w 400 _ (by omega) $$ [$Hw] as Hw
    iapply HΦ $$ %Rooms.badSecret
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe
    ipureintro; exact Response.json_valid (by omega) (by omega)
  | true =>
    wp_auto
    simp only [↓reduceIte]
    wp_apply secret.wp_Digest
    wp_apply wp_cancel names s w _ _ (Secret.digest code) requestId
      $$ [$Hserver $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer

theorem serveList_does (s : Loc) :
    isServer (GF := GF) names s ⊢
      Rooms.app.does names (methods (go.GoType.PointerType server.ty) go!"serveList" #s)
        fun request values => match Rooms.pageOf request with
          | some page => Rooms.act (.list (segmentOf values (ascii "room")) page)
          | none => .respond Rooms.badPage := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  wp_route
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
  rw [show (Param.values values go!"room").headD [] = segmentOf values (ascii "room") from rfl]
  wp_apply input.wp_Page $$ [$Hr] as %after %limit %ok ⟨-, %isPage, %begins⟩
  rw [show Rooms.pageOf request = request.page (uint.nat (W64 10000000000000000)) from
    congrArg request.page (by decide), isPage]
  cases ok with
  | false =>
    wp_auto
    wp_apply json.wp_RespondError w 400 _ (by omega) $$ [$Hw] as Hw
    iapply HΦ $$ %Rooms.badPage
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe
    ipureintro; exact Response.json_valid (by omega) (by omega)
  | true =>
    wp_auto
    simp only [↓reduceIte]
    wp_apply wp_list names w _ after limit (begins rfl)
      $$ [$Hpkg $Hdb $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer

/-- `serveHealth` answers 200 or 503, as `Serving` says. The model allows both. -/
theorem serveHealth_does (s : Loc) :
    isServer (GF := GF) names s ⊢
      Rooms.app.does names (methods (go.GoType.PointerType server.ty) go!"serveHealth" #s)
        fun _ _ => Rooms.act .health := by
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
    imod Rooms.stored.take names requestId .health .unavailable (fun _ => .unavailable)
      $$ Hdb Hleft with Hleft
    imodintro
    stored_answer Rooms.stored .health .unavailable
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
    imod Rooms.stored.take names requestId .health .healthy (fun _ => .health)
      $$ Hdb Hleft with Hleft
    imodintro
    stored_answer Rooms.stored .health .healthy

/-! ## The handler -/

/-- `New` makes a handler that follows the model, if the database holds its state. -/
theorem wp_New (stop : GoFunc) (health : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.booking ∗
        isStop stop ∗ wandler.isHealth health ∗ Rooms.stored.inDatabase names }}
      (App (App (Val (@! New)) (Val #stop)) (Val #health))
    {{ (m : Loc), RET #m; Rooms.app.serves names m }} := by
  wp_start as ⟨#Hstop, #Hhealth, #Hdb⟩
  wp_auto
  irename «$r0» => Hs
  generalize «$r0_ptr» = s at *
  ipersist Hs
  iapply wp_fupd
  wp_apply wandler.wp_NewMux as %m Hmux
  let method (name : GoString) : GoFunc := methods (go.GoType.PointerType server.ty) name #s
  let functions := [method go!"serveBook", method go!"serveCancel", method go!"serveList",
    method go!"serveHealth"]
  wp_add_routes m functions Rooms.routes
  imod Rooms.app.serves_of_routes names m functions Rooms.routes rfl
    (isServer names s) (each_does [serveBook_does names s, serveCancel_does names s,
      serveList_does names s, serveHealth_does names s]) $$ Hmux [] with #Hserves
  · unfold isServer
    iexists _
    iframe #
  imodintro
  iapply HΦ $$ Hserves

end proof

end github_com.iasakura.wandler.examples.booking

end Perennial
