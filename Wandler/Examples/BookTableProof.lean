/-
The handlers of examples/booktable/booktable.go follow the model of `Wandler/Examples/Booking.lean`, which is that of
examples/booking.

The server keeps nothing in memory but what its two tables are (`isServer`). The state of the model, the lists of what
was made and what was cancelled, is in an invariant with what the database holds, and `BookTable.Stores` says how the
two agree (`BookTable.stored`, a `StoredApp` of `Wandler/App/Stored.lean`).

* A list takes its action when its view begins, and has the calendar of that moment (`BookTable.look`).
* A `PUT` or a `DELETE` takes its action when its transaction commits. `wp_enter` and `wp_remove` follow the Go code,
  and end each way through it with the theorem of `Wandler/Examples/BookTableStores.lean` about this transaction
  (`BookTable.commits_booked` and the others).
* If the database fails, the request takes the action with the result `unavailable`.

`serveX_does` says for each route that its function does what the model says, and `wp_New` that the handler that `New`
makes follows the model.
-/
module

public import Wandler.App.Stored
public import Wandler.Examples.BookingHistory
public import Wandler.Examples.BookTableRowsProof
public import Wandler.Proof.Health

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Wandler.BookTable

open Perennial Rooms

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
def resultCode : Result → Nat × List Booking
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
  .ofInjective (fun result => Pos.Countable.encode (resultCode result)) fun s t h => by
    have h := Pos.encode_inj h
    cases s <;> cases t <;> simp_all [resultCode]

instance : Pos.Countable app.State := inferInstanceAs (Pos.Countable State)
instance : Pos.Countable app.Result := inferInstanceAs (Pos.Countable Result)

/-- The bookings, with their state in the two tables. -/
abbrev stored : StoredApp where
  app := app
  Stores := Stores
  response _ result := result.response
  response_valid _ result := by cases result <;> exact Response.json_valid (by omega) (by omega)
  unavailable := .unavailable
  refuses _ _ := .unavailable

end Wandler.BookTable

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.examples.booktable

open json (isValue areElements areMembers Value)
open kv.rows (goValue isTable)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt secretExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.booktable.Assumptions]

variable (names : AppNames)

/-- The functions of the server at `s` may be called: its tables are the two tables. -/
def isServer (s : Loc) : IProp GF :=
  iprop(∃ (server : server),
    "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.booktable ∗
    "#Hs" ∷ s ↦□ server ∗
    "#Hstop" ∷ isStop server.stop' ∗
    "#Hhealth" ∷ wandler.isHealth server.health' ∗
    "#Hbookings" ∷ isTable server.bookings' BookTable.bookingsTable ∗
    "#Hcalendar" ∷ isTable server.calendar' BookTable.calendarTable ∗
    "#Hdb" ∷ BookTable.stored.inDatabase names)

instance isServer_persistent (s : Loc) : Persistent (isServer (GF := GF) names s) := by
  unfold isServer named; infer_instance

/-- What `isServer` says, for a proof that keeps `isServer` too. -/
theorem isServer_open (s : Loc) :
    isServer (GF := GF) names s ⊢ ∃ server : server,
      isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.booktable ∗ s ↦□ server ∗
      isStop server.stop' ∗ wandler.isHealth server.health' ∗ isTable server.bookings' BookTable.bookingsTable ∗
      isTable server.calendar' BookTable.calendarTable ∗ BookTable.stored.inDatabase names := by
  unfold isServer
  iintro H
  iNamed H
  iexists server
  iframe #

/-- The two parts of `inDatabase`, which the rules of package `kv/rows` ask for. -/
theorem stored_open :
    BookTable.stored.inDatabase (GF := GF) names ⊢
      BookTable.stored.app.isApp names ∗ BookTable.stored.app.inDatabase names BookTable.Stores := by
  unfold StoredApp.inDatabase
  exact .rfl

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
theorem wp_list (s w : Loc) (room : GoString) (after limit : w64) (begins : uint.nat after ≤ Rooms.maxTime)
    (requestId : ReqId) :
    {{ isServer (GF := GF) names s ∗ ownWriter w .initial ∗
        BookTable.stored.left names requestId (.list room ⟨uint.nat after, uint.nat limit⟩) }}
      (App (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"list")) (Val #w)) (Val #room))
        (Val #after)) (Val #limit))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        BookTable.stored.app.remaining names requestId (.respond response) }} := by
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  ihave ⟨%server, #Hpkg, #Hs, #Hstop, #Hhealth, #Hbookings, #Hcalendar, #Hdb⟩ := isServer_open names s $$ Hserver
  iStructNamed Hs
  wp_auto
  wp_apply BookTable.stored.wp_BeginView names requestId _ (BookTable.look room ⟨uint.nat after, uint.nat limit⟩)
    (BookTable.step_look room _) $$ [$Hdb $Hleft] as %v %sees ⟨Hv, Hleft⟩
  wp_apply kv.rows.wp_Text
  wp_apply wp_calendarKey room after begins
  wp_apply kv.rows.wp_ListByIn v sees _ BookTable.calendarTable 1 (.text room) (c := ⟨ascii "room", .text⟩) rfl rfl
    _ limit $$ [$Hcalendar $Hv] as %rows %slice ⟨Hrows, Hv, -, %isPage⟩
  wp_apply kv.wp_View_End $$ [$Hv]
  cases sees with
  | none =>
    rw [Option.isSome_none]
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    stored_answer BookTable.stored (.list room ⟨uint.nat after, uint.nat limit⟩) .unavailable
  | some store =>
  icases Hleft with ⟨%state, %stores, Hleft⟩
  have listed := stores.page (room := room) (page := ⟨uint.nat after, uint.nat limit⟩) begins (isPage store rfl)
  rw [Option.isSome_some]
  wp_auto
  rw [listed, show BookTable.look room ⟨uint.nat after, uint.nat limit⟩ state =
    .listed (Page.of ⟨uint.nat after, uint.nat limit⟩ Rooms.Booking.stop (state.calendar room)) from rfl]
  have valid (b : Rooms.Booking)
      (mem : b ∈ Page.of ⟨uint.nat after, uint.nat limit⟩ Rooms.Booking.stop (state.calendar room)) :=
    stores.sound.standing_valid (Rooms.mem_calendar.1 (Page.mem_of mem).1)
  generalize Page.of ⟨uint.nat after, uint.nat limit⟩ Rooms.Booking.stop (state.calendar room) = bookings
    at valid ⊢
  ihave %rowsLen := ownSlice_len $$ Hrows
  simp only [List.length_map] at rowsLen
  wp_apply json.wp_ArrayOf _ _ (bookings.map Rooms.Booking.toJson)
    iprop(page_ptr ↦ slice ∗ calendar_ptr ↦ server.calendar' ∗ slice ↦* (bookings.map fun b =>
      ((BookTable.calendarRow room b).key, Rows.fields (BookTable.calendarRow room b))).map KvRow.toGo)
    (by rw [List.length_map]; word) $$ [$page $calendar $Hrows] as %array ⟨-, #Harray⟩
  · iintro !> %i %json %isJson %Ψ !> ⟨page, calendar, Hrows⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "i")]
    wp_call
    wp_auto
    rw [List.getElem?_map, Option.map_eq_some_iff] at isJson
    obtain ⟨b, here, rfl⟩ := isJson
    obtain ⟨length, most, -⟩ := valid b (List.mem_of_getElem? here)
    unfold Rooms.maxTime at most
    have inside := (List.getElem?_eq_some_iff.1 here).1
    rw [ite_eq_left (by word)]
    wp_apply kv.wp_rows_index slice _ _ _
      ((BookTable.calendarRow room b).key, Rows.fields (BookTable.calendarRow room b)) (by word)
      $$ [$Hrows] as Hrows
    · ipureintro
      rw [show (sint.Z i).toNat = uint.nat i by word, List.getElem?_map, here]; rfl
    wp_apply kv.rows.wp_Read _ BookTable.calendarTable
      ((BookTable.calendarRow room b).key, Rows.fields (BookTable.calendarRow room b)) $$ [$Hcalendar] as %row Hrow
    rw [BookTable.calendarRow_read room (by omega) (by omega)]
    wp_apply wp_bookingIn row (BookTable.calendarRow room b) _ (Nat.le_refl 6) $$ [$Hrow] as Hrow
    rw [show BookTable.bookingIn (BookTable.calendarRow room b) = b from rfl]
    wp_apply wp_booking_value b (by omega) (by omega) as %v #Hv
    iapply HΨ
    iframe page calendar Hrows Hv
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
  stored_answer BookTable.stored (.list room ⟨uint.nat after, uint.nat limit⟩) (.listed bookings)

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
theorem wp_enter (s : Loc) (t : w64) (wanted : Rooms.Made) (valid : wanted.Valid) :
    {{ isServer (GF := GF) names s ∗ kvTxn t {} }}
      (App (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"enter")) (Val #t))
        (Val #wanted.room)) (Val #(goBooking wanted.booking))) (Val #wanted.digest))
    {{ (code : w64) (txn : KvTxn), RET #code; kvTxn t txn ∗
        ⌜∃ result, resultOf wanted.booking code = some result ∧
          (code = W64 1 ∨ code = W64 2 ∨ code = W64 3 ∨ code = W64 4) ∧
          BookTable.stored.Commits txn (.book wanted) result⌝ }} := by
  have most := valid.most
  have length := valid.length
  unfold Rooms.maxTime at most
  wp_start as ⟨#Hserver, Ht⟩
  ihave ⟨%server, #Hpkg, #Hs, #Hstop, #Hhealth, #Hbookings, #Hcalendar, #Hdb⟩ := isServer_open names s $$ Hserver
  iStructNamed Hs
  ihave ⟨#Happ, #Hstored⟩ := stored_open names $$ Hdb
  wp_auto
  wp_apply BookTable.stored.wp_GetForUpdate names t _ wanted.room {} $$ [$Hdb $Ht] as %locked Ht
  wp_apply wp_bookingKey
  wp_apply kv.rows.wp_Get BookTable.stored.app names BookTable.Stores t _ BookTable.bookingsTable _ _
    $$ [$Hstored $Happ $Hbookings $Ht] as %seen %old ⟨Hold, Ht⟩
  cases isUsed : seen.join with
  | some text =>
    rw [Option.isSome_some, Option.getD_some]
    wp_auto
    have fits := Rows.Table.rowOf_fits BookTable.bookingsTable_valid
      (BookTable.bookingKey wanted.room wanted.booking.id) text
    have long := Rows.Table.rowOf_length BookTable.bookingsTable_valid
      (BookTable.bookingKey wanted.room wanted.booking.id) text
    rw [show BookTable.bookingsTable.columns.length = 8 from rfl] at long
    have used := BookTable.commits_used (wanted := wanted) (locked := locked) isUsed
    unfold BookTable.usedResult at used
    generalize BookTable.bookingsTable.rowOf (BookTable.bookingKey wanted.room wanted.booking.id) text = row
      at fits long used ⊢
    have small := BookTable.numberAt_lt fits
    ihave %oldLen := ownSlice_len $$ Hold
    rw [List.length_map, long] at oldLen
    wp_apply wp_isSame old row _ wanted (by omega) ⟨small 3, small 4⟩ ⟨by omega, by omega⟩ $$ [$Hold] as Hold
    by_cases same : BookTable.IsSame row wanted
    case neg =>
      rw [ite_eq_right same] at used
      rw [decide_eq_false same]
      wp_auto
      iapply HΦ $$ %(W64 2)
      iframe Ht
      ipureintro; exact ⟨_, rfl, by simp, used⟩
    rw [ite_eq_left same] at used
    rw [decide_eq_true same]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_apply wp_row_number old 7 row _ (by omega) $$ [$Hold] as Hold
    by_cases stands : BookTable.numberAt row 7 = 0
    case neg =>
      rw [ite_eq_right stands] at used
      wp_if (fun zero : W64 (BookTable.numberAt row 7 : Int) = W64 0 => stands (by have := small 7; word))
      iapply HΦ $$ %(W64 3)
      iframe Ht
      ipureintro; exact ⟨_, rfl, by simp, used⟩
    rw [ite_eq_left stands] at used
    wp_if (show W64 (BookTable.numberAt row 7 : Int) = W64 0 by rw [stands]; rfl)
    iapply HΦ $$ %(W64 1)
    iframe Ht
    ipureintro; exact ⟨_, rfl, by simp, used⟩
  | none =>
  rw [Option.isSome_none]
  wp_auto
  wp_apply kv.rows.wp_Text
  wp_apply wp_calendarKey wanted.room (W64 (wanted.booking.start : Int)) (by unfold Rooms.maxTime; word)
  rw [show uint.nat (W64 (wanted.booking.start : Int)) = wanted.booking.start by word]
  wp_apply kv.rows.wp_ListBy BookTable.stored.app names BookTable.Stores t _ BookTable.calendarTable 1
    (.text wanted.room) (c := ⟨ascii "room", .text⟩) rfl rfl _ (W64 1) _
    $$ [$Hstored $Happ $Hcalendar $Ht] as %next %rows ⟨%atMost, Hrows, Ht⟩
  wp_apply wp_isFree _ rows (next.getD []) _ $$ [$Hcalendar $Hrows]
  rw [show uint.nat (W64 (wanted.booking.stop : Int)) = wanted.booking.stop by word]
  cases free : BookTable.isFreeOf (next.getD []) wanted.booking.stop with
  | false =>
    wp_auto
    iapply HΦ $$ %(W64 4)
    iframe Ht
    ipureintro
    exact ⟨_, rfl, by simp, BookTable.commits_taken valid isUsed free⟩
  | true =>
  wp_auto
  wp_apply wp_bookingRow wanted (by omega) (by omega) as %bookingSlice Hbooking
  wp_apply kv.rows.wp_Insert t _ BookTable.bookingsTable bookingSlice _ _
    (BookTable.bookingRow_fits false (by omega) (by omega)) _ $$ [$Hbookings $Hbooking $Ht]
    as %first ⟨-, Ht, %insertsBooking⟩
  wp_apply wp_calendarRow wanted.room wanted.booking length valid.most as %calendarSlice Hrow
  wp_apply kv.rows.wp_Insert t _ BookTable.calendarTable calendarSlice _ _
    (BookTable.calendarRow_fits wanted.room (by omega) (by omega)) _ $$ [$Hcalendar $Hrow $Ht]
    as %second ⟨-, Ht, %insertsCalendar⟩
  iapply HΦ $$ %(W64 1)
  iframe Ht
  ipureintro
  exact ⟨_, rfl, by simp, BookTable.commits_booked valid isUsed free insertsBooking insertsCalendar⟩

/-- `remove` builds the transaction of a cancellation. If it commits, the model takes the action with the result
that the number stands for. -/
theorem wp_remove (s : Loc) (t : w64) (room id digest : GoString) (any : Rooms.Booking) :
    {{ isServer (GF := GF) names s ∗ kvTxn t {} }}
      (App (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"remove")) (Val #t)) (Val #room))
        (Val #id)) (Val #digest))
    {{ (code : w64) (txn : KvTxn), RET #code; kvTxn t txn ∗
        ⌜∃ result, resultOf any code = some result ∧
          (code = W64 5 ∨ code = W64 6 ∨ code = W64 7) ∧
          BookTable.stored.Commits txn (.cancel room id digest) result⌝ }} := by
  wp_start as ⟨#Hserver, Ht⟩
  ihave ⟨%server, #Hpkg, #Hs, #Hstop, #Hhealth, #Hbookings, #Hcalendar, #Hdb⟩ := isServer_open names s $$ Hserver
  iStructNamed Hs
  ihave ⟨#Happ, #Hstored⟩ := stored_open names $$ Hdb
  wp_auto
  wp_apply BookTable.stored.wp_GetForUpdate names t _ room {} $$ [$Hdb $Ht] as %locked Ht
  wp_apply wp_bookingKey
  wp_apply kv.rows.wp_Get BookTable.stored.app names BookTable.Stores t _ BookTable.bookingsTable _ _
    $$ [$Hstored $Happ $Hbookings $Ht] as %seen %old ⟨Hold, Ht⟩
  cases isMade : seen.join with
  | none =>
    rw [Option.isSome_none]
    wp_auto
    iapply HΦ $$ %(W64 6)
    iframe Ht
    ipureintro
    exact ⟨_, rfl, by simp, BookTable.commits_missing isMade⟩
  | some text =>
  rw [Option.isSome_some, Option.getD_some]
  wp_auto
  have fits := Rows.Table.rowOf_fits BookTable.bookingsTable_valid (BookTable.bookingKey room id) text
  have long := Rows.Table.rowOf_length BookTable.bookingsTable_valid (BookTable.bookingKey room id) text
  rw [show BookTable.bookingsTable.columns.length = 8 from rfl] at long
  have refused := BookTable.commits_refused (room := room) (id := id) (digest := digest) (locked := locked) isMade
  have again := BookTable.commits_cancelledAgain (room := room) (id := id) (digest := digest) (locked := locked)
    isMade
  have cancels := BookTable.commits_cancelled (room := room) (id := id) (digest := digest) (locked := locked) isMade
  have cancelledFits := BookTable.cancelled_fits (BookTable.bookingKey room id) text
  generalize BookTable.bookingsTable.rowOf (BookTable.bookingKey room id) text = row
    at fits long refused again cancels cancelledFits ⊢
  have small := BookTable.numberAt_lt fits
  ihave %oldLen := ownSlice_len $$ Hold
  rw [List.length_map, long] at oldLen
  rw [ite_eq_left (by word)]
  wp_apply wp_row_text old 6 row _ (by omega) $$ [$Hold] as Hold
  by_cases same : BookTable.textAt row 6 = digest
  case neg =>
    wp_if same
    iapply HΦ $$ %(W64 7)
    iframe Ht
    ipureintro; exact ⟨_, rfl, by simp, refused same⟩
  wp_if same
  rw [ite_eq_left (by word)]
  wp_apply wp_row_number old 7 row _ (by omega) $$ [$Hold] as Hold
  by_cases stands : BookTable.numberAt row 7 = 0
  case neg =>
    wp_if (fun zero : W64 (BookTable.numberAt row 7 : Int) = W64 0 => stands (by have := small 7; word))
    iapply HΦ $$ %(W64 5)
    iframe Ht
    ipureintro; exact ⟨_, rfl, by simp, again same stands⟩
  wp_if (show W64 (BookTable.numberAt row 7 : Int) = W64 0 by rw [stands]; rfl)
  wp_apply wp_bookingIn old row _ (by omega) $$ [$Hold] as Hold
  wp_apply kv.rows.wp_Bool
  rw [ite_eq_left (by word)]
  wp_apply wp_store_slice_index old _ _ (goValue (.number 1)) $$ [$Hold] as Hold
  · ipureintro; rw [List.length_map]; word
  rw [← List.map_set]
  wp_apply kv.rows.wp_Put BookTable.stored.app names BookTable.Stores t _ BookTable.bookingsTable old
    (row.set 7 (.number 1)) _ cancelledFits _ $$ [$Hstored $Happ $Hbookings $Hold $Ht] as %first ⟨-, Ht, %puts⟩
  wp_apply wp_calendarRow_of_any room (BookTable.bookingIn row) (small 3) (small 4)
    as %slice %calendarOld ⟨Hslice, %calendarFits, %isOld⟩
  wp_apply kv.rows.wp_Remove t _ BookTable.calendarTable slice calendarOld _ calendarFits _
    $$ [$Hcalendar $Hslice $Ht] as %second ⟨-, Ht, %removes⟩
  iapply HΦ $$ %(W64 5)
  iframe Ht
  ipureintro
  exact ⟨_, rfl, by simp, cancels same stands isOld puts removes⟩

/-- `PUT /rooms/ROOM/bookings/ID`, with a booking that the body describes. -/
theorem wp_book (s w : Loc) (wanted : Rooms.Made) (valid : wanted.Valid) (requestId : ReqId) :
    {{ isServer (GF := GF) names s ∗ ownWriter w .initial ∗
        BookTable.stored.left names requestId (.book wanted) }}
      (App (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"book")) (Val #w))
        (Val #wanted.room)) (Val #(goBooking wanted.booking))) (Val #wanted.digest))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        BookTable.stored.app.remaining names requestId (.respond response) }} := by
  have most := valid.most
  have length := valid.length
  unfold Rooms.maxTime at most
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  ihave ⟨%server, #Hpkg, #Hs, #Hstop, #Hhealth, #Hbookings, #Hcalendar, #Hdb⟩ := isServer_open names s $$ Hserver
  iStructNamed Hs
  wp_auto
  ipersist s
  ipersist room
  ipersist b
  ipersist digest
  ihave Hresult : (∃ code : w64, result_ptr ↦ code : IProp GF) $$ [result]
  · iexists _
    iframe
  wp_apply BookTable.stored.wp_DoOrStop names requestId (.book wanted) _ _ _
    iprop(∃ code : w64, result_ptr ↦ code)
    (fun result => iprop(∃ code : w64, result_ptr ↦ code ∗
      ⌜resultOf wanted.booking code = some result ∧ (code = W64 1 ∨ code = W64 2 ∨ code = W64 3 ∨ code = W64 4)⌝))
    (fun result => by iintro ⟨%code, result, -⟩; iexists code; iframe)
    $$ [$Hdb $Hstop $Hleft $Hresult] as %committed Hout
  · iintro !> %t %Ψ !> ⟨⟨%before, result⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply wp_enter names s t wanted valid $$ [$Hserver $Ht]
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
  cases committed with
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %code, result, %isResult, %known⟩
    wp_auto
    rcases known with rfl | rfl | rfl | rfl <;> cases isResult
    · wp_auto
      wp_apply wp_booking_value wanted.booking (by omega) (by omega) as %v #Hv
      wp_apply json.wp_Respond w 200 v _ (by omega) $$ [$Hw $Hv] as Hw
      stored_answer BookTable.stored (.book wanted) (.booked wanted.booking)
    · wp_auto
      wp_apply json.wp_RespondError w 409 _ (by omega) $$ [$Hw] as Hw
      stored_answer BookTable.stored (.book wanted) .used
    · wp_auto
      wp_apply json.wp_RespondError w 410 _ (by omega) $$ [$Hw] as Hw
      stored_answer BookTable.stored (.book wanted) .gone
    · wp_auto
      wp_apply json.wp_RespondError w 409 _ (by omega) $$ [$Hw] as Hw
      stored_answer BookTable.stored (.book wanted) .taken
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hout with ⟨Hleft, %code, result⟩
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    stored_answer BookTable.stored (.book wanted) .unavailable

/-- `DELETE /rooms/ROOM/bookings/ID`, with a secret of this digest. -/
theorem wp_cancel (s w : Loc) (room id digest : GoString) (requestId : ReqId) :
    {{ isServer (GF := GF) names s ∗ ownWriter w .initial ∗
        BookTable.stored.left names requestId (.cancel room id digest) }}
      (App (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"cancel")) (Val #w))
        (Val #room)) (Val #id)) (Val #digest))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        BookTable.stored.app.remaining names requestId (.respond response) }} := by
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  ihave ⟨%server, #Hpkg, #Hs, #Hstop, #Hhealth, #Hbookings, #Hcalendar, #Hdb⟩ := isServer_open names s $$ Hserver
  iStructNamed Hs
  wp_auto
  ipersist s
  ipersist room
  ipersist id
  ipersist digest
  ihave Hresult : (∃ code : w64, result_ptr ↦ code : IProp GF) $$ [result]
  · iexists _
    iframe
  wp_apply BookTable.stored.wp_DoOrStop names requestId (.cancel room id digest) _ _ _
    iprop(∃ code : w64, result_ptr ↦ code)
    (fun result => iprop(∃ code : w64, result_ptr ↦ code ∗
      ⌜resultOf default code = some result ∧ (code = W64 5 ∨ code = W64 6 ∨ code = W64 7)⌝))
    (fun result => by iintro ⟨%code, result, -⟩; iexists code; iframe)
    $$ [$Hdb $Hstop $Hleft $Hresult] as %committed Hout
  · iintro !> %t %Ψ !> ⟨⟨%before, result⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply wp_remove names s t room id digest default $$ [$Hserver $Ht]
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
  cases committed with
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %code, result, %isResult, %known⟩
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
      stored_answer BookTable.stored (.cancel room id digest) .cancelled
    · wp_auto
      wp_apply json.wp_RespondError w 404 _ (by omega) $$ [$Hw] as Hw
      stored_answer BookTable.stored (.cancel room id digest) .missing
    · wp_auto
      wp_apply json.wp_RespondError w 403 _ (by omega) $$ [$Hw] as Hw
      stored_answer BookTable.stored (.cancel room id digest) .refused
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hout with ⟨Hleft, %code, result⟩
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    stored_answer BookTable.stored (.cancel room id digest) .unavailable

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
  ihave ⟨%server, #Hpkg, #Hs, #Hstop, #Hhealth, #Hbookings, #Hcalendar, #Hdb⟩ := isServer_open names s $$ Hserver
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
    wp_apply wp_list names s w _ after limit (begins rfl) requestId
      $$ [$Hserver $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer

/-- `serveHealth` answers 200 or 503, as `Serving` says. The model allows both. -/
theorem serveHealth_does (s : Loc) :
    isServer (GF := GF) names s ⊢
      Rooms.app.does names (methods (go.GoType.PointerType server.ty) go!"serveHealth" #s)
        fun _ _ => Rooms.act .health := by
  iintro #Hserver
  ihave ⟨%server, #Hpkg, #Hs, #Hstop, #Hhealth, #Hbookings, #Hcalendar, #Hdb⟩ := isServer_open names s $$ Hserver
  iStructNamed Hs
  wp_route
  iapply wp_fupd
  wp_apply json.wp_RespondHealth $$ [$Hhealth $Hw] as %serving Hw
  let result : Rooms.Result := if serving then .healthy else .unavailable
  imod BookTable.stored.take names requestId .health result (fun _ => by cases serving <;> constructor)
    $$ Hdb Hleft with Hleft
  imodintro
  rw [show healthResponse serving = result.response by cases serving <;> rfl]
  stored_answer BookTable.stored .health result

/-! ## The handler -/

/-- `New` makes a handler that follows the model, if the database holds its state. -/
theorem wp_New (stop : GoFunc) (health : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.booktable ∗
        isStop stop ∗ wandler.isHealth health ∗ BookTable.stored.inDatabase names }}
      (App (App (Val (@! New)) (Val #stop)) (Val #health))
    {{ (m : Loc), RET #m; Rooms.app.serves names m }} := by
  wp_start as ⟨#Hstop, #Hhealth, #Hdb⟩
  wp_auto
  wp_apply wp_newBookings as %bookings #Hbookings
  wp_apply wp_newCalendar as %calendar #Hcalendar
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

end github_com.iasakura.wandler.examples.booktable

end Perennial
