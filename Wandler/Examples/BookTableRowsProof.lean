/-
The functions of examples/booktable/booktable.go that need no database: how it reads requests, makes the rows of its
two tables, reads a booking in a row, and writes JSON. Each theorem `wp_f` says what the Go function `f` returns, in
the words of the model (`Wandler/Examples/Booking.lean`) and of its tables (`Wandler/Examples/BookTableStores.lean`).
The handlers are in `Wandler/Examples/BookTableProof.lean`.

A row is a slice of `rows.Value`. `wp_row_text` and `wp_row_number` are the rules for `row[i].Text` and
`row[i].Number`.
-/
module

public import Wandler.Examples.BookTableStores
public import Wandler.Proof.AppSteps
public import Wandler.Proof.Input
public import Wandler.Proof.Json.Access
public import Wandler.Proof.Json.Http
public import Wandler.Proof.Json.Init
public import Wandler.Proof.Json.Lists
public import Wandler.Proof.Kv
public import Wandler.Proof.Number
public import Wandler.Proof.Program
public import Wandler.Proof.Request
public import Wandler.Proof.Retry
public import Wandler.Proof.RowsKnown
public import Wandler.Proof.Secret
public import Wandler.Proof.Url
public import Wandler.GeneratedProof.github_com.iasakura.wandler.examples.booktable

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

namespace github_com.iasakura.wandler.examples.booktable

open json (isValue areElements areMembers Value)
open kv.rows (goValue goColumn isTable)

/-- The Go value of a booking. -/
def goBooking [GooseExts] [GoGlobalContext] (b : Rooms.Booking) : booking :=
  ⟨b.id, W64 (b.start : Int), W64 (b.stop : Int), b.name⟩

/-- `bookingOf?`, as `readBooking` computes it. -/
theorem bookingOf_eq {room : Rooms.RoomName} {id : Rooms.BookingId} {request : Wandler.Request} {json : Json}
    (isJson : request.json = some json) {start stop : Int} {name secret : Bytes}
    {hasStart hasStop hasName hasSecret : Bool}
    (isStart : (json.get (ascii "start")).int64? = if hasStart then some start else none)
    (isStop : (json.get (ascii "end")).int64? = if hasStop then some stop else none)
    (isName : (json.get (ascii "name")).string? = if hasName then some name else none)
    (isSecret : (json.get (ascii "secret")).string? = if hasSecret then some secret else none) :
    Rooms.bookingOf? room id request =
      if hasStart = true ∧ hasStop = true ∧ hasName = true ∧ hasSecret = true ∧ Wandler.IsName room ∧
        Wandler.IsName id ∧ 0 ≤ start ∧ start < stop ∧ stop ≤ Rooms.maxTime ∧ 16 ≤ secret.length then
        some (⟨id, start.toNat, stop.toNat, name⟩, secret) else none := by
  unfold Rooms.bookingOf?
  simp only [isJson, isStart, isStop, isName, isSecret, Option.bind_eq_bind, Option.bind_some]
  cases hasStart <;> cases hasStop <;> cases hasName <;> cases hasSecret <;> simp

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.booktable.Assumptions]

package_initialization pkg_id.github_com.iasakura.wandler.examples.booktable

/-! ## Requests -/

/-- `readBooking(room, id, r)` returns the booking and the secret that the request describes, if it describes
them. -/
theorem wp_readBooking (room id : GoString) (r : Loc) (request : Wandler.Request) :
    {{ (ownRequest r request : IProp GF) }}
      (App (App (App (Val (@! readBooking)) (Val #room)) (Val #id)) (Val #r))
    {{ (b : booking) (secret : GoString) (ok : Bool), RET (PairV (PairV #b #secret) #ok);
        ⌜match Rooms.bookingOf? room id request with
          | some (described, its) => ok = true ∧ b = goBooking described ∧ secret = its
          | none => ok = false⌝ }} := by
  wp_start as Hr
  wp_auto
  wp_apply json.wp_Body $$ [$Hr] as %body %isJson ⟨-, Hbody⟩
  cases Hjson : request.json with
  | none =>
    icases Hbody with %Hbody
    subst Hbody
    wp_auto
    iapply HΦ $$ %(zero_val booking) %_ %false
    ipureintro
    rw [show Rooms.bookingOf? room id request = none by unfold Rooms.bookingOf?; rw [Hjson]; rfl]
  | some value =>
    icases Hbody with ⟨%Hok, #Hbody⟩
    subst Hok
    wp_auto
    wp_apply json.wp_Value_Get $$ [$Hbody] as %member #Hmember
    wp_apply json.wp_Value_AsInt $$ [$Hmember] as %start %hasStart %isStart
    wp_apply json.wp_Value_Get $$ [$Hbody] as %member' #Hmember'
    wp_apply json.wp_Value_AsInt $$ [$Hmember'] as %stop %hasStop %isStop
    wp_apply json.wp_Value_Get $$ [$Hbody] as %member'' #Hmember''
    wp_apply json.wp_Value_AsString $$ [$Hmember''] as %name %hasName %isName
    wp_apply json.wp_Value_Get $$ [$Hbody] as %member4 #Hmember4
    wp_apply json.wp_Value_AsString $$ [$Hmember4] as %secret %hasSecret %isSecret
    have answer := bookingOf_eq (room := room) (id := id) Hjson isStart isStop isName isSecret
    have refuse (wrong : ¬ (hasStart = true ∧ hasStop = true ∧ hasName = true ∧ hasSecret = true ∧
        Wandler.IsName room ∧ Wandler.IsName id ∧ 0 ≤ sint.Z start ∧ sint.Z start < sint.Z stop ∧
        sint.Z stop ≤ Rooms.maxTime ∧ 16 ≤ secret.length)) : Rooms.bookingOf? room id request = none :=
      answer.trans (ite_eq_right wrong)
    cases hasStart with
    | false => wp_auto; iapply HΦ $$ %(zero_val booking) %_ %false; ipureintro; rw [refuse (by simp)]
    | true =>
    cases hasStop with
    | false => wp_auto; iapply HΦ $$ %(zero_val booking) %_ %false; ipureintro; rw [refuse (by simp)]
    | true =>
    cases hasName with
    | false => wp_auto; iapply HΦ $$ %(zero_val booking) %_ %false; ipureintro; rw [refuse (by simp)]
    | true =>
    cases hasSecret with
    | false => wp_auto; iapply HΦ $$ %(zero_val booking) %_ %false; ipureintro; rw [refuse (by simp)]
    | true =>
    wp_auto
    wp_apply input.wp_IsName
    by_cases nameRoom : Wandler.IsName room
    case neg =>
      wp_if nameRoom; iapply HΦ $$ %(zero_val booking) %_ %false; ipureintro; rw [refuse (by simp [nameRoom])]
    wp_if nameRoom
    wp_apply input.wp_IsName
    by_cases nameId : Wandler.IsName id
    case neg =>
      wp_if nameId; iapply HΦ $$ %(zero_val booking) %_ %false; ipureintro; rw [refuse (by simp [nameId])]
    wp_if nameId
    wp_if_destruct
    · iapply HΦ $$ %(zero_val booking) %_ %false; ipureintro
      rw [refuse fun h => by have := h.2.2.2.2.2.2.1; word]
    wp_if_destruct
    · iapply HΦ $$ %(zero_val booking) %_ %false; ipureintro
      rw [refuse fun h => by have := h.2.2.2.2.2.2.2.1; word]
    wp_if_destruct
    · iapply HΦ $$ %(zero_val booking) %_ %false; ipureintro
      rw [refuse fun h => by have := h.2.2.2.2.2.2.2.2.1; unfold Rooms.maxTime at this; word]
    wp_apply wp_string_len as %fewBytes
    wp_if_destruct
    · iapply HΦ $$ %(zero_val booking) %_ %false; ipureintro
      rw [refuse fun h => by have := h.2.2.2.2.2.2.2.2.2; word]
    iapply HΦ $$ %_ %secret %true
    ipureintro
    rw [answer, ite_eq_left ⟨rfl, rfl, rfl, rfl, nameRoom, nameId, by word, by word,
      by unfold Rooms.maxTime; word, by word⟩]
    refine ⟨rfl, ?_, rfl⟩
    unfold goBooking
    rw [show W64 (((sint.Z start).toNat : Nat) : Int) = start by word,
      show W64 (((sint.Z stop).toNat : Nat) : Int) = stop by word]

/-- `readSecret(r)` returns the secret that the request has. -/
theorem wp_readSecret (r : Loc) (request : Wandler.Request) :
    {{ (ownRequest r request : IProp GF) }} (App (Val (@! readSecret)) (Val #r))
    {{ (secret : GoString) (ok : Bool), RET (PairV #secret #ok);
        ⌜Rooms.secretOf? request = if ok then some secret else none⌝ }} := by
  wp_start as Hr
  wp_auto
  wp_apply json.wp_Body $$ [$Hr] as %body %isJson ⟨-, Hbody⟩
  unfold Rooms.secretOf?
  cases Hjson : request.json with
  | none =>
    icases Hbody with %Hbody
    subst Hbody
    wp_auto
    iapply HΦ $$ %_ %false
    ipureintro; rfl
  | some value =>
    icases Hbody with ⟨%Hok, #Hbody⟩
    subst Hok
    wp_auto
    wp_apply json.wp_Value_Get $$ [$Hbody] as %member #Hmember
    wp_apply json.wp_Value_AsString $$ [$Hmember] as %secret %hasSecret %isSecret
    iapply HΦ $$ %secret %hasSecret
    ipureintro; exact isSecret

/-- `timeKey` of any number. What a transaction has read is known to be a time only if it commits. -/
theorem wp_timeKey_of_any (end' : w64) :
    {{ (True : IProp GF) }} (App (Val (@! timeKey)) (Val #end'))
    {{ (key : GoString), RET #key;
        ⌜uint.nat end' ≤ Rooms.maxTime → key = BookTable.timeKey (uint.nat end')⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_FormatUint
  iapply HΦ
  ipureintro
  intro few
  rw [show uint.nat (W64 10000000000000000 + end') = 10 ^ 16 + uint.nat end' by
    unfold Rooms.maxTime at few; word]
  rfl

theorem wp_timeKey (end' : w64) (few : uint.nat end' ≤ Rooms.maxTime) :
    {{ (True : IProp GF) }} (App (Val (@! timeKey)) (Val #end'))
    {{ RET #(BookTable.timeKey (uint.nat end') : GoString); True }} := by
  iintro %Φ - HΦ
  wp_apply wp_timeKey_of_any as %key %isKey
  rw [isKey few]
  iapply HΦ
  itrivial

/-! ## JSON -/

/-- `value()` is the booking in JSON. -/
theorem wp_booking_value (b : Rooms.Booking) (fits : b.start < 2 ^ 63) (fits' : b.stop < 2 ^ 63) :
    {{ (True : IProp GF) }}
      (App (Val (goBooking b @!! booking.ty @!! go!"value")) (Val #()))
    {{ (v : Value), RET #v; isValue v b.toJson }} := by
  wp_start
  wp_auto
  wp_apply json.wp_String as %id #Hid
  wp_apply json.wp_Int as %start #Hstart
  wp_apply json.wp_Int as %stop #Hstop
  wp_apply json.wp_String as %name #Hname
  rw [show sint.Z (W64 (b.start : Int)) = (b.start : Int) by word,
    show sint.Z (W64 (b.stop : Int)) = (b.stop : Int) by word]
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply json.wp_Object _ _ _ [(go!"id", .string b.id), (go!"start", .int b.start),
    (go!"end", .int b.stop), (go!"name", .string b.name)] $$ [$Hsl] as %v #Hv
  · rw [show ∀ a b c d z : json.Member, (([a, z, z, z].set (sint.nat (W64 (0 + 1))) b).set
      (sint.nat (W64 (0 + 1 + 1))) c).set (sint.nat (W64 (0 + 1 + 1 + 1))) d = [a, b, c, d] from
        fun _ _ _ _ _ => rfl]
    iapply json.areMembers_cons
    iframe Hid
    iapply json.areMembers_cons
    iframe Hstart
    iapply json.areMembers_cons
    iframe Hstop
    iapply json.areMembers_cons
    iframe Hname
    iapply json.areMembers_nil
  iapply HΦ
  rw [show b.toJson = .object [(go!"id", .string b.id), (go!"start", .int b.start),
    (go!"end", .int b.stop), (go!"name", .string b.name)] from rfl]
  iexact Hv

/-! ## Rows -/

/-- `row[column].Text` -/
theorem wp_row_text (slice : GoSlice) (column : Nat) (row : Rows.Row) (dq : DFrac) (inside : column < row.length) :
    {{ (slice ↦*{dq} row.map goValue : IProp GF) }}
      (App (Val (GoInstruction (GoLoad go.string)))
        (Val #(structFieldRef kv.rows.Value go!"Text"
          (sliceIndexRef kv.rows.Value (sint.Z (W64 (column : Int))) slice))))
    {{ RET #(BookTable.textAt row column : GoString); slice ↦*{dq} row.map goValue }} := by
  iintro %Φ Hrow HΦ
  ihave %rowLen := ownSlice_len $$ Hrow
  simp only [List.length_map] at rowLen
  have position : (sint.Z (W64 (column : Int))).toNat = column := by word
  obtain ⟨value, isValue⟩ : ∃ value, row[column]? = some value := ⟨_, List.getElem?_eq_getElem inside⟩
  have here : (row.map goValue)[(sint.Z (W64 (column : Int))).toNat]? = some (goValue value) := by
    rw [position, List.getElem?_map, isValue]; rfl
  icases ownSlice_elem_acc _ (goValue value) slice dq (row.map goValue) (by word) here $$ Hrow with ⟨Hvalue, Hrow⟩
  have load := (kv.rows.Value.Value_access_load_Text (GF := GF)
    (sliceIndexRef kv.rows.Value (sint.Z (W64 (column : Int))) slice) (goValue value) dq).access_strict
  icases load $$ Hvalue with ⟨Hfield, Hvalue⟩
  wp_apply IntoValTyped.wp_load (t := go.string) _ _ _ $$ Hfield as Hfield
  rw [show (goValue value).Text' = BookTable.textAt row column by
    unfold BookTable.textAt; rw [isValue]; cases value <;> rfl]
  ihave Hrow := Hrow $$ [Hvalue Hfield]
  · iapply Hvalue $$ Hfield
  rw [list_set_lookup_self _ _ (goValue value) here]
  iapply HΦ $$ Hrow

/-- `row[column].Number` -/
theorem wp_row_number (slice : GoSlice) (column : Nat) (row : Rows.Row) (dq : DFrac)
    (inside : column < row.length) :
    {{ (slice ↦*{dq} row.map goValue : IProp GF) }}
      (App (Val (GoInstruction (GoLoad go.uint64)))
        (Val #(structFieldRef kv.rows.Value go!"Number"
          (sliceIndexRef kv.rows.Value (sint.Z (W64 (column : Int))) slice))))
    {{ RET #(W64 (BookTable.numberAt row column : Int)); slice ↦*{dq} row.map goValue }} := by
  iintro %Φ Hrow HΦ
  ihave %rowLen := ownSlice_len $$ Hrow
  simp only [List.length_map] at rowLen
  have position : (sint.Z (W64 (column : Int))).toNat = column := by word
  obtain ⟨value, isValue⟩ : ∃ value, row[column]? = some value := ⟨_, List.getElem?_eq_getElem inside⟩
  have here : (row.map goValue)[(sint.Z (W64 (column : Int))).toNat]? = some (goValue value) := by
    rw [position, List.getElem?_map, isValue]; rfl
  icases ownSlice_elem_acc _ (goValue value) slice dq (row.map goValue) (by word) here $$ Hrow with ⟨Hvalue, Hrow⟩
  have load := (kv.rows.Value.Value_access_load_Number (GF := GF)
    (sliceIndexRef kv.rows.Value (sint.Z (W64 (column : Int))) slice) (goValue value) dq).access_strict
  icases load $$ Hvalue with ⟨Hfield, Hvalue⟩
  wp_apply IntoValTyped.wp_load (t := go.uint64) _ _ _ $$ Hfield as Hfield
  rw [show (goValue value).Number' = W64 (BookTable.numberAt row column : Int) by
    unfold BookTable.numberAt; rw [isValue]; cases value <;> rfl]
  ihave Hrow := Hrow $$ [Hvalue Hfield]
  · iapply Hvalue $$ Hfield
  rw [list_set_lookup_self _ _ (goValue value) here]
  iapply HΦ $$ Hrow

/-- `bookingIn` is the booking that a row of one of the two tables has in its columns. -/
theorem wp_bookingIn (slice : GoSlice) (row : Rows.Row) (dq : DFrac) (long : 6 ≤ row.length) :
    {{ (slice ↦*{dq} row.map goValue : IProp GF) }} (App (Val (@! bookingIn)) (Val #slice))
    {{ RET #(goBooking (BookTable.bookingIn row)); slice ↦*{dq} row.map goValue }} := by
  wp_start as Hrow
  wp_auto
  ihave %rowLen := ownSlice_len $$ Hrow
  simp only [List.length_map] at rowLen
  rw [ite_eq_left (by word)]
  wp_apply wp_row_text slice 2 row dq (by omega) $$ [$Hrow] as Hrow
  rw [ite_eq_left (by word)]
  wp_apply wp_row_number slice 3 row dq (by omega) $$ [$Hrow] as Hrow
  rw [ite_eq_left (by word)]
  wp_apply wp_row_number slice 4 row dq (by omega) $$ [$Hrow] as Hrow
  rw [ite_eq_left (by word)]
  wp_apply wp_row_text slice 5 row dq (by omega) $$ [$Hrow] as Hrow
  rw [show goBooking (BookTable.bookingIn row) = booking.mk (BookTable.textAt row 2)
    (W64 (BookTable.numberAt row 3 : Int)) (W64 (BookTable.numberAt row 4 : Int)) (BookTable.textAt row 5) from rfl]
  iapply HΦ $$ Hrow

theorem wp_bookingKey (room id : GoString) :
    {{ (True : IProp GF) }} (App (App (Val (@! bookingKey)) (Val #room)) (Val #id))
    {{ RET #(BookTable.bookingKey room id : GoString); True }} := by
  wp_start
  wp_auto
  rw [show room ++ [47#8] ++ id = BookTable.bookingKey room id from rfl]
  iapply HΦ; itrivial

/-- `calendarKey` of any number. What a transaction has read is known to be a time only if it commits. -/
theorem wp_calendarKey_of_any (room : GoString) (end' : w64) :
    {{ (True : IProp GF) }} (App (App (Val (@! calendarKey)) (Val #room)) (Val #end'))
    {{ (key : GoString), RET #key;
        ⌜uint.nat end' ≤ Rooms.maxTime → key = BookTable.calendarKey room (uint.nat end')⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_timeKey_of_any as %key %isKey
  iapply HΦ
  ipureintro
  intro few
  rw [isKey few]; rfl

theorem wp_calendarKey (room : GoString) (end' : w64) (few : uint.nat end' ≤ Rooms.maxTime) :
    {{ (True : IProp GF) }} (App (App (Val (@! calendarKey)) (Val #room)) (Val #end'))
    {{ RET #(BookTable.calendarKey room (uint.nat end') : GoString); True }} := by
  iintro %Φ - HΦ
  wp_apply wp_calendarKey_of_any as %key %isKey
  rw [isKey few]
  iapply HΦ
  itrivial

/-- `bookingRow` is the row of a booking that is not cancelled. -/
theorem wp_bookingRow (wanted : Rooms.Made) (start : wanted.booking.start < 2 ^ 64)
    (stop : wanted.booking.stop < 2 ^ 64) :
    {{ (True : IProp GF) }}
      (App (App (App (Val (@! bookingRow)) (Val #wanted.room)) (Val #(goBooking wanted.booking)))
        (Val #wanted.digest))
    {{ (slice : GoSlice), RET #slice; slice ↦* (BookTable.bookingRow wanted false).map goValue }} := by
  wp_start
  wp_auto
  wp_apply wp_bookingKey
  wp_apply kv.rows.wp_Text
  wp_apply kv.rows.wp_Text
  wp_apply kv.rows.wp_Text
  wp_apply kv.rows.wp_Number
  wp_apply kv.rows.wp_Number
  wp_apply kv.rows.wp_Text
  wp_apply kv.rows.wp_Text
  wp_apply kv.rows.wp_Bool
  rw [show uint.nat (W64 (wanted.booking.start : Int)) = wanted.booking.start by word,
    show uint.nat (W64 (wanted.booking.stop : Int)) = wanted.booking.stop by word]
  wp_apply wp_slice_literal ((BookTable.bookingRow wanted false).map goValue)
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  iapply HΦ $$ Hsl

/-- `calendarRow` of any booking is a row of the calendar, and that of the booking if it ends at a time. -/
theorem wp_calendarRow_of_any (room : GoString) (b : Rooms.Booking) (start : b.start < 2 ^ 64)
    (stop : b.stop < 2 ^ 64) :
    {{ (True : IProp GF) }} (App (App (Val (@! calendarRow)) (Val #room)) (Val #(goBooking b)))
    {{ (slice : GoSlice) (row : Rows.Row), RET #slice; slice ↦* row.map goValue ∗
        ⌜BookTable.calendarTable.Fits row ∧
          (b.stop ≤ Rooms.maxTime → row = BookTable.calendarRow room b)⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_calendarKey_of_any as %key %isKey
  wp_apply kv.rows.wp_Text
  wp_apply kv.rows.wp_Text
  wp_apply kv.rows.wp_Text
  wp_apply kv.rows.wp_Number
  wp_apply kv.rows.wp_Number
  wp_apply kv.rows.wp_Text
  rw [show uint.nat (W64 (b.start : Int)) = b.start by word, show uint.nat (W64 (b.stop : Int)) = b.stop by word]
  wp_apply wp_slice_literal (([.text key, .text room, .text b.id, .number b.start, .number b.stop, .text b.name] :
    Rows.Row).map goValue)
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  iapply HΦ $$ %_ %([.text key, .text room, .text b.id, .number b.start, .number b.stop, .text b.name] : Rows.Row)
  iframe Hsl
  ipureintro
  refine ⟨.cons rfl (.cons rfl (.cons rfl (.cons ⟨by decide, start⟩ (.cons ⟨by decide, stop⟩ (.cons rfl .nil))))),
    fun few => ?_⟩
  rw [isKey (by rw [show uint.nat (W64 (b.stop : Int)) = b.stop by word]; exact few),
    show uint.nat (W64 (b.stop : Int)) = b.stop by word]
  rfl

/-- `calendarRow` of a booking that ends at a time is its row in the calendar. -/
theorem wp_calendarRow (room : GoString) (b : Rooms.Booking) (length : b.start < b.stop)
    (most : b.stop ≤ Rooms.maxTime) :
    {{ (True : IProp GF) }} (App (App (Val (@! calendarRow)) (Val #room)) (Val #(goBooking b)))
    {{ (slice : GoSlice), RET #slice; slice ↦* (BookTable.calendarRow room b).map goValue }} := by
  have small : b.stop < 2 ^ 64 := by unfold Rooms.maxTime at most; omega
  iintro %Φ - HΦ
  wp_apply wp_calendarRow_of_any room b (by omega) small as %slice %row ⟨Hslice, %isRow⟩
  rw [isRow.2 most]
  iapply HΦ $$ Hslice

/-- `isSame` compares the row of a booking that was made with the booking that is wanted. -/
theorem wp_isSame (slice : GoSlice) (row : Rows.Row) (dq : DFrac) (wanted : Rooms.Made) (long : 7 ≤ row.length)
    (small : BookTable.numberAt row 3 < 2 ^ 64 ∧ BookTable.numberAt row 4 < 2 ^ 64)
    (small' : wanted.booking.start < 2 ^ 64 ∧ wanted.booking.stop < 2 ^ 64) :
    {{ (slice ↦*{dq} row.map goValue : IProp GF) }}
      (App (App (App (Val (@! isSame)) (Val #slice)) (Val #(goBooking wanted.booking))) (Val #wanted.digest))
    {{ RET #(decide (BookTable.IsSame row wanted)); slice ↦*{dq} row.map goValue }} := by
  wp_start as Hrow
  wp_auto
  wp_apply wp_bookingIn slice row dq (by omega) $$ [$Hrow] as Hrow
  by_cases sameStart : BookTable.numberAt row 3 = wanted.booking.start
  case neg =>
    wp_if (fun same : W64 (BookTable.numberAt row 3 : Int) = W64 (wanted.booking.start : Int) =>
      sameStart (by word))
    rw [decide_eq_false fun same : BookTable.IsSame row wanted => sameStart same.1]
    iapply HΦ $$ Hrow
  wp_if (show W64 (BookTable.numberAt row 3 : Int) = W64 (wanted.booking.start : Int) by rw [sameStart])
  by_cases sameStop : BookTable.numberAt row 4 = wanted.booking.stop
  case neg =>
    wp_if (fun same : W64 (BookTable.numberAt row 4 : Int) = W64 (wanted.booking.stop : Int) =>
      sameStop (by word))
    rw [decide_eq_false fun same : BookTable.IsSame row wanted => sameStop same.2.1]
    iapply HΦ $$ Hrow
  wp_if (show W64 (BookTable.numberAt row 4 : Int) = W64 (wanted.booking.stop : Int) by rw [sameStop])
  by_cases sameName : BookTable.textAt row 5 = wanted.booking.name
  case neg =>
    wp_if sameName
    rw [decide_eq_false fun same : BookTable.IsSame row wanted => sameName same.2.2.1]
    iapply HΦ $$ Hrow
  wp_if sameName
  ihave %rowLen := ownSlice_len $$ Hrow
  simp only [List.length_map] at rowLen
  rw [ite_eq_left (by word)]
  wp_apply wp_row_text slice 6 row dq (by omega) $$ [$Hrow] as Hrow
  rw [show decide (BookTable.IsSame row wanted) = decide (BookTable.textAt row 6 = wanted.digest) from
    decide_eq_decide.2 ⟨fun same => same.2.2.2, fun same => ⟨sameStart, sameStop, sameName, same⟩⟩]
  iapply HΦ $$ Hrow

/-- `isFree` looks at the start of the first row, if there is one. -/
theorem wp_isFree (tl : Loc) (slice : GoSlice) (next : List KvRow) (stop : w64) :
    {{ (isTable tl BookTable.calendarTable ∗ slice ↦* next.map KvRow.toGo : IProp GF) }}
      (App (App (App (Val (@! isFree)) (Val #tl)) (Val #slice)) (Val #stop))
    {{ RET #(BookTable.isFreeOf next (uint.nat stop)); True }} := by
  wp_start as ⟨#Htable, Hrows⟩
  wp_auto
  ihave %rowsLen := ownSlice_len $$ Hrows
  simp only [List.length_map] at rowsLen
  cases next with
  | nil =>
    simp only [List.length_nil] at rowsLen
    wp_if
    rw [show BookTable.isFreeOf [] (uint.nat stop) = true from rfl]
    iapply HΦ
    itrivial
  | cons kept rest =>
    simp only [List.length_cons] at rowsLen
    wp_if
    rw [ite_eq_left (by word)]
    wp_apply kv.wp_rows_index slice _ _ _ kept (by decide) $$ [$Hrows] as Hrows
    · ipureintro; rfl
    wp_apply kv.rows.wp_Read tl BookTable.calendarTable kept $$ [$Htable] as %row Hrow
    have long := Rows.Table.rowOf_length BookTable.calendarTable_valid kept.1 kept.2
    wp_apply wp_bookingIn row _ _ (by rw [long]; decide) $$ [$Hrow] as Hrow
    have small := BookTable.numberAt_lt (Rows.Table.rowOf_fits BookTable.calendarTable_valid kept.1 kept.2) 3
    rw [show decide (uint.Z stop ≤ uint.Z (W64 (BookTable.numberAt
        (BookTable.calendarTable.rowOf kept.1 kept.2) 3 : Int))) = BookTable.isFreeOf (kept :: rest) (uint.nat stop)
      from decide_eq_decide.2 (by constructor <;> intro <;> word)]
    iapply HΦ
    itrivial

/-! ## The tables -/

theorem wp_newBookings :
    {{ (True : IProp GF) }} (App (Val (@! newBookings)) (Val #()))
    {{ (t : Loc), RET #t; isTable t BookTable.bookingsTable }} := by
  wp_start
  wp_auto
  wp_apply wp_slice_literal (BookTable.bookingsTable.columns.map goColumn)
  isplitr
  · ipureintro; rfl
  iintro %columns ⟨Hcolumns, -⟩
  wp_auto
  wp_apply wp_slice_literal (BookTable.bookingsTable.indexes.map fun column : Nat => W64 (column : Int))
  isplitr
  · ipureintro; rfl
  iintro %indexes ⟨Hindexes, -⟩
  wp_auto
  rw [show go!"bookings" = BookTable.bookingsTable.name from rfl]
  wp_apply kv.rows.wp_NewTable BookTable.bookingsTable _ _ BookTable.bookingsTable_valid
    $$ [$Hcolumns $Hindexes] as %t #Htable
  iapply HΦ $$ Htable

theorem wp_newCalendar :
    {{ (True : IProp GF) }} (App (Val (@! newCalendar)) (Val #()))
    {{ (t : Loc), RET #t; isTable t BookTable.calendarTable }} := by
  wp_start
  wp_auto
  wp_apply wp_slice_literal (BookTable.calendarTable.columns.map goColumn)
  isplitr
  · ipureintro; rfl
  iintro %columns ⟨Hcolumns, -⟩
  wp_auto
  wp_apply wp_slice_literal (BookTable.calendarTable.indexes.map fun column : Nat => W64 (column : Int))
  isplitr
  · ipureintro; rfl
  iintro %indexes ⟨Hindexes, -⟩
  wp_auto
  rw [show go!"calendar" = BookTable.calendarTable.name from rfl]
  wp_apply kv.rows.wp_NewTable BookTable.calendarTable _ _ BookTable.calendarTable_valid
    $$ [$Hcolumns $Hindexes] as %t #Htable
  iapply HΦ $$ Htable

end proof

end github_com.iasakura.wandler.examples.booktable

end Perennial
