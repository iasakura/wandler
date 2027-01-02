/-
The functions of examples/booking/booking.go that need no database: how it reads requests and rows, and
writes rows and JSON. Each theorem `wp_f` says what the Go function `f` returns, in the words of the model
(`Wandler/Examples/Booking.lean`) and of its database (`Wandler/Examples/BookingStores.lean`). The handlers
are in `Wandler/Examples/BookingProof.lean`.
-/
module

public import Wandler.Examples.BookingStores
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
public import Wandler.Proof.Secret
public import Wandler.Proof.Url
public import Wandler.GeneratedProof.github_com.iasakura.wandler.examples.booking

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

namespace github_com.iasakura.wandler.examples.booking

open json (isValue areElements areMembers Value)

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
        Wandler.IsName id ∧ 0 ≤ start ∧ start < stop ∧ stop ≤ Rooms.maxTime ∧ 16 ≤ secret.length ∧ 0 ∉ name then
        some (⟨id, start.toNat, stop.toNat, name⟩, secret) else none := by
  unfold Rooms.bookingOf?
  simp only [isJson, isStart, isStop, isName, isSecret, Option.bind_eq_bind, Option.bind_some]
  cases hasStart <;> cases hasStop <;> cases hasName <;> cases hasSecret <;> simp

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.booking.Assumptions]

package_initialization pkg_id.github_com.iasakura.wandler.examples.booking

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
        sint.Z stop ≤ Rooms.maxTime ∧ 16 ≤ secret.length ∧ 0 ∉ name)) :
        Rooms.bookingOf? room id request = none :=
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
      rw [refuse fun h => by have := h.2.2.2.2.2.2.2.2.2.1; word]
    wp_apply wandler.wp_Cut as %first %rest %hasZero %cut
    cases hasZero with
    | true =>
      wp_auto; iapply HΦ $$ %(zero_val booking) %_ %false; ipureintro
      rw [refuse fun h => nomatch cut.symm.trans (cutByte_eq_none.2 h.2.2.2.2.2.2.2.2.2.2)]
    | false =>
    wp_auto
    iapply HΦ $$ %_ %secret %true
    ipureintro
    rw [answer, ite_eq_left ⟨rfl, rfl, rfl, rfl, nameRoom, nameId, by word, by word,
      by unfold Rooms.maxTime; word, by word, cutByte_eq_none.1 cut⟩]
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

/-! ## Rows -/

theorem wp_booking_row (b : Rooms.Booking) (fits : b.start < 2 ^ 64) (fits' : b.stop < 2 ^ 64) :
    {{ (True : IProp GF) }}
      (App (Val (goBooking b @!! booking.ty @!! go!"row")) (Val #()))
    {{ RET #(b.row : GoString); True }} := by
  wp_start
  wp_auto
  wp_apply wp_FormatUint
  wp_apply wp_FormatUint
  rw [show uint.nat (W64 (b.start : Int)) = b.start by word,
    show uint.nat (W64 (b.stop : Int)) = b.stop by word,
    show b.id ++ [32#8] ++ Bytes.ofNat b.start ++ [32#8] ++ Bytes.ofNat b.stop ++ [32#8] ++ b.name = b.row
      from rfl]
  iapply HΦ
  itrivial

/-- `bookingIn` reads what `row` has written. -/
theorem wp_bookingIn (row : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! bookingIn)) (Val #row))
    {{ (b : booking), RET #b;
        ⌜∀ written : Rooms.Booking, row = written.row → Wandler.IsName written.id →
          written.start < 2 ^ 64 → written.stop < 2 ^ 64 → b = goBooking written⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_Cut as %id %afterId %found %cut
  wp_apply wp_Cut as %first %afterStart %found' %cut'
  wp_apply wp_Cut as %second %name %found'' %cut''
  wp_apply wp_ParseUint as %start %ok %parsed
  wp_apply wp_ParseUint as %stop %ok' %parsed'
  iapply HΦ $$ %(booking.mk id start stop name)
  ipureintro
  rintro written rfl isName small small'
  obtain ⟨cutId, cutStart, cutStop⟩ := Rooms.Booking.cut isName
  rw [show Wandler.cutByte (W8 32) _ = _ from cutId] at cut
  cases found with
  | false => cases cut
  | true =>
  cases cut
  rw [show Wandler.cutByte (W8 32) _ = _ from cutStart] at cut'
  cases found' with
  | false => cases cut'
  | true =>
  cases cut'
  rw [show Wandler.cutByte (W8 32) _ = _ from cutStop] at cut''
  cases found'' with
  | false => cases cut''
  | true =>
  cases cut''
  have isStart := parsed_number parsed rfl small
  have isStop := parsed_number parsed' rfl small'
  unfold goBooking
  rw [show start = W64 (written.start : Int) by word, show stop = W64 (written.stop : Int) by word]

/-- `timeKey` of any number. What a transaction has read is known to be a time only if it commits. -/
theorem wp_timeKey_of_any (end' : w64) :
    {{ (True : IProp GF) }} (App (Val (@! timeKey)) (Val #end'))
    {{ (key : GoString), RET #key;
        ⌜uint.nat end' ≤ Rooms.maxTime → key = Rooms.timeKey (uint.nat end')⌝ }} := by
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
    {{ RET #(Rooms.timeKey (uint.nat end') : GoString); True }} := by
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

/-- `isFree` looks at the start of the first row, if there is one. -/
theorem wp_isFree (slice : GoSlice) (rows : List KvRow) (stop : w64) :
    {{ (slice ↦* rows.map KvRow.toGo : IProp GF) }}
      (App (App (Val (@! isFree)) (Val #slice)) (Val #stop))
    {{ (free : Bool), RET #free;
        ⌜match rows with
          | [] => free = true
          | row :: _ => ∀ first : Rooms.Booking, row.2 = first.row → Wandler.IsName first.id →
              first.start < 2 ^ 64 → first.stop < 2 ^ 64 → free = decide (uint.nat stop ≤ first.start)⌝ }} := by
  wp_start as Hrows
  wp_auto
  ihave %rowsLen := ownSlice_len $$ Hrows
  simp only [List.length_map] at rowsLen
  cases rows with
  | nil =>
    simp only [List.length_nil] at rowsLen
    wp_if
    iapply HΦ $$ %true
    ipureintro; rfl
  | cons row rest =>
    simp only [List.length_cons] at rowsLen
    wp_if
    rw [ite_eq_left (by word)]
    wp_apply kv.wp_rows_value slice _ _ _ row (by decide) $$ [$Hrows] as Hrows
    · ipureintro; rfl
    wp_apply wp_bookingIn as %read %isRead
    iapply HΦ
    ipureintro
    intro first isRow isName small small'
    rw [isRead first isRow isName small small']
    unfold goBooking
    dsimp only
    exact decide_eq_decide.2 (by constructor <;> intro <;> word)

end proof

end github_com.iasakura.wandler.examples.booking

end Perennial
