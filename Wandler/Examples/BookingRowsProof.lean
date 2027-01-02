/-
The functions of examples/booking/booking.go that need no database: how it reads requests and rows, and
writes rows and JSON. Each theorem `wp_f` says what the Go function `f` returns, in the words of the model
(`Wandler/Examples/Booking.lean`) and of its database (`Wandler/Examples/BookingStores.lean`). The handlers
are in `Wandler/Examples/BookingProof.lean`.
-/
module

public import Wandler.Examples.BookingStores
public import Wandler.Proof.AppSteps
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
      if hasStart = true ∧ hasStop = true ∧ hasName = true ∧ hasSecret = true ∧ Rooms.IsName room ∧
        Rooms.IsName id ∧ 0 ≤ start ∧ start < stop ∧ stop ≤ Rooms.maxTime ∧ 16 ≤ secret.length then
        some (⟨id, start.toNat, stop.toNat, name⟩, secret) else none := by
  unfold Rooms.bookingOf?
  simp only [isJson, isStart, isStop, isName, isSecret, Option.bind_eq_bind, Option.bind_some]
  cases hasStart <;> cases hasStop <;> cases hasName <;> cases hasSecret <;> simp

/-- `ParseUint` reads the number that is there. -/
theorem parsed_number {digits : GoString} {number : w64} {ok : Bool}
    (parsed : if ok then digits ≠ [] ∧ digits.all Byte.isDigit = true ∧
        uint.nat number = decimalOf digits ∧ uint.nat number ≤ uint.nat (W64 18446744073709551615)
      else digits = [] ∨ digits.all Byte.isDigit = false ∨
        uint.nat (W64 18446744073709551615) < decimalOf digits)
    {n : Nat} (isNumber : digits = Bytes.ofNat n) (fits : n < 2 ^ 64) : uint.nat number = n := by
  subst isNumber
  rw [decimalOf_ofNat, ofNat_all_digits] at parsed
  cases ok with
  | true => exact parsed.2.2.1
  | false =>
    have limit : uint.nat (W64 18446744073709551615) = 2 ^ 64 - 1 := by decide
    rcases parsed with none | notDigits | over
    · exact absurd none (Bytes.ofNat_ne_nil n)
    · cases notDigits
    · rw [limit] at over; omega

/-- `numberOf`, as the Go function of the same name computes it. -/
theorem numberOf_parsed {digits : GoString} {number max : w64} {ok : Bool}
    (parsed : if ok then digits ≠ [] ∧ digits.all Byte.isDigit = true ∧
        uint.nat number = decimalOf digits ∧ uint.nat number ≤ uint.nat max
      else digits = [] ∨ digits.all Byte.isDigit = false ∨ uint.nat max < decimalOf digits) :
    (Bytes.toNat? digits).filter (· ≤ uint.nat max) =
      if ok then some (uint.nat number) else none := by
  unfold Bytes.toNat?
  cases ok with
  | true =>
    obtain ⟨nonempty, isNumber, same, small⟩ := parsed
    rw [ite_eq_left ⟨nonempty, isNumber⟩, same]
    rw [same] at small
    exact Option.filter_some_pos (decide_eq_true small)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases parsed with none | notDigits | over
    · rw [ite_eq_right fun h => h.1 none]; rfl
    · rw [ite_eq_right fun h => by rw [notDigits] at h; exact Bool.false_ne_true h.2]; rfl
    · split
      · exact Option.filter_some_neg (Bool.not_eq_true _ ▸ decide_false_of (Nat.not_le.2 over))
      · rfl

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.booking.Assumptions]

package_initialization pkg_id.github_com.iasakura.wandler.examples.booking

/-! ## Names -/

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx hG sem package_sem in
/-- The bytes of a name, as the comparisons in `isNameByte`. -/
theorem isNameByte_iff (b : w8) : (Byte.isAlpha b ∨ Byte.isDigit b ∨ b ∈ ascii "-_") ↔
    (uint.Z (W8 65) ≤ uint.Z b ∧ uint.Z b ≤ uint.Z (W8 90)) ∨
      (uint.Z (W8 97) ≤ uint.Z b ∧ uint.Z b ≤ uint.Z (W8 122)) ∨
      (uint.Z (W8 48) ≤ uint.Z b ∧ uint.Z b ≤ uint.Z (W8 57)) ∨ b = W8 45 ∨ b = W8 95 := by
  rw [show b ∈ ascii "-_" ↔ b = W8 45 ∨ b = W8 95 by simp [ascii]]
  simp only [Byte.isAlpha, Byte.isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> intro h <;> rcases h with h | h | h <;> word

theorem wp_isNameByte (b : w8) :
    {{ (True : IProp GF) }} (App (Val (@! isNameByte)) (Val #b))
    {{ RET #(decide (Byte.isAlpha b ∨ Byte.isDigit b ∨ b ∈ ascii "-_")); True }} := by
  wp_start
  generalize h : decide (Byte.isAlpha b ∨ Byte.isDigit b ∨ b ∈ ascii "-_") = r
  wp_auto
  repeat' wp_if_destruct
  all_goals cases r
  all_goals
    first
    | iapply HΦ; itrivial
    | have isByte := (isNameByte_iff _).1 (of_decide_eq_true h)
      grind
    | have notByte := mt (isNameByte_iff _).2 (of_decide_eq_false h)
      grind

theorem wp_isName (name : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isName)) (Val #name))
    {{ RET #(decide (Rooms.IsName name)); True }} := by
  wp_start
  generalize Hr : decide (Rooms.IsName name) = r
  wp_auto
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hs" ∷ ⌜name = pre ++ post⌝ ∗
      "%Hpre" ∷ ⌜∀ byte ∈ pre, Byte.isAlpha byte ∨ Byte.isDigit byte ∨ byte ∈ ascii "-_"⌝ :
      IProp GF) $$ [i]
  · iexists [], name
    iframe i
    ipureintro; simp
  wp_for HI
  subst Hs
  wp_apply wp_string_len as %Hl
  cases post with
  | nil =>
    rw [loop_end]
    simp only [List.append_nil] at Hr Hl ⊢
    wp_auto
    by_cases isEmpty : pre = []
    · obtain rfl : false = r := by
        rw [← Hr, isEmpty]; rfl
      wp_if isEmpty
      iapply HΦ; itrivial
    · have isSome : 1 ≤ pre.length := List.length_pos_iff.2 isEmpty
      wp_if isEmpty
      wp_apply wp_string_len as %_
      obtain rfl : decide (uint.Z (W64 (pre.length : Int)) ≤ uint.Z (W64 64)) = r := by
        rw [← Hr]
        exact decide_eq_decide.2 ⟨fun h => ⟨isSome, by word, Hpre⟩, fun h => by have := h.2.1; word⟩
      iapply HΦ; itrivial
  | cons b post =>
    rw [loop_body Hl]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_apply wp_isNameByte
    by_cases Hb : Byte.isAlpha b ∨ Byte.isDigit b ∨ b ∈ ascii "-_"
    · wp_if Hb
      wp_for_post
      iframe
      iexists pre ++ [b], post
      rw [next_index]
      iframe
      ipureintro
      refine ⟨by simp, fun byte mem => ?_⟩
      rcases List.mem_append.1 mem with mem | mem
      · exact Hpre byte mem
      · rw [List.mem_singleton.1 mem]; exact Hb
    · obtain rfl : false = r := by
        rw [← Hr]; exact (decide_false_of fun isName => Hb (isName.2.2 b (by simp))).symm
      wp_if Hb
      wp_for_post
      iapply HΦ; itrivial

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
        Rooms.IsName room ∧ Rooms.IsName id ∧ 0 ≤ sint.Z start ∧ sint.Z start < sint.Z stop ∧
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
    wp_apply wp_isName
    by_cases nameRoom : Rooms.IsName room
    case neg =>
      wp_if nameRoom; iapply HΦ $$ %(zero_val booking) %_ %false; ipureintro; rw [refuse (by simp [nameRoom])]
    wp_if nameRoom
    wp_apply wp_isName
    by_cases nameId : Rooms.IsName id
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

/-- `numberOf` reads a parameter as the model does. -/
theorem wp_numberOf (params : GoSlice) (values : List Wandler.Param) (name : GoString)
    (otherwise max : w64) (dq : DFrac) :
    {{ (params ↦*{dq} values.map Wandler.Param.toGo : IProp GF) }}
      (App (App (App (App (Val (@! numberOf)) (Val #params)) (Val #name)) (Val #otherwise)) (Val #max))
    {{ (n : w64) (ok : Bool), RET (PairV #n #ok); params ↦*{dq} values.map Wandler.Param.toGo ∗
        ⌜Rooms.numberOf values name (uint.nat otherwise) (uint.nat max) =
          if ok then some (uint.nat n) else none⌝ }} := by
  wp_start as Hparams
  wp_auto
  wp_apply wandler.wp_Lookup $$ [$Hparams] as ⟨Hparams, %few⟩
  have fewer : (Param.values values name).length ≤ values.length := by
    unfold Param.values; rw [List.length_map]; exact List.length_filter_le _ _
  unfold Rooms.numberOf
  cases sent : Param.values values name with
  | nil =>
    wp_if
    iapply HΦ $$ %_ %true
    iframe
    ipureintro; rfl
  | cons digits others =>
    rw [sent] at fewer
    simp only [List.length_cons] at fewer ⊢
    wp_if
    cases others with
    | nil =>
      wp_if
      wp_apply wp_ParseUint as %n %ok %parsed
      iapply HΦ $$ %n %ok
      iframe
      ipureintro; exact numberOf_parsed parsed
    | cons other others =>
      simp only [List.length_cons] at fewer ⊢
      wp_if
      iapply HΦ $$ %_ %false
      iframe
      ipureintro; rfl

/-- `pageOf` reads the query of the request as the model does. -/
theorem wp_pageOf (r : Loc) (request : Wandler.Request) :
    {{ (ownRequest r request : IProp GF) }} (App (Val (@! pageOf)) (Val #r))
    {{ (after limit : w64) (ok : Bool), RET (PairV (PairV #after #limit) #ok);
        ⌜Rooms.pageOf request =
          if ok then some ⟨uint.nat after, uint.nat limit⟩ else none⌝ ∗
        ⌜ok = true → uint.nat after ≤ Rooms.maxTime⌝ }} := by
  wp_start as Hr
  wp_auto
  wp_apply wp_Request_Query $$ [$Hr] as %sl %isQuery ⟨Hr, Hquery⟩
  unfold Rooms.pageOf
  cases isQuery with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hquery with %noQuery
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro; rw [noQuery]; exact ⟨rfl, nofun⟩
  | true =>
  simp only [↓reduceIte]
  icases Hquery with ⟨%params, %isQuery, Hparams⟩
  rw [isQuery]
  simp only [Option.bind_eq_bind, Option.bind_some]
  wp_auto
  wp_apply wp_numberOf $$ [$Hparams] as %after %hasAfter ⟨Hparams, %isAfter⟩
  wp_apply wp_numberOf $$ [$Hparams] as %limit %hasLimit ⟨Hparams, %isLimit⟩
  rw [show uint.nat (W64 0) = 0 by decide, show uint.nat (W64 10000000000000000) = 10 ^ 16 by decide]
    at isAfter
  rw [show uint.nat (W64 100) = 100 by decide, show uint.nat (W64 1000) = 1000 by decide] at isLimit
  rw [show ascii "after" = go!"after" from rfl, show ascii "limit" = go!"limit" from rfl, isAfter,
    isLimit]
  have small (has : hasAfter = true) : uint.nat after ≤ Rooms.maxTime := by
    subst has
    unfold Rooms.numberOf at isAfter
    split at isAfter
    · have := Option.some.inj isAfter; omega
    · have := (Option.filter_eq_some_iff.1 isAfter).2; simpa using this
    · cases isAfter
  cases hasAfter with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro; exact ⟨rfl, nofun⟩
  | true =>
  cases hasLimit with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro; exact ⟨rfl, nofun⟩
  | true =>
  wp_auto
  by_cases isZero : limit = W64 0
  · rw [decide_true_of isZero, Bool.not_true]
    iapply HΦ $$ %_ %_ %false
    ipureintro; subst isZero; exact ⟨rfl, nofun⟩
  · rw [decide_false_of isZero, Bool.not_false]
    iapply HΦ $$ %_ %_ %true
    ipureintro
    refine ⟨?_, fun _ => small rfl⟩
    have positive : 1 ≤ uint.nat limit := Nat.one_le_iff_ne_zero.2 fun zero => isZero (by word)
    simp [positive]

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
        ⌜∀ written : Rooms.Booking, row = written.row → Rooms.IsName written.id →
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

/-- `bookingValues` is the page `listed` in JSON, if the rows are those of `listed`. -/
theorem wp_bookingValues (rows : GoSlice) (listed : List Rooms.Booking)
    (valid : ∀ b ∈ listed, Rooms.IsName b.id ∧ b.start < 2 ^ 63 ∧ b.stop < 2 ^ 63) :
    {{ (rows ↦* (listed.map fun b => (Rooms.timeKey b.stop, b.row)).map KvRow.toGo : IProp GF) }}
      (App (Val (@! bookingValues)) (Val #rows))
    {{ (values : GoSlice) (vs : List Value), RET #values; values ↦* vs ∗
        areElements vs (listed.map Rooms.Booking.toJson) }} := by
  wp_start as Hrows
  wp_auto
  ihave %rowsLen := ownSlice_len $$ Hrows
  simp only [List.length_map] at rowsLen
  ihave HI : (∃ (done : Nat) (sl : GoSlice) (vs : List Value),
      "i" ∷ i_ptr ↦ W64 (done : Int) ∗ "values" ∷ values_ptr ↦ sl ∗
      "Hvalues" ∷ sl ↦* vs ∗ "Hcap" ∷ ownSliceCap Value sl (DFrac.own 1) ∗
      "#Hvs" ∷ areElements vs ((listed.take done).map Rooms.Booking.toJson) ∗
      "Hrows" ∷ (rows ↦* (listed.map fun b => (Rooms.timeKey b.stop, b.row)).map KvRow.toGo) ∗
      "%Hdone" ∷ ⌜done ≤ listed.length⌝ : IProp GF) $$ [i values Hrows]
  · iexists 0, slice.nil, []
    rw [show (zero_val GoSlice) = slice.nil from rfl]
    iframe
    isplitr
    · unfold named; iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_empty _ rfl (by decide)
    isplitr
    · rw [List.take_zero, List.map_nil, areElements]; ipureintro; rfl
    ipureintro; exact Nat.zero_le _
  wp_for HI
  by_cases more : done < listed.length
  rotate_left
  · obtain rfl : done = listed.length := by omega
    rw [decide_false_of (by word), ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    wp_auto
    iapply HΦ $$ %sl %vs
    rw [List.take_length]
    iframe # ∗
  rw [loop_on (by word)]
  wp_auto
  have here : listed[done]? = some listed[done] := List.getElem?_eq_getElem more
  obtain ⟨isId, small, small'⟩ := valid _ (List.getElem_mem more)
  generalize isEntry : listed[done] = entry at *
  rw [ite_eq_left (by word)]
  wp_apply kv.wp_rows_value rows _ _ _ (Rooms.timeKey entry.stop, entry.row) (by word)
    $$ [$Hrows] as Hrows
  · ipureintro
    rw [show (sint.Z (W64 (done : Int))).toNat = done by word, List.getElem?_map, here]; rfl
  wp_apply wp_bookingIn as %read %isRead
  rw [isRead entry rfl isId (by omega) (by omega)]
  wp_apply wp_booking_value entry small small' as %v #Hv
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %one ⟨Hone, -⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hvalues $Hcap $Hone] as %sl' ⟨Hvalues, Hcap, -⟩
  wp_for_post
  iframe
  iexists done + 1, sl', vs ++ [v]
  rw [show W64 ((done + 1 : Nat) : Int) = W64 (done : Int) + W64 1 by word,
    ← List.take_append_getElem more, isEntry, List.map_append, List.map_cons, List.map_nil]
  iframe
  isplitl
  · unfold named
    iapply json.areElements_snoc
    iframe Hvs
    iexact Hv
  ipureintro; exact more

/-- `isFree` looks at the start of the first row, if there is one. -/
theorem wp_isFree (slice : GoSlice) (rows : List KvRow) (stop : w64) :
    {{ (slice ↦* rows.map KvRow.toGo : IProp GF) }}
      (App (App (Val (@! isFree)) (Val #slice)) (Val #stop))
    {{ (free : Bool), RET #free;
        ⌜match rows with
          | [] => free = true
          | row :: _ => ∀ first : Rooms.Booking, row.2 = first.row → Rooms.IsName first.id →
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
