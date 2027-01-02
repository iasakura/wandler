/-
How a database holds a state of the bookings (`Wandler/Examples/Booking.lean`).

The model has the list of all bookings that were made, and the list of those that were cancelled. The database has
for each room

    bookings/ROOM    ID     ID START END NAME: every booking that was made
    digests/ROOM     ID     the digest of its secret
    cancelled/ROOM   ID     there, if it was cancelled
    calendar/ROOM    END    ID START END NAME: the bookings that stand, with the end as `timeKey` writes it

`Stores store state` says that these tables say the same as the two lists. `Opens store` is what the program
needs of the database when it first starts: the tables are empty. It is `Stores` for the first state
(`Opens.stores`), and the two transactions that write keep `Stores` (`Stores.booked`, `Stores.cancel`).

A booking overlaps another one in the calendar if and only if it overlaps the first one that ends after it starts
(`Stores.free`, `Stores.taken`). So a transaction has to read one row to find out.
-/
module

public import Wandler.Examples.BookingFacts
public import Wandler.Http.Cut
public import Wandler.Kv.Impl
public import Wandler.Kv.NumberKeys
public import Wandler.Kv.SortedPages

@[expose] public section

noncomputable section

namespace Wandler.Rooms

open Perennial

/-! ## The rows -/

/-- `ID START END NAME` -/
def Booking.row (booking : Booking) : Bytes :=
  booking.id ++ ascii " " ++ Bytes.ofNat booking.start ++ ascii " " ++ Bytes.ofNat booking.stop ++
    ascii " " ++ booking.name

/-- The key of a booking that ends at this time. All have 17 digits, so their bytes are in the order of the
times. -/
def timeKey (time : Nat) : Bytes := Bytes.ofNat (10 ^ 16 + time)

/-- The tables of the room `room`. -/
def bookingsOf (room : RoomName) : Bytes := ascii "bookings/" ++ room
def digestsOf (room : RoomName) : Bytes := ascii "digests/" ++ room
def cancelledOf (room : RoomName) : Bytes := ascii "cancelled/" ++ room
def calendarOf (room : RoomName) : Bytes := ascii "calendar/" ++ room

/-- The database `store` has no booking. It may have other tables. -/
structure Opens (store : KvStore) : Prop where
  bookings (room : RoomName) (key : Bytes) : store !! (bookingsOf room, key) = none
  digests (room : RoomName) (key : Bytes) : store !! (digestsOf room, key) = none
  cancelled (room : RoomName) (key : Bytes) : store !! (cancelledOf room, key) = none
  calendar (room : RoomName) (key : Bytes) : store !! (calendarOf room, key) = none

/-- The database `store` holds the state `state`. -/
structure Stores (store : KvStore) (state : State) : Prop where
  sound : Sound state
  bookings (room : RoomName) (id : BookingId) (row : Bytes) :
    store !! (bookingsOf room, id) = some row ↔
      ∃ made ∈ state.made, (made.room = room ∧ made.booking.id = id) ∧ row = made.booking.row
  digests (room : RoomName) (id : BookingId) (row : Bytes) :
    store !! (digestsOf room, id) = some row ↔
      ∃ made ∈ state.made, (made.room = room ∧ made.booking.id = id) ∧ row = made.digest
  cancelled (room : RoomName) (id : BookingId) :
    (store !! (cancelledOf room, id)).isSome ↔ (room, id) ∈ state.cancelled
  calendar (room : RoomName) (key row : Bytes) :
    store !! (calendarOf room, key) = some row ↔
      ∃ booking ∈ state.standing room, key = timeKey booking.stop ∧ row = booking.row

/-! ## Facts about rows and keys -/

theorem not_mem_name {name : Bytes} (isName : IsName name) : Byte.space ∉ name := fun mem => by
  have no : ¬ (Byte.isAlpha Byte.space ∨ Byte.isDigit Byte.space ∨ Byte.space ∈ ascii "-_") := by
    decide
  exact no (isName.2.2 _ mem)

theorem not_mem_ofNat (n : Nat) : Byte.space ∉ Bytes.ofNat n := fun mem => by
  have := Bytes.ofNat_digit mem
  revert this; decide

theorem Booking.cut {booking : Booking} (isName : IsName booking.id) :
    cutByte Byte.space booking.row =
        some (booking.id, Bytes.ofNat booking.start ++ ascii " " ++ Bytes.ofNat booking.stop ++
          ascii " " ++ booking.name) ∧
      cutByte Byte.space (Bytes.ofNat booking.start ++ ascii " " ++ Bytes.ofNat booking.stop ++
          ascii " " ++ booking.name) =
        some (Bytes.ofNat booking.start, Bytes.ofNat booking.stop ++ ascii " " ++ booking.name) ∧
      cutByte Byte.space (Bytes.ofNat booking.stop ++ ascii " " ++ booking.name) =
        some (Bytes.ofNat booking.stop, booking.name) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Booking.row
    simp only [List.append_assoc]
    exact cutByte_append (not_mem_name isName) _
  · simp only [List.append_assoc]
    exact cutByte_append (not_mem_ofNat _) _
  · simp only [List.append_assoc]
    exact cutByte_append (not_mem_ofNat _) _

/-- A row is of one booking. -/
theorem Booking.row_injective {booking other : Booking} (isName : IsName booking.id)
    (isName' : IsName other.id) (same : booking.row = other.row) : booking = other := by
  obtain ⟨a, b, c⟩ := Booking.cut isName
  obtain ⟨a', b', c'⟩ := Booking.cut isName'
  rw [same, a', Option.some.injEq, Prod.mk.injEq] at a
  rw [← a.2, b', Option.some.injEq, Prod.mk.injEq] at b
  rw [← b.2, c', Option.some.injEq, Prod.mk.injEq] at c
  cases booking; cases other
  cases a.1; cases c.2; cases Bytes.ofNat_injective b.1; cases Bytes.ofNat_injective c.1; rfl

theorem timeKey_injective {n m : Nat} (same : timeKey n = timeKey m) : n = m := by
  have := Bytes.ofNat_injective same; omega

theorem timeKey_lt {n m : Nat} (hn : n ≤ maxTime) (hm : m ≤ maxTime) :
    timeKey n < timeKey m ↔ n < m := by
  have length {n : Nat} (hn : n ≤ maxTime) : (Bytes.ofNat (10 ^ 16 + n)).length = 17 :=
    ofNat_length (k := 16) (by omega) (by omega) (by unfold maxTime at hn; omega)
  unfold timeKey
  rw [Bytes.ofNat_lt_ofNat (by rw [length hn, length hm])]
  omega

theorem tables_same {room room' : RoomName} :
    (bookingsOf room = bookingsOf room' ↔ room = room') ∧ (digestsOf room = digestsOf room' ↔ room = room') ∧
      (cancelledOf room = cancelledOf room' ↔ room = room') ∧
      (calendarOf room = calendarOf room' ↔ room = room') := by
  simp [bookingsOf, digestsOf, cancelledOf, calendarOf]

/-- The names of tables of different kinds differ. -/
theorem tables_differ (room room' : RoomName) :
    bookingsOf room ≠ digestsOf room' ∧ bookingsOf room ≠ cancelledOf room' ∧
      bookingsOf room ≠ calendarOf room' ∧ digestsOf room ≠ cancelledOf room' ∧
      digestsOf room ≠ calendarOf room' ∧ cancelledOf room ≠ calendarOf room' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro same <;>
    first
    | (have := congrArg (·[0]?) same
       simp [bookingsOf, digestsOf, cancelledOf, calendarOf, ascii] at this; done)
    | (have := congrArg (·[2]?) same
       simp [bookingsOf, digestsOf, cancelledOf, calendarOf, ascii] at this)

/-! ## Opening, booking and cancelling -/

theorem Opens.stores {store : KvStore} (opens : Opens store) : Stores store ⟨[], []⟩ where
  sound := .start
  bookings room id row := by rw [opens.bookings]; simp
  digests room id row := by rw [opens.digests]; simp
  cancelled room id := by rw [opens.cancelled]; simp
  calendar room key row := by rw [opens.calendar]; simp [State.standing]

section stores
variable {store : KvStore} {state : State}

/-- What the transaction of a new booking writes. -/
def doBook (wanted : Made) (store : KvStore) : KvStore :=
  <[(calendarOf wanted.room, timeKey wanted.booking.stop) := wanted.booking.row]>
  (<[(digestsOf wanted.room, wanted.booking.id) := wanted.digest]>
  (<[(bookingsOf wanted.room, wanted.booking.id) := wanted.booking.row]> store))

theorem standing_book {wanted : Made} (sound : Sound state)
    (new : ∀ other ∈ state.made, other.room = wanted.room → other.booking.id ≠ wanted.booking.id)
    {room : RoomName} {booking : Booking} :
    booking ∈ State.standing { state with made := state.made ++ [wanted] } room ↔
      booking ∈ state.standing room ∨ wanted.room = room ∧ booking = wanted.booking := by
  simp only [mem_standing, State.Stands, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨made, ⟨mem | rfl, stands⟩, isRoom, rfl⟩
    · exact .inl ⟨made, ⟨mem, stands⟩, isRoom, rfl⟩
    · exact .inr ⟨isRoom, rfl⟩
  · rintro (⟨made, ⟨mem, stands⟩, isRoom, rfl⟩ | ⟨isRoom, rfl⟩)
    · exact ⟨made, ⟨.inl mem, stands⟩, isRoom, rfl⟩
    · refine ⟨wanted, ⟨.inr rfl, fun mem => ?_⟩, isRoom, rfl⟩
      obtain ⟨made, isMade, same⟩ := sound.cancelled _ mem
      simp only [Prod.mk.injEq] at same
      exact new made isMade same.1 same.2

/-- The end of a booking that is free is not that of another one. -/
theorem Sound.stop_new (sound : Sound state) {wanted : Made} (valid : wanted.Valid)
    (free : ∀ other ∈ state.standing wanted.room, ¬ wanted.booking.Overlaps other) :
    ∀ other ∈ state.standing wanted.room, other.stop ≠ wanted.booking.stop := by
  intro other mem same
  have length := (sound.standing_valid mem).1
  have length' := valid.length
  refine free other mem ((overlaps_iff length' length).2 ?_)
  omega

theorem Stores.booked (stores : Stores store state) {wanted : Made} (valid : wanted.Valid)
    (new : ∀ other ∈ state.made, other.room = wanted.room → other.booking.id ≠ wanted.booking.id)
    (free : ∀ other ∈ state.standing wanted.room, ¬ wanted.booking.Overlaps other) :
    Stores (doBook wanted store) { state with made := state.made ++ [wanted] } := by
  -- a row with the ID of the new booking, in the table of bookings or of digests
  have byId {room : RoomName} {id : BookingId} {row : Bytes} {old : Option Bytes} {value : Made → Bytes}
      (stored : old = some row ↔
        ∃ made ∈ state.made, (made.room = room ∧ made.booking.id = id) ∧ row = value made) :
      (if wanted.room = room ∧ wanted.booking.id = id then some (value wanted) else old) = some row ↔
        ∃ made ∈ state.made ++ [wanted], (made.room = room ∧ made.booking.id = id) ∧ row = value made := by
    simp only [List.mem_append, List.mem_singleton]
    by_cases same : wanted.room = room ∧ wanted.booking.id = id
    · rw [ite_eq_left same, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨wanted, .inr rfl, same, rfl⟩
      · rintro ⟨made, mem | rfl, same', rfl⟩
        · exact absurd (same'.2.trans same.2.symm) (new made mem (same'.1.trans same.1.symm))
        · rfl
    · rw [ite_eq_right same, stored]
      constructor
      · rintro ⟨made, mem, h⟩; exact ⟨made, .inl mem, h⟩
      · rintro ⟨made, mem | rfl, same', h⟩
        · exact ⟨made, mem, same', h⟩
        · exact absurd same' same
  have differ := tables_differ
  refine ⟨stores.sound.book valid new free, fun room id row => ?_, fun room id row => ?_, fun room id => ?_,
    fun room key row => ?_⟩
  · unfold doBook
    simp only [GMap.lookup_insert_eq_iff, Prod.mk.injEq, Ne.symm (differ room wanted.room).2.2.1,
      Ne.symm (differ room wanted.room).1, false_and, ite_false, tables_same]
    exact byId (stores.bookings room id row)
  · unfold doBook
    simp only [GMap.lookup_insert_eq_iff, Prod.mk.injEq, Ne.symm (differ room wanted.room).2.2.2.2.1,
      (differ wanted.room room).1, false_and, ite_false, tables_same]
    exact byId (stores.digests room id row)
  · unfold doBook
    simp only [GMap.lookup_insert_eq_iff, Prod.mk.injEq, Ne.symm (differ room wanted.room).2.2.2.2.2,
      (differ wanted.room room).2.1, (differ wanted.room room).2.2.2.1, false_and, ite_false, tables_same]
    exact stores.cancelled room id
  · unfold doBook
    simp only [GMap.lookup_insert_eq_iff, Prod.mk.injEq, (differ wanted.room room).2.2.1,
      (differ wanted.room room).2.2.2.2.1, false_and, ite_false, tables_same]
    simp only [standing_book stores.sound new]
    by_cases same : wanted.room = room ∧ timeKey wanted.booking.stop = key
    · obtain ⟨rfl, rfl⟩ := same
      rw [ite_eq_left ⟨rfl, rfl⟩, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨_, .inr ⟨rfl, rfl⟩, rfl, rfl⟩
      · rintro ⟨booking, mem | ⟨-, rfl⟩, isKey, rfl⟩
        · exact absurd (timeKey_injective isKey).symm (stores.sound.stop_new valid free booking mem)
        · rfl
    · rw [ite_eq_right same, stores.calendar]
      constructor
      · rintro ⟨booking, mem, h⟩; exact ⟨booking, .inl mem, h⟩
      · rintro ⟨booking, mem | ⟨rfl, rfl⟩, rfl, h⟩
        · exact ⟨booking, mem, rfl, h⟩
        · exact absurd ⟨rfl, rfl⟩ same

/-- What the transaction of a cancellation writes. -/
def doCancel (made : Made) (store : KvStore) : KvStore :=
  (<[(cancelledOf made.room, made.booking.id) := []]> store).delete
    (calendarOf made.room, timeKey made.booking.stop)

theorem standing_cancel {made : Made} (sound : Sound state) (isMade : made ∈ state.made)
    {room : RoomName} {booking : Booking} :
    booking ∈ State.standing { state with cancelled := state.cancelled ++ [(made.room, made.booking.id)] } room ↔
      booking ∈ state.standing room ∧ ¬ (made.room = room ∧ booking = made.booking) := by
  simp only [mem_standing, State.Stands, List.mem_append, List.mem_singleton, not_or, Prod.mk.injEq]
  constructor
  · rintro ⟨other, ⟨mem, stands, differ⟩, rfl, rfl⟩
    exact ⟨⟨other, ⟨mem, stands⟩, rfl, rfl⟩, fun same => differ ⟨same.1.symm, by rw [same.2]⟩⟩
  · rintro ⟨⟨other, ⟨mem, stands⟩, rfl, rfl⟩, differ⟩
    refine ⟨other, ⟨mem, stands, fun same => differ ⟨same.1.symm, ?_⟩⟩, rfl, rfl⟩
    rw [sound.unique mem isMade same.1 same.2]

theorem Stores.cancel (stores : Stores store state) {made : Made} (isMade : made ∈ state.made)
    (stands : (made.room, made.booking.id) ∉ state.cancelled) :
    Stores (doCancel made store)
      { state with cancelled := state.cancelled ++ [(made.room, made.booking.id)] } := by
  have differ := tables_differ
  refine ⟨stores.sound.cancel isMade, fun room id row => ?_, fun room id row => ?_, fun room id => ?_,
    fun room key row => ?_⟩
  · unfold doCancel
    simp only [GMap.lookup_delete_iff, GMap.lookup_insert_eq_iff, Prod.mk.injEq,
      Ne.symm (differ room made.room).2.2.1, Ne.symm (differ room made.room).2.1, false_and, ite_false, tables_same]
    exact stores.bookings room id row
  · unfold doCancel
    simp only [GMap.lookup_delete_iff, GMap.lookup_insert_eq_iff, Prod.mk.injEq,
      Ne.symm (differ room made.room).2.2.2.2.1, Ne.symm (differ room made.room).2.2.2.1, false_and, ite_false, tables_same]
    exact stores.digests room id row
  · unfold doCancel
    simp only [GMap.lookup_delete_iff, GMap.lookup_insert_eq_iff, Prod.mk.injEq,
      Ne.symm (differ room made.room).2.2.2.2.2, false_and, ite_false, tables_same, List.mem_append, List.mem_singleton]
    by_cases same : made.room = room ∧ made.booking.id = id
    · rw [ite_eq_left same]; exact ⟨fun _ => .inr ⟨same.1.symm, same.2.symm⟩, fun _ => rfl⟩
    · rw [ite_eq_right same, stores.cancelled]
      exact ⟨.inl, fun h => h.resolve_right fun h => same ⟨h.1.symm, h.2.symm⟩⟩
  · unfold doCancel
    simp only [GMap.lookup_delete_iff, GMap.lookup_insert_eq_iff, Prod.mk.injEq,
      (differ made.room room).2.2.2.2.2, false_and, ite_false, tables_same]
    simp only [standing_cancel stores.sound isMade]
    have standing : made.booking ∈ state.standing made.room := mem_standing.2 ⟨made, ⟨isMade, stands⟩, rfl, rfl⟩
    by_cases same : made.room = room ∧ timeKey made.booking.stop = key
    · obtain ⟨rfl, rfl⟩ := same
      rw [ite_eq_left ⟨rfl, rfl⟩]
      refine ⟨nofun, fun ⟨booking, ⟨mem, other⟩, isKey, _⟩ => ?_⟩
      -- two bookings that stand in one room do not end at the same time
      have stop := timeKey_injective isKey
      have apart := stores.sound.standing_apart mem standing fun same => other ⟨rfl, same⟩
      have length := (stores.sound.standing_valid mem).1
      have length' := (stores.sound.standing_valid standing).1
      rw [overlaps_iff length length'] at apart
      omega
    · rw [ite_eq_right same, stores.calendar]
      constructor
      · rintro ⟨booking, mem, rfl, h⟩
        exact ⟨booking, ⟨mem, fun ⟨isRoom, isSame⟩ => same ⟨isRoom, by rw [isSame]⟩⟩, rfl, h⟩
      · rintro ⟨booking, ⟨mem, -⟩, h⟩; exact ⟨booking, mem, h⟩

/-! ## What the transactions read -/

/-- The page of a table `calendar/ROOM` is the page of the model. -/
theorem Stores.page (stores : Stores store state) {room : RoomName} {page : Page}
    (begins : page.after ≤ maxTime) {rows : List KvRow}
    (isPage : store.IsPage ⟨calendarOf room, timeKey page.after, page.limit⟩ rows) :
    rows = (page.of (state.calendar room)).map fun booking => (timeKey booking.stop, booking.row) :=
  isPage.of_sorted timeKey_lt (stores.sound.calendar_stops room)
    (fun _ mem => (stores.sound.standing_valid (mem_calendar.1 mem)).2.1) begins fun name value => by
      simp only [mem_calendar]; exact stores.calendar room name value

/-- No booking ends after `start`, so none overlaps one that begins then. -/
theorem Stores.free_of_none (stores : Stores store state) {room : RoomName} {booking : Booking}
    (length : booking.start < booking.stop) (begins : booking.start ≤ maxTime)
    (isPage : store.IsPage ⟨calendarOf room, timeKey booking.start, 1⟩ []) :
    ∀ other ∈ state.standing room, ¬ booking.Overlaps other := by
  intro other mem overlaps
  obtain ⟨length', most, -⟩ := stores.sound.standing_valid mem
  rw [overlaps_iff length length'] at overlaps
  have := (isPage.mem_iff Nat.zero_lt_one _ _).2 ⟨(stores.calendar room _ _).2 ⟨other, mem, rfl, rfl⟩,
    (timeKey_lt begins most).2 overlaps.1⟩
  cases this

/-- `row` is the row of the first booking of the calendar that ends after `booking` starts. If it starts before `booking`
ends the two overlap, and otherwise `booking` overlaps none. -/
theorem Stores.first (stores : Stores store state) {room : RoomName} {booking : Booking}
    (length : booking.start < booking.stop) (begins : booking.start ≤ maxTime) {row : KvRow}
    (isPage : store.IsPage ⟨calendarOf room, timeKey booking.start, 1⟩ [row]) :
    ∃ first ∈ state.standing room, row.2 = first.row ∧
      (first.start < booking.stop → booking.Overlaps first) ∧
      (booking.stop ≤ first.start → ∀ other ∈ state.standing room, ¬ booking.Overlaps other) := by
  obtain ⟨found, isAfter⟩ := isPage.isHere row.1 row.2 List.mem_cons_self
  obtain ⟨first, mem, isKey, isRow⟩ := (stores.calendar room _ _).1 found
  obtain ⟨length', most, -⟩ := stores.sound.standing_valid mem
  have isAfter : timeKey booking.start < row.1 := isAfter
  rw [isKey, timeKey_lt begins most] at isAfter
  refine ⟨first, mem, isRow, fun before => (overlaps_iff length length').2 ⟨isAfter, before⟩,
    fun free other mem' overlaps => ?_⟩
  obtain ⟨length'', most', -⟩ := stores.sound.standing_valid mem'
  rw [overlaps_iff length length''] at overlaps
  -- the other one ends after `booking` starts, so it is the first one or after it
  have order : first.stop ≤ other.stop := by
    rcases isPage.complete _ _ ((stores.calendar room _ _).2 ⟨other, mem', rfl, rfl⟩)
      ((timeKey_lt begins most').2 overlaps.1) with here | ⟨-, before⟩
    · have same : (timeKey other.stop, other.row) = row := List.mem_singleton.1 here
      rw [← same] at isKey
      exact Nat.le_of_eq (timeKey_injective isKey).symm
    · have less := before row List.mem_cons_self
      rw [isKey, timeKey_lt most most'] at less
      omega
  by_cases same : first = other
  · subst same; omega
  · have apart := stores.sound.standing_apart mem mem' same
    rw [overlaps_iff length' length''] at apart
    omega

/-! ## Actions that only read -/

/-- The result of a request for a page, in the state `state`. -/
def look (room : RoomName) (page : Page) (state : State) : Result := .listed (page.of (state.calendar room))

theorem step_look (room : RoomName) (page : Page) (state : State) :
    Step state (.list room page) (look room page state) state := .list

end stores

end Wandler.Rooms
