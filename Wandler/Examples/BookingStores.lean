/-
How a database holds a state of the bookings (`Wandler/Examples/Booking.lean`).

The model has the list of all bookings that were made, and the list of those that were cancelled. The database has
for each room

    bookings/ROOM    ID     ID START END NAME: every booking that was made
    digests/ROOM     ID     the digest of its secret
    cancelled/ROOM   ID     there, if it was cancelled
    calendar/ROOM    END    ID START END NAME: the bookings that stand, with the end as `timeKey` writes it

`rows state` are the rows of these tables in the state `state`, and `Stores store state` says that the database `store`
has them. `Opens store` is what the program needs of the database when it first starts: the tables are empty. It is
`Stores` for the first state (`Opens.stores`), and the two transactions that write keep `Stores` (`Stores.booked`,
`Stores.cancel`).

A booking overlaps another one in the calendar if and only if it overlaps the first one that ends after it starts
(`Stores.free`, `Stores.taken`). So a transaction has to read one row to find out.
-/
module

public import Wandler.Examples.BookingFacts
public import Wandler.Http.Cut
public import Wandler.Kv.Impl
public import Wandler.Kv.Tables

@[expose] public section

noncomputable section

namespace Wandler.Rooms

open Perennial

/-! ## The rows -/

/-- `ID START END NAME` -/
def Booking.row (booking : Booking) : Bytes :=
  booking.id ++ ascii " " ++ Bytes.ofNat booking.start ++ ascii " " ++ Bytes.ofNat booking.stop ++
    ascii " " ++ booking.name

/-- The key of a booking that ends at this time. -/
abbrev timeKey (time : Nat) : Bytes := numberKey time

/-- The tables: four for each room. -/
inductive Table where
  | bookings (room : RoomName)
  | digests (room : RoomName)
  | cancelled (room : RoomName)
  | calendar (room : RoomName)

def Table.name : Table → Bytes
  | .bookings room => ascii "bookings/" ++ room
  | .digests room => ascii "digests/" ++ room
  | .cancelled room => ascii "cancelled/" ++ room
  | .calendar room => ascii "calendar/" ++ room

/-- The rows of each table, as pairs of a key and a value. -/
def rows (state : State) : Table → List KvRow
  | .bookings room => (state.made.filter fun made => made.room = room).map fun made =>
      (made.booking.id, made.booking.row)
  | .digests room => (state.made.filter fun made => made.room = room).map fun made =>
      (made.booking.id, made.digest)
  | .cancelled room => (state.cancelled.filter fun gone => gone.1 = room).map fun gone => (gone.2, [])
  | .calendar room => (state.calendar room).map fun booking => (timeKey booking.stop, booking.row)

/-- The database `store` has no booking. It may have other tables. -/
def Opens (store : KvStore) : Prop := ∀ (table : Table) (key : Bytes), store !! (table.name, key) = none

/-- The database `store` holds the state `state`. -/
structure Stores (store : KvStore) (state : State) : Prop where
  sound : Sound state
  holds : store.Holds Table.name (rows state)

/-! ## Facts about rows and keys -/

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
    exact cutByte_append isName.no_space _
  · simp only [List.append_assoc]
    exact cutByte_append (Bytes.ofNat_no_space _) _
  · simp only [List.append_assoc]
    exact cutByte_append (Bytes.ofNat_no_space _) _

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

theorem Table.name_injective {table table' : Table} (same : table.name = table'.name) : table = table' := by
  cases table <;> cases table' <;> simp_all [Table.name, ascii]

/-! ## Opening, booking and cancelling -/

theorem Opens.stores {store : KvStore} (opens : Opens store) : Stores store ⟨[], []⟩ where
  sound := .start
  holds table key value := by
    rw [opens]; cases table <;> simp [rows, State.calendar, State.standing]

section stores
variable {store : KvStore} {state : State}

/-- A row of the calendar. -/
theorem mem_calendar_rows {room : RoomName} {key value : Bytes} : (key, value) ∈ rows state (.calendar room) ↔
    ∃ booking ∈ state.standing room, key = timeKey booking.stop ∧ value = booking.row := by
  simp [rows, mem_calendar, eq_comm]

theorem Stores.bookings (stores : Stores store state) (room : RoomName) (id : BookingId) (row : Bytes) :
    store !! ((Table.bookings room).name, id) = some row ↔
      ∃ made ∈ state.made, (made.room = room ∧ made.booking.id = id) ∧ row = made.booking.row := by
  rw [stores.holds]; simp [rows, and_assoc, eq_comm]

theorem Stores.digests (stores : Stores store state) (room : RoomName) (id : BookingId) (row : Bytes) :
    store !! ((Table.digests room).name, id) = some row ↔
      ∃ made ∈ state.made, (made.room = room ∧ made.booking.id = id) ∧ row = made.digest := by
  rw [stores.holds]; simp [rows, and_assoc, eq_comm]

theorem Stores.cancelled (stores : Stores store state) (room : RoomName) (id : BookingId) :
    (store !! ((Table.cancelled room).name, id)).isSome ↔ (room, id) ∈ state.cancelled := by
  rw [stores.holds.isSome]; simp [rows]; grind

/-- What the transaction of a new booking writes. -/
def doBook (wanted : Made) (store : KvStore) : KvStore :=
  <[((Table.calendar wanted.room).name, timeKey wanted.booking.stop) := wanted.booking.row]>
  (<[((Table.digests wanted.room).name, wanted.booking.id) := wanted.digest]>
  (<[((Table.bookings wanted.room).name, wanted.booking.id) := wanted.booking.row]> store))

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
  refine ⟨stores.sound.book valid new free, fun table key value => ?_⟩
  have was := stores.holds table key value
  unfold doBook
  simp only [KvStore.lookup_put Table.name_injective]
  cases table <;> simp only [reduceCtorEq, false_and, ite_false, Table.bookings.injEq, Table.digests.injEq,
    Table.calendar.injEq]
  case bookings room =>
    refine KvStore.added was (fun ⟨isRoom, isId⟩ mem => ?_) (by simp [rows]; grind)
    obtain ⟨other, isOther, same, -⟩ := (stores.bookings room key value).1 (was.2 mem)
    exact new other isOther (same.1.trans isRoom.symm) (same.2.trans isId.symm)
  case digests room =>
    refine KvStore.added was (fun ⟨isRoom, isId⟩ mem => ?_) (by simp [rows]; grind)
    obtain ⟨other, isOther, same, -⟩ := (stores.digests room key value).1 (was.2 mem)
    exact new other isOther (same.1.trans isRoom.symm) (same.2.trans isId.symm)
  case cancelled => exact was
  case calendar room =>
    refine KvStore.added was (fun ⟨isRoom, isKey⟩ mem => ?_)
      (by simp only [mem_calendar_rows, standing_book stores.sound new]; grind)
    obtain ⟨other, isOther, isKey', -⟩ := mem_calendar_rows.1 mem
    subst isRoom
    exact stores.sound.stop_new valid free other isOther (numberKey_injective (isKey'.symm.trans isKey.symm))

/-- What the transaction of a cancellation writes. -/
def doCancel (made : Made) (store : KvStore) : KvStore :=
  (<[((Table.cancelled made.room).name, made.booking.id) := []]> store).delete
    ((Table.calendar made.room).name, timeKey made.booking.stop)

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
  refine ⟨stores.sound.cancel isMade, fun table key value => ?_⟩
  have was := stores.holds table key value
  unfold doCancel
  simp only [KvStore.lookup_remove Table.name_injective, KvStore.lookup_put Table.name_injective]
  cases table <;> simp only [reduceCtorEq, false_and, ite_false, Table.cancelled.injEq, Table.calendar.injEq]
  case bookings => exact was
  case digests => exact was
  case cancelled room => exact KvStore.changed was (by simp [rows]; grind)
  case calendar room =>
    refine KvStore.removed was ?_
    simp only [mem_calendar_rows, standing_cancel stores.sound isMade]
    constructor
    · rintro ⟨booking, ⟨mem, other⟩, isKey, isRow⟩
      refine ⟨⟨booking, mem, isKey, isRow⟩, fun ⟨isRoom, isKey'⟩ => other ⟨isRoom, ?_⟩⟩
      -- two bookings that stand in one room do not end at the same time
      subst isRoom
      exact stores.sound.standing_unique mem (mem_standing.2 ⟨made, ⟨isMade, stands⟩, rfl, rfl⟩)
        (numberKey_injective (isKey'.trans isKey).symm)
    · rintro ⟨⟨booking, mem, isKey, isRow⟩, other⟩
      exact ⟨booking, ⟨mem, fun ⟨isRoom, same⟩ => other ⟨isRoom, by rw [isKey, same]⟩⟩, isKey, isRow⟩

/-! ## What the transactions read -/

/-- The page of a table `calendar/ROOM` is the page of the model. -/
theorem Stores.page (stores : Stores store state) {room : RoomName} {page : Page Nat}
    (begins : page.after ≤ maxTime) {found : List KvRow}
    (isPage : store.IsPage ⟨(Table.calendar room).name, timeKey page.after, page.limit⟩ found) :
    found = (page.of Booking.stop (state.calendar room)).map fun booking =>
      (timeKey booking.stop, booking.row) :=
  stores.holds.page isPage rfl (stores.sound.calendar_stops room)
    (fun _ mem => (stores.sound.standing_valid (mem_calendar.1 mem)).2.1) begins

/-- No booking ends after `start`, so none overlaps one that begins then. -/
theorem Stores.free_of_none (stores : Stores store state) {room : RoomName} {booking : Booking}
    (length : booking.start < booking.stop) (begins : booking.start ≤ maxTime)
    (isPage : store.IsPage ⟨(Table.calendar room).name, timeKey booking.start, 1⟩ []) :
    ∀ other ∈ state.standing room, ¬ booking.Overlaps other := by
  intro other mem overlaps
  obtain ⟨length', most, -⟩ := stores.sound.standing_valid mem
  rw [overlaps_iff length length'] at overlaps
  have := (isPage.mem_iff Nat.zero_lt_one _ _).2 ⟨(stores.holds _ _ _).2 (mem_calendar_rows.2 ⟨other, mem, rfl, rfl⟩),
    (numberKey_lt begins most).2 overlaps.1⟩
  cases this

/-- `row` is the row of the first booking of the calendar that ends after `booking` starts. If it starts before `booking`
ends the two overlap, and otherwise `booking` overlaps none. -/
theorem Stores.first (stores : Stores store state) {room : RoomName} {booking : Booking}
    (length : booking.start < booking.stop) (begins : booking.start ≤ maxTime) {row : KvRow}
    (isPage : store.IsPage ⟨(Table.calendar room).name, timeKey booking.start, 1⟩ [row]) :
    ∃ first ∈ state.standing room, row.2 = first.row ∧
      (first.start < booking.stop → booking.Overlaps first) ∧
      (booking.stop ≤ first.start → ∀ other ∈ state.standing room, ¬ booking.Overlaps other) := by
  obtain ⟨found, isAfter⟩ := isPage.isHere row.1 row.2 List.mem_cons_self
  obtain ⟨first, mem, isKey, isRow⟩ := mem_calendar_rows.1 ((stores.holds _ _ _).1 found)
  obtain ⟨length', most, -⟩ := stores.sound.standing_valid mem
  have isAfter : timeKey booking.start < row.1 := isAfter
  rw [isKey, numberKey_lt begins most] at isAfter
  refine ⟨first, mem, isRow, fun before => (overlaps_iff length length').2 ⟨isAfter, before⟩,
    fun free other mem' overlaps => ?_⟩
  obtain ⟨length'', most', -⟩ := stores.sound.standing_valid mem'
  rw [overlaps_iff length length''] at overlaps
  -- the other one ends after `booking` starts, so it is the first one or after it
  have order : first.stop ≤ other.stop := by
    rcases isPage.complete _ _ ((stores.holds _ _ _).2 (mem_calendar_rows.2 ⟨other, mem', rfl, rfl⟩))
      ((numberKey_lt begins most').2 overlaps.1) with here | ⟨-, before⟩
    · have same : (timeKey other.stop, other.row) = row := List.mem_singleton.1 here
      rw [← same] at isKey
      exact Nat.le_of_eq (numberKey_injective isKey).symm
    · have less := before row List.mem_cons_self
      rw [isKey, numberKey_lt most most'] at less
      omega
  by_cases same : first = other
  · subst same; omega
  · have apart := stores.sound.standing_apart mem mem' same
    rw [overlaps_iff length' length''] at apart
    omega

/-! ## Actions that only read -/

/-- The result of a request for a page, in the state `state`. -/
def look (room : RoomName) (page : Page Nat) (state : State) : Result := .listed (page.of Booking.stop (state.calendar room))

theorem step_look (room : RoomName) (page : Page Nat) (state : State) :
    Step state (.list room page) (look room page state) state := .list

end stores

end Wandler.Rooms
