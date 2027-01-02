/-
How a database holds a state of the bookings (`Wandler/Examples/Booking.lean`), for the program of examples/booktable,
which keeps them in two tables with columns (package `kv/rows`).

The model has the list of all bookings that were made, and the list of those that were cancelled. The database has

    bookings   key ROOM/ID  | room | id | start | stop | name | digest | cancelled    every booking that was made
    calendar   key ROOM/END | room | id | start | stop | name                         the bookings that stand

and the table `calendar` has an index of `room`. `bookingsRows state` and `calendarRows state` are the rows of the two
tables in the state `state`, as values of the columns. How they are bytes in the database, and that the index has the
same rows, is said once, in `Wandler/Kv/Rows.lean`. `Stores store state` says that the database `store` holds these
rows. `Opens store` is what the program needs of the database when it first starts: the tables are empty.

What a transaction reads:

* the row of a booking says which booking was made with this ID (`Stores.made_of_row`), and if there is none, none was
  (`Stores.none_made`);
* a page of the index for a room is the page of the calendar of the model (`Stores.page`), and the first row that ends
  after a new booking starts says whether the room is free (`Stores.free_iff`).

What the transactions of the program do is in the last section: each theorem `commits_…` says that a transaction is one
action of the model, with one result, and that the database holds the state after it.
-/
module

public import Wandler.Examples.BookingFacts
public import Wandler.Kv.NumberKeys
public import Wandler.Kv.RowsKnown

@[expose] public section

noncomputable section

namespace Wandler.BookTable

open Perennial Rooms

/-! ## The tables -/

/-- Every booking that was made. -/
def bookingsTable : Rows.Table where
  name := ascii "bookings"
  columns := [⟨ascii "key", .text⟩, ⟨ascii "room", .text⟩, ⟨ascii "id", .text⟩, ⟨ascii "start", .int⟩,
    ⟨ascii "stop", .int⟩, ⟨ascii "name", .text⟩, ⟨ascii "digest", .text⟩, ⟨ascii "cancelled", .bool⟩]
  indexes := []

/-- The bookings that stand, with an index of the room. -/
def calendarTable : Rows.Table where
  name := ascii "calendar"
  columns := [⟨ascii "key", .text⟩, ⟨ascii "room", .text⟩, ⟨ascii "id", .text⟩, ⟨ascii "start", .int⟩,
    ⟨ascii "stop", .int⟩, ⟨ascii "name", .text⟩]
  indexes := [1]

theorem bookingsTable_valid : bookingsTable.Valid := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem calendarTable_valid : calendarTable.Valid := ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The key of a booking in the table `bookings`: `ROOM/ID`. -/
def bookingKey (room : RoomName) (id : BookingId) : Bytes := room ++ ascii "/" ++ id

/-- A time as it is in a key: all have 17 digits. -/
abbrev timeKey (time : Nat) : Bytes := numberKey time

/-- The key of a booking that ends at `time` in the table `calendar`: `ROOM/END`. -/
def calendarKey (room : RoomName) (time : Nat) : Bytes := room ++ ascii "/" ++ timeKey time

/-- The row of a booking that was made, in the table `bookings`. -/
def bookingRow (made : Made) (isCancelled : Bool) : Rows.Row :=
  [.text (bookingKey made.room made.booking.id), .text made.room, .text made.booking.id, .number made.booking.start,
    .number made.booking.stop, .text made.booking.name, .text made.digest, .number (if isCancelled then 1 else 0)]

/-- The row of a booking that stands, in the table `calendar`. -/
def calendarRow (room : RoomName) (booking : Booking) : Rows.Row :=
  [.text (calendarKey room booking.stop), .text room, .text booking.id, .number booking.start, .number booking.stop,
    .text booking.name]

/-- The rows of the table `bookings` in a state. -/
def bookingsRows (state : State) : List Rows.Row :=
  state.made.map fun made => bookingRow made (decide ((made.room, made.booking.id) ∈ state.cancelled))

/-- The rows of the table `calendar` in a state. -/
def calendarRows (state : State) : List Rows.Row :=
  (state.made.filter fun made => (made.room, made.booking.id) ∉ state.cancelled).map fun made =>
    calendarRow made.room made.booking

/-- The database `store` holds the state `state`. -/
structure Stores (store : KvStore) (state : State) : Prop where
  sound : Sound state
  bookings : bookingsTable.Holds store (bookingsRows state)
  calendar : calendarTable.Holds store (calendarRows state)

/-- The database `store` has no booking: the tables of the database that the two tables use are empty. It may have
other tables. -/
def Opens (store : KvStore) : Prop :=
  ∀ kvTable key : Bytes, bookingsTable.Has kvTable ∨ calendarTable.Has kvTable → store !! (kvTable, key) = none

theorem Opens.stores {store : KvStore} (opens : Opens store) : Stores store ⟨[], []⟩ where
  sound := .start
  bookings := .empty bookingsTable_valid fun kvTable key has => opens kvTable key (.inl has)
  calendar := .empty calendarTable_valid fun kvTable key has => opens kvTable key (.inr has)

/-! ## What a row has in a column -/

/-- The text that a row has in a column. It is empty if the row has a number there, or no such column. -/
def textAt (row : Rows.Row) (column : Nat) : Bytes :=
  match row[column]? with
  | some (.text bytes) => bytes
  | _ => []

/-- The number that a row has in a column. It is 0 if the row has a text there, or no such column. -/
def numberAt (row : Rows.Row) (column : Nat) : Nat :=
  match row[column]? with
  | some (.number n) => n
  | _ => 0

/-- The booking of a row of the table `bookings` or of the table `calendar`: both have it in the same columns. -/
def bookingIn (row : Rows.Row) : Booking := ⟨textAt row 2, numberAt row 3, numberAt row 4, textAt row 5⟩

/-- A number of a row of a table is below `2 ^ 64`. -/
theorem numberAt_lt {table : Rows.Table} {row : Rows.Row} (fits : table.Fits row) (column : Nat) :
    numberAt row column < 2 ^ 64 := by
  unfold Rows.Table.Fits at fits
  generalize table.columns.map Rows.Column.kind = kinds at fits
  induction fits generalizing column with
  | nil => exact Nat.two_pow_pos 64
  | @cons value kind rest kinds first _ ih =>
    cases column with
    | zero =>
      cases value with
      | text bytes => exact Nat.two_pow_pos 64
      | number n => exact first.2
    | succ column => exact ih column

/-- A row of a table with another value in one column is a row of the table, if the value is of the kind of the
column. -/
theorem fits_set {table : Rows.Table} {row : Rows.Row} (fits : table.Fits row) {column : Nat} {value : Rows.Value}
    {kind : Rows.Kind} (isKind : (table.columns.map Rows.Column.kind)[column]? = some kind)
    (valueFits : value.Fits kind) : table.Fits (row.set column value) := by
  unfold Rows.Table.Fits at fits ⊢
  generalize table.columns.map Rows.Column.kind = kinds at fits isKind
  induction fits generalizing column with
  | nil => cases isKind
  | cons first rest ih =>
    cases column with
    | zero => cases isKind; exact .cons valueFits rest
    | succ column => exact .cons first (ih isKind)

theorem bookingRow_fits {made : Made} (isCancelled : Bool) (start : made.booking.start < 2 ^ 64)
    (stop : made.booking.stop < 2 ^ 64) : bookingsTable.Fits (bookingRow made isCancelled) :=
  .cons rfl (.cons rfl (.cons rfl (.cons ⟨by decide, start⟩ (.cons ⟨by decide, stop⟩ (.cons rfl (.cons rfl
    (.cons ⟨by decide, by cases isCancelled <;> decide⟩ .nil)))))))

theorem calendarRow_fits (room : RoomName) {booking : Booking} (start : booking.start < 2 ^ 64)
    (stop : booking.stop < 2 ^ 64) : calendarTable.Fits (calendarRow room booking) :=
  .cons rfl (.cons rfl (.cons rfl (.cons ⟨by decide, start⟩ (.cons ⟨by decide, stop⟩ (.cons rfl .nil)))))

/-- The row of a booking that is cancelled now is a row of the table, whatever the bytes were. -/
theorem cancelled_fits (key text : Bytes) :
    bookingsTable.Fits ((bookingsTable.rowOf key text).set 7 (.number 1)) :=
  fits_set (Rows.Table.rowOf_fits bookingsTable_valid key text) (kind := .bool) rfl ⟨by decide, by decide⟩

/-! ## Keys -/

theorem IsName.no_slash {name : Bytes} (isName : IsName name) : Rows.slash ∉ name := fun mem => by
  have no : ¬ (Byte.isAlpha Rows.slash ∨ Byte.isDigit Rows.slash ∨ Rows.slash ∈ ascii "-_") := by decide
  exact no (isName.2.2 _ mem)

theorem timeKey_no_slash (time : Nat) : Rows.slash ∉ timeKey time := fun mem => by
  have := Bytes.ofNat_digit mem
  revert this; decide

/-- Two texts with a slash between them are the same two texts as two others with a slash between them, if the first
two have no slash. -/
theorem eq_of_slash {first second first' second' : Bytes} (none : Rows.slash ∉ first) (none' : Rows.slash ∉ second)
    (same : first ++ ascii "/" ++ second = first' ++ ascii "/" ++ second') : first = first' ∧ second = second' := by
  have parts (a b : Bytes) : a ++ ascii "/" ++ b = a ++ Rows.slash :: b := by
    rw [List.append_assoc]; rfl
  rw [parts, parts] at same
  induction first generalizing first' with
  | nil =>
    cases first' with
    | nil => exact ⟨rfl, (List.cons.inj same).2⟩
    | cons byte rest =>
      have tail := (List.cons.inj same).2
      exact absurd (by rw [tail]; simp) none'
  | cons byte rest ih =>
    cases first' with
    | nil => exact absurd (by rw [(List.cons.inj same).1]; simp) none
    | cons byte' rest' =>
      obtain ⟨sameByte, sameRest⟩ := List.cons.inj same
      obtain ⟨isRest, isSecond⟩ := ih (fun mem => none (List.mem_cons_of_mem _ mem)) sameRest
      exact ⟨by rw [sameByte, isRest], isSecond⟩

/-- The key of a booking is of one room and one ID. -/
theorem bookingKey_injective {made : Made} (valid : made.Valid) {room : RoomName} {id : BookingId}
    (same : bookingKey made.room made.booking.id = bookingKey room id) : made.room = room ∧ made.booking.id = id :=
  eq_of_slash (IsName.no_slash valid.room) (IsName.no_slash valid.id) same

/-- The key of a row of the calendar is of one room and one end. -/
theorem calendarKey_injective {room room' : RoomName} {time time' : Nat} (isName : IsName room)
    (same : calendarKey room time = calendarKey room' time') : room = room' ∧ time = time' := by
  obtain ⟨isRoom, isTime⟩ := eq_of_slash (IsName.no_slash isName) (timeKey_no_slash time) same
  exact ⟨isRoom, numberKey_injective isTime⟩

/-- The keys of one room in the calendar are in the order of the ends. -/
theorem calendarKey_lt (room : RoomName) {time time' : Nat} (few : time ≤ maxTime) (few' : time' ≤ maxTime) :
    calendarKey room time < calendarKey room time' ↔ time < time' := by
  unfold calendarKey
  rw [List.append_assoc, List.append_assoc, List.append_left_lt_iff, List.append_left_lt_iff]
  exact numberKey_lt few few'

/-! ## The rows of a state -/

section stores
variable {store : KvStore} {state : State}

theorem mem_bookingsRows {row : Rows.Row} : row ∈ bookingsRows state ↔
    ∃ made ∈ state.made, row = bookingRow made (decide ((made.room, made.booking.id) ∈ state.cancelled)) := by
  unfold bookingsRows
  rw [List.mem_map]
  exact exists_congr fun made => and_congr_right fun _ => eq_comm

theorem mem_calendarRows {row : Rows.Row} : row ∈ calendarRows state ↔
    ∃ made, state.Stands made ∧ row = calendarRow made.room made.booking := by
  unfold calendarRows State.Stands
  rw [List.mem_map]
  refine exists_congr fun made => and_congr ?_ eq_comm
  rw [List.mem_filter, decide_eq_true_eq]

/-- The row of a booking that stands is in the calendar. -/
theorem calendarRow_mem {made : Made} (stands : state.Stands made) :
    calendarRow made.room made.booking ∈ calendarRows state := mem_calendarRows.2 ⟨made, stands, rfl⟩

/-- A table of the database is of one of the two tables only. -/
theorem apart {kvTable : Bytes} (has : bookingsTable.Has kvTable) : ¬ calendarTable.Has kvTable :=
  fun has' => absurd (has.same has') (by decide)

/-! ## What a transaction reads -/

/-- The row of the table `bookings` under the key of an ID is that of the booking which was made with this ID. -/
theorem Stores.made_of_row (stores : Stores store state) {room : RoomName} {id : BookingId} {text : Bytes}
    (read : store !! (bookingsTable.name, bookingKey room id) = some text) :
    ∃ made ∈ state.made, (made.room = room ∧ made.booking.id = id) ∧
      bookingsTable.rowOf (bookingKey room id) text =
        bookingRow made (decide ((made.room, made.booking.id) ∈ state.cancelled)) := by
  obtain ⟨made, isMade, isRow⟩ := mem_bookingsRows.1 (stores.bookings.found bookingsTable_valid read)
  exact ⟨made, isMade, bookingKey_injective (stores.sound.valid made isMade) (congrArg Rows.Row.key isRow).symm, isRow⟩

/-- If there is no row under the key of an ID, no booking was made with it. -/
theorem Stores.none_made (stores : Stores store state) {room : RoomName} {id : BookingId}
    (read : store !! (bookingsTable.name, bookingKey room id) = none) :
    ∀ made ∈ state.made, made.room = room → made.booking.id ≠ id := by
  rintro made isMade rfl rfl
  exact stores.bookings.missing read _ (mem_bookingsRows.2 ⟨made, isMade, rfl⟩) rfl

/-- What is read of the row of a booking in the calendar is the row. -/
theorem calendarRow_read (room : RoomName) {booking : Booking} (start : booking.start < 2 ^ 64)
    (stop : booking.stop < 2 ^ 64) :
    calendarTable.rowOf (calendarRow room booking).key (Rows.fields (calendarRow room booking)) =
      calendarRow room booking :=
  Rows.Table.rowOf_fields calendarTable_valid (calendarRow_fits room start stop)

/-- A page of the index of the calendar for a room is the page of the model. -/
theorem Stores.page (stores : Stores store state) {room : RoomName} {page : Page Nat}
    (begins : page.after ≤ maxTime) {found : List KvRow}
    (isPage : store.IsPage ⟨calendarTable.indexName 1 room, calendarKey room page.after, page.limit⟩ found) :
    found = (page.of Booking.stop (state.calendar room)).map fun booking =>
      ((calendarRow room booking).key, Rows.fields (calendarRow room booking)) := by
  have few {booking : Booking} (mem : booking ∈ state.calendar room) : booking.stop ≤ maxTime :=
    (stores.sound.standing_valid (mem_calendar.1 mem)).2.1
  rw [stores.calendar.pageBy (column := 1) (by decide) (page := ⟨calendarKey room page.after, page.limit⟩) isPage
    (those := (state.calendar room).map (calendarRow room)) (fun row => ?_) ?_]
  · unfold Page.of
    rw [List.filter_map, ← List.map_take, List.map_map]
    congr 2
    exact List.filter_congr fun booking mem => decide_eq_decide.2 (calendarKey_lt room begins (few mem))
  · rw [List.pairwise_map]
    exact (stores.sound.calendar_stops room).imp_of_mem fun mem mem' less =>
      (calendarKey_lt room (few mem) (few mem')).2 less
  · rw [mem_calendarRows, List.mem_map]
    constructor
    · rintro ⟨booking, mem, rfl⟩
      obtain ⟨made, stands, rfl, rfl⟩ := mem_standing.1 (mem_calendar.1 mem)
      exact ⟨⟨made, stands, rfl⟩, rfl⟩
    · rintro ⟨⟨made, stands, rfl⟩, rfl⟩
      exact ⟨made.booking, mem_calendar.2 (mem_standing.2 ⟨made, stands, rfl, rfl⟩), rfl⟩

/-- A booking overlaps none that stands if and only if the first one that ends after it starts, if there is one,
starts when it has ended. So one row of the calendar says whether the room is free. -/
theorem free_iff_first (sound : Sound state) (room : RoomName) {booking : Booking}
    (length : booking.start < booking.stop) :
    (∀ other ∈ state.standing room, ¬ booking.Overlaps other) ↔
      ∀ first ∈ (⟨booking.start, 1⟩ : Page Nat).of Booking.stop (state.calendar room),
        booking.stop ≤ first.start := by
  have ends := (sound.calendar_inOrder room).sublist
    (List.filter_sublist (p := fun other : Booking => decide (booking.start < other.stop)))
  have valid (first : Booking)
      (isFirst : first ∈ (state.calendar room).filter fun other => decide (booking.start < other.stop)) :
      first.start < first.stop := (sound.standing_valid (mem_calendar.1 (List.mem_filter.1 isFirst).1)).1
  unfold Page.of
  constructor
  · intro free first mem
    obtain ⟨isStanding, isAfter⟩ := List.mem_filter.1 (List.mem_of_mem_take mem)
    have isStanding := mem_calendar.1 isStanding
    have apart := free first isStanding
    rw [overlaps_iff length (sound.standing_valid isStanding).1] at apart
    simp only [decide_eq_true_eq] at isAfter
    omega
  · intro starts other isStanding overlaps
    rw [overlaps_iff length (sound.standing_valid isStanding).1] at overlaps
    have mem : other ∈ (state.calendar room).filter fun other => decide (booking.start < other.stop) :=
      List.mem_filter.2 ⟨mem_calendar.2 isStanding, by simpa using overlaps.1⟩
    generalize (state.calendar room).filter (fun other => decide (booking.start < other.stop)) = after
      at starts ends mem valid
    cases after with
    | nil => cases mem
    | cons first rest =>
      have free := starts first (by simp)
      have length' := valid first List.mem_cons_self
      rcases List.mem_cons.1 mem with rfl | later
      · omega
      · have := List.rel_of_pairwise_cons ends later
        omega

/-- What the Go function `isFree` makes of the first row of the calendar that ends after a booking starts, if there is
one: whether the booking has ended when that one starts. -/
def isFreeOf (next : List KvRow) (stop : Nat) : Bool :=
  match next with
  | [] => true
  | kept :: _ => decide (stop ≤ numberAt (calendarTable.rowOf kept.1 kept.2) 3)

/-- So `isFree` says whether the booking overlaps none that stands. -/
theorem Stores.free_iff (stores : Stores store state) {room : RoomName} {booking : Booking}
    (length : booking.start < booking.stop) (most : booking.stop ≤ maxTime) {found : List KvRow}
    (isPage : store.IsPage ⟨calendarTable.indexName 1 room, calendarKey room booking.start, 1⟩ found) :
    isFreeOf found booking.stop = true ↔ ∀ other ∈ state.standing room, ¬ booking.Overlaps other := by
  rw [free_iff_first stores.sound room length,
    stores.page (page := ⟨booking.start, 1⟩) (Nat.le_of_lt (Nat.lt_of_lt_of_le length most)) isPage]
  have valid (first : Booking) (mem : first ∈ Page.of ⟨booking.start, 1⟩ Booking.stop (state.calendar room)) :=
    stores.sound.standing_valid (mem_calendar.1 (Page.mem_of mem).1)
  have short : (Page.of ⟨booking.start, 1⟩ Booking.stop (state.calendar room)).length ≤ 1 :=
    List.length_take_le _ _
  generalize Page.of ⟨booking.start, 1⟩ Booking.stop (state.calendar room) = onPage at valid short
  match onPage, short, valid with
  | [], _, _ => simp [isFreeOf]
  | [first], _, valid =>
    obtain ⟨length', most', -⟩ := valid first (List.mem_singleton.2 rfl)
    unfold maxTime at most'
    simp only [List.map_cons, List.map_nil, isFreeOf, List.mem_singleton, forall_eq, decide_eq_true_eq]
    rw [calendarRow_read room (by omega) (by omega)]
    rfl
  | _ :: _ :: _, short, _ => simp at short

/-! ## What the transactions write -/

/-- The end of a booking that is free is not that of another one. -/
theorem stop_new (sound : Sound state) {wanted : Made} (valid : wanted.Valid)
    (free : ∀ other ∈ state.standing wanted.room, ¬ wanted.booking.Overlaps other) :
    ∀ other ∈ state.standing wanted.room, other.stop ≠ wanted.booking.stop := by
  intro other mem same
  have length := (sound.standing_valid mem).1
  have length' := valid.length
  refine free other mem ((overlaps_iff length' length).2 ?_)
  omega

/-- A new booking: its row is put into both tables, which have no row with its keys. `txn` is the transaction before
the writes. -/
theorem Stores.booked (stores : Stores store state) {wanted : Made} (valid : wanted.Valid)
    (new : ∀ other ∈ state.made, other.room = wanted.room → other.booking.id ≠ wanted.booking.id)
    (free : ∀ other ∈ state.standing wanted.room, ¬ wanted.booking.Overlaps other) {txn first second : KvTxn}
    (reads : txn.apply store = store) (insertsBooking : bookingsTable.Inserts (bookingRow wanted false) txn first)
    (insertsCalendar : calendarTable.Inserts (calendarRow wanted.room wanted.booking) first second) :
    Stores (second.apply store) { state with made := state.made ++ [wanted] } := by
  have stands : (wanted.room, wanted.booking.id) ∉ state.cancelled := fun mem => by
    obtain ⟨made, isMade, same⟩ := stores.sound.cancelled _ mem
    exact new made isMade (Prod.mk.inj same).1 (Prod.mk.inj same).2
  refine ⟨stores.sound.book valid new free, ?_, ?_⟩
  · have held := insertsBooking.holds store _ (by rw [reads]; exact stores.bookings) fun other mem same => by
      obtain ⟨made, isMade, rfl⟩ := mem_bookingsRows.1 mem
      obtain ⟨isRoom, isId⟩ := bookingKey_injective (stores.sound.valid made isMade) same
      exact new made isMade isRoom isId
    refine (held.congr bookingsTable_valid fun kvTable key has =>
      insertsCalendar.others store kvTable key (apart has)).of_mem fun row => ?_
    simp only [bookingsRows, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, decide_eq_false stands]
    exact or_comm
  · have before : calendarTable.Holds (first.apply store) (calendarRows state) :=
      stores.calendar.congr calendarTable_valid fun kvTable key has => by
        rw [insertsBooking.others store kvTable key fun has' => apart has' has, reads]
    have held := insertsCalendar.holds store _ before fun other mem same => by
      obtain ⟨made, isStanding, rfl⟩ := mem_calendarRows.1 mem
      obtain ⟨isRoom, isStop⟩ := calendarKey_injective (stores.sound.valid made isStanding.1).room same
      exact stop_new stores.sound valid free made.booking (mem_standing.2 ⟨made, isStanding, isRoom, rfl⟩) isStop
    refine held.of_mem fun row => ?_
    rw [List.mem_cons, mem_calendarRows, mem_calendarRows]
    constructor
    · rintro ⟨made, ⟨isMade, notCancelled⟩, rfl⟩
      rcases List.mem_append.1 isMade with old | new
      · exact .inr ⟨made, ⟨old, notCancelled⟩, rfl⟩
      · cases List.mem_singleton.1 new; exact .inl rfl
    · rintro (rfl | ⟨made, ⟨isMade, notCancelled⟩, rfl⟩)
      · exact ⟨wanted, ⟨List.mem_append_right _ (List.mem_singleton.2 rfl), stands⟩, rfl⟩
      · exact ⟨made, ⟨List.mem_append_left _ isMade, notCancelled⟩, rfl⟩

/-- A cancellation: the row of the booking says so now, and its row in the calendar is removed. `txn` is the
transaction before the writes. -/
theorem Stores.cancelled (stores : Stores store state) {made : Made} (isMade : made ∈ state.made)
    (stands : (made.room, made.booking.id) ∉ state.cancelled) {txn first second : KvTxn}
    (reads : txn.apply store = store) (puts : bookingsTable.Puts (bookingRow made true) txn first)
    (current : first.Current store)
    (removes : calendarTable.Removes (calendarRow made.room made.booking) first second) :
    Stores (second.apply store) { state with cancelled := state.cancelled ++ [(made.room, made.booking.id)] } := by
  -- a booking that was made with the room and the ID of `made` is `made`
  have one {other : Made} (isOther : other ∈ state.made)
      (same : (other.room, other.booking.id) = (made.room, made.booking.id)) : other = made :=
    stores.sound.unique isOther isMade (Prod.mk.inj same).1 (Prod.mk.inj same).2
  have isNow : (made.room, made.booking.id) ∈ state.cancelled ++ [(made.room, made.booking.id)] :=
    List.mem_append_right _ (List.mem_singleton.2 rfl)
  refine ⟨stores.sound.cancel isMade, ?_, ?_⟩
  · have held := puts.holds store _ current (by rw [reads]; exact stores.bookings) (by rw [reads])
    refine (held.congr bookingsTable_valid fun kvTable key has =>
      removes.others store kvTable key (apart has)).of_mem fun row => ?_
    rw [mem_bookingsRows]
    simp only [Rows.put, List.mem_cons, List.mem_filter, decide_eq_true_eq, mem_bookingsRows]
    constructor
    · rintro ⟨other, isOther, rfl⟩
      by_cases same : other = made
      · subst same; exact .inl (congrArg (bookingRow other) (decide_eq_true isNow))
      · refine .inr ⟨⟨other, isOther, congrArg (bookingRow other) (decide_eq_decide.2 ?_)⟩, fun sameKey => same ?_⟩
        · rw [List.mem_append, List.mem_singleton]
          exact ⟨fun mem => mem.resolve_right fun isNew => same (one isOther isNew), .inl⟩
        · obtain ⟨isRoom, isId⟩ := bookingKey_injective (stores.sound.valid other isOther) sameKey
          exact stores.sound.unique isOther isMade isRoom isId
    · rintro (rfl | ⟨⟨other, isOther, rfl⟩, otherKey⟩)
      · exact ⟨made, isMade, (congrArg (bookingRow made) (decide_eq_true isNow)).symm⟩
      · refine ⟨other, isOther, congrArg (bookingRow other) (decide_eq_decide.2 ?_)⟩
        rw [List.mem_append, List.mem_singleton]
        exact ⟨.inl, fun mem => mem.resolve_right fun isNew => otherKey (by rw [one isOther isNew]; rfl)⟩
  · have before : calendarTable.Holds (first.apply store) (calendarRows state) :=
      stores.calendar.congr calendarTable_valid fun kvTable key has => by
        rw [puts.others store kvTable key fun has' => apart has' has, reads]
    refine (removes.holds store _ before (calendarRow_mem ⟨isMade, stands⟩)).of_mem fun row => ?_
    simp only [Rows.delete, List.mem_filter, decide_eq_true_eq]
    rw [mem_calendarRows, mem_calendarRows]
    constructor
    · rintro ⟨other, ⟨isOther, notCancelled⟩, rfl⟩
      have isStanding : state.Stands other := ⟨isOther, fun mem => notCancelled (List.mem_append_left _ mem)⟩
      refine ⟨⟨other, isStanding, rfl⟩, fun sameKey => notCancelled ?_⟩
      -- two bookings that stand in one room do not end at the same time
      obtain ⟨isRoom, isStop⟩ := calendarKey_injective (stores.sound.valid other isOther).room sameKey
      rw [isRoom, stores.sound.standing_unique (mem_standing.2 ⟨other, isStanding, isRoom, rfl⟩)
        (mem_standing.2 ⟨made, ⟨isMade, stands⟩, rfl, rfl⟩) isStop]
      exact isNow
    · rintro ⟨⟨other, ⟨isOther, notCancelled⟩, rfl⟩, otherKey⟩
      refine ⟨other, ⟨isOther, fun mem => ?_⟩, rfl⟩
      rcases List.mem_append.1 mem with old | new
      · exact notCancelled old
      · exact otherKey (by rw [one isOther (List.mem_singleton.1 new)])

end stores

/-! ## The transactions

Each theorem is about the transaction that one way through the Go functions `enter` and `remove` builds. It says
that the database commits it only where the model can take the action with this result, and that the database holds
the state of the model after it (`App.Commits`). -/

/-- The transaction that has locked a room and read the row of a booking. -/
def lookTxn (room : RoomName) (id : BookingId) (locked seen : Option (Option Bytes)) : KvTxn :=
  (({} : KvTxn).read (ascii "rooms", room) locked).read (bookingsTable.name, bookingKey room id) seen

/-- When it commits, what it has seen is what the database has under the key. -/
theorem lookTxn_current {room : RoomName} {id : BookingId} {locked seen : Option (Option Bytes)} {store : KvStore}
    (current : (lookTxn room id locked seen).Current store) :
    seen.join = store !! (bookingsTable.name, bookingKey room id) := by
  simp only [lookTxn, KvTxn.current_read] at current
  rw [current.2]; rfl

/-- So the row that it has seen is that of the booking which was made with this ID. -/
theorem lookTxn_found {room : RoomName} {id : BookingId} {locked seen : Option (Option Bytes)} {text : Bytes}
    (found : seen.join = some text) {store : KvStore} {state : State} (stores : Stores store state)
    (current : (lookTxn room id locked seen).Current store) :
    ∃ made ∈ state.made, (made.room = room ∧ made.booking.id = id) ∧
      bookingsTable.rowOf (bookingKey room id) text =
        bookingRow made (decide ((made.room, made.booking.id) ∈ state.cancelled)) :=
  stores.made_of_row ((lookTxn_current current).symm.trans found)

/-- The row of the table `bookings` has the times and the name of the booking that is wanted, and its digest. -/
def IsSame (row : Rows.Row) (wanted : Made) : Prop :=
  numberAt row 3 = wanted.booking.start ∧ numberAt row 4 = wanted.booking.stop ∧
    textAt row 5 = wanted.booking.name ∧ textAt row 6 = wanted.digest

instance (row : Rows.Row) (wanted : Made) : Decidable (IsSame row wanted) := by unfold IsSame; infer_instance

/-- What a `PUT` is answered if a booking was made with its ID, and `row` is the row of that booking. -/
def usedResult (wanted : Made) (row : Rows.Row) : Result :=
  if IsSame row wanted then (if numberAt row 7 = 0 then .booked wanted.booking else .gone) else .used

/-- The ID is used: a transaction that only reads finds out what has become of the booking. -/
theorem commits_used {wanted : Made} {locked seen : Option (Option Bytes)} {text : Bytes}
    (isUsed : seen.join = some text) :
    app.Commits Stores (lookTxn wanted.room wanted.booking.id locked seen) (.book wanted)
      (usedResult wanted (bookingsTable.rowOf (bookingKey wanted.room wanted.booking.id) text)) := by
  intro store state stores current
  refine ⟨state, ?_, stores⟩
  obtain ⟨made, isMade, ⟨isRoom, isId⟩, isRow⟩ := lookTxn_found isUsed stores current
  have same (isCancelled : Bool) : IsSame (bookingRow made isCancelled) wanted ↔ made = wanted := by
    constructor
    · rintro ⟨isStart, isStop, isName, isDigest⟩
      obtain ⟨room, ⟨id, start, stop, name⟩, digest⟩ := made
      cases isRoom; cases isId
      cases (isStart : start = wanted.booking.start); cases (isStop : stop = wanted.booking.stop)
      cases (isName : name = wanted.booking.name); cases (isDigest : digest = wanted.digest)
      rfl
    · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
  rw [isRow]
  unfold usedResult
  by_cases isWanted : made = wanted
  · subst isWanted
    rw [ite_eq_left ((same _).2 rfl)]
    by_cases gone : (made.room, made.booking.id) ∈ state.cancelled
    · rw [decide_eq_true gone, ite_eq_right (show ¬ numberAt (bookingRow made true) 7 = 0 from Nat.succ_ne_zero 0)]
      exact .bookGone isMade gone
    · rw [decide_eq_false gone, ite_eq_left (show numberAt (bookingRow made false) 7 = 0 from rfl)]
      exact .bookAgain isMade gone
  · rw [ite_eq_right fun isSame => isWanted ((same _).1 isSame)]
    exact .bookUsed isMade isRoom isId isWanted

/-- The transaction of a `PUT` with a new ID: it has also read the first row of the calendar of the room that ends
after the booking starts. -/
def bookTxn (wanted : Made) (locked seen : Option (Option Bytes)) (next : Option (List KvRow)) : KvTxn :=
  (lookTxn wanted.room wanted.booking.id locked seen).list
    ⟨calendarTable.indexName 1 wanted.room, calendarKey wanted.room wanted.booking.start, 1⟩ next

/-- When it commits, no booking has the ID, and `isFree` of what it has read says whether the room is free. -/
theorem bookTxn_current {wanted : Made} (valid : wanted.Valid) {locked seen : Option (Option Bytes)}
    {next : Option (List KvRow)} (isNew : seen.join = none) {store : KvStore} {state : State}
    (stores : Stores store state) (current : (bookTxn wanted locked seen next).Current store) :
    (∀ other ∈ state.made, other.room = wanted.room → other.booking.id ≠ wanted.booking.id) ∧
      (isFreeOf (next.getD []) wanted.booking.stop = true ↔
        ∀ other ∈ state.standing wanted.room, ¬ wanted.booking.Overlaps other) := by
  rw [bookTxn, KvTxn.current_list] at current
  obtain ⟨looked, rows, rfl, isPage⟩ := current
  exact ⟨stores.none_made ((lookTxn_current looked).symm.trans isNew), stores.free_iff valid.length valid.most isPage⟩

/-- The room is taken. -/
theorem commits_taken {wanted : Made} (valid : wanted.Valid) {locked seen : Option (Option Bytes)}
    {next : Option (List KvRow)} (isNew : seen.join = none)
    (taken : isFreeOf (next.getD []) wanted.booking.stop = false) :
    app.Commits Stores (bookTxn wanted locked seen next) (.book wanted) .taken := by
  intro store state stores current
  obtain ⟨-, free⟩ := bookTxn_current valid isNew stores current
  obtain ⟨other, mem, overlaps⟩ : ∃ other ∈ state.standing wanted.room, wanted.booking.Overlaps other :=
    Classical.byContradiction fun none => by
      rw [free.2 fun other mem overlaps => none ⟨other, mem, overlaps⟩] at taken
      cases taken
  exact ⟨state, .bookTaken mem overlaps, stores⟩

/-- The room is free: the transaction inserts the booking into both tables. -/
theorem commits_booked {wanted : Made} (valid : wanted.Valid) {locked seen : Option (Option Bytes)}
    {next : Option (List KvRow)} (isNew : seen.join = none)
    (free : isFreeOf (next.getD []) wanted.booking.stop = true) {first second : KvTxn}
    (insertsBooking : bookingsTable.Inserts (bookingRow wanted false) (bookTxn wanted locked seen next) first)
    (insertsCalendar : calendarTable.Inserts (calendarRow wanted.room wanted.booking) first second) :
    app.Commits Stores second (.book wanted) (.booked wanted.booking) := by
  intro store state stores current
  obtain ⟨new, isFree⟩ := bookTxn_current valid isNew stores
    ((insertsBooking.current store).1 ((insertsCalendar.current store).1 current))
  exact ⟨_, .book new (isFree.1 free), stores.booked valid new (isFree.1 free) rfl insertsBooking insertsCalendar⟩

/-- No booking has the ID that is to be cancelled. -/
theorem commits_missing {room : RoomName} {id : BookingId} {digest : Bytes} {locked seen : Option (Option Bytes)}
    (isMissing : seen.join = none) :
    app.Commits Stores (lookTxn room id locked seen) (.cancel room id digest) .missing :=
  fun _ state stores current =>
    ⟨state, .cancelMissing (stores.none_made ((lookTxn_current current).symm.trans isMissing)), stores⟩

/-- The booking has another digest. -/
theorem commits_refused {room : RoomName} {id : BookingId} {digest : Bytes} {locked seen : Option (Option Bytes)}
    {text : Bytes} (found : seen.join = some text)
    (differs : textAt (bookingsTable.rowOf (bookingKey room id) text) 6 ≠ digest) :
    app.Commits Stores (lookTxn room id locked seen) (.cancel room id digest) .refused := by
  intro store state stores current
  obtain ⟨made, isMade, ⟨rfl, rfl⟩, isRow⟩ := lookTxn_found found stores current
  rw [isRow] at differs
  exact ⟨state, .cancelRefused isMade fun same => differs same.symm, stores⟩

/-- The booking is cancelled already. -/
theorem commits_cancelledAgain {room : RoomName} {id : BookingId} {digest : Bytes}
    {locked seen : Option (Option Bytes)} {text : Bytes} (found : seen.join = some text)
    (same : textAt (bookingsTable.rowOf (bookingKey room id) text) 6 = digest)
    (gone : numberAt (bookingsTable.rowOf (bookingKey room id) text) 7 ≠ 0) :
    app.Commits Stores (lookTxn room id locked seen) (.cancel room id digest) .cancelled := by
  intro store state stores current
  obtain ⟨made, isMade, ⟨rfl, rfl⟩, isRow⟩ := lookTxn_found found stores current
  rw [isRow] at same gone
  cases same
  by_cases isGone : (made.room, made.booking.id) ∈ state.cancelled
  · exact ⟨state, .cancelAgain isMade isGone, stores⟩
  · rw [decide_eq_false isGone] at gone
    exact absurd rfl gone

/-- The booking stands: the transaction puts its row again, as cancelled, and removes `old` from the calendar, which
is the row of the booking there if the row that was read is one of a booking. -/
theorem commits_cancelled {room : RoomName} {id : BookingId} {digest : Bytes} {locked seen : Option (Option Bytes)}
    {text : Bytes} (found : seen.join = some text)
    (same : textAt (bookingsTable.rowOf (bookingKey room id) text) 6 = digest)
    (stands : numberAt (bookingsTable.rowOf (bookingKey room id) text) 7 = 0) {old : Rows.Row}
    (isOld : (bookingIn (bookingsTable.rowOf (bookingKey room id) text)).stop ≤ maxTime →
      old = calendarRow room (bookingIn (bookingsTable.rowOf (bookingKey room id) text)))
    {first second : KvTxn}
    (puts : bookingsTable.Puts ((bookingsTable.rowOf (bookingKey room id) text).set 7 (.number 1))
      (lookTxn room id locked seen) first)
    (removes : calendarTable.Removes old first second) :
    app.Commits Stores second (.cancel room id digest) .cancelled := by
  intro store state stores current
  have current := (removes.current store).1 current
  obtain ⟨made, isMade, ⟨rfl, rfl⟩, isRow⟩ := lookTxn_found found stores (puts.current store current)
  rw [isRow] at same stands isOld puts
  cases same
  have notCancelled : (made.room, made.booking.id) ∉ state.cancelled := fun gone => by
    rw [decide_eq_true gone] at stands; cases stands
  rw [decide_eq_false notCancelled] at puts isOld
  cases isOld (stores.sound.valid made isMade).most
  exact ⟨_, .cancel isMade notCancelled, stores.cancelled isMade notCancelled rfl puts current removes⟩

/-! ## Actions that only read -/

/-- The result of a request for a page, in the state `state`. -/
def look (room : RoomName) (page : Page Nat) (state : State) : Result :=
  .listed (page.of Booking.stop (state.calendar room))

theorem step_look (room : RoomName) (page : Page Nat) (state : State) :
    Step state (.list room page) (look room page state) state := .list

end Wandler.BookTable
