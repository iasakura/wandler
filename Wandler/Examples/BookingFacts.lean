/-
Facts about the states of the model of the bookings (`Wandler/Examples/Booking.lean`): what holds of every state
(`Sound`), and that the lists of a state only grow (`State.Before`).
-/
module

public import Wandler.Examples.Booking
public import Wandler.Json.Utf8

@[expose] public section

noncomputable section

namespace Wandler.Rooms

/-- What is checked before a booking is made. -/
structure Made.Valid (made : Made) : Prop where
  room : IsName made.room
  id : IsName made.booking.id
  length : made.booking.start < made.booking.stop
  most : made.booking.stop ≤ maxTime
  name : Rfc3629.IsUtf8 made.booking.name

/-- `made` was made and not cancelled. -/
def State.Stands (state : State) (made : Made) : Prop :=
  made ∈ state.made ∧ (made.room, made.booking.id) ∉ state.cancelled

/-- What holds of every state that the application is in. -/
structure Sound (state : State) : Prop where
  valid : ∀ made ∈ state.made, made.Valid
  /-- An ID is used once in a room. -/
  once : state.made.Pairwise fun made later => made.room = later.room → made.booking.id ≠ later.booking.id
  /-- What stands in one room does not overlap. -/
  apart : ∀ {made other : Made}, state.Stands made → state.Stands other → made.room = other.room →
    made ≠ other → ¬ made.booking.Overlaps other.booking
  /-- What was cancelled was made before. -/
  cancelled : ∀ one ∈ state.cancelled, ∃ made ∈ state.made, (made.room, made.booking.id) = one

/-- `state` was there before `later`, or is the same. -/
structure State.Before (state later : State) : Prop where
  made : state.made ⊆ later.made
  cancelled : state.cancelled ⊆ later.cancelled

theorem State.Before.refl (state : State) : state.Before state := ⟨List.Subset.refl _, List.Subset.refl _⟩

theorem State.Before.trans {first second third : State} (before : first.Before second)
    (before' : second.Before third) : first.Before third :=
  ⟨before.made.trans before'.made, before.cancelled.trans before'.cancelled⟩

theorem step_before {state after : State} {action : Action} {result : Result}
    (step : Step state action result after) : state.Before after := by
  cases step with
  | book => exact ⟨List.subset_append_left _ _, List.Subset.refl _⟩
  | cancel => exact ⟨List.Subset.refl _, List.subset_append_left _ _⟩
  | _ => exact .refl _

/-! ## Times -/

theorem overlaps_iff {booking other : Booking} (length : booking.start < booking.stop)
    (length' : other.start < other.stop) :
    booking.Overlaps other ↔ booking.start < other.stop ∧ other.start < booking.stop := by
  constructor
  · rintro ⟨time, _, _⟩; omega
  · rintro ⟨_, _⟩; exact ⟨max booking.start other.start, by omega, by omega⟩

theorem Booking.Overlaps.symm {booking other : Booking} (overlaps : booking.Overlaps other) :
    other.Overlaps booking := by
  obtain ⟨time, here, here'⟩ := overlaps; exact ⟨time, here', here⟩

section sound
variable {state : State}

/-- In one room one ID is one booking. -/
theorem Sound.unique (sound : Sound state) {made other : Made} (mem : made ∈ state.made)
    (mem' : other ∈ state.made) (room : made.room = other.room) (id : made.booking.id = other.booking.id) :
    made = other := by
  refine Classical.byContradiction fun differ => ?_
  exact List.Pairwise.forall_of_forall_of_flip
    (R := fun a b : Made => a.room = b.room → a.booking.id = b.booking.id → a = b) (fun _ _ _ _ => rfl)
    (sound.once.imp fun ne room same => absurd same (ne room))
    (sound.once.imp fun ne room same => absurd same.symm (ne room.symm)) mem mem' room id |> differ

theorem mem_standing {room : RoomName} {booking : Booking} :
    booking ∈ state.standing room ↔ ∃ made, state.Stands made ∧ made.room = room ∧ made.booking = booking := by
  unfold State.standing State.Stands
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨made, ⟨mem, rfl, stands⟩, rfl⟩; exact ⟨made, ⟨mem, stands⟩, rfl, rfl⟩
  · rintro ⟨made, ⟨mem, stands⟩, rfl, rfl⟩; exact ⟨made, ⟨mem, rfl, stands⟩, rfl⟩

theorem mem_calendar {room : RoomName} {booking : Booking} :
    booking ∈ state.calendar room ↔ booking ∈ state.standing room := List.mem_mergeSort

theorem Sound.standing_apart (sound : Sound state) {room : RoomName} {booking other : Booking}
    (mem : booking ∈ state.standing room) (mem' : other ∈ state.standing room) (differ : booking ≠ other) :
    ¬ booking.Overlaps other := by
  obtain ⟨made, stands, rfl, rfl⟩ := mem_standing.1 mem
  obtain ⟨made', stands', room, rfl⟩ := mem_standing.1 mem'
  exact sound.apart stands stands' room.symm fun same => differ (by rw [same])

theorem Sound.standing_valid (sound : Sound state) {room : RoomName} {booking : Booking}
    (mem : booking ∈ state.standing room) : booking.start < booking.stop ∧ booking.stop ≤ maxTime ∧
      IsName booking.id ∧ Rfc3629.IsUtf8 booking.name := by
  obtain ⟨made, stands, rfl, rfl⟩ := mem_standing.1 mem
  have valid := sound.valid _ stands.1
  exact ⟨valid.length, valid.most, valid.id, valid.name⟩

theorem Sound.standing_nodup (sound : Sound state) (room : RoomName) : (state.standing room).Nodup := by
  unfold State.standing
  refine List.pairwise_map.2 ((sound.once.sublist List.filter_sublist).imp_of_mem
    fun mem mem' apart same => ?_)
  have here := (List.mem_filter.1 mem).2
  have here' := (List.mem_filter.1 mem').2
  simp only [decide_eq_true_eq] at here here'
  exact apart (here.1.trans here'.1.symm) (congrArg Booking.id same)

/-- In the calendar each booking ends before the next one begins. -/
theorem Sound.calendar_inOrder (sound : Sound state) (room : RoomName) :
    (state.calendar room).Pairwise fun booking later => booking.stop ≤ later.start := by
  have byStart : (state.calendar room).Pairwise fun booking later =>
      decide (booking.start ≤ later.start) = true :=
    List.pairwise_mergeSort (fun _ _ _ h h' => by simp only [decide_eq_true_eq] at *; omega)
      (fun _ _ => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have nodup : (state.calendar room).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.2 (sound.standing_nodup room)
  refine (byStart.and nodup).imp_of_mem fun mem mem' ⟨order, differ⟩ => ?_
  have mem := mem_calendar.1 mem
  have mem' := mem_calendar.1 mem'
  have apart := sound.standing_apart mem mem' differ
  have length := (sound.standing_valid mem).1
  have length' := (sound.standing_valid mem').1
  rw [overlaps_iff length length'] at apart
  simp only [decide_eq_true_eq] at order
  omega

/-- So the calendar is also in the order of the ends. -/
theorem Sound.calendar_stops (sound : Sound state) (room : RoomName) :
    (state.calendar room).Pairwise fun booking later => booking.stop < later.stop :=
  (sound.calendar_inOrder room).imp_of_mem fun _ mem' order => by
    have := (sound.standing_valid (mem_calendar.1 mem')).1; omega

theorem mem_page {page : Page} {all : List Booking} {booking : Booking} (mem : booking ∈ page.of all) :
    booking ∈ all ∧ page.after < booking.stop := by
  have := List.mem_filter.1 (List.mem_of_mem_take mem)
  exact ⟨this.1, by simpa using this.2⟩

/-! ## The steps keep a state sound -/

theorem Sound.start : Sound ⟨[], []⟩ := ⟨nofun, .nil, fun stands => (nomatch stands.1), nofun⟩

theorem Sound.book (sound : Sound state) {wanted : Made} (valid : wanted.Valid)
    (new : ∀ other ∈ state.made, other.room = wanted.room → other.booking.id ≠ wanted.booking.id)
    (free : ∀ other ∈ state.standing wanted.room, ¬ wanted.booking.Overlaps other) :
    Sound { state with made := state.made ++ [wanted] } where
  valid made mem := by
    rcases List.mem_append.1 mem with mem | mem
    · exact sound.valid made mem
    · rw [List.mem_singleton.1 mem]; exact valid
  once := List.pairwise_append.2 ⟨sound.once, List.pairwise_singleton _ _, fun made mem other mem' => by
    rw [List.mem_singleton.1 mem']; exact new made mem⟩
  apart := by
    intro made other stands stands' room differ
    rcases List.mem_append.1 stands.1 with mem | mem <;> rcases List.mem_append.1 stands'.1 with mem' | mem'
    · exact sound.apart ⟨mem, stands.2⟩ ⟨mem', stands'.2⟩ room differ
    · cases List.mem_singleton.1 mem'
      exact fun overlaps => free _ (mem_standing.2 ⟨made, ⟨mem, stands.2⟩, room, rfl⟩) overlaps.symm
    · cases List.mem_singleton.1 mem
      exact free _ (mem_standing.2 ⟨other, ⟨mem', stands'.2⟩, room.symm, rfl⟩)
    · exact absurd ((List.mem_singleton.1 mem).trans (List.mem_singleton.1 mem').symm) differ
  cancelled one mem := by
    obtain ⟨made, isMade, same⟩ := sound.cancelled one mem
    exact ⟨made, List.mem_append_left _ isMade, same⟩

theorem Sound.cancel (sound : Sound state) {made : Made} (isMade : made ∈ state.made) :
    Sound { state with cancelled := state.cancelled ++ [(made.room, made.booking.id)] } where
  valid := sound.valid
  once := sound.once
  apart stands stands' := sound.apart ⟨stands.1, fun mem => stands.2 (List.mem_append_left _ mem)⟩
    ⟨stands'.1, fun mem => stands'.2 (List.mem_append_left _ mem)⟩
  cancelled one mem := by
    rcases List.mem_append.1 mem with mem | mem
    · exact sound.cancelled one mem
    · cases List.mem_singleton.1 mem; exact ⟨made, isMade, rfl⟩

/-- After a booking with the result `booked`, it stands. -/
theorem stands_of_booked {wanted : Made} {told : Booking} {after : State} (sound : Sound state)
    (step : Step state (.book wanted) (.booked told) after) : after.Stands wanted := by
  cases step with
  | book new free =>
    refine ⟨List.mem_append_right _ (List.mem_singleton.2 rfl), fun mem => ?_⟩
    obtain ⟨made, isMade, same⟩ := sound.cancelled _ mem
    simp only [Prod.mk.injEq] at same
    exact new made isMade same.1 same.2
  | bookAgain mem stands => exact ⟨mem, stands⟩

/-- Of the bookings on a page, and a booking in the calendar that ends after the page begins: it is on the page
too, if the page is not full or reaches it. -/
theorem Sound.mem_page_of (sound : Sound state) {room : RoomName} {page : Page} {booking : Booking}
    (mem : booking ∈ state.standing room) (begins : page.after < booking.stop)
    (reaches : (page.of (state.calendar room)).length < page.limit ∨
      ∃ last ∈ page.of (state.calendar room), ¬ last.stop < booking.stop) :
    booking ∈ page.of (state.calendar room) := by
  have mem' : booking ∈ (state.calendar room).filter fun booking => page.after < booking.stop :=
    List.mem_filter.2 ⟨mem_calendar.2 mem, by simpa using begins⟩
  have inOrder := (sound.calendar_stops room).sublist
    (List.filter_sublist (p := fun booking => decide (page.after < booking.stop)))
  unfold Page.of at reaches ⊢
  rw [← List.take_append_drop page.limit
    ((state.calendar room).filter fun booking => page.after < booking.stop)] at mem' inOrder
  rcases List.mem_append.1 mem' with here | rest
  · exact here
  exfalso
  rcases reaches with short | ⟨last, isLast, notLess⟩
  · have := List.length_pos_of_mem rest
    rw [List.length_drop] at this
    rw [List.length_take] at short
    omega
  · exact notLess ((List.pairwise_append.1 inOrder).2.2 last isLast booking rest)

end sound

end Wandler.Rooms
