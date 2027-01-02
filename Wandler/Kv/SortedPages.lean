/-
A page of a table whose keys are numbers, and whose rows are the items of a sorted list.

`KvStore.IsPage.of_sorted` says that what `List` returns is the page of the model, for an application whose model
has the items as a list and whose database has one row for each.
-/
module

public import Wandler.Kv.Pages

@[expose] public section

namespace Wandler

open Perennial

/-- The table `table` of `store` has one row for each of `items`, with the key `key (number item)` and the value
`row item`. The items are in the order of their numbers, which are at most `most`, and for such numbers the order of the
keys is that of the numbers. Then the page of `table` that begins after the key of the number `after` has the first
`limit` items with a larger number. -/
theorem KvStore.IsPage.of_sorted {Item : Type} {store : KvStore} {table : GoString} {items : List Item}
    {number : Item → Nat} {key : Nat → GoString} {row : Item → GoString} {most after limit : Nat}
    {rows : List KvRow} (isPage : store.IsPage ⟨table, key after, limit⟩ rows)
    (keys : ∀ {n m : Nat}, n ≤ most → m ≤ most → (key n < key m ↔ n < m))
    (sorted : items.Pairwise fun item later => number item < number later)
    (few : ∀ item ∈ items, number item ≤ most) (begins : after ≤ most)
    (here : ∀ name value : GoString, store !! (table, name) = some value ↔
      ∃ item ∈ items, name = key (number item) ∧ value = row item) :
    rows = ((items.filter fun item => after < number item).take limit).map fun item =>
      (key (number item), row item) := by
  refine isPage.unique ?_
  have inPage {item : Item} (mem : item ∈ (items.filter fun item => after < number item).take limit) :
      item ∈ items ∧ after < number item := by
    have := List.mem_filter.1 (List.mem_of_mem_take mem)
    exact ⟨this.1, by simpa using this.2⟩
  have rest : (items.filter fun item => after < number item).Pairwise fun item later =>
      number item < number later := sorted.sublist List.filter_sublist
  refine ⟨fun name value mem => ?_, ?_, ?_, fun name value found isAfter => ?_⟩
  · obtain ⟨item, isItem, same⟩ := List.mem_map.1 mem
    cases same
    obtain ⟨mem, isAfter⟩ := inPage isItem
    exact ⟨(here _ _).2 ⟨item, mem, rfl, rfl⟩, (keys begins (few item mem)).2 isAfter⟩
  · rw [List.pairwise_map]
    exact (rest.sublist (List.take_sublist _ _)).imp_of_mem fun mem mem' less =>
      (keys (few _ (inPage mem).1) (few _ (inPage mem').1)).2 less
  · rw [List.length_map]; exact List.length_take_le _ _
  · obtain ⟨item, mem, rfl, rfl⟩ := (here _ _).1 found
    have isAfter := (keys begins (few item mem)).1 isAfter
    have mem' : item ∈ items.filter fun item => after < number item :=
      List.mem_filter.2 ⟨mem, by simpa using isAfter⟩
    have split := List.take_append_drop limit (items.filter fun item => after < number item)
    rw [← split] at mem' rest
    rcases List.mem_append.1 mem' with first | later
    · exact .inl (List.mem_map.2 ⟨item, first, rfl⟩)
    · have more := List.length_pos_of_mem later
      rw [List.length_drop] at more
      refine .inr ⟨?_, fun before isRow => ?_⟩
      · rw [List.length_map, List.length_take]; dsimp only; omega
      · obtain ⟨earlier, first, rfl⟩ := List.mem_map.1 isRow
        exact (keys (few _ (inPage first).1) (few _ mem)).2
          ((List.pairwise_append.1 rest).2.2 earlier first item later)

end Wandler
