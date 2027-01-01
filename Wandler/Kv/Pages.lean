/-
What `List` returns, as facts about `KvStore.IsPage` of `Wandler/Kv/Impl.lean`.

* For every database and range there is exactly one page (`exists_isPage`, `IsPage.unique`). So the
  model has an answer wherever the real database has one, and the same one.
* A page with fewer rows than asked for has all that is left of the table (`IsPage.mem_iff`).
* A page, and the one that goes on with its last key, are one longer page (`IsPage.append`). So a
  program that reads page by page in one transaction sees the whole table, each key once.
-/
module

public import Wandler.Kv.Impl
import Batteries.Data.List.Perm

@[expose] public section

namespace Wandler

open Perennial

namespace KvStore

variable {store : KvStore} {range : KvRange} {rows : List KvRow}

theorem bytes_lt_trans {a b c : GoString} (h : a < b) (h' : b < c) : a < c := List.lt_trans h h'

theorem bytes_lt_irrefl (a : GoString) : ¬ a < a := List.lt_irrefl a

theorem bytes_lt_or_eq_or_gt (a b : GoString) : a < b ∨ a = b ∨ b < a := by
  by_cases h : a < b
  · exact .inl h
  by_cases h' : b < a
  · exact .inr (.inr h')
  exact .inr (.inl (List.le_antisymm (List.not_lt.1 h') (List.not_lt.1 h)))

theorem IsPage.nodup (page : store.IsPage range rows) : rows.Nodup :=
  page.inOrder.imp fun {a b} h (e : a = b) => bytes_lt_irrefl b.1 (e ▸ h)

/-- A page with fewer rows than asked for has every key of the table after `range.after`. -/
theorem IsPage.mem_iff (page : store.IsPage range rows) (short : rows.length < range.limit)
    (key value : GoString) :
    (key, value) ∈ rows ↔ store !! (range.table, key) = some value ∧ range.after < key := by
  refine ⟨page.isHere key value, fun ⟨found, isAfter⟩ => ?_⟩
  rcases page.complete key value found isAfter with h | ⟨full, -⟩
  · exact h
  · omega

theorem IsPage.subset {rows' : List KvRow} (page : store.IsPage range rows)
    (page' : store.IsPage range rows') : rows ⊆ rows' := by
  intro row mem
  obtain ⟨key, value⟩ := row
  obtain ⟨found, isAfter⟩ := page.isHere key value mem
  rcases page'.complete key value found isAfter with h | ⟨full, before⟩
  · exact h
  exfalso
  have sub : rows' ⊆ rows := by
    intro row' mem'
    obtain ⟨found', isAfter'⟩ := page'.isHere row'.1 row'.2 mem'
    rcases page.complete row'.1 row'.2 found' isAfter' with h | ⟨-, before'⟩
    · exact h
    · exact (bytes_lt_irrefl _ (bytes_lt_trans (before row' mem') (before' _ mem))).elim
  have notThere : (key, value) ∉ rows' := fun h => bytes_lt_irrefl _ (before _ h)
  have more := (List.subperm_of_subset (List.nodup_cons.2 ⟨notThere, page'.nodup⟩)
    (List.cons_subset.2 ⟨mem, sub⟩)).length_le
  have := page.atMost
  simp only [List.length_cons] at more
  omega

/-- The database has no choice what to return. -/
theorem IsPage.unique {rows' : List KvRow} (page : store.IsPage range rows)
    (page' : store.IsPage range rows') : rows = rows' := by
  have perm : rows.Perm rows' := (List.perm_ext_iff_of_nodup page.nodup page'.nodup).2
    fun _ => ⟨fun h => page.subset page' h, fun h => page'.subset page h⟩
  exact perm.eq_of_pairwise
    (fun _ _ _ _ h h' => (bytes_lt_irrefl _ (bytes_lt_trans h h')).elim) page.inOrder page'.inOrder

/-- A page, and the one after its last key. -/
theorem IsPage.append {table after last value : GoString} {limit more : Nat}
    {rows later : List KvRow}
    (page : store.IsPage ⟨table, after, limit⟩ rows) (full : rows.length = limit)
    (isLast : rows.getLast? = some (last, value))
    (next : store.IsPage ⟨table, last, more⟩ later) :
    store.IsPage ⟨table, after, limit + more⟩ (rows ++ later) := by
  obtain ⟨before, rfl⟩ := List.getLast?_eq_some_iff.1 isLast
  have upTo : ∀ row ∈ before ++ [(last, value)], row.1 < last ∨ row = (last, value) := by
    intro row mem
    rcases List.mem_append.1 mem with h | h
    · exact .inl ((List.pairwise_append.1 page.inOrder).2.2 row h _ List.mem_cons_self)
    · exact .inr (List.mem_singleton.1 h)
  have isAfter : after < last := (page.isHere last value (by simp)).2
  refine ⟨fun key value' mem => ?_, ?_, ?_, fun key value' found later' => ?_⟩
  · rcases List.mem_append.1 mem with h | h
    · exact page.isHere key value' h
    · have := next.isHere key value' h
      exact ⟨this.1, bytes_lt_trans isAfter this.2⟩
  · refine List.pairwise_append.2 ⟨page.inOrder, next.inOrder, fun row mem row' mem' => ?_⟩
    have beyond : last < row'.1 := (next.isHere row'.1 row'.2 mem').2
    rcases upTo row mem with h | rfl
    · exact bytes_lt_trans h beyond
    · exact beyond
  · have := next.atMost
    simp only [List.length_append] at full this ⊢
    omega
  · rcases page.complete key value' found later' with h | ⟨-, beyond⟩
    · exact .inl (List.mem_append_left _ h)
    have beyondLast : last < key := beyond (last, value) (by simp)
    rcases next.complete key value' found beyondLast with h | ⟨nextFull, beyond'⟩
    · exact .inl (List.mem_append_right _ h)
    · refine .inr ⟨by rw [List.length_append, full]; exact congrArg _ nextFull, fun row mem => ?_⟩
      rcases List.mem_append.1 mem with h | h
      · exact beyond row h
      · exact beyond' row h

/-- Every range has a page. -/
theorem exists_isPage (store : KvStore) (range : KvRange) : ∃ rows, store.IsPage range rows := by
  let there : List KvRow := store.toList.filterMap fun ((table, key), value) =>
    if table = range.table ∧ range.after < key then some (key, value) else none
  have mem_there (key value : GoString) : (key, value) ∈ there ↔
      store !! (range.table, key) = some value ∧ range.after < key := by
    simp only [there, List.mem_filterMap]
    constructor
    · rintro ⟨⟨⟨table, key'⟩, value'⟩, mem, h⟩
      simp only at h
      split at h
      · next cond => cases h; exact ⟨cond.1 ▸ (GMap.mem_toList _ _ _).1 mem, cond.2⟩
      · cases h
    · rintro ⟨found, isAfter⟩
      exact ⟨((range.table, key), value), (GMap.mem_toList _ _ _).2 found, by simp [isAfter]⟩
  let le (a b : KvRow) : Bool := decide (¬ b.1 < a.1)
  let all := (listDedup there).mergeSort le
  have mem_all (row : KvRow) : row ∈ all ↔ row ∈ there := by
    rw [List.mem_mergeSort, mem_list_dedup]
  have sorted : all.Pairwise fun row later => row.1 < later.1 := by
    have inOrder : all.Pairwise fun row later => le row later = true := by
      refine List.pairwise_mergeSort (fun a b c h h' => ?_) (fun a b => ?_) _
      · have h := of_decide_eq_true h
        have h' := of_decide_eq_true h'
        exact decide_eq_true fun h'' => by
          rcases bytes_lt_or_eq_or_gt a.1 b.1 with ab | ab | ab
          · exact h' (bytes_lt_trans h'' ab)
          · exact h' (ab ▸ h'')
          · exact h ab
      · simpa [le] using List.le_total a.1 b.1
    have once : all.Nodup := (List.mergeSort_perm _ _).nodup_iff.2 (nodup_list_dedup _)
    refine (inOrder.and once).imp_of_mem fun {a b} memA memB ⟨h, different⟩ => ?_
    rcases bytes_lt_or_eq_or_gt a.1 b.1 with ab | ab | ab
    · exact ab
    · have hereA := ((mem_there a.1 a.2).1 ((mem_all a).1 memA)).1
      have hereB := ((mem_there b.1 b.2).1 ((mem_all b).1 memB)).1
      rw [ab, hereB] at hereA
      exact (different (Prod.ext ab (Option.some.inj hereA).symm)).elim
    · exact (of_decide_eq_true h ab).elim
  refine ⟨all.take range.limit, fun key value mem => ?_, sorted.sublist (List.take_sublist _ _),
    List.length_take_le _ _, fun key value found isAfter => ?_⟩
  · exact (mem_there key value).1 ((mem_all _).1 (List.mem_of_mem_take mem))
  · have mem := (mem_all _).2 ((mem_there key value).2 ⟨found, isAfter⟩)
    rw [← List.take_append_drop range.limit all] at mem sorted
    rcases List.mem_append.1 mem with h | h
    · exact .inl h
    · refine .inr ⟨?_, fun row h' => (List.pairwise_append.1 sorted).2.2 row h' _ h⟩
      have := List.length_pos_of_mem h
      rw [List.length_drop] at this
      rw [List.length_take]; omega

/-- The page that the range has in `store`. -/
noncomputable def page (store : KvStore) (range : KvRange) : List KvRow :=
  (exists_isPage store range).choose

theorem isPage_page (store : KvStore) (range : KvRange) :
    store.IsPage range (store.page range) :=
  (exists_isPage store range).choose_spec

end KvStore

end Wandler
