/-
How a database holds a state of `Wandler/Examples/Counts.lean`.

The model has the files with their content. The database has one row for each name that a file was put under,
with the numbers of the last one:

    files    NAME    "LINES BYTES"
-/
module

public import Wandler.Examples.Counts
public import Wandler.Http.Cut
public import Wandler.Kv.Impl

@[expose] public section

noncomputable section

namespace Wandler.Counts

open Perennial

/-- `LINES BYTES` -/
def Numbers.row (numbers : Numbers) : Bytes :=
  Bytes.ofNat numbers.lines ++ ascii " " ++ Bytes.ofNat numbers.bytes

/-- The database `store` holds the state `files`. -/
structure Stores (store : KvStore) (files : Files) : Prop where
  row (name : FileName) : store !! (ascii "files", name) =
    (files.lookup name).map fun content => (numbersOf content).row
  short : ∀ file ∈ files, file.2.length ≤ maxFile

/-- The table `files` of the database `store` is empty. The program needs no more when it first starts. -/
def Opens (store : KvStore) : Prop := ∀ name : FileName, store !! (ascii "files", name) = none

theorem Opens.stores {store : KvStore} (opens : Opens store) : Stores store [] :=
  ⟨fun name => by rw [opens]; rfl, by simp⟩

section stores
variable {store : KvStore} {files : Files} {name : FileName} {content : Bytes}

theorem lookup_mem (found : files.lookup name = some content) : (name, content) ∈ files := by
  obtain ⟨before, after, rfl, -⟩ := List.lookup_eq_some_iff.1 found
  simp

theorem Stores.length_le (stores : Stores store files) (found : files.lookup name = some content) :
    content.length ≤ maxFile := stores.short _ (lookup_mem found)

theorem Stores.put (stores : Stores store files) (short : content.length ≤ maxFile) :
    Stores (<[(ascii "files", name) := (numbersOf content).row]> store) ((name, content) :: files) where
  row other := by
    simp only [GMap.lookup_insert_eq_iff, Prod.mk.injEq, true_and, List.lookup_cons]
    by_cases same : name = other
    · subst same; simp
    · rw [ite_eq_right same, stores.row, beq_false_of_ne (Ne.symm same)]
  short file mem := by
    rcases List.mem_cons.1 mem with rfl | mem
    · exact short
    · exact stores.short file mem

end stores

theorem cut_row (numbers : Numbers) : cutByte Byte.space numbers.row =
    some (Bytes.ofNat numbers.lines, Bytes.ofNat numbers.bytes) := by
  unfold Numbers.row
  rw [List.append_assoc]
  refine cutByte_append (fun mem => ?_) _
  have := Bytes.ofNat_digit mem
  revert this; decide

end Wandler.Counts
