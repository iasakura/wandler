/-
What clients write into the paths, the bodies and the queries of their requests: names, numbers, and which page of a
list they ask for. These are definitions for the models of applications. The Go functions of package input compute the same
(`Wandler/Proof/Input.lean`).
-/
module

public import Wandler.Http.Cut
public import Wandler.Http.Render
public import Wandler.Http.Url
public import Wandler.Json.Utf8

@[expose] public section

namespace Wandler

/-- 1 to 64 letters, digits, `-` and `_`. -/
def IsName (name : Bytes) : Prop :=
  1 ≤ name.length ∧ name.length ≤ 64 ∧
    ∀ byte ∈ name, Byte.isAlpha byte ∨ Byte.isDigit byte ∨ byte ∈ ascii "-_"

instance (name : Bytes) : Decidable (IsName name) := by unfold IsName; infer_instance

/-- The value of the parameter `name`, or `otherwise` if the client has not sent it. A parameter that was sent
twice has no value. -/
def textOf (params : List Param) (name otherwise : Bytes) : Option Bytes :=
  match Param.values params name with
  | [] => some otherwise
  | [value] => some value
  | _ => none

/-- The value of the parameter `name`, a number up to `most`, or `otherwise` if the client has not sent it. A
parameter that was sent twice has no value. -/
def numberOf (params : List Param) (name : Bytes) (otherwise most : Nat) : Option Nat :=
  match Param.values params name with
  | [] => some otherwise
  | [digits] => (Bytes.toNat? digits).filter (· ≤ most)
  | _ => none

/-- Some items of a list: the first `limit` of those whose keys are more than `after`. -/
structure Page (Key : Type) where
  after : Key
  limit : Nat

/-- What is on the page, of the items `all`, where `key` gives the key of an item. -/
def Page.of {Key Item : Type} [LT Key] [DecidableLT Key] (page : Page Key) (key : Item → Key) (all : List Item) :
    List Item :=
  (all.filter fun item => page.after < key item).take page.limit

/-- The `limit` in a query: a number from 1 to 1000, and 100 if the client has not sent it. -/
def limitOf (params : List Param) : Option Nat :=
  (numberOf params (ascii "limit") 100 1000).filter (1 ≤ ·)

/-- What `?after=N&limit=M` asks for, if it asks for a page of a list whose items have numbers up to `most`.
Without `after`, which is a number up to `most`, the page begins after the number 0. -/
def Request.page (request : Request) (most : Nat) : Option (Page Nat) := do
  let params ← request.query
  let after ← numberOf params (ascii "after") 0 most
  let limit ← limitOf params
  some ⟨after, limit⟩

/-- What `?after=KEY&limit=M` asks for, if it asks for a page of a list whose items have keys in the order of their
bytes. Without `after` the page begins with the first item: no key comes before `[]`. -/
def Request.textPage (request : Request) : Option (Page Bytes) := do
  let params ← request.query
  let after ← textOf params (ascii "after") []
  let limit ← limitOf params
  some ⟨after, limit⟩

/-! ## Facts about names -/

theorem IsName.utf8 {name : Bytes} (isName : IsName name) : Rfc3629.IsUtf8 name := by
  refine Rfc3629.isUtf8_of_ascii (List.all_eq_true.2 fun byte mem => ?_)
  have small : ∀ byte : Byte, Byte.isAlpha byte ∨ Byte.isDigit byte ∨ byte ∈ ascii "-_" →
      byte.toNat < 0x80 := by decide +kernel
  exact decide_eq_true (small byte (isName.2.2 byte mem))

theorem IsName.ne_nil {name : Bytes} (isName : IsName name) : name ≠ [] := fun empty => by
  have := isName.1; rw [empty] at this; cases this

/-- Neither a name nor the digits of a number have a space, so a row that has them between spaces can be cut
there. -/
theorem IsName.no_space {name : Bytes} (isName : IsName name) : Byte.space ∉ name := fun mem => by
  have no : ¬ (Byte.isAlpha Byte.space ∨ Byte.isDigit Byte.space ∨ Byte.space ∈ ascii "-_") := by
    decide
  exact no (isName.2.2 _ mem)

theorem Bytes.ofNat_no_space (n : Nat) : Byte.space ∉ Bytes.ofNat n := fun mem => by
  have := Bytes.ofNat_digit mem
  revert this; decide

/-! ## Facts about pages -/

theorem numberOf_le {params : List Param} {name : Bytes} {otherwise most n : Nat}
    (isNumber : numberOf params name otherwise most = some n) (small : otherwise ≤ most) : n ≤ most := by
  unfold numberOf at isNumber
  split at isNumber
  · cases isNumber; exact small
  · simpa using (Option.filter_eq_some_iff.1 isNumber).2
  · cases isNumber

theorem Page.mem_of {Key Item : Type} [LT Key] [DecidableLT Key] {page : Page Key} {key : Item → Key}
    {all : List Item} {item : Item} (mem : item ∈ page.of key all) : item ∈ all ∧ page.after < key item := by
  have := List.mem_filter.1 (List.mem_of_mem_take mem)
  exact ⟨this.1, by simpa using this.2⟩

/-- An item that comes after the page begins is on the page, if the page is not full or reaches it. -/
theorem Page.reached {Item : Type} {page : Page Nat} {key : Item → Nat} {all : List Item} {item : Item}
    (sorted : all.Pairwise fun item later => key item < key later) (mem : item ∈ all) (begins : page.after < key item)
    (reaches : (page.of key all).length < page.limit ∨ ∃ last ∈ page.of key all, ¬ key last < key item) :
    item ∈ page.of key all := by
  have mem' : item ∈ all.filter fun item => page.after < key item :=
    List.mem_filter.2 ⟨mem, by simpa using begins⟩
  have inOrder := sorted.sublist (List.filter_sublist (p := fun item => decide (page.after < key item)))
  unfold Page.of at reaches ⊢
  rw [← List.take_append_drop page.limit (all.filter fun item => page.after < key item)] at mem' inOrder
  rcases List.mem_append.1 mem' with here | rest
  · exact here
  exfalso
  rcases reaches with short | ⟨last, isLast, notLess⟩
  · have := List.length_pos_of_mem rest
    rw [List.length_drop] at this
    rw [List.length_take] at short
    omega
  · exact notLess ((List.pairwise_append.1 inOrder).2.2 last isLast item rest)

end Wandler
