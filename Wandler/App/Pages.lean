/-
A client that reads a whole list, page by page.

A request asks for at most `limit` items that come after the key `after`. The client then asks for the items
after the last one that it got, until a page is shorter than it may be. `GotPages` says this, for any notion
of a page. An application says with `GotPage` what one page is, in terms of a request and its response.

* `GotPages.in_order`: if the keys on each page are in order, so are those of all pages together.
* `GotPages.has`: an item that has to be on the page which reaches its key is on one of the pages.
* `GotPages.of_growing`: if the list only ever grows at its end, all pages together are the list of one
  moment, that of the last page, although it grew while the client read.

`Wandler/Examples/Shop*.lean` uses the first two, and `Wandler/Examples/Ledger*.lean` the third.
-/
module

public import Wandler.App.Moments

@[expose] public section

namespace Wandler

variable {Key Item Info : Type}

/-- A client got all items of a list after the key `after`, page by page.

`GotPage requestId after limit info items` says that the answer to the request `requestId` was a page: the
items `items`, which are the first `limit` ones after the key `after`, and `info`, what the page says besides
them. The first page is the answer to the request `firstId`. Each other page begins after the key of the last
item of the page before, and the client asked for it when it had that page. The last page has fewer items than
it may have, and says `info`. `items` are the items of all these pages together. -/
inductive GotPages (history : List Event) (GotPage : ReqId → Key → Nat → Info → List Item → Prop)
    (keyOf : Item → Key) :
    (firstId : ReqId) → (after : Key) → (info : Info) → (items : List Item) → Prop
  | last {firstId : ReqId} {after : Key} {limit : Nat} {info : Info} {items : List Item} :
      GotPage firstId after limit info items → items.length < limit →
      GotPages history GotPage keyOf firstId after info items
  | next {firstId nextId : ReqId} {after : Key} {limit : Nat} {before info : Info}
      {items rest : List Item} {lastItem : Item} :
      GotPage firstId after limit before (items ++ [lastItem]) →
      ArrivesAfter history nextId firstId →
      GotPages history GotPage keyOf nextId (keyOf lastItem) info rest →
      GotPages history GotPage keyOf firstId after info (items ++ [lastItem] ++ rest)

namespace GotPages
variable {history : List Event} {GotPage : ReqId → Key → Nat → Info → List Item → Prop}
  {keyOf : Item → Key} {firstId : ReqId} {after : Key} {info : Info} {items : List Item}

/-- If on each page the keys are in order, and after the key that the page begins after, all this holds of all
pages together. -/
theorem in_order {less : Key → Key → Prop} (trans : ∀ {a b c}, less a b → less b c → less a c)
    (page : ∀ {requestId after limit info items}, GotPage requestId after limit info items →
      (items.Pairwise fun item later => less (keyOf item) (keyOf later)) ∧
        ∀ item ∈ items, less after (keyOf item))
    (got : GotPages history GotPage keyOf firstId after info items) :
    (items.Pairwise fun item later => less (keyOf item) (keyOf later)) ∧
      ∀ item ∈ items, less after (keyOf item) := by
  induction got with
  | last got _ => exact page got
  | @next _ _ _ _ _ _ items rest lastItem got _ _ ih =>
    obtain ⟨inPage, afterStart⟩ := page got
    refine ⟨List.pairwise_append.2 ⟨inPage, ih.1, fun item mem later mem' => ?_⟩, fun item mem => ?_⟩
    · rcases List.mem_append.1 mem with mem | mem
      · exact trans ((List.pairwise_append.1 inPage).2.2 item mem lastItem (by simp)) (ih.2 later mem')
      · rw [List.mem_singleton.1 mem]; exact ih.2 later mem'
    · rcases List.mem_append.1 mem with mem | mem
      · exact afterStart item mem
      · exact trans (afterStart lastItem (by simp)) (ih.2 item mem)

/-- Something happened before the answer `earlierId`, such as that an item with the key `key` was added.
If each page that was asked for later, and that reaches this key, has an item for which `Wanted` holds,
then one of the pages has it. -/
theorem has {less : Key → Key → Prop} {Wanted : Item → Prop} {key : Key} {earlierId : ReqId}
    (wf : Wf history)
    (page : ∀ {requestId after limit info items}, GotPage requestId after limit info items →
      ArrivesAfter history requestId earlierId → less after key →
      (items.length < limit ∨ ∃ item ∈ items, ¬ less (keyOf item) key) → ∃ item ∈ items, Wanted item)
    (got : GotPages history GotPage keyOf firstId after info items)
    (isLater : ArrivesAfter history firstId earlierId) (inRange : less after key) :
    ∃ item ∈ items, Wanted item := by
  induction got with
  | last got short => exact page got isLater inRange (.inl short)
  | @next _ _ _ _ _ _ items rest lastItem got isNext _ ih =>
    by_cases beyond : less (keyOf lastItem) key
    · obtain ⟨item, mem, wanted⟩ := ih (isNext.trans wf isLater) beyond
      exact ⟨item, List.mem_append_right _ mem, wanted⟩
    · obtain ⟨item, mem, wanted⟩ := page got isLater inRange (.inr ⟨lastItem, by simp, beyond⟩)
      exact ⟨item, List.mem_append_left _ mem, wanted⟩

/-- The items of a list have the numbers 1, 2, and so on, and the list only ever grows at its end. Each page is
a part of the list in the state in which its request has acted (`Acted`), and `Says state info` is what the page
says of that state besides. Then all pages together are all that the list has after the first `after` items in
one state `last`, and `Says last info`. -/
theorem of_growing {State : Type} {GotPage : ReqId → Nat → Nat → Info → List Item → Prop}
    {number : Item → Nat} {after : Nat} (list : State → List Item) (Acted : ReqId → State → Prop)
    (Says : State → Info → Prop) (Follows : State → State → Prop) (refl : ∀ s, Follows s s)
    (trans : ∀ {s t u}, Follows s t → Follows t u → Follows s u)
    (grows : ∀ {s t}, Follows s t → list s <+: list t)
    (numbered : ∀ {s} {i : Nat} {item}, (list s)[i]? = some item → number item = i + 1)
    (ordered : ∀ {laterId firstId later first}, ArrivesAfter history laterId firstId →
      Acted firstId first → Acted laterId later → Follows first later)
    (page : ∀ {requestId after limit info items}, GotPage requestId after limit info items →
      ∃ state, Acted requestId state ∧ Says state info ∧ items = ((list state).drop after).take limit)
    (got : GotPages history GotPage number firstId after info items) :
    ∃ first last : State,
      Acted firstId first ∧ Follows first last ∧ Says last info ∧ items = (list last).drop after := by
  induction got with
  | @last firstId after limit info items got short =>
    obtain ⟨state, acted, says, rfl⟩ := page got
    refine ⟨state, state, acted, refl _, says, ?_⟩
    refine List.take_of_length_le ?_
    rw [List.length_take] at short
    omega
  | @next firstId nextId after limit before info items rest lastItem got isNext _ ih =>
    obtain ⟨state, acted, -, here⟩ := page got
    obtain ⟨next, last, acted', sofar, says, rfl⟩ := ih
    have sofar := trans (ordered isNext acted acted') sofar
    refine ⟨state, last, acted, sofar, says, ?_⟩
    obtain ⟨more, same⟩ := grows sofar
    -- the page has the items `after + 1` to `after + (items.length + 1)`
    have lengths := congrArg List.length here
    rw [List.length_take, List.length_append, List.length_singleton, List.length_drop] at lengths
    have whole : items ++ [lastItem] = ((list state).drop after).take (items.length + 1) := by
      rw [here]
      refine List.take_eq_take_iff.2 ?_
      rw [List.length_drop]; omega
    have isNumber : number lastItem = after + (items.length + 1) := by
      have at_last : (items ++ [lastItem])[items.length]? = some lastItem := by simp
      rw [whole, List.getElem?_take_of_lt (by omega), List.getElem?_drop] at at_last
      rw [numbered at_last]; omega
    rw [isNumber, whole, ← same, List.drop_append_of_le_length (i := after) (by omega),
      ← List.drop_drop, List.drop_append_of_le_length (i := after) (by omega),
      List.drop_append_of_le_length (i := items.length + 1) (by rw [List.length_drop]; omega),
      ← List.append_assoc, List.take_append_drop]

end GotPages

end Wandler
