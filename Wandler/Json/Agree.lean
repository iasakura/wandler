/-
The reader of JSON (`Json.parse` in `Wandler/Json/Read.lean`) finds exactly the texts of RFC 8259
that Wandler accepts, and the values that they stand for.

To review it, read the statements of

* `Json.parse_eq_some`: `Json.parse` computes the relation `Json.IsText`
  (`Wandler/Json/Meaning.lean`);
* `isText_unique`: a text has one syntax tree, whether Wandler accepts it or not;
* `Json.IsText.unique`: so it stands for one value.
-/
module

public import Wandler.Json.ReadFacts

@[expose] public section

set_option maxRecDepth 100000

namespace Wandler

open Rule Rfc5234 Rfc3629

namespace Rfc8259

/-! ## Lists with commas

`IsElements` and `IsMembers` say the same about values and about members. -/

/-- `item *( value-separator item )` -/
inductive IsItems {α : Type} (item : Bytes → α → Prop) : Bytes → List α → Prop
  | one {text : Bytes} {x : α} : item text x → IsItems item text [x]
  | more {text separator rest : Bytes} {x : α} {xs : List α} :
      item text x → valueSeparator separator → IsItems item rest xs →
      IsItems item (text ++ separator ++ rest) (x :: xs)

theorem IsElements.items {text : Bytes} {elements : List Value} :
    IsElements text elements → IsItems IsValue text elements
  | .one h => .one h
  | .more h separator rest => .more h separator rest.items

theorem IsMembers.items {text : Bytes} {members : List Member} :
    IsMembers text members → IsItems IsMember text members
  | .one h => .one h
  | .more h separator rest => .more h separator rest.items

theorem IsItems.elements {text : Bytes} {elements : List Value} (h : IsItems IsValue text elements) :
    IsElements text elements := by
  induction h with
  | one h => exact .one h
  | more h separator _ ih => exact .more h separator ih

theorem IsItems.members {text : Bytes} {members : List Member} (h : IsItems IsMember text members) :
    IsMembers text members := by
  induction h with
  | one h => exact .one h
  | more h separator _ ih => exact .more h separator ih

section lists
variable {α : Type} {read : Bytes → Option (α × Bytes)} {item : Bytes → α → Prop} {good : α → Prop}

/-- Where `read` finds items only, `readItems` finds lists of them only. -/
theorem readItems_eq_some {close : Nat} (hclose : close < 256)
    (sound : ∀ {s rest x}, read s = some (x, rest) →
      ∃ text space, item text x ∧ ws space ∧ s = text ++ space ++ rest ∧ good x)
    {fuel : Nat} {s rest : Bytes} {xs : List α}
    (h : readItems read (BitVec.ofNat 8 close) fuel s = some (xs, rest)) :
    ∃ text last, IsItems item text xs ∧ (ws ++ char close ++ ws) last ∧ s = text ++ last ++ rest ∧
      ∀ x ∈ xs, good x := by
  induction fuel generalizing s xs with
  | zero => cases h
  | succ fuel ih =>
    rw [readItems] at h
    split at h
    · next x b after hread =>
      obtain ⟨text, space, hitem, hspace, rfl, hgood⟩ := sound hread
      obtain ⟨space', hspace', hafter⟩ := skipSpace_eq after
      split at h
      · next hb =>
        subst hb
        cases h
        refine ⟨text, space ++ BitVec.ofNat 8 close :: space', .one hitem,
          (structural_iff close _ hclose).2 ⟨space, space', hspace, hspace', rfl⟩, ?_, by simpa⟩
        simp [← hafter]
      · split at h
        · next hb =>
          subst hb
          obtain ⟨⟨xs, rest'⟩, hrest, e⟩ := Option.map_eq_some_iff.1 h
          cases e
          obtain ⟨text', last, hitems, hlast, hs, hgood'⟩ := ih hrest
          refine ⟨text ++ (space ++ (0x2C : Byte) :: space') ++ text', last, .more hitem
            ((structural_iff 0x2C _ (by decide)).2 ⟨space, space', hspace, hspace', rfl⟩) hitems,
            hlast, ?_, ?_⟩
          · rw [hafter, hs]; simp
          · intro y hy
            rcases List.mem_cons.1 hy with rfl | hy
            · exact hgood
            · exact hgood' y hy
        · cases h
    · cases h

theorem ws_ends {space : Bytes} {b : Byte} {rest : Bytes} (h : ws space) (hb : NumberEnds [b]) :
    NumberEnds (space ++ b :: rest) := by
  intro c hc
  cases space with
  | nil => cases hc; exact hb b rfl
  | cons d space =>
    obtain rfl : d = c := Option.some.inj hc
    have hd := (ws_iff _).1 h
    simp only [List.all_cons, Bool.and_eq_true] at hd
    have key : ∀ d : Byte, isSpace d = true →
        d.isDigit = false ∧ d ≠ 0x2E ∧ d ≠ 0x65 ∧ d ≠ 0x45 := by decide
    exact key d hd.1

/-- White space ends before another character. -/
theorem skipSpace_suffix {b : Byte} (h : isSpace b = false) (s rest : Bytes) :
    b :: rest <:+ skipSpace (s ++ b :: rest) := by
  induction s with
  | nil => rw [List.nil_append, skipSpace_cons h]; exact List.suffix_rfl
  | cons c s ih =>
    cases hc : isSpace c with
    | true =>
      rw [show c :: s ++ b :: rest = [c] ++ (s ++ b :: rest) from rfl,
        skipSpace_ws ((ws_iff _).2 (by simp [hc]))]
      exact ih
    | false => rw [List.cons_append, skipSpace_cons hc]; exact ⟨c :: s, rfl⟩

theorem skipSpace_length (s : Bytes) : (skipSpace s).length ≤ s.length :=
  (List.dropWhile_suffix _).length_le

/-- Where `read` finds all items, `readItems` finds all lists of them. -/
theorem readItems_append {close : Nat} (hclose : close < 256) (hcomma : close ≠ 0x2C)
    (hend : NumberEnds [BitVec.ofNat 8 close]) (hspace : isSpace (BitVec.ofNat 8 close) = false)
    (complete : ∀ {text x rest}, item text x → good x → NumberEnds rest →
      read (skipSpace (text ++ rest)) = some (x, skipSpace rest))
    {text last rest : Bytes} {xs : List α} (h : IsItems item text xs)
    (hlast : (ws ++ char close ++ ws) last) (hgood : ∀ x ∈ xs, good x) {fuel : Nat}
    (enough : (skipSpace (text ++ (last ++ rest))).length < fuel) :
    readItems read (BitVec.ofNat 8 close) fuel (skipSpace (text ++ (last ++ rest))) =
      some (xs, skipSpace rest) := by
  induction h generalizing fuel with
  | @one text x hitem =>
    obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨before, after, hbefore, hafter, rfl⟩ := (structural_iff close _ hclose).1 hlast
    have hread := complete (rest := before ++ BitVec.ofNat 8 close :: (after ++ rest)) hitem
      (hgood x (by simp)) (ws_ends hbefore hend)
    rw [readItems, List.append_assoc, List.cons_append, hread, skipSpace_ws hbefore,
      skipSpace_cons hspace]
    dsimp only
    rw [ite_eq_left rfl, skipSpace_ws hafter]
  | @more text separator tail x xs hitem hseparator _ ih =>
    obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨before, after, hbefore, hafter, rfl⟩ := (structural_iff 0x2C _ (by decide)).1 hseparator
    have hread := complete
      (rest := before ++ BitVec.ofNat 8 0x2C :: (after ++ (tail ++ (last ++ rest)))) hitem
      (hgood x (by simp)) (ws_ends hbefore (by rintro _ ⟨⟩; decide))
    have hs : text ++ (before ++ BitVec.ofNat 8 0x2C :: after) ++ tail ++ (last ++ rest) =
        text ++ (before ++ BitVec.ofNat 8 0x2C :: (after ++ (tail ++ (last ++ rest)))) := by simp
    have hshorter := (skipSpace_suffix (b := BitVec.ofNat 8 0x2C) (by decide) (text ++ before)
      (after ++ (tail ++ (last ++ rest)))).length_le
    have hafter' := skipSpace_length (tail ++ (last ++ rest))
    rw [hs] at enough
    simp only [List.append_assoc, List.length_cons, List.length_append] at hshorter enough hafter'
    have hother : BitVec.ofNat 8 0x2C ≠ BitVec.ofNat 8 close := by
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [readItems, hs, hread, skipSpace_ws hbefore, skipSpace_cons (by decide)]
    dsimp only
    rw [ite_eq_right hother, ite_eq_left (by rfl), skipSpace_ws hafter,
      ih (fun y hy => hgood y (by simp [hy])) (by omega)]
    rfl

end lists

/-! ## Values -/

/-- What `readValue` accepts. With `strict`, this is `Json.Supported`. -/
inductive Readable (strict : Bool) : (depth : Nat) → (tree : Value) → Prop
  | false {depth : Nat} : Readable strict depth .false
  | null {depth : Nat} : Readable strict depth .null
  | true {depth : Nat} : Readable strict depth .true
  | number {depth : Nat} {text : Bytes} : Readable strict depth (.number text)
  | string {depth : Nat} {chars : List Char} :
      ReadableString strict chars → Readable strict depth (.string chars)
  | array {depth : Nat} {elements : List Value} :
      (∀ element ∈ elements, Readable strict depth element) →
      Readable strict (depth + 1) (.array elements)
  | object {depth : Nat} {members : List Member} :
      (∀ member ∈ members, Readable strict depth member.2) →
      (∀ member ∈ members, ReadableString strict member.1) →
      (strict = .true → (members.map fun member => stringText member.1).Nodup) →
      Readable strict (depth + 1) (.object members)

theorem readable_true {depth : Nat} {tree : Value} :
    Readable true depth tree ↔ Json.Supported depth tree := by
  constructor
  · intro h
    induction h with
    | false => exact .false
    | null => exact .null
    | true => exact .true
    | number => exact .number
    | string h => exact .string (h rfl)
    | array _ ih => exact .array ih
    | object _ names distinct ih => exact .object ih (fun m hm => names m hm rfl) (distinct rfl)
  · intro h
    induction h with
    | false => exact .false
    | null => exact .null
    | true => exact .true
    | number => exact .number
    | string h => exact .string fun _ => h
    | array _ ih => exact .array ih
    | object _ names distinct ih => exact .object ih (fun m hm _ => names m hm) (fun _ => distinct)

theorem readLiteral_eq_some {literal s rest : Bytes} {value tree : Value}
    (h : readLiteral literal value s = some (tree, rest)) :
    ∃ space, tree = value ∧ ws space ∧ s = literal ++ space ++ rest := by
  rw [readLiteral] at h
  split at h
  · next hprefix =>
    obtain ⟨tail, rfl⟩ := hprefix
    cases h
    obtain ⟨space, hspace, e⟩ := skipSpace_eq tail
    exact ⟨space, rfl, hspace, by simp [← e]⟩
  · cases h

theorem readLiteral_append (literal rest : Bytes) (value : Value) :
    readLiteral literal value (literal ++ rest) = some (value, skipSpace rest) := by
  rw [readLiteral, ite_eq_left (List.prefix_append _ _), List.drop_left]

section value
variable {strict : Bool}

theorem readMember_eq_some {read : Bytes → Option (Value × Bytes)} {good : Value → Prop}
    (sound : ∀ {s rest tree}, read s = some (tree, rest) →
      ∃ text space, IsValue text tree ∧ ws space ∧ s = text ++ space ++ rest ∧ good tree)
    {s rest : Bytes} {member : Member} (h : readMember strict read s = some (member, rest)) :
    ∃ text space, IsMember text member ∧ ws space ∧ s = text ++ space ++ rest ∧
      (good member.2 ∧ ReadableString strict member.1) := by
  rw [readMember] at h
  split at h
  · next hquote =>
    cases s with
    | nil => cases hquote
    | cons b s =>
    cases hquote
    rw [List.tail_cons] at h
    split at h
    · next name b after hname =>
      split at h
      · next hb =>
        subst hb
        obtain ⟨⟨value, rest'⟩, hvalue, e⟩ := Option.map_eq_some_iff.1 h
        cases e
        obtain ⟨nameText, space, hstring, hspace, rfl, hreadable⟩ := readString_eq_some hname
        obtain ⟨space', hspace', e⟩ := skipSpace_eq after
        obtain ⟨valueText, space'', hvalue, hspace'', hs, hgood⟩ := sound hvalue
        refine ⟨_, space'', .mk hstring
          ((structural_iff 0x3A _ (by decide)).2 ⟨space, space', hspace, hspace', rfl⟩) hvalue,
          hspace'', ?_, hgood, hreadable⟩
        rw [e, hs]; simp
      · cases h
    · cases h
  · cases h

theorem readMember_append {read : Bytes → Option (Value × Bytes)} {good : Value → Prop}
    (complete : ∀ {text tree rest}, IsValue text tree → good tree → NumberEnds rest →
      read (skipSpace (text ++ rest)) = some (tree, skipSpace rest))
    {text rest : Bytes} {member : Member} (h : IsMember text member) (hvalue : good member.2)
    (hname : ReadableString strict member.1) (ends : NumberEnds rest) :
    readMember strict read (skipSpace (text ++ rest)) = some (member, skipSpace rest) := by
  cases h with
  | @mk nameText separator valueText name value h₁ h₂ h₃ =>
    obtain ⟨before, after, hbefore, hafter, rfl⟩ := (structural_iff 0x3A _ (by decide)).1 h₂
    obtain ⟨tail, rfl, hread⟩ := readString_append (strict := strict)
      (rest := before ++ BitVec.ofNat 8 0x3A :: (after ++ (valueText ++ rest))) h₁ hname
    have hs : (quotationMark :: tail) ++ (before ++ BitVec.ofNat 8 0x3A :: after) ++ valueText ++ rest =
        quotationMark :: (tail ++ (before ++ BitVec.ofNat 8 0x3A :: (after ++ (valueText ++ rest)))) := by
      simp
    rw [hs, skipSpace_cons (by decide)]
    rw [readMember, ite_eq_left (by rfl), List.tail_cons, hread, skipSpace_ws hbefore,
      skipSpace_cons (by decide)]
    dsimp only
    rw [ite_eq_left (by rfl), skipSpace_ws hafter, complete h₃ hvalue ends]
    rfl

/-- What `readValue` finds is a value, with white space after it. -/
theorem readValue_eq_some {depth : Nat} {s rest : Bytes} {tree : Value}
    (h : readValue strict depth s = some (tree, rest)) :
    ∃ text space, IsValue text tree ∧ ws space ∧ s = text ++ space ++ rest ∧
      Readable strict depth tree := by
  induction depth using Nat.strongRecOn generalizing s rest tree with
  | ind depth ih =>
  rw [readValue.eq_def] at h
  cases s with
  | nil => cases h
  | cons b s =>
  dsimp only at h
  split at h
  · next hb =>
    subst hb
    obtain ⟨⟨chars, rest'⟩, hstring, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    obtain ⟨text, space, hchars, hspace, rfl, hreadable⟩ := readString_eq_some hstring
    exact ⟨quotationMark :: text, space, .string hchars, hspace, rfl, .string hreadable⟩
  split at h
  · next hb =>
    subst hb
    cases depth with
    | zero => cases h
    | succ depth =>
    obtain ⟨⟨members, rest'⟩, hfilter, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    obtain ⟨hlist, hdistinct⟩ := Option.filter_eq_some_iff.1 hfilter
    have hdistinct' : strict = true → (members.map fun member => stringText member.1).Nodup := by
      rintro rfl
      simpa using hdistinct
    obtain ⟨space, hspace, e⟩ := skipSpace_eq s
    have hfirst : beginObject ([] ++ (0x7B : Byte) :: space) :=
      (structural_iff 0x7B _ (by decide)).2 ⟨_, _, ws_nil, hspace, rfl⟩
    rw [readList] at hlist
    split at hlist
    · next hclose =>
      cases hlist
      generalize skipSpace s = s' at *
      cases s' with
      | nil => cases hclose
      | cons c s' =>
        cases hclose
        obtain ⟨space', hspace', e'⟩ := skipSpace_eq s'
        refine ⟨_, [], .object (.empty hfirst
          ((structural_iff 0x7D _ (by decide)).2 ⟨[], space', ws_nil, hspace', rfl⟩)), ws_nil, ?_,
          .object (by simp) (by simp) hdistinct'⟩
        rw [e, List.tail_cons]; simp [← e']
    · obtain ⟨text, last, hitems, hlast, hs, hgood⟩ := readItems_eq_some (close := 0x7D) (by decide)
        (readMember_eq_some (strict := strict) (ih depth (Nat.lt_succ_self _))) hlist
      refine ⟨_, [], .object (.members hfirst hitems.members hlast), ws_nil, ?_,
        .object (fun m hm => (hgood m hm).1) (fun m hm => (hgood m hm).2) hdistinct'⟩
      rw [e, hs]; simp
  split at h
  · next hb =>
    subst hb
    cases depth with
    | zero => cases h
    | succ depth =>
    obtain ⟨⟨elements, rest'⟩, hlist, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    obtain ⟨space, hspace, e⟩ := skipSpace_eq s
    have hfirst : beginArray ([] ++ (0x5B : Byte) :: space) :=
      (structural_iff 0x5B _ (by decide)).2 ⟨_, _, ws_nil, hspace, rfl⟩
    rw [readList] at hlist
    split at hlist
    · next hclose =>
      cases hlist
      generalize skipSpace s = s' at *
      cases s' with
      | nil => cases hclose
      | cons c s' =>
        cases hclose
        obtain ⟨space', hspace', e'⟩ := skipSpace_eq s'
        refine ⟨_, [], .array (.empty hfirst
          ((structural_iff 0x5D _ (by decide)).2 ⟨[], space', ws_nil, hspace', rfl⟩)), ws_nil, ?_,
          .array (by simp)⟩
        rw [e, List.tail_cons]; simp [← e']
    · obtain ⟨text, last, hitems, hlast, hs, hgood⟩ := readItems_eq_some (close := 0x5D) (by decide)
        (ih depth (Nat.lt_succ_self _)) hlist
      refine ⟨_, [], .array (.elements hfirst hitems.elements hlast), ws_nil, ?_, .array hgood⟩
      rw [e, hs]; simp
  split at h
  · obtain ⟨⟨text, rest'⟩, hnumber, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    obtain ⟨space, hnumber, hspace, hs⟩ := readNumber_eq_some hnumber
    exact ⟨_, space, .number hnumber, hspace, hs, .number⟩
  split at h
  · obtain ⟨space, rfl, hspace, hs⟩ := readLiteral_eq_some h
    exact ⟨_, space, .true, hspace, hs, .true⟩
  split at h
  · obtain ⟨space, rfl, hspace, hs⟩ := readLiteral_eq_some h
    exact ⟨_, space, .false, hspace, hs, .false⟩
  · obtain ⟨space, rfl, hspace, hs⟩ := readLiteral_eq_some h
    exact ⟨_, space, .null, hspace, hs, .null⟩

/-- A list that is not empty does not start with the character that ends it. -/
theorem readList_append {α : Type} {read : Bytes → Option (α × Bytes)} {item : Bytes → α → Prop}
    {good : α → Prop} {close : Nat} (hclose : close < 256) (hcomma : close ≠ 0x2C)
    (hend : NumberEnds [BitVec.ofNat 8 close]) (hspace : isSpace (BitVec.ofNat 8 close) = false)
    (hread : ∀ s, read (BitVec.ofNat 8 close :: s) = none)
    (complete : ∀ {text x rest}, item text x → good x → NumberEnds rest →
      read (skipSpace (text ++ rest)) = some (x, skipSpace rest))
    {text last rest : Bytes} {xs : List α} (h : IsItems item text xs)
    (hlast : (ws ++ char close ++ ws) last) (hgood : ∀ x ∈ xs, good x) :
    readList read (BitVec.ofNat 8 close) (skipSpace (text ++ (last ++ rest))) =
      some (xs, skipSpace rest) := by
  have hitems := readItems_append hclose hcomma hend hspace complete (rest := rest) h hlast hgood
    (Nat.lt_succ_self _)
  rw [readList, ite_eq_right, hitems]
  intro hhead
  generalize skipSpace (text ++ (last ++ rest)) = s at *
  cases s with
  | nil => cases hhead
  | cons b s =>
    cases hhead
    rw [readItems, hread] at hitems
    cases hitems

/-- `readValue` finds every value that it may accept, with the white space after it. -/
theorem readValue_append {depth : Nat} {text rest : Bytes} {tree : Value} (h : IsValue text tree)
    (readable : Readable strict depth tree) (ends : NumberEnds rest) :
    readValue strict depth (skipSpace (text ++ rest)) = some (tree, skipSpace rest) := by
  induction depth using Nat.strongRecOn generalizing text rest tree with
  | ind depth ih =>
  cases h with
  | false =>
    rw [show skipSpace (ascii "false" ++ rest) = ascii "false" ++ rest from
      skipSpace_cons (by decide) _, readValue.eq_def]
    exact readLiteral_append (ascii "false") rest .false
  | null =>
    rw [show skipSpace (ascii "null" ++ rest) = ascii "null" ++ rest from
      skipSpace_cons (by decide) _, readValue.eq_def]
    exact readLiteral_append (ascii "null") rest .null
  | true =>
    rw [show skipSpace (ascii "true" ++ rest) = ascii "true" ++ rest from
      skipSpace_cons (by decide) _, readValue.eq_def]
    exact readLiteral_append (ascii "true") rest .true
  | number h =>
    obtain ⟨b, tail, rfl, hb⟩ := number_head h
    have key : ∀ b : Byte, b = 0x2D ∨ b.isDigit = true →
        isSpace b = false ∧ b ≠ quotationMark ∧ b ≠ 0x7B ∧ b ≠ 0x5B := by decide
    obtain ⟨hspace, h₁, h₂, h₃⟩ := key b hb
    have hread := readNumber_append h ends
    rw [List.cons_append] at hread ⊢
    rw [skipSpace_cons hspace, readValue.eq_def]
    dsimp only
    rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_left hb, hread]
    rfl
  | string h =>
    cases readable with
    | string hreadable =>
    obtain ⟨tail, rfl, hread⟩ := readString_append (rest := rest) h hreadable
    rw [List.cons_append, skipSpace_cons (by decide), readValue.eq_def]
    dsimp only
    rw [ite_eq_left rfl, hread]
    rfl
  | object h =>
    cases readable with
    | @object depth _ hvalues hnames hdistinct =>
    have ih := @ih depth (Nat.lt_succ_self _)
    have open_eq {first more : Bytes} {members : List Member} (hfirst : beginObject first)
        (hlist : readList (readMember strict (readValue strict depth)) 0x7D (skipSpace more) =
          some (members, skipSpace rest))
        (hdistinct : strict = true → (members.map fun member => stringText member.1).Nodup) :
        readValue strict (depth + 1) (skipSpace (first ++ more)) =
          some (.object members, skipSpace rest) := by
      obtain ⟨before, after, hbefore, hafter, rfl⟩ := (structural_iff 0x7B _ (by decide)).1 hfirst
      rw [List.append_assoc, skipSpace_ws hbefore, List.cons_append, skipSpace_cons (by decide),
        readValue.eq_def]
      dsimp only
      rw [ite_eq_right (by decide), ite_eq_left (by rfl), skipSpace_ws hafter, hlist,
        Option.filter_some, ite_eq_left]
      · rfl
      · cases strict with
        | false => rfl
        | true => simpa using hdistinct rfl
    cases h with
    | empty hfirst hlast =>
      rw [List.append_assoc]
      refine open_eq hfirst ?_ hdistinct
      obtain ⟨before, after, hbefore, hafter, rfl⟩ := (structural_iff 0x7D _ (by decide)).1 hlast
      rw [List.append_assoc, skipSpace_ws hbefore, List.cons_append, skipSpace_cons (by decide),
        readList, ite_eq_left (by rfl), List.tail_cons, skipSpace_ws hafter]
    | members hfirst hmembers hlast =>
      rw [List.append_assoc, List.append_assoc]
      refine open_eq hfirst ?_ hdistinct
      exact readList_append (close := 0x7D) (item := IsMember)
        (good := fun member => Readable strict depth member.2 ∧ ReadableString strict member.1)
        (by decide) (by decide) (by rintro _ ⟨⟩; decide) (by decide) (fun _ => rfl)
        (fun h hgood ends => readMember_append (good := Readable strict depth) ih h hgood.1 hgood.2 ends)
        hmembers.items hlast fun m hm => ⟨hvalues m hm, hnames m hm⟩
  | array h =>
    cases readable with
    | @array depth _ hvalues =>
    have ih := @ih depth (Nat.lt_succ_self _)
    have open_eq {first more : Bytes} {elements : List Value} (hfirst : beginArray first)
        (hlist : readList (readValue strict depth) 0x5D (skipSpace more) =
          some (elements, skipSpace rest)) :
        readValue strict (depth + 1) (skipSpace (first ++ more)) =
          some (.array elements, skipSpace rest) := by
      obtain ⟨before, after, hbefore, hafter, rfl⟩ := (structural_iff 0x5B _ (by decide)).1 hfirst
      rw [List.append_assoc, skipSpace_ws hbefore, List.cons_append, skipSpace_cons (by decide),
        readValue.eq_def]
      dsimp only
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by rfl), skipSpace_ws hafter,
        hlist]
      rfl
    cases h with
    | empty hfirst hlast =>
      rw [List.append_assoc]
      refine open_eq hfirst ?_
      obtain ⟨before, after, hbefore, hafter, rfl⟩ := (structural_iff 0x5D _ (by decide)).1 hlast
      rw [List.append_assoc, skipSpace_ws hbefore, List.cons_append, skipSpace_cons (by decide),
        readList, ite_eq_left (by rfl), List.tail_cons, skipSpace_ws hafter]
    | elements hfirst helements hlast =>
      rw [List.append_assoc, List.append_assoc]
      refine open_eq hfirst ?_
      exact readList_append (close := 0x5D) (item := IsValue) (good := Readable strict depth)
        (by decide) (by decide) (by rintro _ ⟨⟩; decide) (by decide)
        (fun s => by rw [readValue.eq_def]; rfl) ih helements.items hlast hvalues

end value

/-! ## Whole texts -/

theorem readText_eq_some {strict : Bool} {depth : Nat} {text : Bytes} {tree : Value} :
    readText strict depth text = some tree ↔ IsText text tree ∧ Readable strict depth tree := by
  constructor
  · intro h
    rw [readText] at h
    split at h
    · next tree' hvalue =>
      cases h
      obtain ⟨value, space, hvalue, hspace, hs, hreadable⟩ := readValue_eq_some hvalue
      obtain ⟨space', hspace', e⟩ := skipSpace_eq text
      rw [e, hs, List.append_nil, ← List.append_assoc]
      exact ⟨.mk hspace' hvalue hspace, hreadable⟩
    · cases h
  · rintro ⟨⟨hbefore, hvalue, hafter⟩, hreadable⟩
    have ends {space : Bytes} (h : ws space) : NumberEnds space := by
      intro b hb
      exact ws_ends (b := 0x20) (rest := []) h (by rintro _ ⟨⟩; decide) b
        (by rw [List.head?_append, hb]; rfl)
    have hspace {space : Bytes} (h : ws space) : skipSpace space = [] := by
      simpa [skipSpace] using skipSpace_ws h []
    rw [readText, List.append_assoc, skipSpace_ws hbefore,
      readValue_append hvalue hreadable (ends hafter), hspace hafter]

mutual

/-- Some limit of the depth is enough for a value. -/
theorem exists_readable : (tree : Value) → ∃ depth, ∀ more, Readable false (depth + more) tree
  | .false => ⟨0, fun _ => .false⟩
  | .null => ⟨0, fun _ => .null⟩
  | .true => ⟨0, fun _ => .true⟩
  | .number _ => ⟨0, fun _ => .number⟩
  | .string _ => ⟨0, fun _ => .string nofun⟩
  | .array elements =>
    let ⟨depth, h⟩ := exists_readable_elements elements
    ⟨depth + 1, fun more => by rw [Nat.add_right_comm]; exact .array (h more)⟩
  | .object members =>
    let ⟨depth, h⟩ := exists_readable_members members
    ⟨depth + 1, fun more => by
      rw [Nat.add_right_comm]; exact .object (h more) (fun _ _ => nofun) nofun⟩

theorem exists_readable_elements : (elements : List Value) →
    ∃ depth, ∀ more, ∀ element ∈ elements, Readable false (depth + more) element
  | [] => ⟨0, by simp⟩
  | element :: rest =>
    let ⟨depth, h⟩ := exists_readable element
    let ⟨depth', h'⟩ := exists_readable_elements rest
    ⟨depth + depth', fun more => by
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · rw [Nat.add_assoc]; exact h _
      · rw [Nat.add_comm depth, Nat.add_assoc]; exact h' _ e he⟩

theorem exists_readable_members : (members : List Member) →
    ∃ depth, ∀ more, ∀ member ∈ members, Readable false (depth + more) member.2
  | [] => ⟨0, by simp⟩
  | (_, value) :: rest =>
    let ⟨depth, h⟩ := exists_readable value
    let ⟨depth', h'⟩ := exists_readable_members rest
    ⟨depth + depth', fun more => by
      intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · rw [Nat.add_assoc]; exact h _
      · rw [Nat.add_comm depth, Nat.add_assoc]; exact h' _ m hm⟩

end

/-- A JSON text has one syntax tree. -/
theorem isText_unique {text : Bytes} {tree tree' : Value} (h : IsText text tree)
    (h' : IsText text tree') : tree = tree' := by
  obtain ⟨depth, hdepth⟩ := exists_readable tree
  obtain ⟨depth', hdepth'⟩ := exists_readable tree'
  have h₁ := readText_eq_some.2 ⟨h, hdepth depth'⟩
  have h₂ := readText_eq_some.2 ⟨h', Nat.add_comm _ _ ▸ hdepth' depth⟩
  exact Option.some.inj (h₁.symm.trans h₂)

end Rfc8259

/-! ## The theorems -/

/-- `Json.parse` accepts exactly the texts of RFC 8259 that are `Json.Supported`, and its result is
what they stand for. -/
theorem Json.parse_eq_some {depth : Nat} {text : Bytes} {json : Json} :
    Json.parse depth text = some json ↔ Json.IsText depth text json := by
  simp only [Json.parse, Option.map_eq_some_iff, Rfc8259.readText_eq_some, Rfc8259.readable_true,
    Json.IsText, and_assoc]

/-- A text stands for one value, whatever the limit of the reader is. -/
theorem Json.IsText.unique {depth depth' : Nat} {text : Bytes} {json json' : Json}
    (h : Json.IsText depth text json) (h' : Json.IsText depth' text json') : json = json' := by
  obtain ⟨tree, htree, -, rfl⟩ := h
  obtain ⟨tree', htree', -, rfl⟩ := h'
  rw [Rfc8259.isText_unique htree htree']

end Wandler
