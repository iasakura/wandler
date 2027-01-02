/-
A page has one reading: if the bytes `text` are a page with the elements `a`, and also one with the elements `b`, then
`a = b` (`IsDocument.unique`).
-/
module

public import Wandler.Html.Whatwg

@[expose] public section

set_option maxRecDepth 100000

namespace Wandler.Html

/-! ## Bytes of a text -/

/-- The byte of a text at the start of `s`, and what follows it. -/
def readByte (s : Bytes) : Option (Byte × Bytes) :=
  match s with
  | [] => none
  | byte :: rest =>
    if byte = 0x26 then
      references.findSome? fun (written, stands) => if written <+: s then some (stands, s.drop written.length) else none
    else if byte = 0x3C ∨ byte = 0x22 then none
    else some (byte, rest)

theorem readByte_of {written rest : Bytes} {byte : Byte} (isByte : IsByte written byte) :
    readByte (written ++ rest) = some (byte, rest) := by
  cases isByte with
  | plain notControl noMark =>
    have marks : byte ≠ 0x26 ∧ byte ≠ 0x3C ∧ byte ≠ 0x22 := by
      refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact noMark (by decide))
    rw [List.singleton_append, readByte]
    simp only [marks, or_self, ↓reduceIte]
  | reference isReference =>
    simp only [references, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at isReference
    rcases isReference with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [ascii, readByte, references]

/-- Where a text ends: no byte of a text begins with this. -/
abbrev Ends (rest : Bytes) : Prop := readByte rest = none

theorem IsText.unique {s s' rest rest' text text' : Bytes} (is : IsText s text) (is' : IsText s' text')
    (ends : Ends rest) (ends' : Ends rest') (same : s ++ rest = s' ++ rest') : text = text' ∧ rest = rest' := by
  induction is generalizing s' text' with
  | nothing =>
    cases is' with
    | nothing => exact ⟨rfl, same⟩
    | more isByte isRest =>
      rw [List.nil_append, List.append_assoc] at same
      rw [same, Ends, readByte_of isByte] at ends; cases ends
  | @more written more byte text isByte isRest ih =>
    cases is' with
    | nothing =>
      rw [List.nil_append, List.append_assoc] at same
      rw [← same, Ends, readByte_of isByte] at ends'; cases ends'
    | more isByte' isRest' =>
      rw [List.append_assoc, List.append_assoc] at same
      have read := readByte_of (rest := more ++ rest) isByte
      rw [same, readByte_of isByte'] at read
      simp only [Option.some.injEq, Prod.mk.injEq] at read
      obtain ⟨rfl, tails⟩ := ih isRest' read.2.symm
      exact ⟨by rw [read.1], tails⟩

/-! ## Names -/

theorem ascii_marks : ascii " " = [0x20] ∧ ascii "=\"" = [0x3D, 0x22] ∧ ascii "\"" = [0x22] ∧ ascii "<" = [0x3C] ∧
    ascii ">" = [0x3E] ∧ ascii "</" = [0x3C, 0x2F] ∧ ascii "\n" = [0x0A] := by decide +kernel

/-- A byte of the name of an element or of an attribute. -/
def IsNameByte (byte : Byte) : Prop := Byte.isAlpha byte = true ∨ Byte.isDigit byte = true ∨ byte = 0x2D

instance (byte : Byte) : Decidable (IsNameByte byte) := by unfold IsNameByte; infer_instance

theorem attribute_name {attr : Attribute} (isAllowed : attr.Allowed) : ∀ byte ∈ attr.name, IsNameByte byte := by
  have plain : ∀ name ∈ plainAttributes, ∀ byte ∈ name, IsNameByte byte := by decide +kernel
  have url : ∀ name ∈ urlAttributes, ∀ byte ∈ name, IsNameByte byte := by decide +kernel
  rcases isAllowed with isPlain | ⟨isUrl, -⟩
  · exact plain _ isPlain
  · exact url _ isUrl

/-- The names of the elements that a page may have. -/
abbrev IsElement (name : Bytes) : Prop :=
  name ∈ voidElements ∨ name ∈ normalElements ∨ name = ascii "title" ∨ name = ascii "textarea"

/-- A name begins with a letter. -/
theorem element_name {name : Bytes} (isElement : IsElement name) :
    (∃ first more, name = first :: more ∧ first ≠ 0x2F ∧ first ≠ 0x21) ∧ ∀ byte ∈ name, IsNameByte byte := by
  have all : ∀ name ∈ voidElements ++ normalElements ++ [ascii "title", ascii "textarea"],
      (∃ first ∈ name.head?, first ≠ 0x2F ∧ first ≠ 0x21) ∧ ∀ byte ∈ name, IsNameByte byte := by
    decide +kernel
  have := all name (by simpa [or_assoc] using isElement)
  cases name with
  | nil => simp at this
  | cons first more => exact ⟨⟨first, more, rfl, by simpa using this.1⟩, this.2⟩

/-- A name ends where the first byte is that is not one of a name. -/
theorem name_unique {name name' rest rest' : Bytes} {stop stop' : Byte} (isName : ∀ byte ∈ name, IsNameByte byte)
    (isName' : ∀ byte ∈ name', IsNameByte byte) (isStop : ¬ IsNameByte stop) (isStop' : ¬ IsNameByte stop')
    (same : name ++ stop :: rest = name' ++ stop' :: rest') : name = name' ∧ stop :: rest = stop' :: rest' := by
  induction name generalizing name' with
  | nil =>
    cases name' with
    | nil => exact ⟨rfl, same⟩
    | cons first more => cases same; exact absurd (isName' _ List.mem_cons_self) isStop
  | cons first more ih =>
    cases name' with
    | nil => cases same; exact absurd (isName _ List.mem_cons_self) isStop'
    | cons first' more' =>
      rw [List.cons_append, List.cons_append] at same
      have tails := List.cons.inj same
      have := ih (fun byte mem => isName byte (List.mem_cons_of_mem _ mem))
        (fun byte mem => isName' byte (List.mem_cons_of_mem _ mem)) tails.2
      exact ⟨by rw [tails.1, this.1], this.2⟩

/-! ## Tags -/

theorem IsAttributes.unique {s s' rest rest' : Bytes} {attributes attributes' : List Attribute}
    (are : IsAttributes s attributes) (are' : IsAttributes s' attributes')
    (same : s ++ 0x3E :: rest = s' ++ 0x3E :: rest') : attributes = attributes' ∧ rest = rest' := by
  induction are generalizing s' attributes' with
  | nothing =>
    cases are' with
    | nothing => exact ⟨rfl, (List.cons.inj same).2⟩
    | more => simp [ascii] at same
  | @more value more attr attributes isAllowed isValue isRest ih =>
    cases are' with
    | nothing => simp [ascii] at same
    | @more value' more' attr' attributes' isAllowed' isValue' isRest' =>
      simp only [ascii_marks, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq, true_and] at same
      obtain ⟨names, same⟩ := name_unique (attribute_name isAllowed) (attribute_name isAllowed') (by decide) (by decide) same
      obtain ⟨values, same⟩ := isValue.unique isValue' rfl rfl (List.cons.inj (List.cons.inj same).2).2
      obtain ⟨rfl, rfl⟩ := ih isRest' (List.cons.inj same).2
      cases attr; cases attr'
      cases names; cases values
      exact ⟨rfl, rfl⟩

/-- After the name of an element there is a blank or `>`. -/
theorem IsAttributes.stop {s : Bytes} {attributes : List Attribute} (are : IsAttributes s attributes) (rest : Bytes) :
    ∃ stop more, s ++ 0x3E :: rest = stop :: more ∧ ¬ IsNameByte stop := by
  cases are with
  | nothing => exact ⟨_, _, rfl, by decide⟩
  | more => exact ⟨0x20, _, by simp only [List.append_assoc]; rfl, by decide⟩

theorem IsStartTag.unique {name name' tag tag' rest rest' : Bytes} {attributes attributes' : List Attribute}
    (isTag : IsStartTag name tag attributes) (isTag' : IsStartTag name' tag' attributes') (isElement : IsElement name)
    (isElement' : IsElement name') (same : tag ++ rest = tag' ++ rest') :
    name = name' ∧ attributes = attributes' ∧ rest = rest' := by
  cases isTag with | @mk written _ are _ =>
  cases isTag' with | @mk written' _ are' _ =>
  simp only [ascii_marks, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq, true_and] at same
  obtain ⟨stop, more, begins, isStop⟩ := are.stop rest
  obtain ⟨stop', more', begins', isStop'⟩ := are'.stop rest'
  rw [begins, begins'] at same
  obtain ⟨names, same⟩ := name_unique (element_name isElement).2 (element_name isElement').2 isStop isStop' same
  rw [← begins, ← begins'] at same
  exact ⟨names, are.unique are' same⟩

/-- What begins with a start tag begins with `<` and a letter. -/
theorem IsStartTag.begins {name tag : Bytes} {attributes : List Attribute} (isTag : IsStartTag name tag attributes)
    (isElement : IsElement name) (rest : Bytes) :
    ∃ first more, tag ++ rest = 0x3C :: first :: more ∧ first ≠ 0x2F ∧ first ≠ 0x21 := by
  cases isTag with | mk are _ =>
  obtain ⟨⟨first, more, rfl, isFirst⟩, -⟩ := element_name isElement
  exact ⟨first, _, by simp only [List.append_assoc]; rfl, isFirst⟩

/-! ## Contents -/

/-- Where the content of an element ends: at an end tag, or at the end of the page. -/
def Closes (rest : Bytes) : Prop := rest = [] ∨ ∃ more, rest = 0x3C :: 0x2F :: more

theorem Closes.ends {rest : Bytes} (closes : Closes rest) : Ends rest := by
  rcases closes with rfl | ⟨more, rfl⟩ <;> rfl

theorem closes_endTag (name rest : Bytes) : Closes (endTag name ++ rest) :=
  .inr ⟨_, by simp only [endTag, List.append_assoc]; rfl⟩

theorem IsStartTag.no_byte {name tag rest : Bytes} {attributes : List Attribute} (isTag : IsStartTag name tag attributes)
    (isElement : IsElement name) : readByte (tag ++ rest) = none := by
  obtain ⟨_, _, begins, -⟩ := isTag.begins isElement rest
  rw [begins]; rfl

theorem IsStartTag.not_closes {name tag rest : Bytes} {attributes : List Attribute}
    (isTag : IsStartTag name tag attributes) (isElement : IsElement name) : ¬ Closes (tag ++ rest) := by
  obtain ⟨_, _, begins, noSlash, -⟩ := isTag.begins isElement rest
  rw [begins]
  rintro (empty | ⟨_, same⟩)
  · cases empty
  · cases same; exact noSlash rfl

theorem names_differ : (∀ name ∈ voidElements, name ∉ normalElements ∧ name ≠ ascii "title" ∧ name ≠ ascii "textarea") ∧
    (∀ name ∈ normalElements, name ≠ ascii "title" ∧ name ≠ ascii "textarea") ∧ ascii "title" ≠ ascii "textarea" := by
  decide +kernel

theorem map_byte_injective {text text' : Bytes} (same : text.map Node.byte = text'.map Node.byte) : text = text' :=
  List.map_inj_right (fun _ _ h => Node.byte.inj h) |>.1 same

/-- An element that is written, as far as its start tag and its kind go. -/
theorem IsContent.element_or {s : Bytes} {content : Content} (is : IsContent s content) :
    (s = [] ∧ content = []) ∨
    (∃ written rest byte more, s = written ++ rest ∧ content = .byte byte :: more ∧ IsByte written byte) ∨
    (∃ name tag attributes rest, s = tag ++ rest ∧ IsStartTag name tag attributes ∧ IsElement name) := by
  cases is with
  | nothing => exact .inl ⟨rfl, rfl⟩
  | byte isByte isRest => exact .inr (.inl ⟨_, _, _, _, rfl, rfl, isByte⟩)
  | void isVoid isTag => exact .inr (.inr ⟨_, _, _, _, rfl, isTag, .inl isVoid⟩)
  | normal isNormal isTag =>
    exact .inr (.inr ⟨_, _, _, _, (List.append_assoc ..).trans (List.append_assoc ..), isTag, .inr (.inl isNormal)⟩)
  | title isTag =>
    exact .inr (.inr ⟨_, _, _, _, (List.append_assoc ..).trans (List.append_assoc ..), isTag, .inr (.inr (.inl rfl))⟩)
  | textarea isTag =>
    exact .inr (.inr ⟨_, _, _, _, ((List.append_assoc ..).trans (List.append_assoc ..)).trans (List.append_assoc ..), isTag, .inr (.inr (.inr rfl))⟩)

theorem IsContent.unique {s s' rest rest' : Bytes} {content content' : Content} (is : IsContent s content)
    (is' : IsContent s' content') (closes : Closes rest) (closes' : Closes rest') (same : s ++ rest = s' ++ rest') :
    content = content' ∧ rest = rest' := by
  induction is generalizing s' content' rest rest' with
  | nothing =>
    rw [List.nil_append] at same
    rcases is'.element_or with ⟨rfl, rfl⟩ | ⟨_, _, _, _, rfl, -, isByte⟩ | ⟨_, _, _, _, rfl, isTag, isElement⟩
    · exact ⟨rfl, same⟩
    · have := closes.ends
      rw [same, List.append_assoc, Ends, readByte_of isByte] at this; cases this
    · rw [same, List.append_assoc] at closes
      exact absurd closes (isTag.not_closes isElement)
  | @byte written more byte content isByte isRest ih =>
    rw [List.append_assoc] at same
    have read := readByte_of (rest := more ++ rest) isByte
    rw [same] at read
    cases is' with
    | nothing => rw [List.nil_append, closes'.ends] at read; cases read
    | byte isByte' isRest' =>
      rw [List.append_assoc, readByte_of isByte'] at read
      simp only [Option.some.injEq, Prod.mk.injEq] at read
      have := ih isRest' closes closes' read.2.symm
      exact ⟨by rw [read.1, this.1], this.2⟩
    | void isVoid isTag => rw [List.append_assoc, isTag.no_byte (.inl isVoid)] at read; cases read
    | normal isNormal isTag =>
      simp only [List.append_assoc] at read; rw [isTag.no_byte (.inr (.inl isNormal))] at read; cases read
    | title isTag =>
      simp only [List.append_assoc] at read; rw [isTag.no_byte (.inr (.inr (.inl rfl)))] at read; cases read
    | textarea isTag =>
      simp only [List.append_assoc] at read; rw [isTag.no_byte (.inr (.inr (.inr rfl)))] at read; cases read
  | void isVoid isTag isRest ih =>
    have differ := names_differ.1 _ isVoid
    simp only [List.append_assoc] at same
    cases is' with
    | nothing =>
      rw [List.nil_append] at same; rw [← same] at closes'
      exact absurd closes' (isTag.not_closes (.inl isVoid))
    | byte isByte' =>
      have read := congrArg readByte same
      rw [isTag.no_byte (.inl isVoid), List.append_assoc, readByte_of isByte'] at read; cases read
    | void isVoid' isTag' isRest' =>
      simp only [List.append_assoc] at same
      obtain ⟨rfl, rfl, tails⟩ := isTag.unique isTag' (.inl isVoid) (.inl isVoid') same
      obtain ⟨rfl, ends⟩ := ih isRest' closes closes' tails
      exact ⟨rfl, ends⟩
    | normal isNormal' isTag' =>
      simp only [List.append_assoc] at same
      obtain ⟨rfl, -⟩ := isTag.unique isTag' (.inl isVoid) (.inr (.inl isNormal')) same
      exact absurd isNormal' differ.1
    | title isTag' =>
      simp only [List.append_assoc] at same
      exact absurd (isTag.unique isTag' (.inl isVoid) (.inr (.inr (.inl rfl))) same).1 differ.2.1
    | textarea isTag' =>
      simp only [List.append_assoc] at same
      exact absurd (isTag.unique isTag' (.inl isVoid) (.inr (.inr (.inr rfl))) same).1 differ.2.2
  | normal isNormal isTag isInside isRest ihInside ih =>
    have differ := names_differ.2.1 _ isNormal
    simp only [List.append_assoc] at same
    cases is' with
    | nothing =>
      rw [List.nil_append] at same; rw [← same] at closes'
      exact absurd closes' (isTag.not_closes (.inr (.inl isNormal)))
    | byte isByte' =>
      have read := congrArg readByte same
      rw [isTag.no_byte (.inr (.inl isNormal)), List.append_assoc, readByte_of isByte'] at read; cases read
    | void isVoid' isTag' =>
      simp only [List.append_assoc] at same
      obtain ⟨rfl, -⟩ := isTag.unique isTag' (.inr (.inl isNormal)) (.inl isVoid') same
      exact absurd isNormal (names_differ.1 _ isVoid').1
    | normal isNormal' isTag' isInside' isRest' =>
      simp only [List.append_assoc] at same
      obtain ⟨rfl, rfl, tails⟩ := isTag.unique isTag' (.inr (.inl isNormal)) (.inr (.inl isNormal')) same
      obtain ⟨rfl, tails⟩ := ihInside isInside' (closes_endTag _ _) (closes_endTag _ _) tails
      obtain ⟨rfl, ends⟩ := ih isRest' closes closes' (List.append_cancel_left tails)
      exact ⟨rfl, ends⟩
    | title isTag' =>
      simp only [List.append_assoc] at same
      exact absurd (isTag.unique isTag' (.inr (.inl isNormal)) (.inr (.inr (.inl rfl))) same).1 differ.1
    | textarea isTag' =>
      simp only [List.append_assoc] at same
      exact absurd (isTag.unique isTag' (.inr (.inl isNormal)) (.inr (.inr (.inr rfl))) same).1 differ.2
  | title isTag isInside isRest ih =>
    simp only [List.append_assoc] at same
    cases is' with
    | nothing =>
      rw [List.nil_append] at same; rw [← same] at closes'
      exact absurd closes' (isTag.not_closes (.inr (.inr (.inl rfl))))
    | byte isByte' =>
      have read := congrArg readByte same
      rw [isTag.no_byte (.inr (.inr (.inl rfl))), List.append_assoc, readByte_of isByte'] at read; cases read
    | void isVoid' isTag' =>
      simp only [List.append_assoc] at same
      exact absurd (isTag.unique isTag' (.inr (.inr (.inl rfl))) (.inl isVoid') same).1.symm (names_differ.1 _ isVoid').2.1
    | normal isNormal' isTag' =>
      simp only [List.append_assoc] at same
      exact absurd (isTag.unique isTag' (.inr (.inr (.inl rfl))) (.inr (.inl isNormal')) same).1.symm
        (names_differ.2.1 _ isNormal').1
    | title isTag' isInside' isRest' =>
      simp only [List.append_assoc] at same
      obtain ⟨-, rfl, tails⟩ := isTag.unique isTag' (.inr (.inr (.inl rfl))) (.inr (.inr (.inl rfl))) same
      obtain ⟨rfl, tails⟩ := isInside.unique isInside' (closes_endTag _ _).ends (closes_endTag _ _).ends tails
      obtain ⟨rfl, ends⟩ := ih isRest' closes closes' (List.append_cancel_left tails)
      exact ⟨rfl, ends⟩
    | textarea isTag' =>
      simp only [List.append_assoc] at same
      exact absurd (isTag.unique isTag' (.inr (.inr (.inl rfl))) (.inr (.inr (.inr rfl))) same).1 names_differ.2.2
  | textarea isTag isInside isRest ih =>
    simp only [List.append_assoc] at same
    cases is' with
    | nothing =>
      rw [List.nil_append] at same; rw [← same] at closes'
      exact absurd closes' (isTag.not_closes (.inr (.inr (.inr rfl))))
    | byte isByte' =>
      have read := congrArg readByte same
      rw [isTag.no_byte (.inr (.inr (.inr rfl))), List.append_assoc, readByte_of isByte'] at read; cases read
    | void isVoid' isTag' =>
      simp only [List.append_assoc] at same
      exact absurd (isTag.unique isTag' (.inr (.inr (.inr rfl))) (.inl isVoid') same).1.symm (names_differ.1 _ isVoid').2.2
    | normal isNormal' isTag' =>
      simp only [List.append_assoc] at same
      exact absurd (isTag.unique isTag' (.inr (.inr (.inr rfl))) (.inr (.inl isNormal')) same).1.symm
        (names_differ.2.1 _ isNormal').2
    | title isTag' =>
      simp only [List.append_assoc] at same
      exact absurd (isTag.unique isTag' (.inr (.inr (.inr rfl))) (.inr (.inr (.inl rfl))) same).1.symm names_differ.2.2
    | textarea isTag' isInside' isRest' =>
      simp only [List.append_assoc] at same
      obtain ⟨-, rfl, tails⟩ := isTag.unique isTag' (.inr (.inr (.inr rfl))) (.inr (.inr (.inr rfl))) same
      obtain ⟨rfl, tails⟩ := isInside.unique isInside' (closes_endTag _ _).ends (closes_endTag _ _).ends
        (List.append_cancel_left tails)
      obtain ⟨rfl, ends⟩ := ih isRest' closes closes' (List.append_cancel_left tails)
      exact ⟨rfl, ends⟩

/-- A page has one reading. -/
theorem IsDocument.unique {text : Bytes} {root root' : Node} (is : IsDocument text root) (is' : IsDocument text root') :
    root = root' := by
  generalize same : text = text' at is'
  cases is with | mk isContent =>
  cases is' with | mk isContent' =>
  have := (isContent.unique isContent' (.inl rfl) (.inl rfl)
    (by rw [List.append_nil, List.append_nil]; exact List.append_cancel_left same)).1
  exact (List.cons.inj this).1

end Wandler.Html
