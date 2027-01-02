/-
What Wandler writes for a JSON value (`Json.encode`) is a JSON text that stands for it.

To review it, read `Json.WellFormed` and the statements of

* `Json.encode_isText`: the text stands for the value;
* `Json.parse_encode`: a reader gets the same value, for the values that have a text at all, and
  only for these;
* `Json.encode_grammar`: the text follows the grammar for the other values too, if their numbers are
  numbers;
* `Json.int?_int` and `Json.int_wellFormed`: an integer is written as a number, and read as the
same.
-/
module

public import Wandler.Http.Render
public import Wandler.Json.Agree
public import Wandler.Json.Encode

@[expose] public section

set_option maxRecDepth 100000

namespace Wandler

open Rfc3629

/-- There is a text that stands for `json`, where arrays and objects are nested at most `depth`
deep: its strings are in UTF-8, its numbers are numbers of JSON, and no object has a name twice. -/
inductive Json.WellFormed : (depth : Nat) → (json : Json) → Prop
  | null {depth : Nat} : WellFormed depth .null
  | bool {depth : Nat} {b : Bool} : WellFormed depth (.bool b)
  | number {depth : Nat} {text : Bytes} : Rfc8259.number text → WellFormed depth (.number text)
  | string {depth : Nat} {text : Bytes} : IsUtf8 text → WellFormed depth (.string text)
  | array {depth : Nat} {elements : List Json} :
      (∀ element ∈ elements, WellFormed depth element) →
      WellFormed (depth + 1) (.array elements)
  | object {depth : Nat} {members : List (Bytes × Json)} :
      (∀ member ∈ members, WellFormed depth member.2) →
      (∀ member ∈ members, IsUtf8 member.1) →
      (members.map fun member => member.1).Nodup →
      WellFormed (depth + 1) (.object members)

/-- `P` holds of every number in `json`. -/
inductive Json.Numbers (P : Bytes → Prop) : Json → Prop
  | null : Numbers P .null
  | bool {b : Bool} : Numbers P (.bool b)
  | number {text : Bytes} : P text → Numbers P (.number text)
  | string {text : Bytes} : Numbers P (.string text)
  | array {elements : List Json} :
      (∀ element ∈ elements, Numbers P element) → Numbers P (.array elements)
  | object {members : List (Bytes × Json)} :
      (∀ member ∈ members, Numbers P member.2) → Numbers P (.object members)

namespace Rfc8259

/-! ## Strings -/

/-- How `Json.encode` writes a character. -/
def charOf (character : Nat) : Char :=
  if character = 0x22 ∨ character = 0x5C ∨ character = 0x0A ∨ character = 0x0D ∨ character = 0x09 then
    .escaped character
  else if character < 0x20 then .unicode character
  else .unescaped character

theorem escapeFrom_left (octets rest : Bytes) :
    Json.escapeFrom octets.length (octets ++ rest) = octets ++ Json.escapeFrom 0 rest := by
  induction octets with
  | nil => rfl
  | cons b octets ih =>
    rw [List.length_cons, List.cons_append, Json.escapeFrom, ih]; rfl

theorem escapeFrom_invalid {b : Byte} {rest : Bytes} (h : characterSize (b :: rest) = 0) :
    Json.escapeFrom 0 (b :: rest) = ascii "\\ufffd" ++ Json.escapeFrom 0 rest := by
  rw [Json.escapeFrom, h]

/-- How a character that is one octet is written. -/
theorem escapeOctet_isChar : ∀ b : Byte, b.toNat < 0x80 →
    Json.escapeOctet b = match charOf b.toNat with
      | .escaped _ => [escape, (if b = 0x22 ∨ b = 0x5C then b else if b = 0x0A then 0x6E
          else if b = 0x0D then 0x72 else 0x74)]
      | .unicode _ => escape :: 0x75 :: [0x30, 0x30, Json.hexDigitOf (b.toNat / 16),
          Json.hexDigitOf (b.toNat % 16)]
      | .unescaped _ => [b] := by
  decide +kernel

theorem escapes_charOf : ∀ b : Byte,
    b.toNat = 0x22 ∨ b.toNat = 0x5C ∨ b.toNat = 0x0A ∨ b.toNat = 0x0D ∨ b.toNat = 0x09 →
    ((if b = 0x22 ∨ b = 0x5C then b else if b = 0x0A then 0x6E
          else if b = 0x0D then 0x72 else 0x74 : Byte), b.toNat) ∈ escapes := by
  decide +kernel

theorem hex_control : ∀ b : Byte, b.toNat < 0x20 →
    ([0x30, 0x30, Json.hexDigitOf (b.toNat / 16), Json.hexDigitOf (b.toNat % 16)] : Bytes).all
      Byte.isHex = true ∧
    hexadecimal [0x30, 0x30, Json.hexDigitOf (b.toNat / 16), Json.hexDigitOf (b.toNat % 16)] =
      b.toNat := by
  decide +kernel

theorem escapeOctet_large : ∀ b : Byte, 0x80 ≤ b.toNat → Json.escapeOctet b = [b] := by
  decide +kernel

/-- What is written for a character is a `char`. -/
theorem escapeFrom_utf8 {character : Nat} (h : IsCharacter character) (rest : Bytes) :
    ∃ text, IsChar text (charOf character) ∧
      Json.escapeFrom 0 (utf8 character ++ rest) = text ++ Json.escapeFrom 0 rest := by
  have hsize := characterSize_utf8 h rest
  obtain ⟨b, tail, hb, hvalue⟩ := utf8_head h
  have hunfold : Json.escapeFrom 0 (utf8 character ++ rest) =
      Json.escapeOctet b ++ (tail ++ Json.escapeFrom 0 rest) := by
    rw [hb, List.cons_append] at hsize ⊢
    rw [Json.escapeFrom, hsize, List.length_cons]
    dsimp only
    rw [escapeFrom_left]
  rw [hunfold]
  rcases hvalue with ⟨hsmall, hvalue⟩ | ⟨hlarge, hvalue⟩
  · have htail : tail = [] := by
      have : (utf8 character).length = 1 := by rw [utf8, ite_eq_left (by omega)]; rfl
      rw [hb] at this
      simpa using this
    subst htail
    subst hvalue
    have hoctet := escapeOctet_isChar b hsmall
    refine ⟨Json.escapeOctet b, ?_, by rw [List.nil_append]⟩
    rw [hoctet]
    cases hchar : charOf b.toNat with
    | escaped c =>
      obtain ⟨hc, hescape⟩ : c = b.toNat ∧ (b.toNat = 0x22 ∨ b.toNat = 0x5C ∨ b.toNat = 0x0A ∨
          b.toNat = 0x0D ∨ b.toNat = 0x09) := by
        unfold charOf at hchar
        split at hchar
        · cases hchar; exact ⟨rfl, ‹_›⟩
        · split at hchar <;> cases hchar
      subst hc
      exact .escaped (escapes_charOf b hescape)
    | unicode n =>
      obtain ⟨hn, hcontrol⟩ : n = b.toNat ∧ b.toNat < 0x20 := by
        unfold charOf at hchar
        split at hchar
        · cases hchar
        · split at hchar <;> cases hchar
          exact ⟨rfl, ‹_›⟩
      obtain ⟨hex, value⟩ := hex_control b hcontrol
      have := IsChar.unicode ((Rule.times_byte hexdig_iff 4 _).2 ⟨rfl, hex⟩)
      rw [value] at this
      subst hn
      exact this
    | unescaped c =>
      obtain ⟨hc, hplain⟩ : c = b.toNat ∧ (0x20 ≤ b.toNat ∧ b.toNat ≠ 0x22 ∧ b.toNat ≠ 0x5C) := by
        unfold charOf at hchar
        split at hchar
        · cases hchar
        · split at hchar <;> cases hchar
          exact ⟨rfl, by omega⟩
      subst hc
      rw [show ([b] : Bytes) = utf8 b.toNat from hb.symm]
      exact .unescaped ((unescaped_iff h).2 hplain) h
  · refine ⟨utf8 character, ?_, by rw [escapeOctet_large b hvalue, hb]; rfl⟩
    have hchar : charOf character = .unescaped character := by
      rw [charOf, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hchar]
    exact .unescaped ((unescaped_iff h).2 (by omega)) h

theorem characters_cons_charOf {character : Nat} (h : IsCharacter character) (rest : List Char) :
    characters (charOf character :: rest) = (characters rest).map (character :: ·) := by
  unfold charOf
  split
  · rw [characters]
  split
  · next hsmall =>
    have hhigh : ¬ IsHighSurrogate character := by unfold IsHighSurrogate; omega
    cases rest with
    | nil => simp [characters, h]
    | cons char rest =>
      cases char <;> simp [characters, h, hhigh]
  · rw [characters]

/-- What is written for a string in UTF-8 stands for it. -/
theorem quote_isString {text : Bytes} (h : IsUtf8 text) :
    ∃ chars, IsString (Json.quote text) chars ∧ characters chars ≠ none ∧ stringText chars = text := by
  obtain ⟨cs, hcs, rfl⟩ := h
  have key : ∃ chars, IsChars (Json.escapeFrom 0 (cs.flatMap utf8)) chars ∧
      characters chars = some cs := by
    induction cs with
    | nil => exact ⟨[], .nil, rfl⟩
    | cons c cs ih =>
      obtain ⟨chars, hchars, hcharacters⟩ := ih fun c hc => hcs c (by simp [hc])
      obtain ⟨text, hchar, e⟩ := escapeFrom_utf8 (hcs c (by simp)) (cs.flatMap utf8)
      refine ⟨charOf c :: chars, ?_, ?_⟩
      · rw [List.flatMap_cons, e]; exact .cons hchar hchars
      · rw [characters_cons_charOf (hcs c (by simp)), hcharacters]; rfl
  obtain ⟨chars, hchars, hcharacters⟩ := key
  exact ⟨chars, .mk hchars, by simp [hcharacters], by rw [stringText, hcharacters]; rfl⟩

/-- What is written for any string is a string. -/
theorem quote_grammar (text : Bytes) : ∃ chars, IsString (Json.quote text) chars := by
  have key : ∀ (n : Nat) (text : Bytes), text.length ≤ n →
      ∃ chars, IsChars (Json.escapeFrom 0 text) chars := by
    intro n
    induction n with
    | zero => intro text h; cases text with
      | nil => exact ⟨[], .nil⟩
      | cons => cases h
    | succ n ih =>
      intro text h
      cases text with
      | nil => exact ⟨[], .nil⟩
      | cons b rest =>
      by_cases hsize : characterSize (b :: rest) = 0
      · obtain ⟨chars, hchars⟩ := ih rest (by simpa using h)
        refine ⟨.unicode 0xFFFD :: chars, ?_⟩
        rw [escapeFrom_invalid hsize]
        exact .cons (.unicode (digits := ascii "fffd")
          ((Rule.times_byte hexdig_iff 4 _).2 ⟨rfl, by decide⟩)) hchars
      · obtain ⟨hcharacter, hutf8, hlength⟩ := utf8_characterNumber hsize
        obtain ⟨chars, hchars⟩ := ih ((b :: rest).drop (characterSize (b :: rest))) (by
          simp only [List.length_drop, List.length_cons] at h ⊢; omega)
        obtain ⟨text, hchar, e⟩ := escapeFrom_utf8 hcharacter
          ((b :: rest).drop (characterSize (b :: rest)))
        rw [hutf8, List.take_append_drop] at e
        exact ⟨_, e ▸ IsChars.cons hchar hchars⟩
  obtain ⟨chars, hchars⟩ := key _ text (Nat.le_refl _)
  exact ⟨chars, .mk hchars⟩

/-! ## Values -/

theorem bracket (n : Nat) (h : n < 256) : (ws ++ char n ++ ws) [BitVec.ofNat 8 n] :=
  (structural_iff n _ h).2 ⟨[], [], ws_nil, ws_nil, rfl⟩

/-- `All₂ P xs ys`: the lists have the same length, and `P` holds of the items at the same place. -/
inductive All₂ {α β : Type} (P : α → β → Prop) : List α → List β → Prop
  | nil : All₂ P [] []
  | cons {x : α} {y : β} {xs : List α} {ys : List β} : P x y → All₂ P xs ys → All₂ P (x :: xs) (y :: ys)

theorem All₂.left {α β : Type} {P : α → β → Prop} {Q : α → Prop} {xs : List α} {ys : List β}
    (h : All₂ P xs ys) (hq : ∀ x y, P x y → Q x) : ∀ x ∈ xs, Q x := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hq _ _ h
    · exact ih x hx

theorem encodeElements_grammar {P : Value → Json → Prop} :
    (elements : List Json) → elements ≠ [] →
    (∀ element ∈ elements, ∃ tree, IsValue element.encode tree ∧ P tree element) →
    ∃ trees, IsElements (Json.encodeElements elements) trees ∧ All₂ P trees elements
  | [], h, _ => absurd rfl h
  | [element], _, h => by
    obtain ⟨tree, htree, hP⟩ := h element (by simp)
    exact ⟨[tree], .one htree, .cons hP .nil⟩
  | element :: next :: rest, _, h => by
    obtain ⟨tree, htree, hP⟩ := h element (by simp)
    obtain ⟨trees, htrees, hPs⟩ := encodeElements_grammar (next :: rest) (by simp)
      fun e he => h e (by simp at he ⊢; exact .inr he)
    exact ⟨tree :: trees, .more htree (bracket 0x2C (by decide)) htrees, .cons hP hPs⟩

theorem encodeMembers_grammar {P : Member → Bytes × Json → Prop} :
    (members : List (Bytes × Json)) → members ≠ [] →
    (∀ member ∈ members, ∃ name tree, IsString (Json.quote member.1) name ∧
      IsValue member.2.encode tree ∧ P (name, tree) member) →
    ∃ trees, IsMembers (Json.encodeMembers members) trees ∧ All₂ P trees members
  | [], h, _ => absurd rfl h
  | [(name, value)], _, h => by
    obtain ⟨chars, tree, hname, htree, hP⟩ := h _ List.mem_cons_self
    exact ⟨[(chars, tree)], .one (.mk hname (bracket 0x3A (by decide)) htree), .cons hP .nil⟩
  | (name, value) :: next :: rest, _, h => by
    obtain ⟨chars, tree, hname, htree, hP⟩ := h _ List.mem_cons_self
    obtain ⟨trees, htrees, hPs⟩ := encodeMembers_grammar (next :: rest) (by simp)
      fun e he => h e (List.mem_cons_of_mem _ he)
    exact ⟨(chars, tree) :: trees, .more (.mk hname (bracket 0x3A (by decide)) htree)
      (bracket 0x2C (by decide)) htrees, .cons hP hPs⟩

theorem elementsToJson_eq {trees : List Value} {elements : List Json} {P : Value → Json → Prop}
    (h : All₂ P trees elements) (hP : ∀ tree json, P tree json → tree.toJson = json) :
    elementsToJson trees = elements := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [elementsToJson, hP _ _ h, ih]

theorem membersToJson_eq {trees : List Member} {members : List (Bytes × Json)}
    {P : Member → Bytes × Json → Prop} (h : All₂ P trees members)
    (hP : ∀ tree member, P tree member → (stringText tree.1, tree.2.toJson) = member) :
    membersToJson trees = members := by
  induction h with
  | nil => rfl
  | @cons x y xs ys h _ ih =>
    obtain ⟨name, value⟩ := x
    rw [membersToJson, ih, hP _ _ h]

theorem names_eq {trees : List Member} {members : List (Bytes × Json)}
    {P : Member → Bytes × Json → Prop} (h : All₂ P trees members)
    (hP : ∀ tree member, P tree member → stringText tree.1 = member.1) :
    (trees.map fun tree => stringText tree.1) = members.map fun member => member.1 := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, ih, hP _ _ h]

theorem encode_isValue {depth : Nat} {json : Json} (h : json.WellFormed depth) :
    ∃ tree, IsValue json.encode tree ∧ Json.Supported depth tree ∧ tree.toJson = json := by
  induction h with
  | null => exact ⟨.null, .null, .null, rfl⟩
  | @bool depth b =>
    cases b with
    | false => exact ⟨.false, .false, .false, rfl⟩
    | true => exact ⟨.true, .true, .true, rfl⟩
  | @number depth text h => exact ⟨.number text, .number h, .number, rfl⟩
  | string h =>
    obtain ⟨chars, hstring, hcharacters, rfl⟩ := quote_isString h
    exact ⟨.string chars, .string hstring, .string hcharacters, rfl⟩
  | @array depth elements _ ih =>
    by_cases hne : elements = []
    · subst hne
      exact ⟨.array [], .array (.empty (first := [0x5B]) (last := [0x5D]) (bracket 0x5B (by decide))
        (bracket 0x5D (by decide))), .array (by simp), rfl⟩
    obtain ⟨trees, htrees, hall⟩ := encodeElements_grammar elements hne ih
    exact ⟨.array trees, .array (.elements (bracket 0x5B (by decide)) htrees (bracket 0x5D (by decide))),
      .array (hall.left fun _ _ h => h.1),
      by rw [Value.toJson, elementsToJson_eq hall fun _ _ h => h.2]⟩
  | @object depth members _ hnames hdistinct ih =>
    by_cases hne : members = []
    · subst hne
      exact ⟨.object [], .object (.empty (first := [0x7B]) (last := [0x7D]) (bracket 0x7B (by decide))
        (bracket 0x7D (by decide))), .object (by simp) (by simp) (by simp), rfl⟩
    obtain ⟨trees, htrees, hall⟩ := encodeMembers_grammar
      (P := fun tree member => (characters tree.1 ≠ none ∧ stringText tree.1 = member.1) ∧
        Json.Supported depth tree.2 ∧ tree.2.toJson = member.2) members hne fun member hmember => by
      obtain ⟨tree, htree, hsupported⟩ := ih member hmember
      obtain ⟨chars, hstring, hname⟩ := quote_isString (hnames member hmember)
      exact ⟨chars, tree, hstring, htree, hname, hsupported⟩
    refine ⟨.object trees,
      .object (.members (bracket 0x7B (by decide)) htrees (bracket 0x7D (by decide))),
      .object (hall.left fun _ _ h => h.2.1) (hall.left fun _ _ h => h.1.1) ?_, ?_⟩
    · rw [names_eq hall fun _ _ h => h.1.2]; exact hdistinct
    · rw [Value.toJson, membersToJson_eq hall fun _ member h => by rw [h.1.2, h.2.2]]

theorem characters_isCharacter {text : Bytes} {chars : List Char} (h : IsChars text chars) :
    ∀ cs, characters chars = some cs → ∀ c ∈ cs, IsCharacter c := by
  have hescapes : ∀ pair ∈ escapes, IsCharacter pair.2 := by
    unfold IsCharacter; decide
  have key : ∀ (n : Nat) {text : Bytes} {chars : List Char}, chars.length ≤ n → IsChars text chars →
      ∀ cs, characters chars = some cs → ∀ c ∈ cs, IsCharacter c := by
    intro n
    induction n with
    | zero =>
      intro text chars hlen _ cs hcs
      cases chars with
      | nil => cases hcs; simp
      | cons => cases hlen
    | succ n ih =>
      intro text chars hlen h cs hcs
      cases h with
      | nil => cases hcs; simp
      | @cons first rest char chars hchar hrest =>
        have step {c : Nat} {cs' : List Nat} (hc : IsCharacter c) {text : Bytes} {chars' : List Char}
            (hlen : chars'.length ≤ n) (hchars : IsChars text chars')
            (hcs' : characters chars' = some cs')
            (e : c :: cs' = cs) : ∀ c ∈ cs, IsCharacter c := by
          subst e
          intro d hd
          rcases List.mem_cons.1 hd with rfl | hd
          · exact hc
          · exact ih hlen hchars _ hcs' d hd
        have hlen' : chars.length ≤ n := by simpa using hlen
        cases hchar with
        | @unescaped character _ hcharacter =>
          rw [characters] at hcs
          obtain ⟨cs', hcs', e⟩ := Option.map_eq_some_iff.1 hcs
          exact step hcharacter hlen' hrest hcs' e
        | @escaped letter character hescape =>
          rw [characters] at hcs
          obtain ⟨cs', hcs', e⟩ := Option.map_eq_some_iff.1 hcs
          exact step (hescapes _ hescape) hlen' hrest hcs' e
        | @unicode digits hdigits =>
          rw [characters.eq_def] at hcs
          split at hcs
          · next => simp at *
          · next heq => simp at heq
          · next heq => simp at heq
          · next high low rest' heq =>
            simp only [List.cons.injEq, Char.unicode.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            split at hcs
            · next hpair =>
              obtain ⟨cs', hcs', e⟩ := Option.map_eq_some_iff.1 hcs
              cases hrest with
              | cons _ hrest' =>
              refine step (c := 0x10000 + (hexadecimal digits - 0xD800) * 2 ^ 10 + (low - 0xDC00)) ?_
                (by simp at hlen'; omega) hrest' hcs' e
              obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hpair
              refine ⟨?_, ?_⟩
              · show _ ≤ 0x10FFFF
                omega
              · omega
            · split at hcs
              · obtain ⟨cs', hcs', e⟩ := Option.map_eq_some_iff.1 hcs
                exact step ‹_› hlen' hrest hcs' e
              · cases hcs
          · next number rest' _ heq =>
            simp only [List.cons.injEq, Char.unicode.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            split at hcs
            · obtain ⟨cs', hcs', e⟩ := Option.map_eq_some_iff.1 hcs
              exact step ‹_› hlen' hrest hcs' e
            · cases hcs
  exact key _ (Nat.le_refl _) h

theorem stringText_isUtf8 {text : Bytes} {chars : List Char} (h : IsString text chars) :
    IsUtf8 (stringText chars) := by
  obtain ⟨h⟩ := h
  rw [stringText]
  cases hcs : characters chars with
  | none => exact ⟨[], by simp, rfl⟩
  | some cs => exact ⟨cs, characters_isCharacter h cs hcs, rfl⟩

theorem IsItems.mem {α : Type} {item : Bytes → α → Prop} {text : Bytes} {xs : List α}
    (h : IsItems item text xs) : ∀ x ∈ xs, ∃ text, item text x := by
  induction h with
  | one h => simpa using ⟨_, h⟩
  | more h _ _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, h⟩
    · exact ih x hx

theorem elementsToJson_map (elements : List Value) :
    elementsToJson elements = elements.map (·.toJson) := by
  induction elements with
  | nil => rfl
  | cons _ _ ih => rw [elementsToJson, ih]; rfl

theorem membersToJson_map (members : List Member) :
    membersToJson members = members.map fun member => (stringText member.1, member.2.toJson) := by
  induction members with
  | nil => rfl
  | cons member _ ih => cases member; rw [membersToJson, ih]; rfl

/-- There is a text for a value that a text stands for. -/
theorem toJson_wellFormed {depth : Nat} {tree : Value} (h : Json.Supported depth tree) :
    (∃ text, IsValue text tree) → tree.toJson.WellFormed depth := by
  induction h with
  | false => exact fun _ => .bool
  | null => exact fun _ => .null
  | true => exact fun _ => .bool
  | number => rintro ⟨_, ⟨⟩⟩; exact .number ‹_›
  | string => rintro ⟨_, ⟨⟩⟩; exact .string (stringText_isUtf8 ‹_›)
  | @array depth elements _ ih =>
    rintro ⟨_, ⟨⟩⟩
    next h =>
    rw [Value.toJson, elementsToJson_map]
    refine .array fun element helement => ?_
    obtain ⟨tree, htree, rfl⟩ := List.mem_map.1 helement
    cases h with
    | empty => cases htree
    | elements _ helements _ => exact ih tree htree (helements.items.mem tree htree)
  | @object depth members _ _ hdistinct ih =>
    rintro ⟨_, ⟨⟩⟩
    next h =>
    have hmembers : ∀ member ∈ members, ∃ text, IsMember text member := by
      cases h with
      | empty => simp
      | members _ hmembers _ => exact hmembers.items.mem
    rw [Value.toJson, membersToJson_map]
    refine .object ?_ ?_ (by rw [List.map_map]; exact hdistinct)
    · intro member hmember
      obtain ⟨tree, htree, rfl⟩ := List.mem_map.1 hmember
      obtain ⟨_, hmember⟩ := hmembers tree htree
      cases hmember with
      | mk _ _ hvalue => exact ih _ htree ⟨_, hvalue⟩
    · intro member hmember
      obtain ⟨tree, htree, rfl⟩ := List.mem_map.1 hmember
      obtain ⟨_, hmember⟩ := hmembers tree htree
      cases hmember with
      | mk hname _ _ => exact stringText_isUtf8 hname

/-! ## Numbers -/

theorem int_ofNat (n : Nat) : int (Bytes.ofNat n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  have split : Bytes.ofNat n =
      (if n < 10 then [] else Bytes.ofNat (n / 10)) ++ [BitVec.ofNat 8 (Nat.digitChar (n % 10)).toNat] := by
    rw [Bytes.ofNat, Nat.toDigits_eq_ite (by decide)]
    split
    · next h => rw [Nat.mod_eq_of_lt h]; rfl
    · rw [List.map_append]; rfl
  have hdigit : ∀ d < 10, BitVec.ofNat 8 (Nat.digitChar d).toNat = BitVec.ofNat 8 (0x30 + d)
    | 0, _ => by rw [Nat.digitChar_eq_zero.2 rfl]; rfl
    | 1, _ => by rw [Nat.digitChar_eq_one.2 rfl]; rfl
    | 2, _ => by rw [Nat.digitChar_eq_two.2 rfl]; rfl
    | 3, _ => by rw [Nat.digitChar_eq_three.2 rfl]; rfl
    | 4, _ => by rw [Nat.digitChar_eq_four.2 rfl]; rfl
    | 5, _ => by rw [Nat.digitChar_eq_five.2 rfl]; rfl
    | 6, _ => by rw [Nat.digitChar_eq_six.2 rfl]; rfl
    | 7, _ => by rw [Nat.digitChar_eq_seven.2 rfl]; rfl
    | 8, _ => by rw [Nat.digitChar_eq_eight.2 rfl]; rfl
    | 9, _ => by rw [Nat.digitChar_eq_nine.2 rfl]; rfl
  rw [split, hdigit _ (Nat.mod_lt _ (by decide))]
  by_cases h : n < 10
  · rw [ite_eq_left h, Nat.mod_eq_of_lt h, List.nil_append]
    by_cases hzero : n = 0
    · subst hzero; exact .inl ((char_iff 0x30 _ (by decide)).2 rfl)
    · exact .inr ⟨[_], [], rfl, ⟨_, rfl, by simp; omega, by simp; omega⟩,
        (Rule.many_byte digit_iff _).2 rfl⟩
  · rw [ite_eq_right h]
    have hpos : n / 10 ≠ 0 := by omega
    rcases ih (n / 10) (by omega) with hzero | ⟨first, rest, e, hfirst, hrest⟩
    · rw [zero, char_iff 0x30 _ (by decide)] at hzero
      have := Bytes.toNat?_ofNat (n / 10)
      rw [hzero] at this
      exact absurd (Option.some.inj this).symm hpos
    · refine .inr ⟨first, rest ++ [_], by rw [e, List.append_assoc], hfirst, ?_⟩
      rw [Rule.many_byte digit_iff] at hrest ⊢
      rw [List.all_append, hrest]
      have key : ∀ d < 10, ([BitVec.ofNat 8 (0x30 + d)] : Bytes).all Byte.isDigit = true := by decide
      rw [key _ (Nat.mod_lt _ (by decide))]; rfl

/-! ## Values that no text stands for -/

theorem encode_isValue_of_numbers {json : Json} (h : json.Numbers Rfc8259.number) :
    ∃ tree, IsValue json.encode tree := by
  induction h with
  | null => exact ⟨_, .null⟩
  | @bool b =>
    cases b with
    | false => exact ⟨_, .false⟩
    | true => exact ⟨_, .true⟩
  | number h => exact ⟨_, .number h⟩
  | @string text => exact (quote_grammar text).elim fun chars h => ⟨_, .string h⟩
  | @array elements _ ih =>
    by_cases hne : elements = []
    · subst hne
      exact ⟨.array [], .array (.empty (first := [0x5B]) (last := [0x5D]) (bracket 0x5B (by decide))
        (bracket 0x5D (by decide)))⟩
    obtain ⟨trees, htrees, -⟩ := encodeElements_grammar (P := fun _ _ => True) elements hne
      fun e he => (ih e he).elim fun tree h => ⟨tree, h, trivial⟩
    exact ⟨.array trees, .array (.elements (bracket 0x5B (by decide)) htrees (bracket 0x5D (by decide)))⟩
  | @object members _ ih =>
    by_cases hne : members = []
    · subst hne
      exact ⟨.object [], .object (.empty (first := [0x7B]) (last := [0x7D]) (bracket 0x7B (by decide))
        (bracket 0x7D (by decide)))⟩
    obtain ⟨trees, htrees, -⟩ := encodeMembers_grammar (P := fun _ _ => True) members hne
      fun m hm => by
        obtain ⟨tree, h⟩ := ih m hm
        obtain ⟨chars, h'⟩ := quote_grammar m.1
        exact ⟨chars, tree, h', h, trivial⟩
    exact ⟨.object trees,
      .object (.members (bracket 0x7B (by decide)) htrees (bracket 0x7D (by decide)))⟩

end Rfc8259

/-! ## The theorems -/

/-- The text that Wandler writes for a value stands for this value. -/
theorem Json.encode_isText {depth : Nat} {json : Json} (h : json.WellFormed depth) :
    Json.IsText depth json.encode json := by
  obtain ⟨tree, hvalue, hsupported, heq⟩ := Rfc8259.encode_isValue h
  refine ⟨tree, ?_, hsupported, heq⟩
  have := Rfc8259.IsText.mk Rfc8259.ws_nil hvalue Rfc8259.ws_nil
  rwa [List.nil_append, List.append_nil] at this

theorem Json.IsText.wellFormed {depth : Nat} {text : Bytes} {json : Json}
    (h : Json.IsText depth text json) : json.WellFormed depth := by
  obtain ⟨tree, ⟨_, hvalue, _⟩, hsupported, rfl⟩ := h
  exact Rfc8259.toJson_wellFormed hsupported ⟨_, hvalue⟩

/-- A text stands for no object that has a name twice. So `lookup` finds every member by its name. -/
theorem Json.IsText.lookup_iff {depth : Nat} {text : Bytes} {members : List (Bytes × Json)}
    (h : Json.IsText depth text (.object members)) {name : Bytes} {value : Json} :
    (Json.object members).lookup name = some value ↔ (name, value) ∈ members := by
  have distinct : (members.map fun member => member.1).Nodup := by
    cases h.wellFormed with | object _ _ distinct => exact distinct
  clear h
  change List.lookup name members = some value ↔ _
  induction members with
  | nil => simp
  | cons member rest ih =>
    obtain ⟨first, here⟩ := member
    rw [List.map_cons, List.nodup_cons] at distinct
    by_cases same : name = first
    · subst same
      have notInRest : (name, value) ∉ rest := fun mem => distinct.1 (List.mem_map.2 ⟨_, mem, rfl⟩)
      simp [notInRest, eq_comm]
    · have differ : (name == first) = false := by simpa using same
      simp [List.lookup_cons, differ, ih distinct.2, same]

/-- A reader with the limit `depth` gets the value that Wandler wrote, if some text stands for it.
There is no such text for a value with a string that is not in UTF-8, for example. -/
theorem Json.parse_encode {depth : Nat} {json : Json} :
    Json.parse depth json.encode = some json ↔ json.WellFormed depth :=
  ⟨fun h => (Json.parse_eq_some.1 h).wellFormed, fun h => Json.parse_eq_some.2 (Json.encode_isText h)⟩

/-- The text that Wandler writes follows the grammar for every value whose numbers are numbers: also
where a string is not in UTF-8, or a name is in an object twice. -/
theorem Json.encode_grammar {json : Json} (h : json.Numbers Rfc8259.number) :
    ∃ tree, Rfc8259.IsText json.encode tree := by
  obtain ⟨tree, hvalue⟩ := Rfc8259.encode_isValue_of_numbers h
  refine ⟨tree, ?_⟩
  have := Rfc8259.IsText.mk Rfc8259.ws_nil hvalue Rfc8259.ws_nil
  rwa [List.nil_append, List.append_nil] at this

/-- Any limit of the depth is enough for an integer. -/
theorem Json.int_wellFormed (depth : Nat) (n : Int) : (Json.int n).WellFormed depth := by
  refine .number ?_
  have h := Rfc8259.int_ofNat n.natAbs
  have key {text : Bytes} (h : (Rule.opt Rfc8259.minus ++ Rfc8259.int) text) : Rfc8259.number text :=
    ⟨text, [], by simp, ⟨text, [], by simp, h, .inl rfl⟩, .inl rfl⟩
  split
  · exact key ⟨_, _, rfl, .inr ((Rfc8259.char_iff 0x2D _ (by decide)).2 rfl), h⟩
  · exact key ⟨[], _, rfl, .inl rfl, h⟩

/-- An integer is read as the number that was written. -/
theorem Json.int?_int (n : Int) : (Json.int n).int? = some n := by
  rw [Json.int, Json.int?, Json.decimalInt?]
  split
  · next h =>
    rw [ite_eq_left (by rfl),
      show (ascii "-" ++ Bytes.ofNat n.natAbs).tail = Bytes.ofNat n.natAbs from rfl,
      Bytes.toNat?_ofNat, Option.map_some]
    congr 1
    omega
  · next h =>
    rw [ite_eq_right, Bytes.toNat?_ofNat, Option.map_some]
    · congr 1
      omega
    · intro hhead
      have := Bytes.ofNat_digit (List.mem_of_mem_head? hhead)
      exact absurd this (by decide)

end Wandler
