/-
A decoder of HPACK blocks, as a function. It computes the relation `IsFieldBlock` (`decode_iff`), so
a block has at most one meaning (`IsFieldBlock.unique`).

Each function reads one part of a block. It returns what the part says and the octets after it.
-/
module

public import Wandler.Http.Hpack.Huffman

@[expose] public section

namespace Wandler.Hpack

/-! ## Integers -/

def readIntegerTail : Bytes → Option (Nat × Bytes)
  | [] => none
  | octet :: rest =>
    if octet.toNat < 128 then some (octet.toNat, rest)
    else (readIntegerTail rest).map fun (n, rest) => (octet.toNat - 128 + 128 * n, rest)

/-- An integer with a prefix of `N` bits. The bits before the prefix are not checked. -/
def readInteger (N : Nat) : Bytes → Option (Nat × Bytes)
  | [] => none
  | octet :: rest =>
    if octet.toNat % 2 ^ N < 2 ^ N - 1 then some (octet.toNat % 2 ^ N, rest)
    else (readIntegerTail rest).map fun (n, rest) => (2 ^ N - 1 + n, rest)

/-! ## Strings and fields -/

def readString (octets : Bytes) : Option (Bytes × Bytes) :=
  match readInteger 7 octets with
  | none => none
  | some (length, rest) =>
    if rest.length < length then none
    else if octets.head?.any (·.toNat < 128) then some (rest.take length, rest.drop length)
    else (readHuffman (rest.take length)).map (·, rest.drop length)

def readLiteral (table : Table) (N : Nat) (octets : Bytes) : Option (Field × Bytes) :=
  match readInteger N octets with
  | none => none
  | some (index, rest) =>
    match if index = 0 then readString rest else (table.lookup index).map (·.name, rest) with
    | none => none
    | some (name, rest) => (readString rest).map fun (value, rest) => (⟨name, value⟩, rest)

/-- One field, the table after it, and the octets after it. -/
def readField (table : Table) (octets : Bytes) : Option (Field × Table × Bytes) :=
  match octets with
  | [] => none
  | octet :: _ =>
    if 0b1_0000000 ≤ octet.toNat then
      match readInteger 7 octets with
      | none => none
      | some (index, rest) => (table.lookup index).map (·, table, rest)
    else if 0b01_000000 ≤ octet.toNat then
      (readLiteral table 6 octets).map fun (field, rest) => (field, table.insert field, rest)
    else if 0b001_00000 ≤ octet.toNat then none
    else (readLiteral table 4 octets).map fun (field, rest) => (field, table, rest)

/-! ## Blocks -/

theorem readIntegerTail_length {octets rest : Bytes} {n : Nat}
    (h : readIntegerTail octets = some (n, rest)) : rest.length < octets.length := by
  induction octets generalizing n with
  | nil => cases h
  | cons octet octets ih =>
    rw [readIntegerTail] at h
    split at h
    · cases h; simp
    · obtain ⟨⟨m, rest'⟩, h', e⟩ := Option.map_eq_some_iff.1 h
      cases e
      have := ih h'
      simp; omega

theorem readInteger_length {N : Nat} {octets rest : Bytes} {n : Nat}
    (h : readInteger N octets = some (n, rest)) : rest.length < octets.length := by
  cases octets with
  | nil => cases h
  | cons octet octets =>
    rw [readInteger] at h
    split at h
    · cases h; simp
    · obtain ⟨⟨m, rest'⟩, h', e⟩ := Option.map_eq_some_iff.1 h
      cases e
      have := readIntegerTail_length h'
      simp; omega

theorem readString_length {octets string rest : Bytes}
    (h : readString octets = some (string, rest)) : rest.length < octets.length := by
  rw [readString] at h
  split at h
  · cases h
  · next length rest' hlen =>
    have := readInteger_length hlen
    split at h
    · cases h
    · split at h
      · cases h; simp; omega
      · obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 h
        cases e; simp; omega

theorem readLiteral_length {table : Table} {N : Nat} {octets rest : Bytes} {field : Field}
    (h : readLiteral table N octets = some (field, rest)) : rest.length < octets.length := by
  rw [readLiteral] at h
  split at h
  · cases h
  · next index rest₁ hindex =>
    have h₁ := readInteger_length hindex
    split at h
    · cases h
    · next name rest₂ hname =>
      obtain ⟨⟨value, rest₃⟩, hvalue, e⟩ := Option.map_eq_some_iff.1 h
      cases e
      have h₃ := readString_length hvalue
      split at hname
      · have := readString_length hname; omega
      · obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 hname
        cases e; omega

theorem readField_length {table after : Table} {octets rest : Bytes} {field : Field}
    (h : readField table octets = some (field, after, rest)) : rest.length < octets.length := by
  unfold readField at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · next hindex =>
        have := readInteger_length hindex
        obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 h
        cases e; exact this
    · split at h
      · obtain ⟨_, h', e⟩ := Option.map_eq_some_iff.1 h
        cases e; exact readLiteral_length h'
      · split at h
        · cases h
        · obtain ⟨_, h', e⟩ := Option.map_eq_some_iff.1 h
          cases e; exact readLiteral_length h'

/-- The fields of a block, and the table after them. -/
def readFields (table : Table) (octets : Bytes) : Option (List Field × Table) :=
  if octets = [] then some ([], table)
  else match _h : readField table octets with
    | none => none
    | some (field, table, rest) =>
      (readFields table rest).map fun (fields, after) => (field :: fields, after)
termination_by octets.length
decreasing_by exact readField_length _h

/-- A block: changes of the maximum size, and then fields. -/
def decode (limit : Nat) (table : Table) (octets : Bytes) : Option (List Field × Table) :=
  if octets.head?.any fun octet => 0b001_00000 ≤ octet.toNat ∧ octet.toNat < 0b01_000000 then
    match _h : readInteger 5 octets with
    | none => none
    | some (maxSize, rest) =>
      if maxSize ≤ limit then decode limit (table.resize maxSize) rest else none
  else if table.maxSize ≤ limit then readFields table octets
  else none
termination_by octets.length
decreasing_by exact readInteger_length _h

/-! ## The decoder computes the relation

For each function there are two directions: what it returns satisfies the relation, and it returns
whatever the relation allows. -/

/-! ### Integers -/

theorem readIntegerTail_sound {octets rest : Bytes} {n : Nat}
    (h : readIntegerTail octets = some (n, rest)) :
    ∃ front, octets = front ++ rest ∧ IsIntegerTail front n := by
  induction octets generalizing n with
  | nil => cases h
  | cons octet octets ih =>
    rw [readIntegerTail] at h
    split at h
    · next hlast => cases h; exact ⟨[octet], rfl, .last hlast⟩
    · next hmore =>
      obtain ⟨⟨m, rest'⟩, h', e⟩ := Option.map_eq_some_iff.1 h
      cases e
      obtain ⟨front, rfl, hfront⟩ := ih h'
      exact ⟨octet :: front, rfl, .more (by omega) hfront⟩

theorem readIntegerTail_complete {front : Bytes} {n : Nat} (h : IsIntegerTail front n)
    (rest : Bytes) : readIntegerTail (front ++ rest) = some (n, rest) := by
  induction h with
  | last hlast => simp [readIntegerTail, hlast]
  | more hmore _ ih =>
    rw [List.cons_append, readIntegerTail, ite_eq_right (by omega), ih]; rfl

theorem readInteger_sound {N : Nat} {octet : Byte} {octets rest : Bytes} {n : Nat}
    (h : readInteger N (octet :: octets) = some (n, rest)) :
    ∃ front, octet :: octets = front ++ rest ∧
      IsInteger N (octet.toNat - octet.toNat % 2 ^ N) front n := by
  have hle := Nat.mod_le octet.toNat (2 ^ N)
  have hlt := Nat.mod_lt octet.toNat (Nat.two_pow_pos N)
  rw [readInteger] at h
  split at h
  · next hshort => cases h; exact ⟨[octet], rfl, .short hshort (by omega)⟩
  · next hlong =>
    obtain ⟨⟨m, rest'⟩, h', e⟩ := Option.map_eq_some_iff.1 h
    cases e
    obtain ⟨front, rfl, hfront⟩ := readIntegerTail_sound h'
    exact ⟨octet :: front, rfl, .long (by omega) hfront⟩

theorem readInteger_complete {N pattern : Nat} (hpattern : pattern % 2 ^ N = 0) {front : Bytes}
    {n : Nat} (h : IsInteger N pattern front n) (rest : Bytes) :
    readInteger N (front ++ rest) = some (n, rest) := by
  have hpos := Nat.two_pow_pos N
  have prefix_eq : ∀ m < 2 ^ N, (pattern + m) % 2 ^ N = m := fun m hm => by
    rw [Nat.add_mod, hpattern, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hm]
  cases h with
  | short hn hoctet =>
    rw [List.singleton_append, readInteger, hoctet, prefix_eq n (by omega), ite_eq_left hn]
  | long hoctet htail =>
    rw [List.cons_append, readInteger, hoctet, prefix_eq _ (by omega), ite_eq_right (by omega),
      readIntegerTail_complete htail]
    rfl

/-- The first octet shows the pattern. -/
theorem IsInteger.head {N pattern : Nat} {front : Bytes} {n : Nat}
    (h : IsInteger N pattern front n) : ∃ octet octets, front = octet :: octets ∧ pattern ≤ octet.toNat ∧
      octet.toNat < pattern + 2 ^ N := by
  have hpos := Nat.two_pow_pos N
  cases h with
  | short hn hoctet => exact ⟨_, _, rfl, by omega, by omega⟩
  | long hoctet _ => exact ⟨_, _, rfl, by omega, by omega⟩

/-! ### Strings and fields -/

/-- The octets before `N` bits that are the prefix. -/
theorem pattern_eq {N pattern : Nat} {octet : Byte} (hpattern : pattern % 2 ^ N = 0)
    (hle : pattern ≤ octet.toNat) (hlt : octet.toNat < pattern + 2 ^ N) :
    octet.toNat - octet.toNat % 2 ^ N = pattern := by
  obtain ⟨n, h⟩ := Nat.exists_eq_add_of_le hle
  rw [h, Nat.add_mod, hpattern, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  omega

theorem readString_sound {octets string rest : Bytes}
    (h : readString octets = some (string, rest)) :
    ∃ front, octets = front ++ rest ∧ IsString front string := by
  cases octets with
  | nil => cases h
  | cons octet octets =>
    rw [readString] at h
    split at h
    · cases h
    · next length rest' hlength =>
      obtain ⟨front, hfront, hinteger⟩ := readInteger_sound hlength
      have hoctet := octet.isLt
      rw [hfront]
      split at h
      · cases h
      · next hlong =>
        have hdata : (rest'.take length).length = length := by simp; omega
        split at h
        · next hplain =>
          cases h
          simp only [List.head?_cons, Option.any_some, decide_eq_true_eq] at hplain
          rw [pattern_eq (pattern := 0) (by simp) (by omega) (by omega)] at hinteger
          exact ⟨_, by rw [List.append_assoc, List.take_append_drop], .plain (by rwa [hdata])⟩
        · next hhuffman =>
          obtain ⟨string', hstring, e⟩ := Option.map_eq_some_iff.1 h
          cases e
          simp only [List.head?_cons, Option.any_some, decide_eq_true_eq] at hhuffman
          rw [pattern_eq (pattern := 0b1_0000000) (by simp) (by omega) (by omega)] at hinteger
          exact ⟨_, by rw [List.append_assoc, List.take_append_drop],
            .huffman (by rwa [hdata]) (readHuffman_iff.1 hstring)⟩

theorem readString_complete {front string : Bytes} (h : IsString front string) (rest : Bytes) :
    readString (front ++ rest) = some (string, rest) := by
  cases h with
  | plain hlength =>
    obtain ⟨octet, octets, rfl, -, hlt⟩ := hlength.head
    rw [readString, List.append_assoc, readInteger_complete (by simp) hlength]
    simp [show octet.toNat < 128 by omega]
  | huffman hlength hencoded =>
    obtain ⟨octet, octets, rfl, hle, -⟩ := hlength.head
    rw [readString, List.append_assoc, readInteger_complete (by simp) hlength]
    simp [show ¬ octet.toNat < 128 by omega, readHuffman_iff.2 hencoded]

theorem readLiteral_sound {table : Table} {N : Nat} {octet : Byte} {octets rest : Bytes}
    {field : Field} (h : readLiteral table N (octet :: octets) = some (field, rest)) :
    ∃ front, octet :: octets = front ++ rest ∧
      IsLiteral table N (octet.toNat - octet.toNat % 2 ^ N) front field := by
  rw [readLiteral] at h
  split at h
  · cases h
  · next index rest₁ hindex =>
    obtain ⟨first, hfirst, hinteger⟩ := readInteger_sound hindex
    split at h
    · cases h
    · next name rest₂ hname =>
      obtain ⟨⟨value, rest₃⟩, hvalue, e⟩ := Option.map_eq_some_iff.1 h
      cases e
      obtain ⟨third, rfl, hthird⟩ := readString_sound hvalue
      split at hname
      · next hzero =>
        subst hzero
        obtain ⟨second, rfl, hsecond⟩ := readString_sound hname
        exact ⟨_, by rw [hfirst, List.append_assoc, List.append_assoc],
          .newName hinteger hsecond hthird⟩
      · obtain ⟨entry, hentry, e⟩ := Option.map_eq_some_iff.1 hname
        cases e
        exact ⟨_, by rw [hfirst, List.append_assoc], .indexedName hinteger hentry hthird⟩

theorem lookup_zero (table : Table) : table.lookup 0 = none := by simp [Table.lookup]

theorem readLiteral_complete {table : Table} {N pattern : Nat} (hpattern : pattern % 2 ^ N = 0)
    {front : Bytes} {field : Field} (h : IsLiteral table N pattern front field) (rest : Bytes) :
    readLiteral table N (front ++ rest) = some (field, rest) := by
  cases h with
  | @indexedName _ _ _ index _ hindex hentry hvalue =>
    have hne : ¬ index = 0 := by rintro rfl; rw [lookup_zero] at hentry; cases hentry
    simp [readLiteral, readInteger_complete hpattern hindex, hne, hentry,
      readString_complete hvalue]
  | newName hindex hname hvalue =>
    simp [readLiteral, readInteger_complete hpattern hindex, readString_complete hname,
      readString_complete hvalue]

theorem IsLiteral.head {table : Table} {N pattern : Nat} {front : Bytes} {field : Field}
    (h : IsLiteral table N pattern front field) :
    ∃ octet octets, front = octet :: octets ∧ pattern ≤ octet.toNat ∧
      octet.toNat < pattern + 2 ^ N := by
  cases h with
  | indexedName hindex _ _ | newName hindex _ _ =>
    obtain ⟨octet, octets, rfl, h⟩ := hindex.head
    exact ⟨octet, _, by simp only [List.cons_append]; rfl, h⟩

theorem readField_sound {table after : Table} {octets rest : Bytes} {field : Field}
    (h : readField table octets = some (field, after, rest)) :
    ∃ front, octets = front ++ rest ∧ IsField table front field after := by
  unfold readField at h
  split at h
  · cases h
  · next octet octets =>
    have hoctet := octet.isLt
    split at h
    · split at h
      · cases h
      · next hindex =>
        obtain ⟨field, hfield, e⟩ := Option.map_eq_some_iff.1 h
        cases e
        obtain ⟨front, hfront, hindex⟩ := readInteger_sound hindex
        rw [pattern_eq (pattern := 0b1_0000000) (by simp) (by omega) (by omega)] at hindex
        exact ⟨front, hfront, .indexed hindex hfield⟩
    · split at h
      · obtain ⟨_, h', e⟩ := Option.map_eq_some_iff.1 h
        cases e
        obtain ⟨front, hfront, hliteral⟩ := readLiteral_sound h'
        rw [pattern_eq (pattern := 0b01_000000) (by simp) (by omega) (by omega)] at hliteral
        exact ⟨front, hfront, .withIndexing hliteral⟩
      · split at h
        · cases h
        · obtain ⟨_, h', e⟩ := Option.map_eq_some_iff.1 h
          cases e
          obtain ⟨front, hfront, hliteral⟩ := readLiteral_sound h'
          by_cases hnever : 0b0001_0000 ≤ octet.toNat
          · rw [pattern_eq (pattern := 0b0001_0000) (by simp) (by omega) (by omega)] at hliteral
            exact ⟨front, hfront, .neverIndexed hliteral⟩
          · rw [pattern_eq (pattern := 0b0000_0000) (by simp) (by omega) (by omega)] at hliteral
            exact ⟨front, hfront, .withoutIndexing hliteral⟩

theorem readField_complete {table after : Table} {front : Bytes} {field : Field}
    (h : IsField table front field after) (rest : Bytes) :
    readField table (front ++ rest) = some (field, after, rest) := by
  cases h with
  | indexed hindex hfield =>
    have hread := readInteger_complete (by simp) hindex rest
    obtain ⟨octet, octets, rfl, hle, hlt⟩ := hindex.head
    rw [List.cons_append] at hread ⊢
    simp only [readField, ite_eq_left hle, hread, hfield, Option.map_some]
  | withIndexing hliteral =>
    have hread := readLiteral_complete (by simp) hliteral rest
    obtain ⟨octet, octets, rfl, hle, hlt⟩ := hliteral.head
    rw [List.cons_append] at hread ⊢
    simp only [readField, ite_eq_right (show ¬ 0b1_0000000 ≤ octet.toNat by omega), ite_eq_left hle,
      hread, Option.map_some]
  | withoutIndexing hliteral | neverIndexed hliteral =>
    have hread := readLiteral_complete (by simp) hliteral rest
    obtain ⟨octet, octets, rfl, hle, hlt⟩ := hliteral.head
    rw [List.cons_append] at hread ⊢
    simp only [readField, ite_eq_right (show ¬ 0b1_0000000 ≤ octet.toNat by omega),
      ite_eq_right (show ¬ 0b01_000000 ≤ octet.toNat by omega),
      ite_eq_right (show ¬ 0b001_00000 ≤ octet.toNat by omega), hread, Option.map_some]

theorem IsField.head {table after : Table} {front : Bytes} {field : Field}
    (h : IsField table front field after) :
    ∃ octet octets, front = octet :: octets ∧
      ¬ (0b001_00000 ≤ octet.toNat ∧ octet.toNat < 0b01_000000) := by
  cases h with
  | indexed h _ | withIndexing h | withoutIndexing h | neverIndexed h =>
    obtain ⟨octet, octets, rfl, hle, hlt⟩ := h.head
    exact ⟨octet, octets, rfl, by omega⟩

/-! ### Blocks -/

theorem readFields_iff {before after : Table} {octets : Bytes} {fields : List Field} :
    readFields before octets = some (fields, after) ↔ AreFields before octets fields after := by
  constructor
  · intro h
    induction before, octets using readFields.induct generalizing fields with
    | case1 before => rw [readFields, ite_eq_left rfl] at h; cases h; exact .nil
    | case2 before octets hne hnone => rw [readFields, ite_eq_right hne] at h; grind
    | case3 before octets hne field between rest hfield ih =>
      rw [readFields, ite_eq_right hne] at h
      split at h
      · cases h
      · next hfield' =>
        rw [hfield] at hfield'
        cases hfield'
        obtain ⟨⟨fields', after'⟩, h', e⟩ := Option.map_eq_some_iff.1 h
        cases e
        obtain ⟨front, rfl, hfront⟩ := readField_sound hfield
        exact .cons hfront (ih h')
  · intro h
    induction h with
    | nil => rw [readFields, ite_eq_left rfl]
    | cons hfield _ ih =>
      have hread := readField_complete hfield
      obtain ⟨octet, octets, rfl, -⟩ := hfield.head
      rw [readFields, ite_eq_right (by simp)]
      split
      · next hnone => rw [hread] at hnone; cases hnone
      · next hsome => rw [hread] at hsome; cases hsome; rw [ih]; rfl

/-- The decoder computes the meaning of a block, and fails if there is none. -/
theorem decode_iff {limit : Nat} {before after : Table} {block : Bytes} {fields : List Field} :
    decode limit before block = some (fields, after) ↔
      IsFieldBlock limit before block fields after := by
  constructor
  · intro h
    induction before, block using decode.induct limit with
    | case1 before block hresize hnone => rw [decode, ite_eq_left hresize] at h; grind
    | case2 before block hresize maxSize rest hsize hle ih =>
      rw [decode, ite_eq_left hresize] at h
      split at h
      · cases h
      · next hsize' =>
        rw [hsize] at hsize'
        cases hsize'
        rw [ite_eq_left hle] at h
        cases block with
        | nil => cases hsize
        | cons octet octets =>
          simp only [List.head?_cons, Option.any_some, decide_eq_true_eq] at hresize
          obtain ⟨front, hfront, hinteger⟩ := readInteger_sound hsize
          rw [pattern_eq (pattern := 0b001_00000) (by simp) (by omega) (by omega)] at hinteger
          rw [hfront]
          exact .resize hinteger hle (ih h)
    | case3 before block hresize maxSize rest hsize hle =>
      rw [decode, ite_eq_left hresize] at h
      grind
    | case4 before block hresize hle =>
      rw [decode, ite_eq_right hresize, ite_eq_left hle] at h
      exact .fields hle (readFields_iff.1 h)
    | case5 before block hresize hle =>
      rw [decode, ite_eq_right hresize, ite_eq_right hle] at h
      cases h
  · intro h
    induction h with
    | fields hle hfields =>
      rw [decode, ite_eq_right, ite_eq_left hle, readFields_iff.2 hfields]
      cases hfields with
      | nil => simp
      | cons hfield _ =>
        obtain ⟨octet, octets, rfl, hoctet⟩ := hfield.head
        simpa using hoctet
    | resize hsize hle _ ih =>
      have hread := readInteger_complete (by simp) hsize
      obtain ⟨octet, octets, rfl, hle', hlt⟩ := hsize.head
      have hoctet : 0b001_00000 ≤ octet.toNat ∧ octet.toNat < 0b01_000000 := by omega
      rw [decode, ite_eq_left (by simpa using hoctet)]
      split
      · next hnone => rw [hread] at hnone; cases hnone
      · next hsome => rw [hread] at hsome; cases hsome; rw [ite_eq_left hle, ih]

/-- A block has at most one meaning. -/
theorem IsFieldBlock.unique {limit : Nat} {before after after' : Table} {block : Bytes}
    {fields fields' : List Field} (h : IsFieldBlock limit before block fields after)
    (h' : IsFieldBlock limit before block fields' after') : fields = fields' ∧ after = after' := by
  have := (decode_iff.2 h).symm.trans (decode_iff.2 h')
  cases this
  exact ⟨rfl, rfl⟩

end Wandler.Hpack
