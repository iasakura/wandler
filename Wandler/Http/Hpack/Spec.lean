/-
HPACK, the compression of header fields in HTTP/2: what a block of octets says (RFC 7541).

`IsFieldBlock limit before block fields after`, at the end of this file, says that `block` is an
encoding of `fields` for a receiver whose dynamic table is `before`, and that the table is `after`
once it has read the block. It is a relation and not a function, because the same fields have many
encodings.

This file is meant to be read next to the RFC. Each definition is one rule, and begins with the
number of its section. `Wandler/Http/Hpack/Tables.lean` has appendices A and B; a script copies them
from the text of the RFC. In numbers such as `0b01_000000`, the bits before the `_` are the pattern
that the RFC prints at the start of an octet, and those after it are the prefix, where an integer
starts.

What is proved elsewhere: a block has at most one meaning (`IsFieldBlock.unique` in
`Wandler/Http/Hpack/Decode.lean`), and the examples of appendix C satisfy the relation
(`Wandler/Http/Hpack/Examples.lean`).
-/
module

public import Wandler.Http.Hpack.Tables

@[expose] public section

namespace Wandler.Hpack

/-! ## The tables -/

/-- 4.1: the size of an entry: the lengths of its name and of its value, and 32. -/
def entrySize (field : Field) : Nat := field.name.length + field.value.length + 32

/-- 4.1: the size of a table is the sum of the sizes of its entries. RFC 9113, 6.5.2, measures the
fields of a message in the same way (`SETTINGS_MAX_HEADER_LIST_SIZE`). -/
def listSize (fields : List Field) : Nat := (fields.map entrySize).sum

/-- 2.3.1: the static table. -/
def staticTable : List Field :=
  staticStrings.map fun (name, value) => ⟨ascii name, ascii value⟩

/-- 2.3.2: the dynamic table: its entries, from the newest to the oldest, and its maximum size. -/
structure Table where
  entries : List Field
  maxSize : Nat
deriving Repr, DecidableEq

/-- 2.3.3: the index 1 is the first entry of the static table. The entries of the dynamic table
follow those of the static table. No entry has the index 0. -/
def Table.lookup (table : Table) (index : Nat) : Option Field :=
  if index = 0 then none else (staticTable ++ table.entries)[index - 1]?

/-- 4.3, 4.4: entries are evicted from the end until the size of the others is at most `size`. -/
def evict (size : Nat) (entries : List Field) : List Field :=
  if listSize entries ≤ size then entries else evict size entries.dropLast
termination_by entries.length
decreasing_by cases entries <;> simp_all [listSize]

/-- 4.3: a new maximum size. -/
def Table.resize (table : Table) (maxSize : Nat) : Table :=
  { entries := evict maxSize table.entries, maxSize }

/-- 4.4: entries are evicted until there is room for the new entry, which becomes the first one. An
entry that is larger than the maximum size empties the table, and is not added. -/
def Table.insert (table : Table) (field : Field) : Table :=
  { table with entries :=
      if entrySize field ≤ table.maxSize then
        field :: evict (table.maxSize - entrySize field) table.entries
      else [] }

/-! ## Integers -/

/-- 5.1: the octets after the prefix, the least significant one first. The first bit of an octet
says whether another one follows, and the other 7 bits are a part of the number. -/
inductive IsIntegerTail : Bytes → Nat → Prop
  | last {octet : Byte} :
      octet.toNat < 128 →
      IsIntegerTail [octet] octet.toNat
  | more {octet : Byte} {octets : Bytes} {n : Nat} :
      128 ≤ octet.toNat →
      IsIntegerTail octets n →
      IsIntegerTail (octet :: octets) (octet.toNat - 128 + 128 * n)

/-- 5.1: an integer with a prefix of `N` bits. `pattern` is the first octet with zeros in the
prefix. A number less than `2 ^ N - 1` is in the prefix. For others the prefix is all ones, and the
rest of the number follows. -/
inductive IsInteger (N pattern : Nat) : Bytes → Nat → Prop
  | short {octet : Byte} {n : Nat} :
      n < 2 ^ N - 1 →
      octet.toNat = pattern + n →
      IsInteger N pattern [octet] n
  | long {octet : Byte} {octets : Bytes} {n : Nat} :
      octet.toNat = pattern + (2 ^ N - 1) →
      IsIntegerTail octets n →
      IsInteger N pattern (octet :: octets) (2 ^ N - 1 + n)

/-! ## Strings -/

/-- The bits of a string of octets, the most significant bit of each octet first. -/
def bits (octets : Bytes) : List Bool :=
  octets.flatMap fun octet => (List.range 8).map octet.getMsbD

/-- Appendix B, as bits. -/
def codes : List (List Bool) :=
  codeStrings.map fun code => (code.toList.filter (· ≠ '|')).map (· = '1')

/-- Appendix B: the code of an octet. -/
def codeOf (octet : Byte) : List Bool := codes.getD octet.toNat []

/-- Appendix B: the code of EOS, the end of a string. It has 30 bits. -/
def eosCode : List Bool := codes.getD 256 []

/-- 5.2: the Huffman encoding of a string: the codes of its octets, and padding up to the end of an
octet. Padding has at most 7 bits, and they are the first ones of the code of EOS. A string that
contains the code of EOS itself is therefore not an encoding of anything. -/
def IsHuffman (encoded string : Bytes) : Prop :=
  ∃ padding : List Bool,
    bits encoded = string.flatMap codeOf ++ padding ∧
    padding.length ≤ 7 ∧ padding <+: eosCode

/-- 5.2: a string literal. The first bit says whether it is in Huffman code. The length is that of
the data in the block. -/
inductive IsString : Bytes → Bytes → Prop
  | plain {first string : Bytes} :
      IsInteger 7 0b0_0000000 first string.length →
      IsString (first ++ string) string
  | huffman {first encoded string : Bytes} :
      IsInteger 7 0b1_0000000 first encoded.length →
      IsHuffman encoded string →
      IsString (first ++ encoded) string

/-! ## Fields -/

/-- 6.2: a literal field, whose first octet has the prefix of `N` bits after `pattern`. The name is
that of an entry of the tables, or a string after the index 0. The value is a string. -/
inductive IsLiteral (table : Table) (N pattern : Nat) : Bytes → Field → Prop
  | indexedName {first second value : Bytes} {index : Nat} {entry : Field} :
      IsInteger N pattern first index →
      table.lookup index = some entry →
      IsString second value →
      IsLiteral table N pattern (first ++ second) ⟨entry.name, value⟩
  | newName {first second third name value : Bytes} :
      IsInteger N pattern first 0 →
      IsString second name →
      IsString third value →
      IsLiteral table N pattern (first ++ second ++ third) ⟨name, value⟩

/-- 6.1, 6.2, 3.2: one field, and the table after it. The last two forms differ only for a program
that sends the field on: it must use the form that it got (6.2.3). -/
inductive IsField (table : Table) : Bytes → Field → Table → Prop
  /-- 6.1: an entry of the tables. -/
  | indexed {octets : Bytes} {index : Nat} {field : Field} :
      IsInteger 7 0b1_0000000 octets index →
      table.lookup index = some field →
      IsField table octets field table
  /-- 6.2.1: a literal field with incremental indexing. -/
  | withIndexing {octets : Bytes} {field : Field} :
      IsLiteral table 6 0b01_000000 octets field →
      IsField table octets field (table.insert field)
  /-- 6.2.2: a literal field without indexing. -/
  | withoutIndexing {octets : Bytes} {field : Field} :
      IsLiteral table 4 0b0000_0000 octets field →
      IsField table octets field table
  /-- 6.2.3: a literal field that is never indexed. -/
  | neverIndexed {octets : Bytes} {field : Field} :
      IsLiteral table 4 0b0001_0000 octets field →
      IsField table octets field table

/-- 3.1, 3.2: fields one after another, each with the table that the one before it left. -/
inductive AreFields : Table → Bytes → List Field → Table → Prop
  | nil {table : Table} :
      AreFields table [] [] table
  | cons {before between after : Table} {first rest : Bytes} {field : Field} {fields : List Field} :
      IsField before first field between →
      AreFields between rest fields after →
      AreFields before (first ++ rest) (field :: fields) after

/-! ## Blocks -/

/-- 4.2, 6.3: a block is a sequence of fields. Before them, the sender may change the maximum size
of the table. `limit` is the largest size that the receiver allows: its
`SETTINGS_HEADER_TABLE_SIZE`, once the sender has acknowledged it. A sender whose table may be
larger than that must begin with a change (RFC 9113, 4.3.1), so the first rule has a condition.

The RFC says that a sender needs at most two changes, but not that a receiver refuses more. A
receiver that lowers its limit and raises it again between two blocks must also see a change to the
lower one (4.2): `Signals`. The limit of Wandler's decoder never changes. -/
inductive IsFieldBlock (limit : Nat) : Table → Bytes → List Field → Table → Prop
  | fields {before after : Table} {block : Bytes} {fields : List Field} :
      before.maxSize ≤ limit →
      AreFields before block fields after →
      IsFieldBlock limit before block fields after
  | resize {before after : Table} {first rest : Bytes} {maxSize : Nat} {fields : List Field} :
      IsInteger 5 0b001_00000 first maxSize →
      maxSize ≤ limit →
      IsFieldBlock limit (before.resize maxSize) rest fields after →
      IsFieldBlock limit before (first ++ rest) fields after

/-- 4.2: "In the case that this size is changed more than once in this interval, the smallest maximum
table size that occurs in that interval MUST be signaled in a dynamic table size update." `lowest` is
the smallest limit of the receiver since the last block. A block begins with a change to at most that
size, if the table may be larger. -/
def Signals (lowest : Nat) (before : Table) (block : Bytes) : Prop :=
  before.maxSize ≤ lowest ∨
    ∃ (first rest : Bytes) (maxSize : Nat),
      block = first ++ rest ∧ IsInteger 5 0b001_00000 first maxSize ∧ maxSize ≤ lowest

/-! ## What Wandler's decoder reads

It reads every block that the RFC allows, with the limit `maxTable` on the table.

There is no limit for a single integer, although 5.1 and 7.4 speak of one. An index, a length or a
maximum size that is too large is already an error by the rules above. An integer may also be longer
than it has to be, with octets that add zero. The decoder reads each octet once and keeps none, so
the only limit that this needs is one on the length of the block, which is up to the code that
receives it.

The size of the fields (`listSize`) is not limited here, because a server must be able to go on after
a block with too many (RFC 9113, 10.5.1). The length of the block is no limit for it: one octet can
stand for an entry of the table with 4064 octets, so a block of 16 KB could have more than 60 MB of
fields. -/

/-- The largest size of the dynamic table. It is what every connection starts with (RFC 9113,
6.5.2), so a server that never sends `SETTINGS_HEADER_TABLE_SIZE` has this limit from the first
block to the last. -/
def maxTable : Nat := 4096

end Wandler.Hpack
