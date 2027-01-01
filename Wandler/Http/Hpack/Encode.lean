/-
A simple encoder of HPACK blocks. It writes every field out in full, without the tables and without
the Huffman code, so a block does not depend on the blocks before it.

Each block begins by setting the maximum size of the receiver's table to 0, which every receiver
allows. So the encoder never has to look at the receiver's `SETTINGS_HEADER_TABLE_SIZE`, nor to
announce that its own table gets smaller when the setting does (RFC 7541, 4.2). This costs one octet
for each block.
-/
module

public import Wandler.Http.Hpack.Spec

@[expose] public section

namespace Wandler.Hpack

/-- 5.1: the octets after the prefix. -/
def encodeIntegerTail (n : Nat) : Bytes :=
  if n < 128 then [BitVec.ofNat 8 n]
  else BitVec.ofNat 8 (n % 128 + 128) :: encodeIntegerTail (n / 128)
termination_by n
decreasing_by omega

/-- 5.2: a string as it is, after its length. -/
def encodeString (string : Bytes) : Bytes :=
  (if string.length < 127 then [BitVec.ofNat 8 string.length]
    else 127 :: encodeIntegerTail (string.length - 127)) ++ string

/-- 6.2.2: a literal field without indexing, with a new name. -/
def encodeField (field : Field) : Bytes :=
  0b0000_0000 :: encodeString field.name ++ encodeString field.value

/-- A block that says `fields`. It begins with the maximum size 0 (6.3). -/
def encode (fields : List Field) : Bytes := 0b001_00000 :: fields.flatMap encodeField

theorem encodeIntegerTail_ok (n : Nat) : IsIntegerTail (encodeIntegerTail n) n := by
  induction n using encodeIntegerTail.induct with
  | case1 n h =>
    rw [encodeIntegerTail, ite_eq_left h]
    have hn : (BitVec.ofNat 8 n).toNat = n := by simp only [BitVec.toNat_ofNat]; omega
    have := IsIntegerTail.last (octet := BitVec.ofNat 8 n) (by omega)
    rwa [hn] at this
  | case2 n h ih =>
    rw [encodeIntegerTail, ite_eq_right h]
    have hn : (BitVec.ofNat 8 (n % 128 + 128)).toNat = n % 128 + 128 := by
      simp only [BitVec.toNat_ofNat]; omega
    have := IsIntegerTail.more (octet := BitVec.ofNat 8 (n % 128 + 128)) (by omega) ih
    rwa [hn, show n % 128 + 128 - 128 + 128 * (n / 128) = n by omega] at this

theorem encodeString_ok (string : Bytes) : IsString (encodeString string) string := by
  refine .plain ?_
  split
  · next h => exact .short (by omega) (by simp only [BitVec.toNat_ofNat]; omega)
  · have := IsInteger.long (N := 7) (pattern := 0b0_0000000) (octet := 127) (by decide)
      (encodeIntegerTail_ok (string.length - 127))
    rwa [show 2 ^ 7 - 1 + (string.length - 127) = string.length by omega] at this

theorem encodeField_ok (table : Table) (field : Field) :
    IsField table (encodeField field) field table :=
  .withoutIndexing (.newName (first := [0b0000_0000]) (.short (by decide) (by decide))
    (encodeString_ok field.name) (encodeString_ok field.value))

theorem evict_zero (entries : List Field) : evict 0 entries = [] := by
  induction entries using evict.induct 0 with
  | case1 entries h =>
    rw [evict, ite_eq_left h]
    cases entries with
    | nil => rfl
    | cons field entries => simp [listSize, entrySize] at h
  | case2 entries h ih => rw [evict, ite_eq_right h, ih]

/-- Whatever the table and the limit of the receiver are, a block reads back as the fields that were
encoded. The receiver's table is empty afterwards. -/
theorem encode_ok (limit : Nat) (table : Table) (fields : List Field) :
    IsFieldBlock limit table (encode fields) fields ⟨[], 0⟩ := by
  refine .resize (first := [0b001_00000]) (maxSize := 0) (.short (by decide) (by decide))
    (Nat.zero_le _) ?_
  rw [Table.resize, evict_zero]
  refine .fields (Nat.zero_le _) ?_
  induction fields with
  | nil => exact .nil
  | cons field fields ih => exact .cons (encodeField_ok _ field) ih

/-- 4.2: a block that begins with the maximum size 0 is right after every change of the limit. -/
theorem encode_signals (lowest : Nat) (table : Table) (fields : List Field) :
    Signals lowest table (encode fields) :=
  .inr ⟨[0b001_00000], fields.flatMap encodeField, 0, rfl, .short (by decide) (by decide),
    Nat.zero_le _⟩

end Wandler.Hpack
