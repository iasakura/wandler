/-
Checked examples of the definitions of `Wandler/Http/Hpack`: section C.1 of RFC 7541, and blocks
that a decoder must refuse. The other examples of the RFC are in `Wandler/Http/Hpack/Examples.lean`.
-/
import Wandler.Http.Hpack.Encode
import Wandler.Http.Hpack.Examples

namespace Wandler.Hpack.Tests

open Examples (hex)

/-! ## C.1: integers -/

/-- C.1.1: 10 with a prefix of 5 bits. -/
example : IsInteger 5 0b000_00000 [0b000_01010] 10 := .short (by decide) (by decide)

/-- C.1.2: 1337 with a prefix of 5 bits. -/
example : IsInteger 5 0b000_00000 [0b000_11111, 0b1_0011010, 0b0_0001010] 1337 :=
  .long (n := 1306) (by decide) (.more (n := 10) (by decide) (.last (by decide)))

/-- C.1.3: 42 at the start of an octet. -/
example : IsInteger 8 0b00000000 [0b00101010] 42 := .short (by decide) (by decide)

/-- 5.1: octets that add zero are allowed. This is 1337 again. -/
example : IsInteger 5 0b000_00000 [0b000_11111, 0b1_0011010, 0b1_0001010, 0b1_0000000, 0] 1337 :=
  .long (n := 1306) (by decide)
    (.more (n := 10) (by decide) (.more (n := 0) (by decide) (.more (n := 0) (by decide)
      (.last (by decide)))))

/-! ## Blocks without a meaning -/

/-- The block has no meaning for a receiver with this table. -/
def refused (block : String) (table : Table := ⟨[], 4096⟩) : Bool :=
  decode 4096 table (hex block) = none

example {block : String} {table : Table} (h : refused block table) :
    ¬ ∃ fields after, IsFieldBlock 4096 table (hex block) fields after := by
  rintro ⟨fields, after, h'⟩
  simp [refused, decode_iff.2 h'] at h

-- 2.3.3: an index beyond the tables
#guard refused "be"
#guard refused "7e 0161"
-- 6.1: the index 0
#guard refused "80"
-- a string or an integer that goes on after the end of the block
#guard refused "4003 6162"
#guard refused "ff80 80"
-- 5.2: 8 bits of padding, padding with a 0, and the code of EOS
#guard refused "0001 6181 ff"
#guard refused "0001 6181 18"
#guard refused "0001 6184 ffff ffff"
-- 4.2, 6.3: a table that is too large, and a change after the first field
#guard refused "3fe2 1f"
#guard refused "8220"
-- RFC 9113, 4.3.1: the table is larger than the limit, and the block does not begin with a change
#guard refused "82" ⟨[], 8192⟩

/-! ## Blocks at the limits -/

def x : Field := ⟨ascii "x", ascii "y"⟩

-- 5.2: 7 bits of padding, after codes of 5, 6 and 6 bits
#guard decode 4096 ⟨[], 4096⟩ (hex "0001 6183 03cf 7f") =
  some ([⟨ascii "a", ascii "088"⟩], ⟨[], 4096⟩)
-- 6.3: the largest table, two changes, and a change that lets the next block through
#guard decode 4096 ⟨[x], 4096⟩ (hex "3fe1 1f") = some ([], ⟨[x], 4096⟩)
#guard decode 4096 ⟨[x], 4096⟩ (hex "203f e11f") = some ([], ⟨[], 4096⟩)
#guard decode 4096 ⟨[x], 8192⟩ (hex "3fe1 1fbe") = some ([x], ⟨[x], 4096⟩)
-- 4.4: an entry that is larger than the table empties it
#guard decode 4096 ⟨[x], 34⟩ (hex "4001 7a02 7a7a") = some ([⟨ascii "z", ascii "zz"⟩], ⟨[], 34⟩)

/-! ## The encoder -/

#guard encode [x] = hex "2000 0178 0179"
#guard decode 4096 ⟨[x], 8192⟩ (encode [x, x]) = some ([x, x], ⟨[], 0⟩)

end Wandler.Hpack.Tests
