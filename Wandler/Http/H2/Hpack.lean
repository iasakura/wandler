/-
HPACK (RFC 7541) as the header compression of HTTP/2.

The rules of a connection take the header compression as an argument (`Compression` in
`Wandler/Http/H2/Connection.lean`). Here the argument is the relation of
`Wandler/Http/Hpack/Spec.lean`. A block of HPACK has at most one meaning, so every theorem that
asks this of the compression holds for HPACK.
-/
module

public import Wandler.Http.Hpack.Decode
public import Wandler.Http.H2.HistoryFacts

@[expose] public section

namespace Wandler.H2

/-- RFC 7541 as the header compression of a connection. RFC 9113, 4.3.1 and 6.5.2: the two tables
are empty when the connection is established, and may grow to 4096 octets, which is the initial
value of SETTINGS_HEADER_TABLE_SIZE. -/
def hpack : Compression where
  Table := Hpack.Table
  initial := ⟨[], 4096⟩
  IsFieldBlock := Hpack.IsFieldBlock
  Signals := Hpack.Signals

/-- HPACK reads a block in at most one way. -/
theorem hpack_unique : hpack.Unique := fun h h' => Hpack.IsFieldBlock.unique h h'

/-- What `receive` reads a block of the client with is the decoder of
`Wandler/Http/Hpack/Decode.lean`. -/
theorem decode_hpack (table : hpack.Table) (block : Bytes) :
    decode hpack table block = Hpack.decode serverSettings.headerTableSize table block := by
  cases read : Hpack.decode serverSettings.headerTableSize table block with
  | none =>
    exact decode_eq_none.2 fun fields after isBlock => by
      have found := Hpack.decode_iff.2 isBlock
      rw [read] at found
      cases found
  | some result => exact decode_eq_some hpack_unique (Hpack.decode_iff.1 read)

end Wandler.H2
