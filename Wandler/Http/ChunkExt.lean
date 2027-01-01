/-
The first line of a chunk (RFC 9112, 7.1), as the parser reads it: cutting at a CRLF, and what may
follow the size. `Wandler/Http/ChunkExtAgree.lean` proves that `isChunkExt` decides the rule of the
RFC.
-/
module

public import Wandler.Http.Uri

@[expose] public section

namespace Wandler

/-- What is before and after the first CRLF. -/
def cutCrlf : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: bs =>
    if b = 13 ∧ bs.head? = some 10 then some ([], bs.tail)
    else (cutCrlf bs).map fun (line, rest) => (b :: line, rest)

/-! ## Chunk extensions

Each function below reads something at the start of its argument, and returns what follows it. -/

/-- A `token`. -/
def afterToken (bs : Bytes) : Option Bytes :=
  if bs.head?.any Byte.isToken then some (bs.dropWhile Byte.isToken) else none

/-- The rest of a `quoted-string`, after its first quotation mark. -/
def afterQuoted : Bytes → Option Bytes
  | [] => none
  | [b] => if b = 34 then some [] else none
  | b :: c :: bs =>
    if b = 34 then some (c :: bs)
    else if b = 92 then if c.isFieldValue then afterQuoted bs else none
    else if b.isFieldValue then afterQuoted (c :: bs) else none

/-- The value of a chunk extension: a `token` or a `quoted-string`. -/
def afterExtValue (bs : Bytes) : Option Bytes :=
  if bs.head? = some 34 then afterQuoted bs.tail else afterToken bs

/-- One chunk extension: a semicolon and a name, and possibly an equals sign and a value. There may
be blanks around the signs. -/
def afterExtension (bs : Bytes) : Option Bytes :=
  let semicolon := bs.dropWhile Byte.isBlank
  if semicolon.head? = some 59 then
    match afterToken (semicolon.tail.dropWhile Byte.isBlank) with
    | none => none
    | some rest =>
      let equals := rest.dropWhile Byte.isBlank
      if equals.head? = some 61 then afterExtValue (equals.tail.dropWhile Byte.isBlank)
      else some rest
  else none

theorem afterToken_lt {bs rest : Bytes} (h : afterToken bs = some rest) :
    rest.length < bs.length := by
  unfold afterToken at h
  split at h
  · next hb =>
    cases h
    cases bs with
    | nil => cases hb
    | cons b bs =>
      rw [List.dropWhile_cons_of_pos (by simpa using hb)]
      have := (List.dropWhile_suffix (l := bs) Byte.isToken).length_le
      simp only [List.length_cons]; omega
  · cases h

theorem afterQuoted_lt {bs rest : Bytes} (h : afterQuoted bs = some rest) :
    rest.length < bs.length := by
  fun_induction afterQuoted bs <;> grind

theorem dropBlanks_le (bs : Bytes) : (bs.dropWhile Byte.isBlank).length ≤ bs.length :=
  (List.dropWhile_suffix _).length_le

theorem afterExtension_lt {bs rest : Bytes} (h : afterExtension bs = some rest) :
    rest.length < bs.length := by
  have tail : ∀ bs : Bytes, bs.tail.length ≤ bs.length := fun bs => by cases bs <;> simp
  have h1 := dropBlanks_le bs
  have h2 := dropBlanks_le (bs.dropWhile Byte.isBlank).tail
  have h3 := tail (bs.dropWhile Byte.isBlank)
  unfold afterExtension at h
  simp only at h
  split at h
  · split at h
    · cases h
    · next rest' ht =>
      have h4 := afterToken_lt ht
      have h5 := dropBlanks_le rest'
      have h6 := tail (rest'.dropWhile Byte.isBlank)
      have h7 := dropBlanks_le (rest'.dropWhile Byte.isBlank).tail
      have h8 := tail ((rest'.dropWhile Byte.isBlank).tail.dropWhile Byte.isBlank)
      split at h
      · unfold afterExtValue at h
        split at h
        · have := afterQuoted_lt h; omega
        · have := afterToken_lt h; omega
      · cases h; omega
  · cases h

/-- `chunk-ext`: any number of extensions. -/
def isChunkExt (bs : Bytes) : Bool :=
  if bs = [] then true
  else match _h : afterExtension bs with
    | none => false
    | some rest => isChunkExt rest
termination_by bs.length
decreasing_by exact afterExtension_lt _h

theorem isChunkExt_eq (bs : Bytes) :
    isChunkExt bs = if bs = [] then true else match afterExtension bs with
      | none => false
      | some rest => isChunkExt rest := by
  rw [isChunkExt]
  split
  · rfl
  · split <;> next h => rw [h]

end Wandler
