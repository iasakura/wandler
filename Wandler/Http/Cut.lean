/-
The request parser as the Go code computes it.

The Lean parser (`Wandler/Http/Message.lean`) says what a request is with lists: all lines, all
words of a line, all values of a name. The Go code cuts the first piece off a string and goes on with
the rest. Here are the functions that cut, and proofs that the Lean parser can be computed with them.
The proofs about the Go code then compare it with this form only.
-/
module

public import Wandler.Http.Message

@[expose] public section

namespace Wandler

/-! ## At a byte -/

theorem cutByte_eq_some {sep : Byte} {bs before after : Bytes} :
    cutByte sep bs = some (before, after) ↔ bs = before ++ sep :: after ∧ sep ∉ before := by
  induction bs generalizing before with
  | nil => simp [cutByte]
  | cons b bs ih =>
    rw [cutByte]
    by_cases h : b = sep
    · subst h
      rw [ite_eq_left rfl]
      constructor
      · intro e; cases e; simp
      · rintro ⟨e, hn⟩
        cases before with
        | nil => simp at e; simp [e]
        | cons c before => simp at e; exact absurd e.1.symm (by simpa using fun h => (hn (by simp [h])))
    · rw [ite_eq_right h]
      constructor
      · intro e
        obtain ⟨⟨before', after'⟩, e', e⟩ := Option.map_eq_some_iff.1 e
        cases e
        obtain ⟨rfl, hn⟩ := ih.1 e'
        exact ⟨rfl, by simpa using ⟨fun h' => h h'.symm, hn⟩⟩
      · rintro ⟨e, hn⟩
        cases before with
        | nil => simp at e; exact absurd e.1 h
        | cons c before =>
          simp only [List.cons_append, List.cons.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          rw [ih.2 ⟨rfl, fun h' => hn (by simp [h'])⟩]
          rfl

theorem cutByte_eq_none {sep : Byte} {bs : Bytes} : cutByte sep bs = none ↔ sep ∉ bs := by
  induction bs with
  | nil => simp [cutByte]
  | cons b bs ih =>
    rw [cutByte]
    by_cases h : b = sep
    · simp [h]
    · rw [ite_eq_right h, Option.map_eq_none_iff, ih]
      simp only [List.mem_cons, not_or]
      exact ⟨fun hn => ⟨fun h' => h h'.symm, hn⟩, fun hn => hn.2⟩

/-- A string is cut at its first `sep`. -/
theorem cutByte_append {sep : Byte} {before : Bytes} (h : sep ∉ before) (after : Bytes) :
    cutByte sep (before ++ sep :: after) = some (before, after) :=
  cutByte_eq_some.2 ⟨rfl, h⟩

theorem splitAt_eq_cutByte (sep : Byte) (bs : Bytes) :
    Bytes.splitAt sep bs = match cutByte sep bs with
      | none => [bs]
      | some (before, after) => before :: Bytes.splitAt sep after := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [Bytes.splitAt, cutByte]
    split
    · rfl
    · rw [ih]; cases cutByte sep bs <;> rfl

theorem cutByte_eq_while (sep : Byte) (bs : Bytes) :
    cutByte sep bs = match bs.dropWhile (· ≠ sep) with
      | [] => none
      | _ :: after => some (bs.takeWhile (· ≠ sep), after) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [cutByte, List.dropWhile_cons, List.takeWhile_cons]
    by_cases h : b = sep
    · simp [h]
    · rw [ite_eq_right h, ih]
      simp only [ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte]
      split <;> rfl

theorem splitAt_ne_nil (sep : Byte) (bs : Bytes) : Bytes.splitAt sep bs ≠ [] := by
  rw [splitAt_eq_cutByte]; split <;> simp

/-- The method, the target and the version of a request line. -/
def readRequestLine (line : Bytes) : Option (Bytes × Bytes × Bytes) :=
  match cutByte 32 line with
  | none => none
  | some (method, rest) =>
    match cutByte 32 rest with
    | none => none
    | some (target, version) =>
      if (method ≠ [] ∧ method.all Byte.isToken ∧ method ≠ ascii "CONNECT") ∧
          isTarget method target ∧ (version = ascii "HTTP/1.1" ∨ version = ascii "HTTP/1.0") then
        some (method, target, version)
      else none

theorem readField_eq (line : Bytes) :
    readField line = match cutByte 58 line with
      | none => none
      | some (name, value) =>
        if (name ≠ [] ∧ name.all Byte.isToken) ∧ (Bytes.trim value).all Byte.isFieldValue then
          some ⟨name, Bytes.trim value⟩
        else none := by
  rw [readField, cutByte_eq_while]
  cases line.dropWhile (· ≠ 58) with
  | nil => rfl
  | cons _ value => simp only [and_assoc]

/-! ## At the end of a line -/

/-- The first line and, if a CRLF ended it, what is after it. `none` if there is a CR or LF that is
not part of a CRLF. -/
def cutLine : Bytes → Option (Bytes × Option Bytes)
  | [] => some ([], none)
  | [b] => if b = 13 ∨ b = 10 then none else some ([b], none)
  | b :: b' :: bs =>
    if b = 13 then
      if b' = 10 then some ([], some bs) else none
    else if b = 10 then none
    else (cutLine (b' :: bs)).map fun (line, rest) => (b :: line, rest)

theorem cutLine_length {bs line rest : Bytes} (h : cutLine bs = some (line, some rest)) :
    rest.length < bs.length := by
  induction bs using cutLine.induct generalizing line with
  | case1 => cases h
  | case2 b hb => rw [cutLine, ite_eq_left hb] at h; cases h
  | case3 b hb => rw [cutLine, ite_eq_right hb] at h; cases h
  | case4 bs => simp only [cutLine, ↓reduceIte] at h; cases h; simp; omega
  | case5 b' bs hb' => simp only [cutLine, ↓reduceIte, hb'] at h; cases h
  | case6 b' bs h13 => simp [cutLine] at h
  | case7 b b' bs h13 h10 ih =>
    rw [cutLine, ite_eq_right h13, ite_eq_right h10] at h
    obtain ⟨⟨line', rest'⟩, h', e⟩ := Option.map_eq_some_iff.1 h
    cases e
    have := ih h'
    simp at this ⊢; omega

theorem splitLines_eq (bs : Bytes) :
    splitLines bs = match cutLine bs with
      | none => none
      | some (line, none) => some [line]
      | some (line, some rest) => (splitLines rest).map (line :: ·) := by
  induction bs using cutLine.induct with
  | case1 => rfl
  | case2 b hb => rw [cutLine, splitLines, ite_eq_left hb, ite_eq_left hb]
  | case3 b hb => rw [cutLine, splitLines, ite_eq_right hb, ite_eq_right hb]
  | case4 bs => simp [cutLine, splitLines]
  | case5 b' bs hb' => simp only [cutLine, splitLines, ↓reduceIte, ite_eq_right hb']
  | case6 b' bs h13 => simp [cutLine, splitLines]
  | case7 b b' bs h13 h10 ih =>
    rw [cutLine, splitLines, ite_eq_right h13, ite_eq_right h10, ite_eq_right h13, ite_eq_right h10,
      ih]
    cases cutLine (b' :: bs) with
    | none => rfl
    | some x =>
      obtain ⟨line, rest⟩ := x
      cases rest with
      | none => rfl
      | some rest => simp only [Option.map_some]; cases splitLines rest <;> rfl

/-- The fields on the lines of `rest`, after the fields read so far. -/
def readFields (fields : List Field) : Option Bytes → Option (List Field)
  | none => some fields
  | some rest => ((splitLines rest).bind (·.mapM readField)).map (fields ++ ·)

theorem readFields_some (fields : List Field) (bs : Bytes) :
    readFields fields (some bs) = match cutLine bs with
      | none => none
      | some (line, rest) =>
        match readField line with
        | none => none
        | some field => readFields (fields ++ [field]) rest := by
  rw [readFields, splitLines_eq]
  cases cutLine bs with
  | none => rfl
  | some x =>
    obtain ⟨line, rest⟩ := x
    cases rest with
    | none =>
      simp only [Option.bind_some, List.mapM_cons, List.mapM_nil, readFields]
      cases readField line <;> simp
    | some rest =>
      simp only [readFields]
      cases splitLines rest with
      | none => cases readField line <;> rfl
      | some lines =>
        simp only [Option.map_some, Option.bind_some, List.mapM_cons]
        cases readField line with
        | none => rfl
        | some field => cases lines.mapM readField <;> simp

/-! ## Values of a name -/

theorem values_append (before after : List Field) (name : Bytes) :
    Fields.values (before ++ after) name = Fields.values before name ++ Fields.values after name := by
  simp [Fields.values]

theorem values_single (field : Field) (name : Bytes) :
    Fields.values [field] name = if Bytes.toLower field.name = name then [field.value] else [] := by
  by_cases h : Bytes.toLower field.name = name <;> simp [Fields.values, h]

theorem values_length (fields : List Field) (name : Bytes) :
    (Fields.values fields name).length ≤ fields.length := by
  simpa [Fields.values] using List.length_filter_le _ fields

/-- `field` says that the client wants the connection closed. -/
def Field.wantsClose (field : Field) : Bool :=
  decide (Bytes.toLower field.name = ascii "connection") &&
    decide (Bytes.toLower field.value = ascii "close")

theorem wantsClose_eq (r : Request) :
    r.wantsClose = (decide (r.proto = ascii "HTTP/1.0") || r.fields.any Field.wantsClose) := by
  rw [Request.wantsClose]
  congr 1
  induction r.fields with
  | nil => rfl
  | cons field fields ih =>
    rw [show field :: fields = [field] ++ fields from rfl, values_append, values_single,
      List.any_append, List.any_append, ih]
    by_cases h : Bytes.toLower field.name = ascii "connection" <;> simp [Field.wantsClose, h]

/-! ## The head -/

/-- The length of the body, if it is not too long. -/
def shortBodyLength (fields : List Field) : Option Nat :=
  (Fields.bodyLength fields).filter (· ≤ maxBody)

theorem readLines_eq (head : Bytes) :
    readLines head = match cutLine head with
      | none => none
      | some (line, rest) => (readFields [] rest).map (line, ·) := by
  rw [readLines, splitLines_eq]
  cases cutLine head with
  | none => rfl
  | some x =>
    obtain ⟨line, rest⟩ := x
    cases rest with
    | none => rfl
    | some rest =>
      simp only [readFields]
      cases splitLines rest with
      | none => rfl
      | some lines => simp

/-- The number that the digits `bs` continue, if `n` was read before them. -/
def digitsFrom (n : Nat) (bs : Bytes) : Nat := bs.foldl (fun n b => 10 * n + (b.toNat - 48)) n

theorem le_digitsFrom (n : Nat) (bs : Bytes) : n ≤ digitsFrom n bs := by
  induction bs generalizing n with
  | nil => exact Nat.le_refl n
  | cons b bs ih => exact Nat.le_trans (by omega) (ih (10 * n + (b.toNat - 48)))

theorem shortBodyLength_eq (fields : List Field) :
    shortBodyLength fields =
      if Fields.values fields (ascii "transfer-encoding") ≠ [] then none
      else match Fields.values fields (ascii "content-length") with
        | [] => some 0
        | [value] =>
          if value ≠ [] ∧ value.all Byte.isDigit ∧ digitsFrom 0 value ≤ maxBody then
            some (digitsFrom 0 value)
          else none
        | _ => none := by
  rw [shortBodyLength, Fields.bodyLength]
  split
  · rfl
  · cases Fields.values fields (ascii "content-length") with
    | nil => rfl
    | cons value values =>
      cases values with
      | cons _ _ => rfl
      | nil =>
        simp only [Bytes.toNat?, digitsFrom]
        by_cases h : value ≠ [] ∧ value.all Byte.isDigit
        · rw [ite_eq_left h, Option.filter_some]
          grind
        · rw [ite_eq_right h, Option.filter_none]
          grind

theorem shortBodyLength_le {fields : List Field} {n : Nat} (h : shortBodyLength fields = some n) :
    n ≤ maxBody := by
  simpa using (Option.filter_eq_some_iff.1 h).2

/-- How the body is delimited, if its declared length is not too long. -/
def shortBodyKind (fields : List Field) : Option BodyKind :=
  (Fields.bodyKind fields).filter fun kind =>
    match kind with
    | .length n => n ≤ maxBody
    | .chunked => true

/-- `shortBodyKind`, as the Go code computes it: the transfer coding first. -/
theorem shortBodyKind_eq (fields : List Field) :
    shortBodyKind fields =
      if Fields.values fields (ascii "transfer-encoding") ≠ [] then
        if (Fields.values fields (ascii "transfer-encoding")).length = 1 ∧
            Bytes.toLower ((Fields.values fields (ascii "transfer-encoding")).headD []) =
              ascii "chunked" ∧
            (Fields.values fields (ascii "content-length")).length = 0 then
          some .chunked
        else none
      else (shortBodyLength fields).map .length := by
  rw [shortBodyKind, Fields.bodyKind, shortBodyLength]
  cases hte : Fields.values fields (ascii "transfer-encoding") with
  | nil =>
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    cases Fields.bodyLength fields with
    | none => rfl
    | some n => by_cases hn : n ≤ maxBody <;> simp [Option.filter, hn]
  | cons coding codings =>
    cases codings with
    | cons _ _ => simp [Option.filter]
    | nil =>
      simp only [ne_eq, List.cons_ne_self, not_false_eq_true, ↓reduceIte, List.length_cons,
        List.length_nil, Nat.zero_add, List.headD_cons, true_and, List.length_eq_zero_iff]
      split <;> simp [Option.filter]

/-- The request with these fields and no body, and how its body is delimited. -/
def requestWith (method target version : Bytes) (fields : List Field) :
    Option (Request × BodyKind) :=
  match shortBodyKind fields with
  | none => none
  | some kind =>
    if hostOk version (Fields.values fields (ascii "host")) ∧
        (kind = .chunked → version = ascii "HTTP/1.1") then
      some (⟨method, target, fields, [], version⟩, kind)
    else none

/-- `requestWith`, in the order of the Go code: the transfer coding first, then the host. -/
theorem requestWith_eq (method target version : Bytes) (fields : List Field) :
    requestWith method target version fields = match shortBodyKind fields with
      | none => none
      | some kind =>
        if kind = .chunked ∧ ¬ version = ascii "HTTP/1.1" then none
        else if hostOk version (Fields.values fields (ascii "host")) = true then
          some (⟨method, target, fields, [], version⟩, kind)
        else none := by
  unfold requestWith
  cases shortBodyKind fields with
  | none => rfl
  | some kind =>
    dsimp only
    by_cases hv : kind = .chunked ∧ ¬ version = ascii "HTTP/1.1"
    · rw [ite_eq_left hv, ite_eq_right fun h => hv.2 (h.2 hv.1)]
    · rw [ite_eq_right hv]
      by_cases hh : hostOk version (Fields.values fields (ascii "host")) = true
      · rw [ite_eq_left hh, ite_eq_left ⟨hh, fun hk => Decidable.byContradiction fun h => hv ⟨hk, h⟩⟩]
      · rw [ite_eq_right hh, ite_eq_right fun h => hh h.1]

theorem shortBodyKind_le {fields : List Field} {n : Nat}
    (h : shortBodyKind fields = some (.length n)) : n ≤ maxBody := by
  simpa using (Option.filter_eq_some_iff.1 h).2

/-- A request's head, step by step. -/
theorem readRequestHead_eq (head : Bytes) :
    readRequestHead head = match cutLine head with
      | none => none
      | some (line, rest) =>
        match readRequestLine line with
        | none => none
        | some (method, target, version) =>
          (readFields [] rest).bind (requestWith method target version) := by
  rw [readRequestHead, readLines_eq]
  cases cutLine head with
  | none => rfl
  | some x =>
    obtain ⟨line, rest⟩ := x
    simp only [readRequestLine]
    cases readFields [] rest with
    | none => simp only [Option.map_none, Option.bind_none]; repeat' split <;> try rfl
    | some fields =>
      simp only [Option.map_some, Option.bind_some, splitAt_eq_cutByte 32 line]
      cases cutByte 32 line with
      | none => rfl
      | some x =>
        obtain ⟨method, rest⟩ := x
        simp only [splitAt_eq_cutByte 32 rest]
        cases cutByte 32 rest with
        | none => rfl
        | some x =>
          obtain ⟨target, version⟩ := x
          dsimp only
          rw [splitAt_eq_cutByte 32 version]
          cases hv : cutByte 32 version with
          | some x =>
            obtain ⟨word, more⟩ := x
            have hv1 : version ≠ ascii "HTTP/1.1" := by
              rintro rfl
              rw [show cutByte 32 (ascii "HTTP/1.1") = none by decide] at hv; cases hv
            have hv0 : version ≠ ascii "HTTP/1.0" := by
              rintro rfl
              rw [show cutByte 32 (ascii "HTTP/1.0") = none by decide] at hv; cases hv
            simp only [hv1, hv0, or_self, and_false, ↓reduceIte]
            cases h : Bytes.splitAt 32 more with
            | nil => exact absurd h (splitAt_ne_nil 32 more)
            | cons _ _ => rfl
          | none =>
            simp only [requestWith, shortBodyKind]
            cases Fields.bodyKind fields with
            | none => simp only [Option.filter_none]; split <;> rfl
            | some kind =>
              cases kind with
              | length n =>
                simp only [Option.filter_some, BodyKind.ok, decide_eq_true_eq]
                grind
              | chunked =>
                simp only [Option.filter_some, BodyKind.ok, decide_eq_true_eq, forall_const,
                  ↓reduceIte]
                grind

/-! ## The line of a chunk

What the functions of `Wandler/Http/ChunkExt.lean` return, given the bytes that a loop passed. -/

/-- A loop that looks for the first CRLF has passed `pre`. -/
def NoCrlf (pre post : Bytes) : Prop :=
  cutCrlf (pre ++ post) = (cutCrlf post).map fun (line, rest) => (pre ++ line, rest)

theorem NoCrlf.step {pre post : Bytes} {b : Byte} (h : NoCrlf pre (b :: post))
    (hb : ¬ (b = 13 ∧ post.head? = some 10)) : NoCrlf (pre ++ [b]) post := by
  unfold NoCrlf at h ⊢
  rw [List.append_assoc, List.singleton_append, h, cutCrlf, ite_eq_right hb, Option.map_map]
  congr 1; funext x; simp

/-- There is no CRLF in one byte. -/
theorem NoCrlf.readLine_end {left : Nat} {pre post : Bytes} (h : NoCrlf pre post)
    (hpost : post.length < 2) :
    readLine left (pre ++ post) = if left ≤ (pre ++ post).length then .bad else .more := by
  have hnone : cutCrlf post = none := by
    match post, hpost with
    | [], _ => rfl
    | [b], _ => simp [cutCrlf]
  rw [readLine, h, hnone]; rfl

theorem NoCrlf.readLine_crlf {left : Nat} {pre rest : Bytes} (h : NoCrlf pre (13 :: 10 :: rest))
    (hleft : pre.length + 2 ≤ left) : readLine left (pre ++ 13 :: 10 :: rest) = .done pre rest := by
  rw [readLine, h, show cutCrlf (13 :: 10 :: rest) = some ([], rest) by simp [cutCrlf]]
  simp [hleft]

/-- A line that goes on after `left` bytes. -/
theorem NoCrlf.readLine_long {left : Nat} {pre post : Bytes} (h : NoCrlf pre post)
    (hpost : 2 ≤ post.length) (hleft : left < pre.length + 2) :
    readLine left (pre ++ post) = .bad := by
  rw [readLine, h]
  cases cutCrlf post with
  | none => exact ite_eq_left (by rw [List.length_append]; omega)
  | some x =>
    obtain ⟨line, rest⟩ := x
    exact ite_eq_right (by simp only [List.length_append]; omega)

theorem readLine_zero (bs : Bytes) : readLine 0 bs = .bad := by
  unfold readLine
  cases cutCrlf bs with
  | none => exact ite_eq_left (Nat.zero_le _)
  | some x => exact ite_eq_right (by omega)

theorem afterQuoted_quote (rest : Bytes) : afterQuoted (34 :: rest) = some rest := by
  cases rest <;> simp [afterQuoted]

theorem afterQuoted_backslash (c : Byte) (rest : Bytes) :
    afterQuoted (92 :: c :: rest) = if c.isFieldValue then afterQuoted rest else none := by
  rw [afterQuoted, ite_eq_right (by decide), ite_eq_left rfl]

theorem afterQuoted_byte {b : Byte} (rest : Bytes) (h34 : b ≠ 34) (h92 : b ≠ 92) :
    afterQuoted (b :: rest) = if b.isFieldValue then afterQuoted rest else none := by
  cases rest with
  | nil =>
    show (if b = 34 then some [] else none) = if b.isFieldValue then none else none
    rw [ite_eq_right h34]; split <;> rfl
  | cons c rest => rw [afterQuoted, ite_eq_right h34, ite_eq_right h92]

/-! ## Chunked bodies -/

/-- One step of `readTrailersFuel`, with enough fuel for the bytes that are left. -/
theorem readTrailersFuel_step {fuel left : Nat} {body bs : Bytes} (hf : bs.length < fuel) :
    readTrailersFuel fuel left body bs = match readLine left bs with
      | .more => .more
      | .bad => .bad
      | .done line rest =>
        if line = [] then .done body rest
        else if (readField line).isSome then
          readTrailersFuel (fuel - 1) (left - (line.length + 2)) body rest
        else .bad := by
  cases fuel with
  | zero => omega
  | succ fuel => rfl

/-- One step of `readChunksFuel`, with enough fuel for the bytes that are left. -/
theorem readChunksFuel_step {fuel left : Nat} {body bs : Bytes} (hf : bs.length < fuel) :
    readChunksFuel fuel left body bs = match readLine left bs with
      | .more => .more
      | .bad => .bad
      | .done line rest =>
        match readChunkSize line with
        | none => .bad
        | some n =>
          if n = 0 then readTrailers (left - (line.length + 2)) body rest
          else if maxBody < body.length + n then .bad
          else if rest.length < n + 2 then .more
          else if (rest.drop n).take 2 = crlf then
            readChunksFuel (fuel - 1) (left - (line.length + 4)) (body ++ rest.take n)
              (rest.drop (n + 2))
          else .bad := by
  cases fuel with
  | zero => omega
  | succ fuel => rfl

theorem hexadecimal_snoc (digits : Bytes) (digit : Byte) :
    hexadecimal (digits ++ [digit]) = 16 * hexadecimal digits + hexDigit digit := by
  simp [hexadecimal]

/-- More digits do not make a number smaller. -/
theorem hexadecimal_append (digits more : Bytes) :
    hexadecimal digits ≤ hexadecimal (digits ++ more) := by
  have key : ∀ (more : Bytes) (n : Nat),
      n ≤ more.foldl (fun n digit => 16 * n + hexDigit digit) n := by
    intro more
    induction more with
    | nil => exact fun n => Nat.le_refl n
    | cons d more ih => exact fun n => Nat.le_trans (by omega) (ih (16 * n + hexDigit d))
  rw [hexadecimal, hexadecimal, List.foldl_append]
  exact key more _

/-- The digits that a loop has passed are the hexadecimal digits at the start, once the next byte is
none. -/
theorem takeWhile_split {p : Byte → Bool} {pre post : Bytes} (hpre : pre.all p = true)
    (hpost : post.head?.any p = false) :
    (pre ++ post).takeWhile p = pre ∧ (pre ++ post).dropWhile p = post := by
  rw [List.takeWhile_append_of_pos fun b hb => List.all_eq_true.1 hpre b hb,
    List.dropWhile_append_of_pos fun b hb => List.all_eq_true.1 hpre b hb]
  cases post with
  | nil => simp
  | cons b post =>
    have hb : p b = false := by simpa using hpost
    rw [List.takeWhile_cons_of_neg (by simp [hb]), List.dropWhile_cons_of_neg (by simp [hb])]
    simp

/-- What `afterToken` returns, given the bytes of a token that a loop passed. -/
theorem afterToken_eq {pre post : Bytes} (hpre : pre.all Byte.isToken = true)
    (hpost : post.head?.any Byte.isToken = false) :
    afterToken (pre ++ post) = if pre = [] then none else some post := by
  rw [afterToken, (takeWhile_split hpre hpost).2]
  cases pre with
  | nil => rw [List.nil_append, hpost]; rfl
  | cons b pre =>
    simp only [List.all_cons, Bool.and_eq_true] at hpre
    simp [hpre.1]

/-- What `readChunkSize` returns, given the digits that a loop passed. -/
theorem readChunkSize_eq {pre post : Bytes} (hpre : pre.all Byte.isHex = true)
    (hpost : post.head?.any Byte.isHex = false) :
    readChunkSize (pre ++ post) =
      if pre ≠ [] ∧ isChunkExt post then some (hexadecimal pre) else none := by
  obtain ⟨ht, hd⟩ := takeWhile_split hpre hpost
  rw [readChunkSize, ht, hd]

/-- The size is at least what the first digits say. -/
theorem readChunkSize_le {pre post : Bytes} {n : Nat} (hpre : pre.all Byte.isHex = true)
    (h : readChunkSize (pre ++ post) = some n) : hexadecimal pre ≤ n := by
  rw [readChunkSize] at h
  split at h
  · cases h
    rw [List.takeWhile_append_of_pos fun b hb => List.all_eq_true.1 hpre b hb]
    exact hexadecimal_append _ _
  · cases h

/-- The data of a chunk and the two bytes after it. -/
theorem chunk_split {rest : Bytes} {n : Nat} (h : n + 2 ≤ rest.length) :
    ∃ data c c' after, rest = data ++ c :: c' :: after ∧ data.length = n := by
  have hlen : 2 ≤ (rest.drop n).length := by rw [List.length_drop]; omega
  generalize hd : rest.drop n = tail at hlen
  match tail, hlen with
  | c :: c' :: after, _ =>
    exact ⟨rest.take n, c, c', after, by rw [← hd, List.take_append_drop],
      by rw [List.length_take]; omega⟩

end Wandler
