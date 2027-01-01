/-
The bytes of a response that is sent in parts: its head, which says `Transfer-Encoding: chunked`,
then a chunk for each part of the body, and then the last chunk (RFC 9112, 7.1).

`renders_chunks`: however the body was cut into chunks, these bytes are the response, for a client
that speaks HTTP/1.1.
-/
module

public import Wandler.Http.ChunkAgree
public import Wandler.Http.Progress

@[expose] public section

namespace Wandler

/-! ## What the server writes -/

/-- The number in hexadecimal digits, without zeros before it. -/
def Bytes.ofHex (n : Nat) : Bytes := (Nat.toDigits 16 n).map fun c => BitVec.ofNat 8 c.toNat

/-- The chunk with the content `data`. -/
def chunk (data : Bytes) : Bytes := Bytes.ofHex data.length ++ crlf ++ data ++ crlf

/-- The last chunk and the end of the body, without trailer fields. -/
def lastChunk : Bytes := ascii "0\r\n\r\n"

def chunkedField : Field := ⟨ascii "Transfer-Encoding", ascii "chunked"⟩

/-- The head of `v`, when its body follows in chunks. It is the head that `Response.render` writes,
with `Transfer-Encoding` in place of `Content-Length`. The body of `v` does not matter. -/
def Response.renderChunkedHead (now : Nat) (closing : Bool) (v : Response) : Bytes :=
  renderHead (statusLine v)
    ([chunkedField] ++ (if now < endOfDates then [dateField now] else []) ++ v.sentFields ++
      if closing then [closeField] else []) ++ crlf2

/-! ## It reads back -/

/-- The digit `k`. -/
theorem Bytes.ofHex_digit (k : Nat) (h : k < 16) :
    Bytes.ofHex k = ((ascii "0123456789abcdef").drop k).take 1 := by
  rw [Bytes.ofHex, Nat.toDigits_of_lt_base h]
  match k with
  | 0 => rw [Nat.digitChar_eq_zero.2 rfl]; rfl
  | 1 => rw [Nat.digitChar_eq_one.2 rfl]; rfl
  | 2 => rw [Nat.digitChar_eq_two.2 rfl]; rfl
  | 3 => rw [Nat.digitChar_eq_three.2 rfl]; rfl
  | 4 => rw [Nat.digitChar_eq_four.2 rfl]; rfl
  | 5 => rw [Nat.digitChar_eq_five.2 rfl]; rfl
  | 6 => rw [Nat.digitChar_eq_six.2 rfl]; rfl
  | 7 => rw [Nat.digitChar_eq_seven.2 rfl]; rfl
  | 8 => rw [Nat.digitChar_eq_eight.2 rfl]; rfl
  | 9 => rw [Nat.digitChar_eq_nine.2 rfl]; rfl
  | 10 => rw [Nat.digitChar_eq_a.2 rfl]; rfl
  | 11 => rw [Nat.digitChar_eq_b.2 rfl]; rfl
  | 12 => rw [Nat.digitChar_eq_c.2 rfl]; rfl
  | 13 => rw [Nat.digitChar_eq_d.2 rfl]; rfl
  | 14 => rw [Nat.digitChar_eq_e.2 rfl]; rfl
  | 15 => rw [Nat.digitChar_eq_f.2 rfl]; rfl
  | k + 16 => omega

/-- The digits of a number, from its last digit. -/
theorem Bytes.ofHex_step (n : Nat) (h : 16 ≤ n) :
    Bytes.ofHex n = Bytes.ofHex (n / 16) ++ Bytes.ofHex (n % 16) := by
  rw [Bytes.ofHex, Bytes.ofHex, Bytes.ofHex, ← List.map_append,
    Nat.toDigits_append_toDigits (by decide) (by omega) (by omega), Nat.div_add_mod]

theorem Bytes.ofHex_digits (n : Nat) :
    Bytes.ofHex n ≠ [] ∧ (Bytes.ofHex n).all Byte.isHex = true ∧
      hexadecimal (Bytes.ofHex n) = n := by
  have one (n : Nat) (h : n < 16) : Bytes.ofHex n ≠ [] ∧ (Bytes.ofHex n).all Byte.isHex = true ∧
      hexadecimal (Bytes.ofHex n) = n := by
    have all : ∀ k : Fin 16, ((ascii "0123456789abcdef").drop k).take 1 ≠ [] ∧
        (((ascii "0123456789abcdef").drop k).take 1).all Byte.isHex = true ∧
        hexadecimal (((ascii "0123456789abcdef").drop k).take 1) = k := by decide
    rw [Bytes.ofHex_digit n h]
    exact all ⟨n, h⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 16
    · exact one n h
    · obtain ⟨ne, hex, value⟩ := ih (n / 16) (by omega)
      obtain ⟨-, hex', value'⟩ := one (n % 16) (by omega)
      rw [Bytes.ofHex_step n (by omega)]
      refine ⟨by simp [ne], by rw [List.all_append, hex, hex']; rfl, ?_⟩
      have digit : Bytes.ofHex (n % 16) =
          [BitVec.ofNat 8 (Nat.digitChar (n % 16)).toNat] := by
        rw [Bytes.ofHex, Nat.toDigits_of_lt_base (by omega)]; rfl
      rw [digit] at value' ⊢
      simp only [hexadecimal, List.foldl_append, List.foldl_cons, List.foldl_nil] at value value' ⊢
      omega

theorem chunk_eq (data rest : Bytes) :
    chunk data ++ rest = Bytes.ofHex data.length ++ (crlf ++ (data ++ (crlf ++ rest))) := by
  simp [chunk]

theorem readPartsFuel_chunks {chunks : List Bytes} (notEmpty : ∀ data ∈ chunks, data ≠ [])
    (before rest : Bytes) (fuel : Nat) (enough : chunks.length < fuel) :
    readPartsFuel fuel before (chunks.flatMap chunk ++ lastChunk ++ rest) =
      (before ++ chunks.flatten, .done () rest) := by
  induction chunks generalizing before fuel with
  | nil =>
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have := readPartsFuel_chunk fuel before (size := ascii "0") (data := []) (by decide) (by decide)
      (by decide) rest
    rw [ite_eq_left (by decide)] at this
    rw [List.flatMap_nil, List.nil_append, show lastChunk = ascii "0" ++ (crlf ++ crlf) by decide]
    simpa using this
  | cons data chunks ih =>
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨ne, hex, value⟩ := Bytes.ofHex_digits data.length
    have := readPartsFuel_chunk fuel before ne hex value.symm
      (chunks.flatMap chunk ++ lastChunk ++ rest)
    rw [ite_eq_right (by
      rw [value]; exact fun h => notEmpty data (by simp) (List.length_eq_zero_iff.1 h)),
      ih (fun d hd => notEmpty d (by simp [hd])) _ _ (by simpa using enough), ← chunk_eq] at this
    simpa [List.append_assoc] using this

theorem readParts_chunks {chunks : List Bytes} (notEmpty : ∀ data ∈ chunks, data ≠ [])
    (rest : Bytes) :
    readParts (chunks.flatMap chunk ++ lastChunk ++ rest) = (chunks.flatten, .done () rest) := by
  have enough : chunks.length ≤ (chunks.flatMap chunk).length := by
    clear notEmpty
    induction chunks with
    | nil => simp
    | cons data chunks ih => simp only [List.length_cons, List.flatMap_cons, List.length_append,
        chunk, show crlf.length = 2 from rfl]; omega
  rw [readParts, readPartsFuel_chunks notEmpty [] rest _ (by
    simp only [List.length_append]; omega)]
  simp

/-- A response with a body, sent in chunks to a client that speaks HTTP/1.1, is what a client gets
of it. `chunks` are the parts of its body, in order. None of them is empty: a chunk without content
is the last one. -/
theorem renders_chunks {question : Question} {v : Response} (valid : v.Valid)
    (hasBody : v.noBody = false) (notHead : question.method ≠ ascii "HEAD")
    (version : question.version = ascii "HTTP/1.1") (now : Nat) (closing : Bool)
    {chunks : List Bytes} (notEmpty : ∀ data ∈ chunks, data ≠ [])
    (whole : chunks.flatten = v.body) :
    Renders question (v.onWire question.method)
      (v.renderChunkedHead now closing ++ chunks.flatMap chunk ++ lastChunk) := by
  intro rest
  have chunkedWellFormed : chunkedField.WellFormed := by decide
  have closeWellFormed : closeField.WellFormed := by decide
  have isReserved : chunkedField.isReserved = true ∧ closeField.isReserved = true := by decide
  have dateReserved : (dateField now).isReserved = true := by
    show reservedNames.contains (Bytes.toLower (ascii "Date")) = true; decide
  unfold Response.renderChunkedHead
  generalize hfields : [chunkedField] ++ (if now < endOfDates then [dateField now] else []) ++
    v.sentFields ++ (if closing then [closeField] else []) = fields
  have wellFormed : ∀ f ∈ fields, f.WellFormed := by
    intro f hf
    subst hfields
    simp only [List.mem_append] at hf
    rcases hf with ((hf | hf) | hf) | hf
    · rw [List.mem_singleton.1 hf]; exact chunkedWellFormed
    · split at hf
      · rw [List.mem_singleton.1 hf]; exact dateField_wellFormed now
      · simp at hf
    · exact sentFields_wellFormed valid f hf
    · split at hf
      · rw [List.mem_singleton.1 hf]; exact closeWellFormed
      · simp at hf
  have own {name : Bytes} (hn : name ∈ reservedNames) : Fields.values v.sentFields name = [] :=
    values_addable (sentFields_addable valid) hn
  have coding : Fields.values fields (ascii "transfer-encoding") = [ascii "chunked"] := by
    have e1 : Fields.values [chunkedField] (ascii "transfer-encoding") = [ascii "chunked"] := by
      decide
    have e2 : Fields.values [dateField now] (ascii "transfer-encoding") = [] := by
      show (List.filter _ _).map _ = []
      rw [List.filter_cons_of_neg (by
        show ¬ decide (Bytes.toLower (ascii "Date") = ascii "transfer-encoding") = true; decide)]
      rfl
    have e3 : Fields.values [closeField] (ascii "transfer-encoding") = [] := by decide
    subst hfields
    rw [values_append, values_append, values_append, e1, own (by simp [reservedNames])]
    split <;> split <;>
      simp [e2, e3, show Fields.values [] (ascii "transfer-encoding") = [] from rfl]
  have length : Fields.values fields (ascii "content-length") = [] := by
    have e1 : Fields.values [chunkedField] (ascii "content-length") = [] := by decide
    have e2 : Fields.values [dateField now] (ascii "content-length") = [] := by
      show (List.filter _ _).map _ = []
      rw [List.filter_cons_of_neg (by
        show ¬ decide (Bytes.toLower (ascii "Date") = ascii "content-length") = true; decide)]
      rfl
    have e3 : Fields.values [closeField] (ascii "content-length") = [] := by decide
    subst hfields
    rw [values_append, values_append, values_append, e1, own (by simp [reservedNames])]
    split <;> split <;> simp [e2, e3, show Fields.values [] (ascii "content-length") = [] from rfl]
  have kept : fields.filter (!·.isReserved) = v.sentFields := by
    have h3 : v.sentFields.filter (!·.isReserved) = v.sentFields :=
      List.filter_eq_self.2 fun f hf => by simp [(sentFields_addable valid f hf).not_reserved]
    subst hfields
    split <;> split <;> simp [isReserved.1, isReserved.2, dateReserved, h3]
  have head : readResponseHead question (renderHead (statusLine v) fields) =
      some (⟨v.status, v.sentFields, []⟩, .chunked) := by
    have hs := valid.1
    unfold readResponseHead
    rw [readLines_renderHead (statusLine_plain v) wellFormed]
    simp only [readStatusLine_statusLine valid, coding, length, kept]
    rw [ite_eq_right (by omega), ite_eq_right (by
      rintro (h | h)
      · exact notHead h
      · rw [(noBody_iff v).2 h] at hasBody; cases hasBody),
      ite_eq_left ⟨by decide, version⟩]
  have all : parse none (readResponseHead question) readResponseBody
      (renderHead (statusLine v) fields ++ crlf2 ++ chunks.flatMap chunk ++ lastChunk ++ rest) =
        .done (⟨v.status, v.sentFields, []⟩, v.body) rest := by
    unfold parse
    rw [List.append_assoc _ (chunks.flatMap chunk), List.append_assoc _ _ rest,
      splitHead_renderHead (statusLine_plain v) wellFormed]
    have body := readParts_chunks notEmpty rest
    rw [List.append_assoc] at body
    simp [head, readResponseBody, body, whole]
  rw [parseResponse, all, Response.onWire_of_ne notHead]

end Wandler
