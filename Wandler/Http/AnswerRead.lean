/-
`readAnswer` and the relations of RFC 9112, as the Go code of `httpanswer.go` goes through the bytes: a
head, then a line, then the data of a chunk. The theorems about the Go code use these steps only.
-/
module

public import Wandler.Http.AnswerAgree
public import Wandler.Http.Incremental

@[expose] public section

set_option maxRecDepth 100000

namespace Wandler

open Rule Rfc9110 Rfc9112

/-! ## Heads -/

/-- What follows a head does not matter for it. -/
theorem splitHead_more {head rest : Bytes} (h : splitHead (head ++ (crlf2 ++ rest)) = some (head, rest))
    (rest' : Bytes) : splitHead (head ++ (crlf2 ++ rest')) = some (head, rest') := by
  obtain ⟨-, first⟩ := splitHead_iff.1 h
  refine splitHead_iff.2 ⟨rfl, fun i hi => ?_⟩
  have := first i hi
  unfold EmptyLineAt at this ⊢
  have e : ∀ r, ((head ++ (crlf2 ++ r)).drop i).take 4 = ((head ++ crlf2).drop i).take 4 := by
    intro r
    rw [← List.append_assoc, List.drop_append_of_le_length (by simp; omega),
      List.take_append_of_le_length (by simp [crlf2]; omega)]
  rw [e] at this ⊢
  exact this

/-- `readAnswer` after it has read a head: it drops an interim response, and the body of any other
response follows. -/
theorem readAnswer_eq {method received head after start : Bytes} {fields : List Field}
    {version : Version} {status : Nat} (hsplit : splitHead received = some (head, after))
    (hlines : readLines head = some (start, fields))
    (hstatus : readVersionStatus start = some (version, status)) :
    readAnswer method received =
      if 100 ≤ status ∧ status ≤ 199 then readAnswer method after
      else (answerFraming method version status fields).bind fun framing =>
        (readAnswerBody framing after).map fun body =>
          ⟨status, fields.filter (!·.isReserved), body⟩ := by
  conv => lhs; unfold readAnswer
  split
  · next h => rw [h] at hsplit; cases hsplit
  next h =>
  rw [h] at hsplit
  cases hsplit
  simp only [hlines, hstatus]

/-- A status line has a status of three digits. -/
theorem readVersionStatus_lt {line : Bytes} {version : Version} {status : Nat}
    (h : readVersionStatus line = some (version, status)) : status < 1000 := by
  unfold readVersionStatus at h
  split at h
  · cases h
  split at h
  · cases h
  next status' reason _ =>
  split at h
  · next hc =>
    cases h
    obtain ⟨-, hlen, hdigits, -⟩ := hc
    match status', hlen, hdigits with
    | [a, b, c], _, hdigits =>
      have digit : ∀ b : Byte, Byte.isDigit b = true → b.toNat - 48 ≤ 9 := by decide
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hdigits
      have := digit a hdigits.1
      have := digit b hdigits.2.1
      have := digit c hdigits.2.2
      simp only [decimal, List.foldl_cons, List.foldl_nil]
      omega
  · cases h

/-! ## Which body follows a head -/

/-- There is no body, whatever the fields say. -/
def Bodiless (method : Bytes) (status : Nat) : Prop :=
  method = ascii "HEAD" ∨ (100 ≤ status ∧ status ≤ 199) ∨ status = 204 ∨ status = 304

instance (method : Bytes) (status : Nat) : Decidable (Bodiless method status) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem answerFraming_bodiless {method : Bytes} {version : Version} {status : Nat} {fields : List Field}
    (h : Bodiless method status) : answerFraming method version status fields = some .none := by
  unfold answerFraming
  exact ite_eq_left h

theorem answerFraming_chunked {method : Bytes} {status : Nat} {fields : List Field}
    (h : ¬ Bodiless method status) (kind : Fields.bodyKind fields = some .chunked) :
    answerFraming method .http11 status fields = some .chunked := by
  unfold answerFraming
  unfold Bodiless at h
  rw [ite_eq_right h, kind, ite_eq_right, ite_eq_left rfl]
  rintro ⟨hte, -⟩
  rw [bodyKind_eq, hte, ite_eq_right (by simp)] at kind
  cases hl : Fields.bodyLength fields <;> simp [hl] at kind

theorem answerFraming_close {method : Bytes} {version : Version} {status n : Nat} {fields : List Field}
    (h : ¬ Bodiless method status) (kind : Fields.bodyKind fields = some (.length n))
    (none : Fields.values fields (ascii "content-length") = []) :
    answerFraming method version status fields = some .close := by
  have hte : Fields.values fields (ascii "transfer-encoding") = [] := by
    refine Classical.byContradiction fun hte => ?_
    rw [bodyKind_eq, ite_eq_left hte] at kind
    split at kind <;> cases kind
  unfold answerFraming
  unfold Bodiless at h
  rw [ite_eq_right h, ite_eq_left ⟨hte, none⟩]

theorem answerFraming_length {method : Bytes} {version : Version} {status n : Nat} {fields : List Field}
    (h : ¬ Bodiless method status) (kind : Fields.bodyKind fields = some (.length n))
    (some : Fields.values fields (ascii "content-length") ≠ []) :
    answerFraming method version status fields = .some (.length n) := by
  unfold answerFraming
  unfold Bodiless at h
  rw [ite_eq_right h, ite_eq_right (fun h => some h.2), kind]

/-! ## Chunked bodies -/

/-- After the bytes `before`, which are some chunks with the data `data`, each chunked body continues a
chunked body. -/
def ChunksBefore (before data : Bytes) : Prop :=
  ∀ {bytes : Bytes} {chunks : List Chunk} {last : LastChunk} {trailers : List Field},
    IsChunkedBody bytes (.chunked chunks last trailers) →
    ∃ chunks', IsChunkedBody (before ++ bytes) (.chunked chunks' last trailers) ∧
      (Body.chunked chunks' last trailers).data = data ++ (Body.chunked chunks last trailers).data

theorem ChunksBefore.start : ChunksBefore [] [] := fun h => ⟨_, h, rfl⟩

/-- One more chunk: its first line, and its data. -/
theorem ChunksBefore.chunk {before data line chunk : Bytes} (h : ChunksBefore before data)
    (size : readChunkSize line = some chunk.length) (some : chunk ≠ []) :
    ChunksBefore (before ++ (line ++ crlf) ++ chunk ++ crlf) (data ++ chunk) := by
  intro bytes chunks last trailers hbody
  obtain ⟨digits, ext, rfl, hdigits, hext, hlen⟩ := readChunkSize_iff.1 size
  obtain ⟨chunks', hwhole, hdata⟩ := h (.chunk (.mk hdigits hext some hlen) hbody)
  refine ⟨chunks', by simpa [List.append_assoc] using hwhole, ?_⟩
  rw [hdata]
  simp [Body.data]

/-- After the bytes `before`, which are some field lines, each field section continues a field section. -/
def FieldsBefore (before : Bytes) : Prop :=
  ∀ {bytes : Bytes} {fields : List Field}, IsFieldSection bytes fields →
    ∃ fields', IsFieldSection (before ++ bytes) fields'

theorem FieldsBefore.start : FieldsBefore [] := fun h => ⟨_, h⟩

theorem FieldsBefore.field {before line : Bytes} {field : Field} (h : FieldsBefore before)
    (isField : readField line = some field) : FieldsBefore (before ++ (line ++ crlf)) := by
  intro bytes fields hfields
  obtain ⟨fields', h⟩ := h (.cons (readField_iff.1 isField) hfields)
  exact ⟨fields', by simpa [List.append_assoc] using h⟩

/-- The end of a chunked body: the line of the last chunk, the trailer fields, and an empty line. -/
theorem ChunksBefore.last {before data line trailers : Bytes} (h : ChunksBefore before data)
    (size : readChunkSize line = some 0) (fields : FieldsBefore trailers) :
    ∃ body, IsChunkedBody (before ++ (line ++ crlf) ++ (trailers ++ crlf)) body ∧ body.data = data := by
  obtain ⟨digits, ext, rfl, hdigits, hext, hzero⟩ := readChunkSize_iff.1 size
  obtain ⟨hne, hex⟩ := (chunkSize_iff digits).1 hdigits
  obtain ⟨fields', hfields⟩ := fields .nil
  rw [List.append_nil] at hfields
  obtain ⟨chunks, hwhole, hdata⟩ := h (.last
    (.mk ((zeros_iff digits).2 ⟨hne, zeros_of_hexadecimal hex hzero.symm⟩) hext) hfields)
  refine ⟨_, by simpa [List.append_assoc] using hwhole, ?_⟩
  rw [hdata]
  simp [Body.data]

/-- A chunked body that was read is the one that `readAnswer` reads, whatever follows it. -/
theorem readAnswerBody_chunked {bytes : Bytes} {body : Body} (h : IsChunkedBody bytes body)
    (rest : Bytes) : readAnswerBody .chunked (bytes ++ rest) = some body.data :=
  readAnswerBody_iff.2 ⟨bytes, rest, body, rfl, .chunked h, rfl, nofun⟩

end Wandler
