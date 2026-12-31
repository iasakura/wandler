/-
The parser's reading of a chunked body is that of RFC 9112, 7.1, for bodies without chunk extensions
and without trailer fields: `readChunks_iff`.
-/
module

public import Wandler.Http.FieldAgree

@[expose] public section

set_option maxRecDepth 100000

namespace Wandler

open Rule Rfc5234 Rfc9110 Rfc9112

/-! ## The parts of a chunked body -/

theorem chunkSize_iff (bs : Bytes) : chunkSize bs ↔ bs ≠ [] ∧ bs.all Byte.isHex = true :=
  many1_byte hexdig_iff bs

theorem zeros_iff (bs : Bytes) : many1 (text "0") bs ↔ bs ≠ [] ∧ bs.all (· == 48) = true := by
  have h : ∀ bs, (text "0") bs ↔ ∃ b, bs = [b] ∧ (b == 48) = true :=
    byte_iff (Single.text "0") (by simp only [text_single]; decide)
  exact many1_byte h bs

theorem hexadecimal_zeros {bs : Bytes} (h : bs.all (· == 48) = true) : hexadecimal bs = 0 := by
  unfold hexadecimal
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.foldl_cons, h.1]
    exact ih h.2

theorem Rfc9112.IsChunk.inv {bytes : Bytes} {chunk : Chunk} (h : IsChunk bytes chunk) :
    ∃ size ext data, bytes = (size ++ ext) ++ (crlf ++ (data ++ crlf)) ∧ chunkSize size ∧
      opt chunkExt ext ∧ data ≠ [] ∧ data.length = hexadecimal size ∧ chunk = ⟨size, ext, data⟩ := by
  cases h with
  | @mk size ext data hsize hext hne hlen =>
    exact ⟨size, ext, data, by simp, hsize, hext, hne, hlen, rfl⟩

theorem Rfc9112.IsLastChunk.inv {bytes : Bytes} {last : LastChunk} (h : IsLastChunk bytes last) :
    ∃ zeros ext, bytes = (zeros ++ ext) ++ crlf ∧ many1 (text "0") zeros ∧ opt chunkExt ext ∧
      last = ⟨zeros, ext⟩ := by
  cases h with
  | @mk zeros ext hzeros hext => exact ⟨zeros, ext, rfl, hzeros, hext, rfl⟩

theorem Rfc9112.IsChunkedBody.inv {bytes : Bytes} {body : Body} (h : IsChunkedBody bytes body) :
    (∃ lastBytes trailerBytes last trailers, bytes = lastBytes ++ trailerBytes ++ crlf ∧
        IsLastChunk lastBytes last ∧ IsFieldSection trailerBytes trailers ∧
        body = .chunked [] last trailers) ∨
      ∃ chunkBytes rest chunk chunks last trailers, bytes = chunkBytes ++ rest ∧
        IsChunk chunkBytes chunk ∧ IsChunkedBody rest (.chunked chunks last trailers) ∧
        body = .chunked (chunk :: chunks) last trailers := by
  cases h with
  | last hlast htrailers => exact .inl ⟨_, _, _, _, rfl, hlast, htrailers, rfl⟩
  | chunk hchunk hrest => exact .inr ⟨_, _, _, _, _, _, rfl, hchunk, hrest, rfl⟩

/-- Hexadecimal digits that write zero are zeros. -/
theorem zeros_of_hexadecimal {bs : Bytes} (hex : bs.all Byte.isHex = true)
    (h : hexadecimal bs = 0) : bs.all (· == 48) = true := by
  have digit : ∀ b : Byte, b.isHex = true → hexDigit b = 0 → b = 48 := by decide
  have key : ∀ (bs : Bytes) (n : Nat), bs.all Byte.isHex = true →
      bs.foldl (fun n digit => 16 * n + hexDigit digit) n = 0 → n = 0 ∧ bs.all (· == 48) = true := by
    intro bs
    induction bs with
    | nil => intro n _ h; exact ⟨h, rfl⟩
    | cons b bs ih =>
      intro n hex h
      simp only [List.all_cons, Bool.and_eq_true] at hex
      rw [List.foldl_cons] at h
      obtain ⟨h0, hall⟩ := ih _ hex.2 h
      have h0 : 16 * n + hexDigit b = 0 := h0
      have hb : b = 48 := digit b hex.1 (by omega)
      exact ⟨by omega, by rw [List.all_cons, hb, hall]; rfl⟩
  exact (key bs 0 hex h).2

theorem zeros_hex {zeros : Bytes} (h : zeros.all (· == 48) = true) :
    zeros.all Byte.isHex = true := by
  rw [List.all_eq_true] at h ⊢
  intro b hb
  have := h b hb
  rw [beq_iff_eq] at this
  subst this
  decide

theorem chunked_length {bytes : Bytes} {body : Body} (h : IsChunkedBody bytes body) :
    ∀ chunks last trailers, body = .chunked chunks last trailers → chunks.length < bytes.length := by
  induction h with
  | last _ _ =>
    intro chunks last trailers e
    cases e
    simp only [List.length_append, List.length_nil, crlf, List.length_cons]
    omega
  | @chunk chunkBytes rest chunk chunks' last' trailers' hchunk _ ih =>
    intro chunks last trailers e
    cases e
    have := ih _ _ _ rfl
    cases hchunk with
    | mk _ _ _ _ =>
      simp only [List.length_append, List.length_cons, crlf, List.length_nil] at this ⊢
      omega

/-- The first line of a chunk: its digits, then CRLF. -/
theorem readChunkSize_iff {bs rest : Bytes} {n : Nat} :
    readChunkSize bs = .done n rest ↔
      ∃ digits, bs = digits ++ (crlf ++ rest) ∧ digits ≠ [] ∧ digits.length ≤ 16 ∧
        digits.all Byte.isHex = true ∧ n = hexadecimal digits := by
  constructor
  · intro h
    unfold readChunkSize at h
    split at h
    · cases h
    · next hlen =>
      split at h
      · cases h
      · split at h <;> cases h
      · next b b' rest' hd =>
        split at h
        · next hc =>
          cases h
          obtain ⟨rfl, rfl, hne⟩ := hc
          refine ⟨bs.takeWhile Byte.isHex, ?_, hne, by omega, List.all_takeWhile, rfl⟩
          have := List.takeWhile_append_dropWhile (p := Byte.isHex) (l := bs)
          rw [hd] at this
          exact this.symm
        · cases h
  · rintro ⟨digits, rfl, hne, hlen, hex, rfl⟩
    have ht : (digits ++ (crlf ++ rest)).takeWhile Byte.isHex = digits := by
      rw [List.takeWhile_append_of_pos fun b hb => List.all_eq_true.1 hex b hb]
      show digits ++ List.takeWhile Byte.isHex (13 :: 10 :: rest) = digits
      rw [List.takeWhile_cons_of_neg (by decide), List.append_nil]
    have hd : (digits ++ (crlf ++ rest)).dropWhile Byte.isHex = 13 :: 10 :: rest := by
      rw [List.dropWhile_append_of_pos fun b hb => List.all_eq_true.1 hex b hb]
      show List.dropWhile Byte.isHex (13 :: 10 :: rest) = 13 :: 10 :: rest
      rw [List.dropWhile_cons_of_neg (by decide)]
    unfold readChunkSize
    rw [ht, hd, ite_eq_right (by omega)]
    simp [hne]

theorem readEnd_iff {body bs data rest : Bytes} :
    readEnd body bs = .done data rest ↔ bs = crlf ++ rest ∧ data = body := by
  constructor
  · intro h
    match bs, h with
    | [b], h => simp only [readEnd] at h; split at h <;> cases h
    | b :: b' :: rest', h =>
      simp only [readEnd] at h
      split at h
      · next hc =>
        cases h
        obtain ⟨rfl, rfl⟩ := hc
        exact ⟨rfl, rfl⟩
      · cases h
  · rintro ⟨rfl, rfl⟩
    simp [readEnd, crlf]

/-- A field section without fields is empty. -/
theorem isFieldSection_nil {bs : Bytes} (h : IsFieldSection bs []) : bs = [] := by
  obtain ⟨lines, rfl, hfl⟩ := isFieldSection_iff.1 h
  cases hfl
  rfl

/-- The chunks that the parser reads: no extensions, and sizes of at most 16 digits. -/
def PlainChunks (chunks : List Chunk) (last : LastChunk) : Prop :=
  (∀ chunk ∈ chunks, chunk.ext = [] ∧ chunk.size.length ≤ 16) ∧ last.ext = [] ∧
    last.zeros.length ≤ 16

/-- `readChunks` reads the chunked bodies of RFC 9112 that have no chunk extensions and no trailer
fields, and whose data, with the data `body` of the chunks before, has at most `maxBody` bytes. -/
theorem readChunksFuel_iff {fuel : Nat} {body bs data rest : Bytes} :
    readChunksFuel fuel body bs = .done data rest ↔
      ∃ (bytes : Bytes) (chunks : List Chunk) (last : LastChunk),
        bs = bytes ++ rest ∧ IsChunkedBody bytes (.chunked chunks last []) ∧
        PlainChunks chunks last ∧ data = body ++ chunks.flatMap Chunk.data ∧
        (chunks = [] ∨ data.length ≤ maxBody) ∧ chunks.length < fuel := by
  constructor
  · intro h
    induction fuel generalizing body bs with
    | zero => cases h
    | succ fuel ih =>
      rw [readChunksFuel] at h
      cases hs : readChunkSize bs with
      | more => rw [hs] at h; cases h
      | bad => rw [hs] at h; cases h
      | done n r =>
        rw [hs] at h
        obtain ⟨digits, rfl, hne, hlen, hex, rfl⟩ := readChunkSize_iff.1 hs
        simp only at h
        split at h
        · next hzero =>
          obtain ⟨rfl, rfl⟩ := readEnd_iff.1 h
          have hlast : IsLastChunk (digits ++ [] ++ crlf) ⟨digits, []⟩ :=
            .mk ((zeros_iff digits).2 ⟨hne, zeros_of_hexadecimal hex hzero⟩) (.inl rfl)
          refine ⟨digits ++ crlf ++ crlf, [], ⟨digits, []⟩, by simp, ?_, ⟨by simp, rfl, hlen⟩,
            by simp, .inl rfl, by simp⟩
          have := IsChunkedBody.last hlast .nil
          simpa using this
        · next hzero =>
          split at h
          · cases h
          · next hmax =>
            split at h
            · cases h
            · next hshort =>
              split at h
              · next hcrlf =>
                obtain ⟨bytes, chunks, last, hbs, hbody, hplain, rfl, hsize, hfuel⟩ := ih h
                have hr : r = r.take (hexadecimal digits) ++ (crlf ++ r.drop (hexadecimal digits + 2)) := by
                  have e1 : r.drop (hexadecimal digits) =
                      (r.drop (hexadecimal digits)).take 2 ++ (r.drop (hexadecimal digits)).drop 2 :=
                    (List.take_append_drop 2 _).symm
                  rw [hcrlf, List.drop_drop] at e1
                  conv => lhs; rw [← List.take_append_drop (hexadecimal digits) r, e1]
                have hdata : (r.take (hexadecimal digits)).length = hexadecimal digits := by
                  rw [List.length_take]; omega
                have hchunk : IsChunk (digits ++ [] ++ crlf ++ r.take (hexadecimal digits) ++ crlf)
                    ⟨digits, [], r.take (hexadecimal digits)⟩ :=
                  .mk ((chunkSize_iff digits).2 ⟨hne, hex⟩) (.inl rfl)
                    (by intro h0; rw [h0] at hdata; exact hzero hdata.symm) hdata
                refine ⟨digits ++ [] ++ crlf ++ r.take (hexadecimal digits) ++ crlf ++ bytes,
                  ⟨digits, [], r.take (hexadecimal digits)⟩ :: chunks, last, ?_,
                  .chunk hchunk hbody, ?_, by simp, .inr ?_, by simpa using hfuel⟩
                · conv => lhs; rw [hr, hbs]
                  simp
                · refine ⟨fun chunk hc => ?_, hplain.2⟩
                  rcases List.mem_cons.1 hc with rfl | hc
                  · exact ⟨rfl, hlen⟩
                  · exact hplain.1 chunk hc
                · rcases hsize with rfl | hsize
                  · simp only [List.flatMap_nil, List.append_nil, List.length_append, hdata]
                    omega
                  · simpa [List.append_assoc] using hsize
              · cases h
  · rintro ⟨bytes, chunks, last, rfl, hbody, hplain, rfl, hsize, hfuel⟩
    induction chunks generalizing fuel body bytes with
    | nil =>
      obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
      rcases hbody.inv with ⟨lastBytes, trailerBytes, last', trailers, rfl, hlast, htrailers, e⟩ |
        ⟨_, _, _, _, _, _, _, _, _, e⟩
      · cases e
        obtain rfl := isFieldSection_nil htrailers
        obtain ⟨zeros, ext, rfl, hzeros, -, rfl⟩ := hlast.inv
        obtain ⟨-, rfl, hlen⟩ := hplain
        obtain ⟨hne, hall⟩ := (zeros_iff zeros).1 hzeros
        have hs : readChunkSize (zeros ++ [] ++ crlf ++ [] ++ crlf ++ rest) = .done 0 (crlf ++ rest) :=
          readChunkSize_iff.2 ⟨zeros, by simp, hne, hlen, zeros_hex hall, (hexadecimal_zeros hall).symm⟩
        rw [readChunksFuel, hs]
        simp only [↓reduceIte]
        rw [readEnd_iff.2 ⟨rfl, rfl⟩]
        simp
      · cases e
    | cons chunk chunks ih =>
      obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
      rcases hbody.inv with ⟨_, _, _, _, _, _, _, e⟩ |
        ⟨chunkBytes, tail, chunk', chunks', last', trailers, rfl, hchunk, htail, e⟩
      · cases e
      · cases e
        obtain ⟨size, ext, data, rfl, hsize', -, hne, hlen, rfl⟩ := hchunk.inv
        obtain ⟨hext, hdigits⟩ := hplain.1 ⟨size, ext, data⟩ List.mem_cons_self
        change ext = [] at hext
        change size.length ≤ 16 at hdigits
        subst hext
        obtain ⟨hsne, hhex⟩ := (chunkSize_iff size).1 hsize'
        have htotal : (body ++ (data ++ chunks.flatMap Chunk.data)).length ≤ maxBody := by
          rcases hsize with h | h
          · cases h
          · simpa using h
        have hs : readChunkSize (size ++ [] ++ (crlf ++ (data ++ crlf)) ++ tail ++ rest) =
            .done (hexadecimal size) (data ++ crlf ++ tail ++ rest) :=
          readChunkSize_iff.2 ⟨size, by simp, hsne, hdigits, hhex, rfl⟩
        rw [readChunksFuel, hs]
        dsimp only
        have hzero : hexadecimal size ≠ 0 := by
          rw [← hlen]; exact fun h0 => hne (List.length_eq_zero_iff.1 h0)
        simp only [List.length_append] at htotal
        rw [ite_eq_right hzero, ite_eq_right (by omega),
          ite_eq_right (by simp [crlf]; omega)]
        have e1 : (data ++ crlf ++ tail ++ rest).drop (hexadecimal size) = crlf ++ tail ++ rest := by
          rw [← hlen]; simp [List.append_assoc]
        have e2 : (data ++ crlf ++ tail ++ rest).take (hexadecimal size) = data := by
          rw [← hlen]; simp [List.append_assoc]
        have e3 : (data ++ crlf ++ tail ++ rest).drop (hexadecimal size + 2) = tail ++ rest := by
          rw [← List.drop_drop, e1]; simp [crlf]
        rw [e1, ite_eq_left (by simp [crlf]), e2, e3]
        have := ih (fuel := fuel) (body := body ++ data) tail htail
          ⟨fun c hc => hplain.1 c (by simp [hc]), hplain.2⟩
          (.inr (by simp only [List.length_append]; omega)) (by simpa using hfuel)
        simpa [List.append_assoc] using this

/-- `readChunks` reads the chunked bodies of RFC 9112 without chunk extensions and trailer fields,
with at most `maxBody` bytes of data. -/
theorem readChunks_iff {bs data rest : Bytes} :
    readChunks [] bs = .done data rest ↔
      ∃ (bytes : Bytes) (chunks : List Chunk) (last : LastChunk),
        bs = bytes ++ rest ∧ IsChunkedBody bytes (.chunked chunks last []) ∧
        PlainChunks chunks last ∧ data = chunks.flatMap Chunk.data ∧ data.length ≤ maxBody := by
  unfold readChunks
  rw [readChunksFuel_iff]
  constructor
  · rintro ⟨bytes, chunks, last, rfl, hbody, hplain, rfl, hsize, -⟩
    refine ⟨bytes, chunks, last, rfl, hbody, hplain, by simp, ?_⟩
    rcases hsize with rfl | hsize
    · simp
    · exact hsize
  · rintro ⟨bytes, chunks, last, rfl, hbody, hplain, rfl, hsize⟩
    refine ⟨bytes, chunks, last, rfl, hbody, hplain, by simp, .inr (by simpa using hsize), ?_⟩
    exact Nat.lt_of_lt_of_le (chunked_length hbody _ _ _ rfl) (by simp)

end Wandler
