/-
The parser's reading of a chunked body is that of RFC 9112, 7.1, for bodies within
the limits: `readChunks_iff`. And so is the reading of a chunked body that a server sends, for
bodies without chunk extensions and trailer fields: `readParts_iff`.
-/
module

public import Wandler.Http.ChunkExtAgree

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

/-- A chunked body has more bytes than its data. -/
theorem chunked_length {bytes : Bytes} {body : Body} (h : IsChunkedBody bytes body) :
    body.data.length < bytes.length := by
  induction h with
  | last _ _ => simp [Body.data, crlf]; omega
  | chunk hchunk _ ih =>
    obtain ⟨size, ext, data, rfl, -, -, -, -, rfl⟩ := hchunk.inv
    simp only [Body.data, List.flatMap_cons, List.length_append] at ih ⊢
    omega

/-! ## Lines -/

theorem cutCrlf_plain {line : Bytes} (h : Plain line) (rest : Bytes) :
    cutCrlf (line ++ (crlf ++ rest)) = some (line, rest) := by
  induction line with
  | nil => simp [crlf, cutCrlf]
  | cons b line ih =>
    rw [List.cons_append, cutCrlf, ite_eq_right fun hb => (h b (by simp)).1 hb.1,
      ih fun c hc => h c (by simp [hc])]
    rfl

theorem readLine_plain {left : Nat} {line : Bytes} (h : Plain line) (hlen : line.length + 2 ≤ left)
    (rest : Bytes) : readLine left (line ++ (crlf ++ rest)) = .done line rest := by
  rw [readLine, cutCrlf_plain h]
  exact ite_eq_left hlen

theorem readLine_split {left : Nat} {bs line rest : Bytes}
    (h : readLine left bs = .done line rest) :
    bs = line ++ (crlf ++ rest) ∧ line.length + 2 ≤ left := by
  refine ⟨?_, (readLine_length h).2⟩
  unfold readLine at h
  split at h
  · next hc =>
    split at h
    · cases h; rw [cutCrlf_some hc, List.append_assoc]
    · cases h
  · split at h <;> cases h

/-- The size in the line of a chunk. -/
theorem readChunkSize_iff {line : Bytes} {n : Nat} :
    readChunkSize line = some n ↔
      ∃ size ext, line = size ++ ext ∧ chunkSize size ∧ opt chunkExt ext ∧
        n = hexadecimal size := by
  constructor
  · intro h
    unfold readChunkSize at h
    split at h
    · next hc =>
      cases h
      exact ⟨_, _, List.takeWhile_append_dropWhile.symm,
        (chunkSize_iff _).2 ⟨hc.1, List.all_takeWhile⟩, (isChunkExt_iff _).2 hc.2, rfl⟩
    · cases h
  · rintro ⟨size, ext, rfl, hsize, hext, rfl⟩
    obtain ⟨hne, hex⟩ := (chunkSize_iff size).1 hsize
    have hhead : ext.head?.any Byte.isHex = false := by
      have := chunkExt_head hext
      cases ext with
      | nil => rfl
      | cons b ext => simpa using this b rfl
    rw [readChunkSize_eq hex hhead, ite_eq_left ⟨hne, (isChunkExt_iff ext).1 hext⟩]

/-! ## The whole body -/

/-- `readTrailers` reads the trailer section of RFC 9112, 7.1.2, and the empty line after it. -/
theorem readTrailersFuel_iff {fuel left : Nat} {body bs data rest : Bytes} (hf : bs.length < fuel) :
    readTrailersFuel fuel left body bs = .done data rest ↔
      ∃ (bytes : Bytes) (trailers : List Field),
        bs = bytes ++ (crlf ++ rest) ∧ IsFieldSection bytes trailers ∧ data = body ∧
        bytes.length + 2 ≤ left := by
  constructor
  · intro h
    induction fuel generalizing left bs with
    | zero => cases h
    | succ fuel ih =>
      rw [readTrailersFuel] at h
      cases hl : readLine left bs with
      | more => rw [hl] at h; cases h
      | bad => rw [hl] at h; cases h
      | done line r =>
        rw [hl] at h
        obtain ⟨rfl, hlen⟩ := readLine_split hl
        simp only at h
        split at h
        · next he => cases h; subst he; exact ⟨[], [], rfl, .nil, rfl, hlen⟩
        · split at h
          · next hfield =>
            obtain ⟨field, hfield⟩ := Option.isSome_iff_exists.1 hfield
            simp only [List.length_append, show crlf.length = 2 from rfl] at hf
            obtain ⟨bytes, trailers, rfl, hsection, rfl, hleft⟩ := ih (by omega) h
            refine ⟨line ++ crlf ++ bytes, field :: trailers, by simp,
              .cons (readField_iff.1 hfield) hsection, rfl, ?_⟩
            simp only [List.length_append, show crlf.length = 2 from rfl]
            omega
          · cases h
  · rintro ⟨bytes, trailers, rfl, hsection, rfl, hleft⟩
    induction hsection generalizing fuel left with
    | nil =>
      rw [readTrailersFuel_step hf, readLine_plain (by simp [Plain]) hleft]
      rfl
    | @cons line tail field fields hline _ ih =>
      simp only [List.length_append, show crlf.length = 2 from rfl] at hf hleft
      have hs : readLine left (line ++ crlf ++ tail ++ (crlf ++ rest)) =
          .done line (tail ++ (crlf ++ rest)) := by
        rw [List.append_assoc, List.append_assoc]
        exact readLine_plain hline.plain.1 (by omega) _
      rw [readTrailersFuel_step (by simp only [List.length_append, show crlf.length = 2 from rfl]
                                    omega), hs]
      simp only
      rw [ite_eq_right hline.plain.2, ite_eq_left (by rw [readField_iff.2 hline]; rfl)]
      exact ih (by simp only [List.length_append, show crlf.length = 2 from rfl]; omega) (by omega)

/-- `readChunksFuel` reads the chunked bodies of RFC 9112 whose data, with the data `body` of the
chunks before, has at most `maxBody` bytes, and that have at most `left` other bytes. -/
theorem readChunksFuel_iff {maxBody fuel left : Nat} {body bs data rest : Bytes}
    (hf : bs.length < fuel) :
    readChunksFuel maxBody fuel left body bs = .done data rest ↔
      ∃ (bytes : Bytes) (chunks : List Chunk) (last : LastChunk) (trailers : List Field),
        bs = bytes ++ rest ∧ IsChunkedBody bytes (.chunked chunks last trailers) ∧
        data = body ++ chunks.flatMap Chunk.data ∧ (chunks = [] ∨ data.length ≤ maxBody) ∧
        bytes.length ≤ (chunks.flatMap Chunk.data).length + left := by
  have two : crlf.length = 2 := rfl
  constructor
  · intro h
    induction fuel generalizing left body bs with
    | zero => cases h
    | succ fuel ih =>
      rw [readChunksFuel] at h
      cases hl : readLine left bs with
      | more => rw [hl] at h; cases h
      | bad => rw [hl] at h; cases h
      | done line r =>
      rw [hl] at h
      obtain ⟨rfl, hlen⟩ := readLine_split hl
      simp only [List.length_append, two] at h hf
      cases hs : readChunkSize line with
      | none => rw [hs] at h; cases h
      | some n =>
      rw [hs] at h
      obtain ⟨size, ext, rfl, hsize, hext, rfl⟩ := readChunkSize_iff.1 hs
      obtain ⟨hne, hex⟩ := (chunkSize_iff size).1 hsize
      simp only [List.length_append] at h hlen hf
      split at h
      · next hzero =>
        obtain ⟨bytes, trailers, rfl, hsection, rfl, hleft⟩ :=
          (readTrailersFuel_iff (by omega)).1 h
        have hlast : IsLastChunk (size ++ ext ++ crlf) ⟨size, ext⟩ :=
          .mk ((zeros_iff size).2 ⟨hne, zeros_of_hexadecimal hex hzero⟩) hext
        refine ⟨size ++ ext ++ crlf ++ bytes ++ crlf, [], ⟨size, ext⟩, trailers, by simp,
          .last hlast hsection, by simp, .inl rfl, ?_⟩
        simp only [List.length_append, List.flatMap_nil, List.length_nil, two]
        omega
      · next hzero =>
        split at h
        · cases h
        · next hmax =>
          split at h
          · cases h
          · next hshort =>
            split at h
            · next hcrlf =>
              obtain ⟨bytes, chunks, last, trailers, hbs, hbody, rfl, hdata, hleft⟩ :=
                ih (by simp only [List.length_drop]; omega) h
              have hr : r = r.take (hexadecimal size) ++
                  (crlf ++ r.drop (hexadecimal size + 2)) := by
                have e1 : r.drop (hexadecimal size) =
                    (r.drop (hexadecimal size)).take 2 ++ (r.drop (hexadecimal size)).drop 2 :=
                  (List.take_append_drop 2 _).symm
                rw [hcrlf, List.drop_drop] at e1
                conv => lhs; rw [← List.take_append_drop (hexadecimal size) r, e1]
              have hn : (r.take (hexadecimal size)).length = hexadecimal size := by
                rw [List.length_take]; omega
              have hchunk : IsChunk (size ++ ext ++ crlf ++ r.take (hexadecimal size) ++ crlf)
                  ⟨size, ext, r.take (hexadecimal size)⟩ :=
                .mk hsize hext (by intro h0; rw [h0] at hn; exact hzero hn.symm) hn
              have hover := chunked_length hbody
              simp only [Body.data] at hover
              refine ⟨size ++ ext ++ crlf ++ r.take (hexadecimal size) ++ crlf ++ bytes,
                ⟨size, ext, r.take (hexadecimal size)⟩ :: chunks, last, trailers, ?_,
                .chunk hchunk hbody, by simp, .inr ?_, ?_⟩
              · conv => lhs; rw [hr, hbs]
                simp
              · rcases hdata with rfl | hdata
                · simp only [List.flatMap_nil, List.append_nil, List.length_append, hn]
                  omega
                · exact hdata
              · simp only [List.length_append, List.flatMap_cons, hn, two]
                omega
            · cases h
  · rintro ⟨bytes, chunks, last, trailers, rfl, hbody, rfl, hdata, hleft⟩
    induction chunks generalizing fuel left body bytes with
    | nil =>
      rcases hbody.inv with ⟨lastBytes, trailerBytes, last', trailers', rfl, hlast, hsection, e⟩ |
        ⟨_, _, _, _, _, _, _, _, _, e⟩
      · cases e
        obtain ⟨zeros, ext, rfl, hzeros, hext, rfl⟩ := hlast.inv
        obtain ⟨hne, hall⟩ := (zeros_iff zeros).1 hzeros
        simp only [List.length_append, List.flatMap_nil, List.length_nil, two] at hleft hf
        have hs : readLine left (zeros ++ ext ++ crlf ++ trailerBytes ++ crlf ++ rest) =
            .done (zeros ++ ext) (trailerBytes ++ (crlf ++ rest)) := by
          simpa using readLine_plain (left := left) (chunkLine_plain (zeros_hex hall) hext)
            (by rw [List.length_append]; omega) (trailerBytes ++ (crlf ++ rest))
        rw [readChunksFuel_step (by simp only [List.length_append, two]; omega), hs]
        simp only
        rw [readChunkSize_iff.2
            ⟨zeros, ext, rfl, (chunkSize_iff _).2 ⟨hne, zeros_hex hall⟩, hext, rfl⟩,
          hexadecimal_zeros hall]
        simp only [↓reduceIte, List.flatMap_nil, List.append_nil]
        refine (readTrailersFuel_iff (Nat.lt_succ_self _)).2
          ⟨trailerBytes, trailers, rfl, hsection, rfl, ?_⟩
        rw [List.length_append]; omega
      · cases e
    | cons chunk chunks ih =>
      rcases hbody.inv with ⟨_, _, _, _, _, _, _, e⟩ |
        ⟨chunkBytes, tail, chunk', chunks', last', trailers', rfl, hchunk, htail, e⟩
      · cases e
      · cases e
        obtain ⟨size, ext, data, rfl, hsize, hext, hne, hlen, rfl⟩ := hchunk.inv
        obtain ⟨hsne, hhex⟩ := (chunkSize_iff size).1 hsize
        have htotal : (body ++ (data ++ chunks.flatMap Chunk.data)).length ≤ maxBody := by
          rcases hdata with h | h
          · cases h
          · simpa using h
        have hover := chunked_length htail
        simp only [Body.data] at hover
        simp only [List.length_append, List.flatMap_cons, two] at hleft hf htotal
        have hs : readLine left (size ++ ext ++ (crlf ++ (data ++ crlf)) ++ tail ++ rest) =
            .done (size ++ ext) (data ++ (crlf ++ (tail ++ rest))) := by
          simpa using readLine_plain (left := left) (chunkLine_plain hhex hext)
            (by rw [List.length_append]; omega) (data ++ (crlf ++ (tail ++ rest)))
        rw [readChunksFuel_step (by simp only [List.length_append, two]; omega), hs]
        simp only
        rw [readChunkSize_iff.2 ⟨size, ext, rfl, hsize, hext, rfl⟩]
        have hzero : hexadecimal size ≠ 0 := by
          rw [← hlen]; exact fun h0 => hne (List.length_eq_zero_iff.1 h0)
        simp only
        rw [ite_eq_right hzero, ite_eq_right (by omega),
          ite_eq_right (by simp only [List.length_append, two]; omega)]
        have e1 : (data ++ (crlf ++ (tail ++ rest))).drop (hexadecimal size) =
            crlf ++ (tail ++ rest) := by rw [← hlen]; simp
        have e2 : (data ++ (crlf ++ (tail ++ rest))).take (hexadecimal size) = data := by
          rw [← hlen]; simp
        have e3 : (data ++ (crlf ++ (tail ++ rest))).drop (hexadecimal size + 2) =
            tail ++ rest := by rw [← List.drop_drop, e1]; simp [crlf]
        rw [e1, ite_eq_left (by simp [crlf]), e2, e3]
        have := ih (fuel := fuel - 1) (left := left - ((size ++ ext).length + 4))
          (body := body ++ data) tail (by simp only [List.length_append]; omega) htail
          (.inr (by simp only [List.length_append]; omega))
          (by simp only [List.length_append]; omega)
        simpa [List.append_assoc] using this

/-- `readChunks` reads the chunked bodies of RFC 9112 with at most `maxBody` bytes of data and at
most `left` other bytes. -/
theorem readChunks_iff {maxBody left : Nat} {bs data rest : Bytes} :
    readChunks maxBody left [] bs = .done data rest ↔
      ∃ (bytes : Bytes) (body : Body),
        bs = bytes ++ rest ∧ IsChunkedBody bytes body ∧ body.data = data ∧
        data.length ≤ maxBody ∧ bytes.length ≤ data.length + left := by
  unfold readChunks
  rw [readChunksFuel_iff (Nat.lt_succ_self _)]
  constructor
  · rintro ⟨bytes, chunks, last, trailers, rfl, hbody, rfl, hdata, hleft⟩
    refine ⟨bytes, _, rfl, hbody, rfl, ?_, hleft⟩
    rcases hdata with rfl | hdata
    · simp
    · exact hdata
  · rintro ⟨bytes, body, rfl, hbody, rfl, hdata, hleft⟩
    obtain ⟨chunks, last, trailers, rfl⟩ : ∃ chunks last trailers,
        body = .chunked chunks last trailers := by cases hbody <;> exact ⟨_, _, _, rfl⟩
    exact ⟨bytes, chunks, last, trailers, rfl, hbody, rfl, .inr hdata, hleft⟩

/-! ## The chunked body of a response -/

/-- One chunk, or the last one if its size is 0: then `data` is empty. -/
theorem readPartsFuel_chunk (fuel : Nat) (before : Bytes) {size data : Bytes} (ne : size ≠ [])
    (hex : size.all Byte.isHex = true) (len : data.length = hexadecimal size) (after : Bytes) :
    readPartsFuel (fuel + 1) before (size ++ (crlf ++ (data ++ (crlf ++ after)))) =
      if hexadecimal size = 0 then (before ++ data, .done () after)
      else readPartsFuel fuel (before ++ data) after := by
  have plain : Plain size := by
    have digit : ∀ b : Byte, b.isHex = true → b ≠ 13 ∧ b ≠ 10 := by decide
    exact fun b hb => digit b (List.all_eq_true.1 hex b hb)
  have h1 : (data ++ (crlf ++ after)).take (hexadecimal size) = data := by rw [← len]; simp
  have h2 : (data ++ (crlf ++ after)).drop (hexadecimal size) = crlf ++ after := by
    rw [← len]; simp
  have h3 : (data ++ (crlf ++ after)).drop (hexadecimal size + 2) = after := by
    rw [← List.drop_drop, h2]; simp [crlf]
  have h4 : ¬ (data ++ (crlf ++ after)).length < hexadecimal size + 2 := by
    simp only [List.length_append, show crlf.length = 2 from rfl]; omega
  rw [readPartsFuel, cutCrlf_plain plain]
  dsimp only
  rw [ite_eq_right (by simp [ne, hex]), ite_eq_right h4, h1, h2, h3,
    ite_eq_right (by simp [crlf])]
  split
  · next zero =>
    have : data = [] := List.length_eq_zero_iff.1 (len.trans zero)
    subst this
    simp [crlf]
  · rfl

theorem readPartsFuel_iff {fuel : Nat} {before bs content rest : Bytes} (hf : bs.length < fuel) :
    readPartsFuel fuel before bs = (content, .done () rest) ↔
      ∃ (bytes : Bytes) (chunks : List Chunk) (last : LastChunk),
        bs = bytes ++ rest ∧ IsChunkedBody bytes (.chunked chunks last []) ∧
        (∀ chunk ∈ chunks, chunk.ext = []) ∧ last.ext = [] ∧
        content = before ++ chunks.flatMap Chunk.data := by
  constructor
  · intro h
    induction fuel generalizing before bs with
    | zero => cases h
    | succ fuel ih =>
      have h0 := h
      rw [readPartsFuel] at h
      cases hc : cutCrlf bs with
      | none => rw [hc] at h; cases h
      | some cut =>
      obtain ⟨size, after⟩ := cut
      rw [hc] at h
      have hbs := cutCrlf_some hc
      dsimp only at h
      split at h
      · cases h
      next hsize =>
      obtain ⟨ne, hex⟩ : size ≠ [] ∧ size.all Byte.isHex = true := by simpa using hsize
      split at h
      · cases h
      next short =>
      split at h
      · cases h
      next ends =>
      have ends := Decidable.not_not.1 ends
      have split2 : after = after.take (hexadecimal size) ++
          (crlf ++ after.drop (hexadecimal size + 2)) := by
        have e1 : after.drop (hexadecimal size) =
            (after.drop (hexadecimal size)).take 2 ++ (after.drop (hexadecimal size)).drop 2 :=
          (List.take_append_drop 2 _).symm
        rw [ends, List.drop_drop] at e1
        conv => lhs; rw [← List.take_append_drop (hexadecimal size) after, e1]
      generalize hdata : after.take (hexadecimal size) = data at split2
      generalize after.drop (hexadecimal size + 2) = tail at split2
      have len : data.length = hexadecimal size := by
        rw [← hdata, List.length_take]; omega
      subst split2
      rw [hbs, List.append_assoc, readPartsFuel_chunk fuel before ne hex len] at h0
      subst hbs
      split at h0
      · next zero =>
        cases h0
        have : data = [] := List.length_eq_zero_iff.1 (len.trans zero)
        subst this
        exact ⟨size ++ [] ++ crlf ++ [] ++ crlf, [], ⟨size, []⟩, by simp,
          .last (.mk ((zeros_iff size).2 ⟨ne, zeros_of_hexadecimal hex zero⟩) (.inl rfl)) .nil,
          by simp, rfl, by simp⟩
      · next zero =>
        simp only [List.length_append, show crlf.length = 2 from rfl] at hf
        obtain ⟨bytes, chunks, last, rfl, body, exts, ext, rfl⟩ := ih (by omega) h0
        refine ⟨size ++ [] ++ crlf ++ data ++ crlf ++ bytes, ⟨size, [], data⟩ :: chunks, last,
          by simp, .chunk (.mk ((chunkSize_iff size).2 ⟨ne, hex⟩) (.inl rfl) ?_ len) body, ?_, ext,
          by simp⟩
        · rintro rfl; exact zero len.symm
        · intro chunk hm
          rcases List.mem_cons.1 hm with rfl | hm
          · rfl
          · exact exts chunk hm
  · rintro ⟨bytes, chunks, last, rfl, body, exts, ext, rfl⟩
    induction chunks generalizing fuel before bytes with
    | nil =>
      rcases body.inv with ⟨lastBytes, trailerBytes, last', trailers, rfl, hlast, hsection, e⟩ |
        ⟨_, _, _, _, _, _, _, _, _, e⟩
      · cases e
        obtain ⟨zeros, ext', rfl, hzeros, -, rfl⟩ := hlast.inv
        cases ext
        cases hsection
        obtain ⟨ne, zero⟩ := (zeros_iff zeros).1 hzeros
        obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
        have := readPartsFuel_chunk k before (data := []) ne (zeros_hex zero)
          (hexadecimal_zeros zero).symm rest
        rw [ite_eq_left (hexadecimal_zeros zero)] at this
        simpa using this
      · cases e
    | cons chunk chunks ih =>
      rcases body.inv with ⟨_, _, _, _, _, _, _, e⟩ |
        ⟨chunkBytes, tail, chunk', chunks', last', trailers, rfl, hchunk, htail, e⟩
      · cases e
      · cases e
        obtain ⟨size, ext', data, rfl, hsize, -, hne, len, rfl⟩ := hchunk.inv
        have : ext' = [] := exts ⟨size, ext', data⟩ (by simp)
        subst this
        obtain ⟨ne, hex⟩ := (chunkSize_iff size).1 hsize
        have zero : hexadecimal size ≠ 0 := by
          rw [← len]; exact fun h0 => hne (List.length_eq_zero_iff.1 h0)
        obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
        have step := readPartsFuel_chunk k before ne hex len (tail ++ rest)
        rw [ite_eq_right zero] at step
        simp only [List.length_append, show crlf.length = 2 from rfl] at hf
        have := ih (fuel := k) (before := before ++ data) tail
          (by simp only [List.length_append]; omega) htail fun c hc => exts c (by simp [hc])
        rw [this] at step
        simpa [List.append_assoc] using step

/-- `readParts` reads the chunked bodies of RFC 9112 without chunk extensions and trailer fields. -/
theorem readParts_iff {bs content rest : Bytes} :
    readParts bs = (content, .done () rest) ↔
      ∃ (bytes : Bytes) (chunks : List Chunk) (last : LastChunk),
        bs = bytes ++ rest ∧ IsChunkedBody bytes (.chunked chunks last []) ∧
        (∀ chunk ∈ chunks, chunk.ext = []) ∧ last.ext = [] ∧
        content = chunks.flatMap Chunk.data := by
  unfold readParts
  rw [readPartsFuel_iff (Nat.lt_succ_self _)]
  simp

end Wandler
