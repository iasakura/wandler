/-
A rendered response reads back as itself, whatever follows it on the connection.
-/
module

public import Wandler.Http.Message

@[expose] public section

namespace Wandler

/-! ## Lines without CR or LF -/

/-- No CR and no LF. -/
def Plain (l : Bytes) : Prop := ∀ b ∈ l, b ≠ 13 ∧ b ≠ 10

theorem splitHead_plain {l : Bytes} (hl : Plain l) (bs : Bytes) :
    splitHead (l ++ bs) = (splitHead bs).map fun (h, r) => (l ++ h, r) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb := (hl b (by simp)).1
    rw [List.cons_append, splitHead, ite_eq_right, ih fun x hx => hl x (by simp [hx])]
    · cases splitHead bs <;> rfl
    · intro h
      simp only [crlf2, List.take_succ_cons, List.cons.injEq] at h
      exact hb h.1

/-- A CRLF before a line that is not empty ends a line, not the head. -/
theorem splitHead_crlf {b : Byte} (hb : b ≠ 13) (bs : Bytes) :
    splitHead (13 :: 10 :: b :: bs) =
      (splitHead (b :: bs)).map fun (h, r) => (13 :: 10 :: h, r) := by
  rw [splitHead, ite_eq_right, splitHead, ite_eq_right]
  · cases splitHead (b :: bs) <;> rfl
  · simp [crlf2]
  · simpa [crlf2] using fun h => absurd h hb

theorem splitHead_crlf2 (r : Bytes) : splitHead (crlf2 ++ r) = some ([], r) := by
  simp [crlf2, splitHead]

theorem splitLines_plain {l : Bytes} (hl : Plain l) : splitLines l = some [l] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb := hl b (by simp)
    have ih := ih fun x hx => hl x (by simp [hx])
    cases l with
    | nil => rw [splitLines, ite_eq_right (by simpa using hb)]
    | cons b' l => rw [splitLines, ite_eq_right hb.1, ite_eq_right hb.2, ih]

theorem splitLines_crlf {l : Bytes} (hl : Plain l) (bs : Bytes) (ls : List Bytes)
    (h : splitLines bs = some ls) : splitLines (l ++ 13 :: 10 :: bs) = some (l :: ls) := by
  induction l with
  | nil => simp [splitLines, h]
  | cons b l ih =>
    have hb := hl b (by simp)
    have ih := ih fun x hx => hl x (by simp [hx])
    cases hm : l ++ 13 :: 10 :: bs with
    | nil => simp at hm
    | cons b' m =>
      rw [List.cons_append, hm, splitLines, ite_eq_right hb.1, ite_eq_right hb.2, ← hm, ih]

/-! ## Numbers -/

theorem Bytes.ofNat_digit {n : Nat} {b : Byte} (hb : b ∈ Bytes.ofNat n) : Byte.isDigit b := by
  simp only [Bytes.ofNat, List.mem_map] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  have hd := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le]
    at hd
  have h1 : 48 ≤ c.toNat := hd.1
  have h2 : c.toNat ≤ 57 := hd.2
  simp only [Byte.isDigit, BitVec.toNat_ofNat, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem Bytes.ofNat_ne_nil (n : Nat) : Bytes.ofNat n ≠ [] := by
  simp [Bytes.ofNat, Nat.toDigits_ne_nil]

theorem Bytes.toNat?_ofNat (n : Nat) : Bytes.toNat? (Bytes.ofNat n) = some n := by
  unfold Bytes.toNat?
  rw [ite_eq_left ⟨Bytes.ofNat_ne_nil n, List.all_eq_true.2 fun _ => Bytes.ofNat_digit⟩]
  congr 1
  conv => rhs; rw [← Nat.ofDigitChars_ten_toDigits (n := n)]
  rw [Nat.ofDigitChars_eq_foldl, Bytes.ofNat, List.foldl_map]
  have hd : ∀ c ∈ Nat.toDigits 10 n, c.toNat < 256 := fun c hc => by
    have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at this
    have h2 : c.toNat ≤ 57 := this.2
    omega
  generalize Nat.toDigits 10 n = l at hd
  generalize 0 = k
  induction l generalizing k with
  | nil => rfl
  | cons c l ih =>
    simp only [List.foldl_cons]
    rw [ih fun c hc => hd c (by simp [hc])]
    have : (BitVec.ofNat 8 c.toNat).toNat = c.toNat := by
      simpa using Nat.mod_eq_of_lt (hd c (by simp))
    rw [this]; rfl

theorem digit_plain {l : Bytes} (h : ∀ b ∈ l, Byte.isDigit b) : Plain l := fun b hb => by
  have := h b hb
  simp only [Byte.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
  constructor <;> rintro rfl <;> simp at this

theorem trim_digits {l : Bytes} (h : ∀ b ∈ l, Byte.isDigit b) : Bytes.trim l = l := by
  have nb : ∀ b, Byte.isDigit b → Byte.isBlank b = false := by
    intro b hb
    simp only [Byte.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hb
    simp only [Byte.isBlank, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    constructor <;> rintro rfl <;> simp at hb
  have dw : ∀ l : Bytes, (∀ b ∈ l, Byte.isDigit b) → l.dropWhile Byte.isBlank = l := by
    intro l h
    cases l with
    | nil => rfl
    | cons b l => rw [List.dropWhile_cons, nb b (h b (by simp))]; simp
  unfold Bytes.trim
  rw [dw l h, dw l.reverse fun b hb => h b (by simpa using hb), List.reverse_reverse]

/-! ## Responses -/

/-- A field line inside a head. -/
theorem splitHead_line {l : Bytes} (hl : Plain l) (hne : l ≠ []) (bs : Bytes) :
    splitHead (13 :: 10 :: (l ++ bs)) =
      (splitHead bs).map fun (h, r) => (13 :: 10 :: (l ++ h), r) := by
  cases l with
  | nil => exact absurd rfl hne
  | cons b l =>
    rw [List.cons_append, splitHead_crlf (hl b (by simp)).1, ← List.cons_append,
      splitHead_plain hl]
    cases splitHead bs <;> rfl

theorem Plain.append {l l' : Bytes} (h : Plain l) (h' : Plain l') : Plain (l ++ l') := by
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · exact h b hb
  · exact h' b hb

theorem ofNat_plain (n : Nat) : Plain (Bytes.ofNat n) := digit_plain fun _ => Bytes.ofNat_digit

/-- The lines of a rendered head. -/
def statusLine (v : Response) : Bytes := ascii "HTTP/1.1 " ++ Bytes.ofNat v.status ++ [32]
def lengthLine (v : Response) : Bytes :=
  ascii "Content-Length: " ++ Bytes.ofNat v.body.length
def closeLine : Bytes := ascii "Connection: close"

def renderedHead (close : Bool) (v : Response) : Bytes :=
  statusLine v ++ 13 :: 10 ::
    (lengthLine v ++ if close then 13 :: 10 :: (closeLine ++ []) else [])

theorem render_eq (close : Bool) (v : Response) :
    v.render close = renderedHead close v ++ crlf2 ++ v.body := by
  have h1 : ascii " \r\nContent-Length: " = 32 :: 13 :: 10 :: ascii "Content-Length: " := by decide
  have h2 : ascii "\r\nConnection: close" = 13 :: 10 :: closeLine := by decide
  unfold Response.render renderedHead statusLine lengthLine
  rw [h1, h2]
  cases close <;> simp

theorem statusLine_plain (v : Response) : Plain (statusLine v) :=
  .append (.append (by unfold Plain; decide) (ofNat_plain _)) (by unfold Plain; decide)

theorem lengthLine_plain (v : Response) : Plain (lengthLine v) :=
  .append (by unfold Plain; decide) (ofNat_plain _)

theorem closeLine_plain : Plain closeLine := by unfold Plain; decide

theorem splitHead_render (close : Bool) (v : Response) (rest : Bytes) :
    splitHead (v.render close ++ rest) = some (renderedHead close v, v.body ++ rest) := by
  have hne : lengthLine v ≠ [] := by simp [lengthLine, ascii]
  rw [render_eq, renderedHead]
  cases close with
  | false =>
    simp only [List.append_assoc, List.cons_append]
    rw [splitHead_plain (statusLine_plain v), splitHead_line (lengthLine_plain v) hne]
    simp [splitHead_crlf2]
  | true =>
    simp only [ite_true, List.append_assoc, List.cons_append]
    rw [splitHead_plain (statusLine_plain v), splitHead_line (lengthLine_plain v) hne,
      splitHead_line closeLine_plain (by decide)]
    simp [splitHead_crlf2]

theorem readField_length (v : Response) :
    readField (lengthLine v) = some ⟨ascii "Content-Length", Bytes.ofNat v.body.length⟩ := by
  have hdig : ∀ b ∈ Bytes.ofNat v.body.length, Byte.isDigit b := fun _ => Bytes.ofNat_digit
  have hname : lengthLine v = ascii "Content-Length" ++ 58 :: 32 :: Bytes.ofNat v.body.length := by
    have : ascii "Content-Length: " = ascii "Content-Length" ++ [58, 32] := by decide
    rw [lengthLine, this]; simp
  have htrim : Bytes.trim (32 :: Bytes.ofNat v.body.length) = Bytes.ofNat v.body.length := by
    have := trim_digits hdig
    unfold Bytes.trim at this ⊢
    rw [List.dropWhile_cons_of_pos (by decide)]; exact this
  have hval : (Bytes.ofNat v.body.length).all Byte.isFieldValue := by
    rw [List.all_eq_true]; intro b hb
    have := hdig b hb
    simp only [Byte.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
    simp only [Byte.isFieldValue, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hall : ∀ b ∈ ascii "Content-Length", (decide (b ≠ 58)) = true := by decide
  unfold readField
  rw [hname, List.takeWhile_append_of_pos hall, List.dropWhile_append_of_pos hall]
  simp only [List.takeWhile_cons, List.dropWhile_cons, ne_eq, not_true_eq_false, decide_false,
    Bool.false_eq_true, ite_false, List.append_nil, htrim]
  rw [ite_eq_left ⟨by decide, by decide, hval⟩]

theorem readLines_render (close : Bool) (v : Response) :
    readLines (renderedHead close v) = some (statusLine v,
      ⟨ascii "Content-Length", Bytes.ofNat v.body.length⟩ ::
        if close then [⟨ascii "Connection", ascii "close"⟩] else []) := by
  have hc : readField closeLine = some ⟨ascii "Connection", ascii "close"⟩ := by decide
  unfold readLines renderedHead
  cases close with
  | false =>
    rw [splitLines_crlf (statusLine_plain v) _ [lengthLine v]
      (by simpa using splitLines_plain (lengthLine_plain v))]
    simp [readField_length]
  | true =>
    rw [ite_eq_left rfl, splitLines_crlf (statusLine_plain v) _ [lengthLine v, closeLine]
      (splitLines_crlf (lengthLine_plain v) _ _
        (by simpa using splitLines_plain closeLine_plain))]
    simp [readField_length, hc]

theorem splitAt_digits {l : Bytes} (hl : ∀ b ∈ l, Byte.isDigit b) (bs : Bytes) :
    Bytes.splitAt 32 (l ++ 32 :: bs) = l :: Bytes.splitAt 32 bs := by
  induction l with
  | nil => simp [Bytes.splitAt]
  | cons b l ih =>
    have hb : b ≠ 32 := by
      rintro rfl; exact absurd (hl 32 (by simp)) (by decide)
    rw [List.cons_append, Bytes.splitAt, ite_eq_right hb, ih fun x hx => hl x (by simp [hx])]

theorem readResponseHead_render (close : Bool) {v : Response} (hv : v.Valid) :
    readResponseHead (renderedHead close v) = some (v.status, v.body.length) := by
  have hstart : Bytes.splitAt 32 (statusLine v) =
      ascii "HTTP/1.1" :: Bytes.ofNat v.status :: [[]] := by
    have : ascii "HTTP/1.1 " = ascii "HTTP/1.1" ++ [32] := by decide
    have hd := splitAt_digits (fun _ => Bytes.ofNat_digit (n := v.status)) []
    have hv : ∀ bs, Bytes.splitAt 32 (ascii "HTTP/1.1" ++ 32 :: bs) =
        ascii "HTTP/1.1" :: Bytes.splitAt 32 bs := by
      intro bs; simp [ascii, Bytes.splitAt]
    unfold statusLine
    rw [this, List.append_assoc, List.append_assoc, List.singleton_append, hv, hd]
    rfl
  have hlen : (Bytes.ofNat v.status).length = 3 := by
    obtain ⟨h1, h2, -⟩ := hv
    rw [Bytes.ofNat, List.length_map]
    have a := (Nat.length_toDigits_le_iff (n := v.status) (k := 3) (b := 10) (by decide)
      (by decide)).2 (by omega)
    have b := mt (Nat.length_toDigits_le_iff (n := v.status) (k := 2) (b := 10) (by decide)
      (by decide)).1 (by omega)
    omega
  have hbody : Fields.bodyLength (⟨ascii "Content-Length", Bytes.ofNat v.body.length⟩ ::
      if close then [⟨ascii "Connection", ascii "close"⟩] else []) = some v.body.length := by
    have e1 : Bytes.toLower (ascii "Content-Length") = ascii "content-length" := by decide
    have e2 : Bytes.toLower (ascii "Connection") = ascii "connection" := by decide
    have n1 : ascii "content-length" ≠ ascii "transfer-encoding" := by decide
    have n2 : ascii "connection" ≠ ascii "transfer-encoding" := by decide
    have n3 : ascii "connection" ≠ ascii "content-length" := by decide
    cases close <;>
      simp [Fields.bodyLength, Fields.values, e1, e2, n1, n2, n3, Bytes.toNat?_ofNat]
  unfold readResponseHead
  rw [readLines_render]
  simp only [hstart, hbody, Bytes.toNat?_ofNat, hlen]
  simp

theorem length_ofNat_le {n k : Nat} (hk : 0 < k) (h : n < 10 ^ k) :
    (Bytes.ofNat n).length ≤ k := by
  rw [Bytes.ofNat, List.length_map]
  exact (Nat.length_toDigits_le_iff (by decide) hk).2 h

/-- The head of a response is short. -/
theorem renderedHead_length (close : Bool) {v : Response} (hv : v.Valid)
    (hb : v.body.length < 2 ^ 64) : (renderedHead close v).length ≤ 100 := by
  have h1 := length_ofNat_le (n := v.status) (k := 3) (by decide) (by have := hv.2.1; omega)
  have h2 := length_ofNat_le (n := v.body.length) (k := 20) (by decide) (by omega)
  have c1 : (ascii "HTTP/1.1 ").length = 9 := by decide
  have c2 : (ascii "Content-Length: ").length = 16 := by decide
  have c3 : closeLine.length = 17 := by decide
  cases close <;>
    simp only [renderedHead, statusLine, lengthLine, List.length_append, List.length_cons,
      List.length_nil, c1, c2, c3, ite_true, Bool.false_eq_true, ite_false] <;> omega

/-- A response a handler may give reads back as itself, whatever follows it. (The body of a Go
response is a `string`, whose length is below `2 ^ 64`.) -/
theorem parseResponse_render (close : Bool) {v : Response} (hv : v.Valid)
    (hb : v.body.length < 2 ^ 64) (rest : Bytes) :
    parseResponse (v.render close ++ rest) = .done v rest := by
  have hlen := renderedHead_length close hv hb
  have : parse readResponseHead (v.render close ++ rest) = .done (v.status, v.body) rest := by
    unfold parse
    rw [splitHead_render]
    simp only [ite_eq_right (Nat.not_lt.2 (Nat.le_trans (Nat.add_le_add_right hlen 4)
      (by decide : 100 + 4 ≤ maxHead))), readResponseHead_render close hv]
    simp
  rw [parseResponse, this]

end Wandler
