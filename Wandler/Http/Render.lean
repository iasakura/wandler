/-
A rendered response reads back as itself, whatever follows it on the connection.
-/
module

public import Wandler.Http.Cut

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

/-! ## Fields -/

theorem Plain.append {l l' : Bytes} (h : Plain l) (h' : Plain l') : Plain (l ++ l') := by
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · exact h b hb
  · exact h' b hb

theorem ofNat_plain (n : Nat) : Plain (Bytes.ofNat n) := digit_plain fun _ => Bytes.ofNat_digit

theorem Byte.isToken_plain {b : Byte} (h : Byte.isToken b) : b ≠ 13 ∧ b ≠ 10 := by
  constructor <;> rintro rfl <;> exact absurd h (by decide)

theorem Byte.isFieldValue_plain {b : Byte} (h : Byte.isFieldValue b) : b ≠ 13 ∧ b ≠ 10 := by
  constructor <;> rintro rfl <;> exact absurd h (by decide)

theorem Field.render_plain {f : Field} (hf : f.WellFormed) : Plain f.render := by
  obtain ⟨-, hn, hv, -⟩ := hf
  refine .append (.append (fun b hb => ?_) (by unfold Plain; decide)) (fun b hb => ?_)
  · exact Byte.isToken_plain (List.all_eq_true.1 hn b hb)
  · exact Byte.isFieldValue_plain (List.all_eq_true.1 hv b hb)

theorem Field.render_ne_nil (f : Field) : f.render ≠ [] := by
  simp [Field.render, ascii]

/-- A field line reads back as the field. -/
theorem readField_render {f : Field} (hf : f.WellFormed) : readField f.render = some f := by
  obtain ⟨hne, hn, hv, ht⟩ := hf
  have hline : f.render = f.name ++ 58 :: 32 :: f.value := by
    simp [Field.render, show ascii ": " = [58, 32] from by decide]
  have hcolon : ∀ b ∈ f.name, (decide (b ≠ 58)) = true := by
    intro b hb
    have := List.all_eq_true.1 hn b hb
    rw [decide_eq_true_eq]
    rintro rfl; exact absurd this (by decide)
  have htrim : Bytes.trim (32 :: f.value) = f.value := by
    unfold Bytes.trim at ht ⊢
    rw [List.dropWhile_cons_of_pos (by decide)]; exact ht
  unfold readField
  rw [hline, List.takeWhile_append_of_pos hcolon, List.dropWhile_append_of_pos hcolon]
  simp only [List.takeWhile_cons, List.dropWhile_cons, ne_eq, not_true_eq_false, decide_false,
    Bool.false_eq_true, ite_false, List.append_nil, htrim]
  rw [ite_eq_left ⟨hne, hn, hv⟩]

/-! ## Heads -/

/-- A head: the start line, then a line for each field. -/
def renderHead (start : Bytes) (fields : List Field) : Bytes :=
  start ++ fields.flatMap (crlf ++ ·.render)

theorem splitHead_renderHead {start : Bytes} (hs : Plain start) {fields : List Field}
    (hf : ∀ f ∈ fields, f.WellFormed) (rest : Bytes) :
    splitHead (renderHead start fields ++ crlf2 ++ rest) = some (renderHead start fields, rest) := by
  have lines : splitHead (fields.flatMap (crlf ++ ·.render) ++ (crlf2 ++ rest)) =
      some (fields.flatMap (crlf ++ ·.render), rest) := by
    induction fields with
    | nil => simp [splitHead_crlf2]
    | cons f fields ih =>
      have ih := ih fun f' h => hf f' (by simp [h])
      have hp := Field.render_plain (hf f (by simp))
      have hne := Field.render_ne_nil f
      rw [List.flatMap_cons]
      generalize f.render = l at hp hne ⊢
      cases l with
      | nil => exact absurd rfl hne
      | cons b l =>
        rw [show ∀ t : Bytes, (crlf ++ b :: l ++ t) ++ (crlf2 ++ rest) =
            13 :: 10 :: b :: (l ++ (t ++ (crlf2 ++ rest))) from fun t => by simp [crlf],
          splitHead_crlf (hp b (by simp)).1, ← List.cons_append, splitHead_plain hp, ih]
        simp [crlf]
  rw [renderHead, List.append_assoc, List.append_assoc, splitHead_plain hs, lines]
  rfl

theorem splitLines_renderHead {start : Bytes} (hs : Plain start) {fields : List Field}
    (hf : ∀ f ∈ fields, f.WellFormed) :
    splitLines (renderHead start fields) = some (start :: fields.map Field.render) := by
  unfold renderHead
  induction fields generalizing start with
  | nil => simpa using splitLines_plain hs
  | cons f fields ih =>
    have := ih (Field.render_plain (hf f (by simp))) fun f' h => hf f' (by simp [h])
    rw [List.flatMap_cons, show start ++ (crlf ++ f.render ++ fields.flatMap (crlf ++ ·.render)) =
      start ++ 13 :: 10 :: (f.render ++ fields.flatMap (crlf ++ ·.render)) from by simp [crlf],
      splitLines_crlf hs _ _ this]
    rfl

theorem readLines_renderHead {start : Bytes} (hs : Plain start) {fields : List Field}
    (hf : ∀ f ∈ fields, f.WellFormed) :
    readLines (renderHead start fields) = some (start, fields) := by
  have : (fields.map Field.render).mapM readField = some fields := by
    clear hs
    induction fields with
    | nil => rfl
    | cons f fields ih =>
      rw [List.map_cons, List.mapM_cons, readField_render (hf f (by simp)),
        ih fun f' h => hf f' (by simp [h])]
      rfl
  unfold readLines
  rw [splitLines_renderHead hs hf]
  simp only [this, Option.map_some]

/-! ## Responses -/

def statusLine (v : Response) : Bytes := ascii "HTTP/1.1 " ++ Bytes.ofNat v.status ++ [32]

def lengthField (v : Response) : Field := ⟨ascii "Content-Length", Bytes.ofNat v.body.length⟩
def dateField (now : Nat) : Field := ⟨ascii "Date", httpDate now⟩
def closeField : Field := ⟨ascii "Connection", ascii "close"⟩

/-- The fields of the rendered response: the framework's own around those of `v`. -/
def renderedFields (now : Nat) (close : Bool) (v : Response) (head : Bool := false) : List Field :=
  (if v.hasLength head then [lengthField v] else []) ++ (if now < endOfDates then [dateField now] else []) ++
    v.sentFields ++ if close then [closeField] else []

/-- The body that is sent. In answer to a `HEAD` request (`head`), none. -/
def sentBody (v : Response) (head : Bool := false) : Bytes :=
  if v.noBody || head then [] else v.body

theorem noBody_iff (v : Response) : v.noBody = true ↔ v.status = 204 ∨ v.status = 304 := by
  simp [Response.noBody]

theorem sentBody_eq {v : Response} (hv : v.Valid) : sentBody v = v.body := by
  unfold sentBody
  cases hb : v.noBody with
  | false => rfl
  | true => exact (hv.1.2.2 hb).symm

theorem render_eq (now : Nat) (close : Bool) (v : Response) (head : Bool := false) :
    v.render now close head =
      renderHead (statusLine v) (renderedFields now close v head) ++ crlf2 ++ sentBody v head := by
  have h1 : ascii "\r\nContent-Length: " = crlf ++ ascii "Content-Length: " := by decide
  have h2 : ascii "\r\nConnection: close" = crlf ++ closeField.render := by decide
  have h3 : (lengthField v).render = ascii "Content-Length: " ++ Bytes.ofNat v.body.length := by
    have : ascii "Content-Length: " = ascii "Content-Length" ++ ascii ": " := by decide
    rw [this]; rfl
  have h4 : ascii " " = [32] := by decide
  have h5 : ascii "\r\nDate: " ++ httpDate now = crlf ++ (dateField now).render := by
    rw [show ascii "\r\nDate: " = crlf ++ (ascii "Date" ++ ascii ": ") by decide, List.append_assoc]
    rfl
  unfold Response.render renderHead renderedFields statusLine sentBody
  rw [h1, h2, h4, h5]
  by_cases h : now < endOfDates <;>
    cases v.hasLength head <;> cases v.noBody <;> cases close <;> cases head <;> simp [h, h3]

theorem statusLine_plain (v : Response) : Plain (statusLine v) :=
  .append (.append (by unfold Plain; decide) (ofNat_plain _)) (by unfold Plain; decide)

theorem lengthField_wellFormed (v : Response) : (lengthField v).WellFormed := by
  have hdig : ∀ b ∈ Bytes.ofNat v.body.length, Byte.isDigit b := fun _ => Bytes.ofNat_digit
  refine ⟨by simp [lengthField, ascii], by
    show (ascii "Content-Length").all Byte.isToken = true; decide, ?_, trim_digits hdig⟩
  rw [List.all_eq_true]; intro b hb
  have := hdig b hb
  simp only [Byte.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
  simp only [Byte.isFieldValue, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- No blank at either end. -/
theorem trim_eq {bs : Bytes} (head : ∀ b ∈ bs.head?, Byte.isBlank b = false)
    (last : ∀ b ∈ bs.getLast?, Byte.isBlank b = false) : Bytes.trim bs = bs := by
  have drop {l : Bytes} (h : ∀ b ∈ l.head?, Byte.isBlank b = false) :
      l.dropWhile Byte.isBlank = l := by
    cases l with
    | nil => rfl
    | cons b l => rw [List.dropWhile_cons, h b rfl]; simp
  rw [Bytes.trim, drop head, drop (by simpa using last), List.reverse_reverse]

theorem dateField_wellFormed (now : Nat) : (dateField now).WellFormed := by
  have digits (n : Nat) : (Bytes.ofNat n).all Byte.isFieldValue = true := by
    rw [List.all_eq_true]; intro b hb
    have := Bytes.ofNat_digit hb
    simp only [Byte.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
    simp only [Byte.isFieldValue, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have two (n : Nat) : (twoDigits n).all Byte.isFieldValue = true := by
    rw [twoDigits, List.all_append, digits, Bool.and_true]
    split <;> decide
  have day : ∀ n : Fin 7, ∃ b bs, dayNames.getD n [] = b :: bs ∧ Byte.isBlank b = false ∧
      (b :: bs).all Byte.isFieldValue = true := by
    intro n
    rcases h : dayNames.getD n [] with _ | ⟨b, bs⟩
    · have all : ∀ n : Fin 7, dayNames.getD n [] ≠ [] := by decide
      exact absurd h (all n)
    · refine ⟨b, bs, rfl, ?_⟩
      have all : ∀ n : Fin 7, ((dayNames.getD n []).head?.all fun b => !Byte.isBlank b) = true ∧
        (dayNames.getD n []).all Byte.isFieldValue = true := by decide
      have := all n
      rw [h] at this
      simpa using this
  have month (n : Nat) : (monthNames.getD n []).all Byte.isFieldValue = true := by
    by_cases h : n < 12
    · have all : ∀ n : Fin 12, (monthNames.getD n []).all Byte.isFieldValue = true := by decide
      exact all ⟨n, h⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa [monthNames] using h)]; rfl
  obtain ⟨b, bs, name, blank, value⟩ := day ⟨now / 86400 % 7, Nat.mod_lt _ (by decide)⟩
  refine ⟨by simp [dateField, ascii], by show (ascii "Date").all Byte.isToken = true; decide, ?_, ?_⟩
  · simp only [dateField, httpDate, List.all_append, digits, two, month, name, value, Bool.and_true,
      Bool.true_and]
    decide
  · refine trim_eq ?_ ?_
    · simp only [dateField, httpDate, name]
      simpa using blank
    · simp only [dateField, httpDate]
      rw [List.getLast?_append]
      simp [show (ascii " GMT").getLast? = some 84 by decide]
      decide

theorem sentFields_wellFormed {v : Response} (hv : v.Valid) : ∀ f ∈ v.sentFields, f.WellFormed := by
  intro f hf
  unfold Response.sentFields at hf
  split at hf
  · exact (hv.2 f hf).1.1
  · rcases List.mem_append.1 hf with hf | hf
    · exact (hv.2 f hf).1.1
    · rw [List.mem_singleton.1 hf]; decide

theorem renderedFields_wellFormed (now : Nat) (close : Bool) {v : Response} (hv : v.Valid)
    (head : Bool := false) : ∀ f ∈ renderedFields now close v head, f.WellFormed := by
  intro f hf
  have hc : closeField.WellFormed := by decide
  simp only [renderedFields, List.mem_append] at hf
  rcases hf with ((hf | hf) | hf) | hf
  · split at hf
    · rw [List.mem_singleton.1 hf]
      exact lengthField_wellFormed v
    · simp at hf
  · split at hf
    · rw [List.mem_singleton.1 hf]
      exact dateField_wellFormed now
    · simp at hf
  · exact sentFields_wellFormed hv f hf
  · cases close with
    | false => simp at hf
    | true => cases List.mem_singleton.1 hf; exact hc

/-- Lower case twice is lower case. -/
theorem Bytes.toLower_toLower (bs : Bytes) :
    Bytes.toLower (Bytes.toLower bs) = Bytes.toLower bs := by
  have twice : ∀ b : Byte, Byte.toLower (Byte.toLower b) = Byte.toLower b := by decide +kernel
  simp [Bytes.toLower, twice]

/-- Whether a field may be added does not depend on the case of its name. `AddHeader` keeps the
name in lower case. -/
theorem Field.addable_lower (f : Field) :
    (⟨Bytes.toLower f.name, f.value⟩ : Field).Addable ↔ f.Addable := by
  have token : ∀ b : Byte, Byte.isToken (Byte.toLower b) = Byte.isToken b := by decide +kernel
  have tokens : (Bytes.toLower f.name).all Byte.isToken = f.name.all Byte.isToken := by
    simp [Bytes.toLower, List.all_map, Function.comp_def, token]
  have empty : Bytes.toLower f.name = [] ↔ f.name = [] := by simp [Bytes.toLower]
  simp only [Field.Addable, Field.WellFormed, Field.isReserved, Field.isOfConnection, tokens,
    Bytes.toLower_toLower, ne_eq, empty]

theorem Field.Addable.not_reserved {f : Field} (h : f.Addable) : f.isReserved = false :=
  (Bool.or_eq_false_iff.1 h.2).1

theorem Field.Addable.not_ofConnection {f : Field} (h : f.Addable) : f.isOfConnection = false :=
  (Bool.or_eq_false_iff.1 h.2).2

/-- The handler's fields are none of the framework's own. -/
theorem values_addable {fields : List Field} (hf : ∀ f ∈ fields, f.Addable) {name : Bytes}
    (hn : name ∈ reservedNames) : Fields.values fields name = [] := by
  unfold Fields.values
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro f h heq
  have := (hf f h).not_reserved
  rw [Field.isReserved, of_decide_eq_true heq, List.contains_iff_mem.2 hn] at this
  cases this

/-- A response that may have a body is sent with its type. -/
theorem Response.sentFields_typed {v : Response} (h : v.noBody = false) :
    Fields.values v.sentFields (ascii "content-type") ≠ [] := by
  unfold Response.sentFields
  split
  · next said => simpa [h] using said
  · rw [values_append]
    simp [show Fields.values [defaultType] (ascii "content-type") = [defaultType.value] by decide]

theorem defaultType_addable : defaultType.Addable := by decide

theorem sentFields_addable {v : Response} (hv : v.Valid) : ∀ f ∈ v.sentFields, f.Addable := by
  intro f hf
  unfold Response.sentFields at hf
  split at hf
  · exact (hv.2 f hf).1
  · rcases List.mem_append.1 hf with hf | hf
    · exact (hv.2 f hf).1
    · rw [List.mem_singleton.1 hf]; exact defaultType_addable

/-- The framework's own fields of a rendered response: no `Transfer-Encoding`, one `Content-Length`
if the response says its length, and one `Date` if the time is one that a date can say. -/
theorem values_rendered (now : Nat) (close : Bool) {v : Response} (hv : v.Valid)
    (head : Bool := false) :
    Fields.values (renderedFields now close v head) (ascii "transfer-encoding") = [] ∧
      Fields.values (renderedFields now close v head) (ascii "content-length") =
        (if v.hasLength head then [Bytes.ofNat v.body.length] else []) ∧
      Fields.values (renderedFields now close v head) (ascii "date") =
        if now < endOfDates then [httpDate now] else [] := by
  have e1 : Bytes.toLower (ascii "Content-Length") = ascii "content-length" := by decide
  have e2 : Bytes.toLower (ascii "Connection") = ascii "connection" := by decide
  have e3 : Bytes.toLower (ascii "Date") = ascii "date" := by decide
  have n1 : ascii "content-length" ≠ ascii "transfer-encoding" := by decide
  have n2 : ascii "connection" ≠ ascii "transfer-encoding" := by decide
  have n3 : ascii "connection" ≠ ascii "content-length" := by decide
  have n4 : ascii "date" ≠ ascii "transfer-encoding" := by decide
  have n5 : ascii "date" ≠ ascii "content-length" := by decide
  have n6 : ascii "content-length" ≠ ascii "date" := by decide
  have n7 : ascii "connection" ≠ ascii "date" := by decide
  have own {name : Bytes} (hn : name ∈ reservedNames) : Fields.values v.sentFields name = [] :=
    values_addable (sentFields_addable hv) hn
  unfold renderedFields
  simp only [values_append, own (show ascii "transfer-encoding" ∈ reservedNames by simp [reservedNames]),
    own (show ascii "content-length" ∈ reservedNames by simp [reservedNames]),
    own (show ascii "date" ∈ reservedNames by simp [reservedNames])]
  by_cases h : now < endOfDates <;> cases v.hasLength head <;> cases close <;>
    simp [h, Fields.values, lengthField, dateField, closeField, e1, e2, e3, n1, n2, n3, n4, n5, n6, n7]

theorem filter_rendered (now : Nat) (close : Bool) {v : Response} (hv : v.Valid)
    (head : Bool := false) :
    (renderedFields now close v head).filter (!·.isReserved) = v.sentFields := by
  have h1 : (lengthField v).isReserved = true := by
    show reservedNames.contains (Bytes.toLower (ascii "Content-Length")) = true; decide
  have h2 : closeField.isReserved = true := by decide
  have h3 : v.sentFields.filter (!·.isReserved) = v.sentFields :=
    List.filter_eq_self.2 fun f hf => by simp [(sentFields_addable hv f hf).not_reserved]
  have h4 : (dateField now).isReserved = true := by
    show reservedNames.contains (Bytes.toLower (ascii "Date")) = true; decide
  unfold renderedFields
  by_cases h : now < endOfDates <;> cases v.hasLength head <;> cases close <;>
    simp [h, h1, h2, h3, h4]

theorem status_length {v : Response} (hv : v.Valid) : (Bytes.ofNat v.status).length = 3 := by
  obtain ⟨⟨h1, h2, -⟩, -⟩ := hv
  rw [Bytes.ofNat, List.length_map]
  have a := (Nat.length_toDigits_le_iff (n := v.status) (k := 3) (b := 10) (by decide)
    (by decide)).2 (by omega)
  have b := mt (Nat.length_toDigits_le_iff (n := v.status) (k := 2) (b := 10) (by decide)
    (by decide)).1 (by omega)
  omega

theorem readStatusLine_statusLine {v : Response} (hv : v.Valid) :
    readStatusLine (statusLine v) = some v.status := by
  have hdig : ∀ b ∈ Bytes.ofNat v.status, Byte.isDigit b := fun _ => Bytes.ofNat_digit
  have hsp : (32 : Byte) ∉ Bytes.ofNat v.status := fun h => absurd (hdig 32 h) (by decide)
  have h1 : statusLine v = ascii "HTTP/1.1" ++ 32 :: (Bytes.ofNat v.status ++ 32 :: []) := by
    simp [statusLine, show ascii "HTTP/1.1 " = ascii "HTTP/1.1" ++ [32] from by decide]
  rw [readStatusLine, h1, cutByte_append (by decide)]
  simp only [cutByte_append hsp]
  rw [ite_eq_left ⟨trivial, status_length hv, List.all_eq_true.2 hdig, rfl⟩, Bytes.toNat?_ofNat]

theorem readResponseHead_render (question : Question) (now : Nat) (close : Bool) {v : Response}
    (hv : v.Valid) :
    readResponseHead question (renderHead (statusLine v)
        (renderedFields now close v (question.method = ascii "HEAD"))) =
      some (⟨v.status, v.sentFields, []⟩,
        .length (sentBody v (question.method = ascii "HEAD")).length) := by
  obtain ⟨hte, hcl, -⟩ := values_rendered now close hv (question.method = ascii "HEAD")
  have hs := hv.1
  unfold readResponseHead sentBody
  rw [readLines_renderHead (statusLine_plain v) (renderedFields_wellFormed now close hv _)]
  simp only [readStatusLine_statusLine hv, hte, hcl, filter_rendered now close hv _]
  rw [ite_eq_right (by omega)]
  by_cases hm : question.method = ascii "HEAD"
  · rw [ite_eq_left (.inl hm)]
    simp [hm]
  · cases hb : v.noBody with
    | true =>
      rw [ite_eq_left (.inr ((noBody_iff v).1 hb))]
      simp
    | false =>
      rw [ite_eq_right (by
        rintro (h | h)
        · exact hm h
        · rw [(noBody_iff v).2 h] at hb; cases hb)]
      simp [Bytes.toNat?_ofNat, hm, Response.hasLength, hb]

/-- What the server writes for a response that a handler may give, in answer to a request with
`question`, reads back as what a client gets of that response, whatever follows it. -/
theorem parseResponse_render (question : Question) (now : Nat) (close : Bool) {v : Response}
    (hv : v.Valid) (rest : Bytes) :
    parseResponse question (v.render now close (question.method = ascii "HEAD") ++ rest) =
      .done (v.onWire question.method) rest := by
  have : parse none (readResponseHead question) readResponseBody
        (v.render now close (question.method = ascii "HEAD") ++ rest) =
      .done (⟨v.status, v.sentFields, []⟩, sentBody v (question.method = ascii "HEAD")) rest := by
    unfold parse
    rw [render_eq now close v (decide (question.method = ascii "HEAD")), List.append_assoc,
      splitHead_renderHead (statusLine_plain v) (renderedFields_wellFormed now close hv _)]
    simp [readResponseHead_render question now close hv, readResponseBody, readLength]
  rw [parseResponse, this]
  by_cases hm : question.method = ascii "HEAD"
  · simp [Response.onWire, hm, sentBody]
  · have := sentBody_eq hv
    simp only [Response.onWire, hm, ↓reduceIte, decide_false]
    rw [this]

end Wandler
