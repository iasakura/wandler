/-
The parser's functions for lines and header fields decide the rules of RFC 9110 and RFC 9112:
`readField_iff`, `readLines_iff`, and how a head is made of its lines.
-/
module

public import Wandler.Http.UriAgree
public import Wandler.Http.Render

@[expose] public section

set_option maxRecDepth 100000

namespace Wandler

open Rule Rfc5234

/-! ## Tokens and whitespace -/

namespace Rfc9110

theorem tchar_iff (bs : Bytes) : tchar bs ↔ ∃ b, bs = [b] ∧ Byte.isToken b = true := by
  refine byte_iff (by unfold tchar DIGIT ALPHA; single) ?_ bs
  unfold tchar DIGIT ALPHA
  simp only [alt_apply, range_single, text_single]
  decide

theorem token_iff (bs : Bytes) : token bs ↔ bs ≠ [] ∧ bs.all Byte.isToken = true :=
  many1_byte tchar_iff bs

theorem blank_iff (bs : Bytes) : (SP ||| HTAB) bs ↔ ∃ b, bs = [b] ∧ Byte.isBlank b = true := by
  refine byte_iff (by unfold SP HTAB; single) ?_ bs
  unfold SP HTAB
  simp only [alt_apply, range_single]
  decide

theorem ows_iff (bs : Bytes) : OWS bs ↔ bs.all Byte.isBlank = true := many_byte blank_iff bs

end Rfc9110

/-! ## Trimming -/

/-- No blank at either end. -/
def Tight (bs : Bytes) : Prop :=
  (∀ b, bs.head? = some b → Byte.isBlank b = false) ∧
    (∀ b, bs.getLast? = some b → Byte.isBlank b = false)

theorem dropWhile_of_head {bs : Bytes} (h : ∀ b, bs.head? = some b → Byte.isBlank b = false) :
    bs.dropWhile Byte.isBlank = bs := by
  cases bs with
  | nil => rfl
  | cons b bs => rw [List.dropWhile_cons_of_neg (by simp [h b rfl])]

theorem dropWhile_all {bs : Bytes} (h : bs.all Byte.isBlank = true) (rest : Bytes) :
    (bs ++ rest).dropWhile Byte.isBlank = rest.dropWhile Byte.isBlank :=
  List.dropWhile_append_of_pos fun b hb => List.all_eq_true.1 h b hb

/-- Blanks around a tight string are trimmed away. -/
theorem trim_append {before value after : Bytes} (hb : before.all Byte.isBlank = true)
    (hv : Tight value) (ha : after.all Byte.isBlank = true) :
    Bytes.trim (before ++ value ++ after) = value := by
  cases value with
  | nil =>
    have hall : (before ++ after).all Byte.isBlank = true := by simp [hb, ha]
    have hdrop : (before ++ after).dropWhile Byte.isBlank = [] := by
      simpa using dropWhile_all hall []
    simp [Bytes.trim, hdrop]
  | cons v value =>
    have hrev : (v :: value ++ after).reverse = after.reverse ++ (v :: value).reverse :=
      List.reverse_append
    rw [Bytes.trim, List.append_assoc, dropWhile_all hb,
      dropWhile_of_head (bs := v :: value ++ after) (fun b hb' => hv.1 b (by simpa using hb')),
      hrev, dropWhile_all (by simpa using ha),
      dropWhile_of_head (bs := (v :: value).reverse)
        (fun b hb' => hv.2 b (by rwa [List.head?_reverse] at hb')), List.reverse_reverse]

/-- What `trim` cuts off is blank. -/
theorem trim_split (bs : Bytes) :
    ∃ before after, bs = before ++ Bytes.trim bs ++ after ∧ before.all Byte.isBlank = true ∧
      after.all Byte.isBlank = true := by
  have key : ∀ l : Bytes, l = l.takeWhile Byte.isBlank ++ l.dropWhile Byte.isBlank ∧
      (l.takeWhile Byte.isBlank).all Byte.isBlank = true := fun l =>
    ⟨List.takeWhile_append_dropWhile.symm, List.all_takeWhile⟩
  obtain ⟨e1, h1⟩ := key bs
  obtain ⟨e2, h2⟩ := key (bs.dropWhile Byte.isBlank).reverse
  refine ⟨bs.takeWhile Byte.isBlank,
    ((bs.dropWhile Byte.isBlank).reverse.takeWhile Byte.isBlank).reverse, ?_, h1, by simp⟩
  have e3 := congrArg List.reverse e2
  rw [List.reverse_reverse, List.reverse_append] at e3
  rw [Bytes.trim, List.append_assoc, ← e3]
  exact e1

theorem trim_tight (bs : Bytes) : Tight (Bytes.trim bs) := by
  have head : ∀ l : Bytes, ∀ b, (l.dropWhile Byte.isBlank).head? = some b →
      Byte.isBlank b = false := by
    intro l b hb
    have := List.head?_dropWhile_not Byte.isBlank l
    rw [hb] at this
    simpa using this
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · -- the trimmed string starts where the string without its leading blanks starts
    generalize hx : bs.dropWhile Byte.isBlank = x at hb
    have hx' : ∀ c, x.head? = some c → Byte.isBlank c = false := fun c hc => head bs c (hx ▸ hc)
    rw [Bytes.trim, hx] at hb
    obtain ⟨t, ht⟩ : (x.reverse.dropWhile Byte.isBlank).reverse <+: x := by
      have := List.dropWhile_suffix (l := x.reverse) Byte.isBlank
      simpa using List.reverse_prefix.2 this
    cases hy : (x.reverse.dropWhile Byte.isBlank).reverse with
    | nil => rw [hy] at hb; cases hb
    | cons c y =>
      rw [hy] at hb ht
      simp only [List.head?_cons, Option.some.injEq] at hb
      subst hb
      exact hx' c (by rw [← ht]; rfl)
  · rw [Bytes.trim, List.getLast?_reverse] at hb
    exact head _ b hb

/-! ## Field values -/

namespace Rfc9110

/-- A byte of a field value that is not blank. -/
def vchar (b : Byte) : Bool := Byte.isFieldValue b && !Byte.isBlank b

theorem fieldVchar_iff (bs : Bytes) : fieldVchar bs ↔ ∃ b, bs = [b] ∧ vchar b = true := by
  refine byte_iff (by unfold fieldVchar VCHAR obsText; single) ?_ bs
  unfold fieldVchar VCHAR obsText
  simp only [alt_apply, range_single]
  decide

theorem inner_iff (bs : Bytes) :
    (SP ||| HTAB ||| fieldVchar) bs ↔ ∃ b, bs = [b] ∧ Byte.isFieldValue b = true := by
  refine byte_iff (by unfold fieldVchar VCHAR obsText SP HTAB; single) ?_ bs
  unfold fieldVchar VCHAR obsText SP HTAB
  simp only [alt_apply, range_single]
  decide

theorem vchar_value {b : Byte} (h : vchar b = true) : Byte.isFieldValue b = true := by
  simp only [vchar, Bool.and_eq_true] at h; exact h.1

theorem vchar_blank {b : Byte} (h : vchar b = true) : Byte.isBlank b = false := by
  simp only [vchar, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h; exact h.2

/-- `field-content`: one byte, or at least three, with no blank at the ends. -/
theorem fieldContent_iff (bs : Bytes) :
    fieldContent bs ↔
      (∃ b, bs = [b] ∧ vchar b = true) ∨
        ∃ b mid e, bs = b :: (mid ++ [e]) ∧ vchar b = true ∧ mid ≠ [] ∧
          mid.all Byte.isFieldValue = true ∧ vchar e = true := by
  unfold fieldContent
  simp only [cat_apply, opt_apply, fieldVchar_iff, many1_byte inner_iff]
  constructor
  · rintro ⟨_, o, rfl, ⟨b, rfl, hb⟩, rfl | ⟨mid, _, rfl, ⟨hne, hmid⟩, e, rfl, he⟩⟩
    · exact .inl ⟨b, rfl, hb⟩
    · exact .inr ⟨b, mid, e, rfl, hb, hne, hmid, he⟩
  · rintro (⟨b, rfl, hb⟩ | ⟨b, mid, e, rfl, hb, hne, hmid, he⟩)
    · exact ⟨[b], [], rfl, ⟨b, rfl, hb⟩, .inl rfl⟩
    · exact ⟨[b], mid ++ [e], rfl, ⟨b, rfl, hb⟩, .inr ⟨mid, [e], rfl, ⟨hne, hmid⟩, e, rfl, he⟩⟩

/-- `field-value = *field-content`: the bytes of a field value, with no blank at the ends. -/
theorem fieldValue_iff (bs : Bytes) :
    fieldValue bs ↔ bs.all Byte.isFieldValue = true ∧ Tight bs := by
  constructor
  · intro h
    refine many_induction (P := fun bs => bs.all Byte.isFieldValue = true ∧ Tight bs)
      ⟨rfl, by simp [Tight]⟩ ?_ h
    rintro part rest hpart - ⟨hall, htight⟩
    have hp : part.all Byte.isFieldValue = true ∧ Tight part ∧ part ≠ [] := by
      rcases (fieldContent_iff part).1 hpart with ⟨b, rfl, hb⟩ | ⟨b, mid, e, rfl, hb, -, hmid, he⟩
      · exact ⟨by simp [vchar_value hb], ⟨by simp [vchar_blank hb], by simp [vchar_blank hb]⟩,
          by simp⟩
      · refine ⟨by simp [vchar_value hb, vchar_value he, hmid], ⟨by simp [vchar_blank hb], ?_⟩,
          by simp⟩
        intro c hc
        rw [show b :: (mid ++ [e]) = (b :: mid) ++ [e] from rfl, List.getLast?_append] at hc
        simp only [List.getLast?_singleton, Option.some_or, Option.some.injEq] at hc
        subst hc
        exact vchar_blank he
    obtain ⟨hpall, hptight, hpne⟩ := hp
    refine ⟨by simp [hpall, hall], fun c hc => ?_, fun c hc => ?_⟩
    · cases part with
      | nil => exact absurd rfl hpne
      | cons p part => exact hptight.1 c (by simpa using hc)
    · rw [List.getLast?_append] at hc
      cases hr : rest.getLast? with
      | none => rw [hr] at hc; exact hptight.2 c (by simpa using hc)
      | some d => rw [hr] at hc; simp only [Option.some_or, Option.some.injEq] at hc; subst hc
                  exact htight.2 d hr
  · rintro ⟨hall, htight⟩
    have v : ∀ b ∈ bs, Byte.isBlank b = false → vchar b = true := fun b hb hblank => by
      simp [vchar, List.all_eq_true.1 hall b hb, hblank]
    cases bs with
    | nil => exact many_nil _
    | cons b rest =>
      have hb := v b (by simp) (htight.1 b rfl)
      rcases List.eq_nil_or_concat rest with rfl | ⟨mid, e, rfl⟩
      · exact many_single ((fieldContent_iff _).2 (.inl ⟨b, rfl, hb⟩))
      · rw [List.concat_eq_append] at *
        have he := v e (by simp) (htight.2 e (by
          rw [show b :: (mid ++ [e]) = (b :: mid) ++ [e] from rfl, List.getLast?_append]; rfl))
        by_cases hmid : mid = []
        · subst hmid
          exact many_cons (part := [b]) ((fieldContent_iff _).2 (.inl ⟨b, rfl, hb⟩))
            (many_single ((fieldContent_iff _).2 (.inl ⟨e, rfl, he⟩)))
        · refine many_single ((fieldContent_iff _).2 (.inr ⟨b, mid, e, rfl, hb, hmid, ?_, he⟩))
          simp only [List.all_cons, List.all_append, Bool.and_eq_true] at hall
          exact hall.2.1

end Rfc9110

/-! ## Field lines -/

open Rfc9110 Rfc9112

theorem blank_plain {b : Byte} (h : Byte.isBlank b = true) : b ≠ 13 ∧ b ≠ 10 := by
  constructor <;> rintro rfl <;> exact absurd h (by decide)

/-- `readField` reads the field lines of the RFC, as their names and values. -/
theorem readField_iff {line : Bytes} {field : Field} :
    readField line = some field ↔ IsFieldLine line field := by
  constructor
  · intro h
    rw [readField_eq] at h
    cases hc : cutByte 58 line with
    | none => rw [hc] at h; cases h
    | some x =>
      obtain ⟨name, rest⟩ := x
      rw [hc] at h
      simp only at h
      split at h
      · next hcond =>
        cases h
        obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
        obtain ⟨before, after, e, hb, ha⟩ := trim_split rest
        have key := IsFieldLine.mk (name := name) (before := before) (value := Bytes.trim rest)
          (after := after) ((token_iff name).2 hcond.1) ((ows_iff before).2 hb)
          ((fieldValue_iff _).2 ⟨hcond.2, trim_tight rest⟩) ((ows_iff after).2 ha)
        have e' : name ++ 58 :: rest = name ++ ascii ":" ++ before ++ Bytes.trim rest ++ after := by
          conv => lhs; rw [e]
          simp [show ascii ":" = [58] from by decide]
        rw [e']
        exact key
      · cases h
  · intro h
    cases h with
    | @mk name before value after hname hbefore hvalue hafter =>
      obtain ⟨hne, htok⟩ := (token_iff name).1 hname
      obtain ⟨hall, htight⟩ := (fieldValue_iff value).1 hvalue
      have hcolon : (58 : Byte) ∉ name := fun hm =>
        absurd (List.all_eq_true.1 htok 58 hm) (by decide)
      rw [readField_eq, show name ++ ascii ":" ++ before ++ value ++ after =
          name ++ 58 :: (before ++ value ++ after) by
        simp [show ascii ":" = [58] from by decide], cutByte_append hcolon]
      simp only [trim_append ((ows_iff before).1 hbefore) htight ((ows_iff after).1 hafter)]
      rw [ite_eq_left ⟨⟨hne, htok⟩, hall⟩]

theorem Rfc9112.IsFieldLine.plain {line : Bytes} {field : Field} (h : IsFieldLine line field) :
    Plain line ∧ line ≠ [] := by
  cases h with
  | @mk name before value after hname hbefore hvalue hafter =>
    obtain ⟨hne, htok⟩ := (token_iff name).1 hname
    refine ⟨fun b hb => ?_, by simp [hne]⟩
    simp only [List.mem_append] at hb
    rcases hb with (((hb | hb) | hb) | hb) | hb
    · exact Byte.isToken_plain (List.all_eq_true.1 htok b hb)
    · rw [show ascii ":" = [58] from by decide, List.mem_singleton] at hb
      subst hb; decide
    · exact blank_plain (List.all_eq_true.1 ((ows_iff before).1 hbefore) b hb)
    · exact Byte.isFieldValue_plain (List.all_eq_true.1 ((fieldValue_iff value).1 hvalue).1 b hb)
    · exact blank_plain (List.all_eq_true.1 ((ows_iff after).1 hafter) b hb)

/-! ## Lines -/

/-- A head: its start line, then each further line after a CRLF. -/
def joinLines (start : Bytes) (lines : List Bytes) : Bytes := start ++ lines.flatMap (crlf ++ ·)

/-- The shape of a head in RFC 9112 (2.1), with a CRLF after each line, is that of `joinLines`. -/
theorem section_eq (start : Bytes) (lines : List Bytes) :
    start ++ crlf ++ lines.flatMap (· ++ crlf) ++ crlf = joinLines start lines ++ crlf2 := by
  induction lines generalizing start with
  | nil => simp [joinLines, crlf, crlf2]
  | cons l lines ih =>
    have := ih (start ++ crlf ++ l)
    simp only [joinLines, List.flatMap_cons, List.append_assoc] at this ⊢
    exact this

theorem splitHead_joinLines {start : Bytes} (hs : Plain start) {lines : List Bytes}
    (hl : ∀ l ∈ lines, Plain l ∧ l ≠ []) (rest : Bytes) :
    splitHead (joinLines start lines ++ crlf2 ++ rest) = some (joinLines start lines, rest) := by
  have tail : splitHead (lines.flatMap (crlf ++ ·) ++ (crlf2 ++ rest)) =
      some (lines.flatMap (crlf ++ ·), rest) := by
    induction lines with
    | nil => simp [splitHead_crlf2]
    | cons l lines ih =>
      have ih := ih fun l' h => hl l' (by simp [h])
      obtain ⟨hp, hne⟩ := hl l (by simp)
      rw [List.flatMap_cons]
      cases l with
      | nil => exact absurd rfl hne
      | cons b l =>
        rw [show ∀ t : Bytes, (crlf ++ b :: l ++ t) ++ (crlf2 ++ rest) =
            13 :: 10 :: b :: (l ++ (t ++ (crlf2 ++ rest))) from fun t => by simp [crlf],
          splitHead_crlf (hp b (by simp)).1, ← List.cons_append, splitHead_plain hp, ih]
        simp [crlf]
  rw [joinLines, List.append_assoc, List.append_assoc, splitHead_plain hs, tail]
  rfl

theorem splitLines_joinLines {start : Bytes} (hs : Plain start) {lines : List Bytes}
    (hl : ∀ l ∈ lines, Plain l) : splitLines (joinLines start lines) = some (start :: lines) := by
  unfold joinLines
  induction lines generalizing start with
  | nil => simpa using splitLines_plain hs
  | cons l lines ih =>
    have := ih (hl l (by simp)) fun l' h => hl l' (by simp [h])
    rw [List.flatMap_cons, show start ++ (crlf ++ l ++ lines.flatMap (crlf ++ ·)) =
      start ++ 13 :: 10 :: (l ++ lines.flatMap (crlf ++ ·)) from by simp [crlf],
      splitLines_crlf hs _ _ this]

theorem splitHead_eq {bs h r : Bytes} (e : splitHead bs = some (h, r)) : bs = h ++ crlf2 ++ r := by
  induction bs generalizing h with
  | nil => simp [splitHead] at e
  | cons b bs ih =>
    rw [splitHead] at e
    split at e
    · next ht =>
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [List.nil_append, ← ht, List.take_append_drop]
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
      obtain ⟨⟨h', r'⟩, e', rfl, rfl⟩ := e
      rw [ih e']; rfl

theorem cutLine_some {bs line : Bytes} {rest : Option Bytes} (h : cutLine bs = some (line, rest)) :
    Plain line ∧ bs = line ++ (rest.map (crlf ++ ·)).getD [] := by
  induction bs using cutLine.induct generalizing line with
  | case1 => cases h; exact ⟨by simp [Plain], rfl⟩
  | case2 b hb => rw [cutLine, ite_eq_left hb] at h; cases h
  | case3 b hb =>
    rw [cutLine, ite_eq_right hb] at h
    cases h
    refine ⟨fun c hc => ?_, rfl⟩
    rw [List.mem_singleton.1 hc]
    exact ⟨fun e => hb (.inl e), fun e => hb (.inr e)⟩
  | case4 bs => simp only [cutLine, ↓reduceIte] at h; cases h; exact ⟨by simp [Plain], rfl⟩
  | case5 b' bs hb' => simp only [cutLine, ↓reduceIte, hb'] at h; cases h
  | case6 b' bs h13 => simp [cutLine] at h
  | case7 b b' bs h13 h10 ih =>
    rw [cutLine, ite_eq_right h13, ite_eq_right h10] at h
    obtain ⟨⟨line', rest'⟩, h', e⟩ := Option.map_eq_some_iff.1 h
    cases e
    obtain ⟨hp, e⟩ := ih h'
    refine ⟨fun c hc => ?_, by rw [e]; rfl⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨h13, h10⟩
    · exact hp c hc

theorem splitLines_some {head : Bytes} {lines : List Bytes} (e : splitLines head = some lines) :
    ∃ start rest, lines = start :: rest ∧ head = joinLines start rest ∧ Plain start ∧
      ∀ l ∈ rest, Plain l := by
  generalize hn : head.length = n
  induction n using Nat.strongRecOn generalizing head lines with
  | _ n ih =>
    rw [splitLines_eq] at e
    cases hc : cutLine head with
    | none => rw [hc] at e; cases e
    | some x =>
      obtain ⟨line, rest⟩ := x
      rw [hc] at e
      obtain ⟨hp, hhead⟩ := cutLine_some hc
      cases rest with
      | none =>
        cases e
        exact ⟨line, [], rfl, by simpa [joinLines] using hhead, hp, by simp⟩
      | some rest =>
        simp only at e
        obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.1 e
        obtain ⟨start', rest', rfl, hrest, hp', hall⟩ := ih _ (hn ▸ cutLine_length hc) hls rfl
        refine ⟨line, start' :: rest', rfl, ?_, hp, ?_⟩
        · rw [hhead, hrest]; simp [joinLines]
        · intro l hl
          rcases List.mem_cons.1 hl with rfl | hl
          · exact hp'
          · exact hall l hl

/-! ## Field sections -/

/-- Each line is the field line of the field at the same place. -/
inductive FieldLines : List Bytes → List Field → Prop
  | nil : FieldLines [] []
  | cons {line : Bytes} {lines : List Bytes} {field : Field} {fields : List Field} :
      IsFieldLine line field → FieldLines lines fields →
      FieldLines (line :: lines) (field :: fields)

theorem isFieldSection_iff {bs : Bytes} {fields : List Field} :
    IsFieldSection bs fields ↔
      ∃ lines, bs = lines.flatMap (· ++ crlf) ∧ FieldLines lines fields := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons hline _ ih =>
      obtain ⟨lines, rfl, hl⟩ := ih
      exact ⟨_ :: lines, by simp, .cons hline hl⟩
  · rintro ⟨lines, rfl, hl⟩
    induction hl with
    | nil => exact .nil
    | cons hline _ ih => simpa using IsFieldSection.cons hline ih

theorem mapM_readField_iff {lines : List Bytes} {fields : List Field} :
    lines.mapM readField = some fields ↔ FieldLines lines fields := by
  induction lines generalizing fields with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | cons l ls ih =>
    rw [List.mapM_cons]
    cases hf : readField l with
    | none =>
      constructor
      · intro h; cases h
      · intro h
        cases h with
        | cons h1 _ => rw [readField_iff.2 h1] at hf; cases hf
    | some f =>
      cases hm : ls.mapM readField with
      | none =>
        constructor
        · intro h; cases h
        · intro h
          cases h with
          | cons _ h2 => rw [ih.2 h2] at hm; cases hm
      | some fs =>
        constructor
        · intro h; cases h; exact .cons (readField_iff.1 hf) (ih.1 hm)
        · intro h
          cases h with
          | cons h1 h2 =>
            rw [readField_iff.2 h1] at hf
            rw [ih.2 h2] at hm
            cases hf; cases hm; rfl

/-- `readLines` reads a head as its start line and its fields. -/
theorem readLines_iff {head start : Bytes} {fields : List Field} :
    readLines head = some (start, fields) ↔
      ∃ lines, head = joinLines start lines ∧ Plain start ∧
        FieldLines lines fields := by
  constructor
  · intro h
    unfold readLines at h
    cases hs : splitLines head with
    | none => rw [hs] at h; cases h
    | some ls =>
      obtain ⟨start', rest, rfl, hhead, hp, -⟩ := splitLines_some hs
      rw [hs] at h
      simp only at h
      obtain ⟨fs, hfs, e⟩ := Option.map_eq_some_iff.1 h
      cases e
      exact ⟨rest, hhead, hp, mapM_readField_iff.1 hfs⟩
  · rintro ⟨lines, rfl, hp, hl⟩
    have hplain : ∀ l ∈ lines, Plain l := by
      intro l hl'
      clear hp
      induction hl with
      | nil => simp at hl'
      | cons h1 _ ih =>
        rcases List.mem_cons.1 hl' with rfl | hl'
        · exact h1.plain.1
        · exact ih hl'
    unfold readLines
    rw [splitLines_joinLines hp hplain]
    simp only [mapM_readField_iff.2 hl, Option.map_some]

end Wandler
