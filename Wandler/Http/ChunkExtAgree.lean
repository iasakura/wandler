/-
`isChunkExt` decides the chunk extensions of RFC 9112, 7.1.1: `isChunkExt_iff`. They have no CR and
no LF, so the line of a chunk ends at the first CRLF: `chunkLine_plain`.
-/
module

public import Wandler.Http.FieldAgree

@[expose] public section

set_option maxRecDepth 100000

namespace Wandler

open Rule Rfc5234 Rfc9110 Rfc9112

/-- One extension: `BWS ";" BWS chunk-ext-name [ BWS "=" BWS chunk-ext-val ]`. -/
def extension : Rule :=
  BWS ++ ";" ++ BWS ++ chunkExtName ++ opt (BWS ++ "=" ++ BWS ++ chunkExtVal)

theorem text_semicolon (bs : Bytes) : (text ";") bs ↔ bs = [59] := by
  rw [text_eq ";" bs, show ascii ";" = [59] from by decide]
theorem text_equals (bs : Bytes) : (text "=") bs ↔ bs = [61] := by
  rw [text_eq "=" bs, show ascii "=" = [61] from by decide]
theorem text_backslash (bs : Bytes) : (text "\\") bs ↔ bs = [92] := by
  rw [text_eq "\\" bs, show ascii "\\" = [92] from by decide]

/-! ## Blanks and tokens -/

theorem dropBlanks_append {blanks rest : Bytes} (h : BWS blanks)
    (hrest : ∀ b, rest.head? = some b → b.isBlank = false) :
    (blanks ++ rest).dropWhile Byte.isBlank = rest := by
  rw [dropWhile_all ((ows_iff blanks).1 h), dropWhile_of_head hrest]

theorem dropBlanks_split (bs : Bytes) :
    ∃ blanks, bs = blanks ++ bs.dropWhile Byte.isBlank ∧ BWS blanks :=
  ⟨bs.takeWhile Byte.isBlank, List.takeWhile_append_dropWhile.symm,
    (ows_iff _).2 List.all_takeWhile⟩

theorem afterToken_append {name rest : Bytes} (h : token name)
    (hrest : ∀ b, rest.head? = some b → b.isToken = false) :
    afterToken (name ++ rest) = some rest := by
  obtain ⟨hne, hall⟩ := (token_iff name).1 h
  have hhead : (name ++ rest).head?.any Byte.isToken = true := by
    cases name with
    | nil => exact absurd rfl hne
    | cons b name => simp only [List.all_cons, Bool.and_eq_true] at hall; simpa using hall.1
  rw [afterToken, ite_eq_left hhead,
    List.dropWhile_append_of_pos fun b hb => List.all_eq_true.1 hall b hb]
  cases rest with
  | nil => rfl
  | cons b rest => rw [List.dropWhile_cons_of_neg (by simp [hrest b rfl])]

theorem afterToken_some {bs rest : Bytes} (h : afterToken bs = some rest) :
    ∃ name, bs = name ++ rest ∧ token name := by
  unfold afterToken at h
  split at h
  · next hhead =>
    cases h
    refine ⟨bs.takeWhile Byte.isToken, List.takeWhile_append_dropWhile.symm,
      (token_iff _).2 ⟨?_, List.all_takeWhile⟩⟩
    cases bs with
    | nil => cases hhead
    | cons b bs => rw [List.takeWhile_cons_of_pos (by simpa using hhead)]; simp
  · cases h

/-! ## Quoted strings -/

theorem qdtext_iff (bs : Bytes) :
    qdtext bs ↔ ∃ b, bs = [b] ∧ (b.isFieldValue && b != 34 && b != 92) = true :=
  byte_iff (by unfold qdtext HTAB SP obsText; single)
    (by unfold qdtext HTAB SP obsText; simp only [alt_apply, range_single]; decide) bs

theorem quotedPair_iff (bs : Bytes) :
    quotedPair bs ↔ ∃ b : Byte, bs = [92, b] ∧ b.isFieldValue = true := by
  have byte : ∀ bs, (HTAB ||| SP ||| VCHAR ||| obsText) bs ↔
      ∃ b, bs = [b] ∧ Byte.isFieldValue b = true :=
    byte_iff (by unfold HTAB SP VCHAR obsText; single)
      (by unfold HTAB SP VCHAR obsText; simp only [alt_apply, range_single]; decide)
  constructor
  · rintro ⟨s, c, rfl, hs, hc⟩
    obtain ⟨b, rfl, hb⟩ := (byte c).1 hc
    exact ⟨b, by rw [(text_backslash s).1 hs]; rfl, hb⟩
  · rintro ⟨b, rfl, hb⟩
    exact ⟨[92], [b], rfl, (text_backslash _).2 rfl, (byte _).2 ⟨b, rfl, hb⟩⟩

theorem dquote_iff (bs : Bytes) : DQUOTE bs ↔ bs = [34] := by
  have := byte_iff (r := DQUOTE) (p := fun b => b == 34) (by unfold DQUOTE; single)
    (by unfold DQUOTE; simp only [range_single]; decide) bs
  simpa using this

theorem afterQuoted_end (rest : Bytes) : afterQuoted (34 :: rest) = some rest := by
  cases rest <;> simp [afterQuoted]

theorem afterQuoted_text {b c : Byte} {rest : Bytes}
    (h : (b.isFieldValue && b != 34 && b != 92) = true) :
    afterQuoted (b :: c :: rest) = afterQuoted (c :: rest) := by
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  rw [afterQuoted, ite_eq_right h.1.2, ite_eq_right h.2, ite_eq_left h.1.1]

theorem afterQuoted_pair {b : Byte} {rest : Bytes} (h : b.isFieldValue = true) :
    afterQuoted (92 :: b :: rest) = afterQuoted rest := by
  rw [afterQuoted, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left h]

theorem afterQuoted_append {inner : Bytes} (h : many (qdtext ||| quotedPair) inner) (rest : Bytes) :
    afterQuoted (inner ++ 34 :: rest) = some rest := by
  refine many_induction (P := fun inner => afterQuoted (inner ++ 34 :: rest) = some rest)
    (afterQuoted_end rest) ?_ h
  rintro part inner hpart - ih
  rcases hpart with hpart | hpart
  · obtain ⟨b, rfl, hb⟩ := (qdtext_iff part).1 hpart
    obtain ⟨c, tail, e⟩ : ∃ c tail, inner ++ 34 :: rest = c :: tail := by
      cases inner with
      | nil => exact ⟨_, _, rfl⟩
      | cons c inner => exact ⟨_, _, rfl⟩
    rw [List.append_assoc, List.singleton_append, e, afterQuoted_text hb, ← e, ih]
  · obtain ⟨b, rfl, hb⟩ := (quotedPair_iff part).1 hpart
    rw [List.append_assoc]
    exact (afterQuoted_pair hb).trans ih

theorem afterQuoted_some {bs rest : Bytes} (h : afterQuoted bs = some rest) :
    ∃ inner, bs = inner ++ 34 :: rest ∧ many (qdtext ||| quotedPair) inner := by
  fun_induction afterQuoted bs with
  | case1 => cases h
  | case2 => cases h; exact ⟨[], by simp_all, many_nil _⟩
  | case3 => cases h
  | case4 => cases h; exact ⟨[], by simp_all, many_nil _⟩
  | case5 c bs hc _ ih =>
    obtain ⟨inner, rfl, hinner⟩ := ih h
    exact ⟨[92, c] ++ inner, rfl,
      many_cons (.inr ((quotedPair_iff _).2 ⟨c, rfl, hc⟩)) hinner⟩
  | case6 => cases h
  | case7 b c bs h1 h2 hb ih =>
    obtain ⟨inner, e, hinner⟩ := ih h
    have hq : (b.isFieldValue && b != 34 && b != 92) = true := by
      rw [hb, bne_iff_ne.2 h1, bne_iff_ne.2 h2]; rfl
    exact ⟨[b] ++ inner, by rw [e]; rfl,
      many_cons (.inl ((qdtext_iff _).2 ⟨b, rfl, hq⟩)) hinner⟩
  | case8 => cases h

/-! ## Values -/

theorem afterExtValue_append {value rest : Bytes} (h : chunkExtVal value)
    (hrest : ∀ b, rest.head? = some b → b.isToken = false) :
    afterExtValue (value ++ rest) = some rest := by
  rcases h with h | ⟨_, q', rfl, ⟨q, inner, rfl, hq, hinner⟩, hq'⟩
  · obtain ⟨hne, hall⟩ := (token_iff value).1 h
    have hhead : (value ++ rest).head? ≠ some 34 := by
      cases value with
      | nil => exact absurd rfl hne
      | cons b value =>
        simp only [List.all_cons, Bool.and_eq_true] at hall
        intro e
        rw [Option.some.inj e] at hall
        exact absurd hall.1 (by decide)
    rw [afterExtValue, ite_eq_right hhead]
    exact afterToken_append h hrest
  · rw [(dquote_iff q).1 hq, (dquote_iff q').1 hq', List.append_assoc, List.append_assoc]
    exact afterQuoted_append hinner rest

theorem afterExtValue_some {bs rest : Bytes} (h : afterExtValue bs = some rest) :
    ∃ value, bs = value ++ rest ∧ chunkExtVal value := by
  unfold afterExtValue at h
  split at h
  · next hhead =>
    cases bs with
    | nil => cases hhead
    | cons b bs =>
      cases hhead
      obtain ⟨inner, e, hinner⟩ := afterQuoted_some h
      rw [List.tail_cons] at e
      exact ⟨[34] ++ inner ++ [34], by rw [e]; simp, .inr ⟨[34] ++ inner, [34], rfl,
        ⟨[34], inner, rfl, (dquote_iff _).2 rfl, hinner⟩, (dquote_iff _).2 rfl⟩⟩
  · obtain ⟨value, e, hvalue⟩ := afterToken_some h
    exact ⟨value, e, .inl hvalue⟩

/-! ## Extensions -/

/-- What may follow an extension: nothing, or blanks and the semicolon of the next one. -/
def Follows (rest : Bytes) : Prop := rest = [] ∨ (rest.dropWhile Byte.isBlank).head? = some 59

theorem Follows.not_token {rest : Bytes} (h : Follows rest) :
    ∀ b, rest.head? = some b → b.isToken = false := by
  have blank : ∀ b : Byte, b.isBlank = true → b.isToken = false := by decide
  intro b hb
  rcases h with rfl | h
  · cases hb
  · cases rest with
    | nil => cases hb
    | cons c rest =>
      cases hb
      by_cases hblank : b.isBlank = true
      · exact blank b hblank
      · rw [List.dropWhile_cons_of_neg hblank] at h
        cases h; decide

theorem extension_follows {ext : Bytes} (h : extension ext) (rest : Bytes) :
    Follows (ext ++ rest) := by
  obtain ⟨_, o, rfl, ⟨_, name, rfl, ⟨_, b2, rfl, ⟨b1, semi, rfl, h1, hsemi⟩, -⟩, -⟩, -⟩ := h
  refine .inr ?_
  rw [(text_semicolon semi).1 hsemi]
  simp only [List.append_assoc]
  rw [dropBlanks_append h1 (by intro b hb; cases hb; decide)]
  rfl

theorem extensions_follow {exts : Bytes} (h : many extension exts) : Follows exts :=
  many_induction (P := Follows) (.inl rfl) (fun _ _ hpart _ _ => extension_follows hpart _) h

theorem token_head {name : Bytes} (h : token name) (rest : Bytes) :
    ∀ b, (name ++ rest).head? = some b → b.isToken = true := by
  obtain ⟨hne, hall⟩ := (token_iff name).1 h
  cases name with
  | nil => exact absurd rfl hne
  | cons b name =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    intro c hc
    cases hc
    exact hall.1

theorem afterExtension_append {ext rest : Bytes} (h : extension ext) (hrest : Follows rest) :
    afterExtension (ext ++ rest) = some rest := by
  have tokenBlank : ∀ b : Byte, b.isToken = true → b.isBlank = false := by decide
  obtain ⟨_, o, rfl, ⟨_, name, rfl, ⟨_, b2, rfl, ⟨b1, semi, rfl, h1, hsemi⟩, h2⟩, hname⟩, ho⟩ := h
  rw [(text_semicolon semi).1 hsemi]
  simp only [List.append_assoc]
  unfold afterExtension
  simp only
  rw [dropBlanks_append h1 (by intro b hb; cases hb; decide), List.singleton_append,
    ite_eq_left List.head?_cons, List.tail_cons,
    dropBlanks_append h2 fun b hb => tokenBlank b (token_head hname _ b hb)]
  rcases ho with rfl | ⟨_, value, rfl, ⟨_, b4, rfl, ⟨b3, eq, rfl, h3, heq⟩, h4⟩, hvalue⟩
  · rw [List.nil_append, afterToken_append hname hrest.not_token]
    refine ite_eq_right ?_
    rcases hrest with rfl | h59
    · simp
    · rw [h59]; decide
  · rw [(text_equals eq).1 heq]
    simp only [List.append_assoc]
    rw [afterToken_append hname]
    · simp only
      rw [dropBlanks_append h3 (by intro b hb; cases hb; decide), List.singleton_append,
        ite_eq_left List.head?_cons, List.tail_cons, dropBlanks_append h4]
      · exact afterExtValue_append hvalue hrest.not_token
      · intro b hb
        rcases hvalue with hv | ⟨_, _, rfl, ⟨q, _, rfl, hq, -⟩, -⟩
        · exact tokenBlank b (token_head hv _ b hb)
        · rw [(dquote_iff q).1 hq] at hb
          cases hb; decide
    · intro b hb
      have blankToken : ∀ b : Byte, b.isBlank = true → b.isToken = false := by decide
      cases b3 with
      | nil => cases hb; decide
      | cons c b3 =>
        cases hb
        exact blankToken b (List.all_eq_true.1 ((ows_iff _).1 h3) b (by simp))

theorem afterExtension_some {bs rest : Bytes} (h : afterExtension bs = some rest) :
    ∃ ext, bs = ext ++ rest ∧ extension ext := by
  have cut : ∀ {bs : Bytes} {c : Byte}, (bs.dropWhile Byte.isBlank).head? = some c →
      ∃ blanks tail, bs = blanks ++ [c] ++ tail ∧ BWS blanks ∧
        (bs.dropWhile Byte.isBlank).tail = tail := by
    intro bs c hc
    obtain ⟨blanks, e, hb⟩ := dropBlanks_split bs
    cases hd : bs.dropWhile Byte.isBlank with
    | nil => rw [hd] at hc; cases hc
    | cons d tail =>
      rw [hd] at hc e
      cases hc
      exact ⟨blanks, tail, by rw [e]; simp, hb, rfl⟩
  unfold afterExtension at h
  simp only at h
  split at h
  · next h59 =>
    obtain ⟨b1, tail, rfl, h1, e1⟩ := cut h59
    rw [e1] at h
    obtain ⟨b2, e2, h2⟩ := dropBlanks_split tail
    split at h
    · cases h
    · next rest' hname =>
      obtain ⟨name, e3, hname⟩ := afterToken_some hname
      have start : ∀ {o : Bytes}, opt (BWS ++ "=" ++ BWS ++ chunkExtVal) o →
          extension (b1 ++ [59] ++ b2 ++ name ++ o) := fun ho =>
        ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, h1, (text_semicolon _).2 rfl⟩, h2⟩, hname⟩, ho⟩
      split at h
      · next h61 =>
        obtain ⟨b3, tail', rfl, h3, e4⟩ := cut h61
        rw [e4] at h
        obtain ⟨b4, e5, h4⟩ := dropBlanks_split tail'
        obtain ⟨value, e6, hvalue⟩ := afterExtValue_some h
        refine ⟨_, ?_, start (.inr ⟨_, _, rfl, ⟨_, _, rfl,
          ⟨b3, [61], rfl, h3, (text_equals _).2 rfl⟩, h4⟩, hvalue⟩)⟩
        rw [e2, e3, e5, e6]; simp
      · cases h
        exact ⟨_, by rw [e2, e3]; simp, start (.inl rfl)⟩
  · cases h

theorem chunkExt_iff (bs : Bytes) : chunkExt bs ↔ isChunkExt bs = true := by
  constructor
  · intro h
    refine many_induction (r := extension) (P := fun bs => isChunkExt bs = true)
      (by rw [isChunkExt_eq, ite_eq_left rfl]) ?_ h
    intro part rest hpart hrest ih
    rw [isChunkExt_eq, afterExtension_append hpart (extensions_follow hrest)]
    split
    · rfl
    · exact ih
  · intro h
    fun_induction isChunkExt bs with
    | case1 => exact many_nil _
    | case2 => cases h
    | case3 bs _ rest hext ih =>
      obtain ⟨ext, rfl, hpart⟩ := afterExtension_some hext
      exact many_cons (r := extension) hpart (ih h)

/-- `isChunkExt` decides what may follow the size of a chunk. -/
theorem isChunkExt_iff (bs : Bytes) : opt chunkExt bs ↔ isChunkExt bs = true := by
  rw [← chunkExt_iff]
  constructor
  · rintro (rfl | h)
    · exact many_nil _
    · exact h
  · exact .inr

/-! ## The line of a chunk -/

/-- No CR and no LF. -/
def unbroken (b : Byte) : Bool := b != 13 && b != 10

theorem unbroken_plain {bs : Bytes} (h : ∀ b ∈ bs, unbroken b = true) : Plain bs := by
  intro b hb
  have := h b hb
  simp only [unbroken, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  exact this

theorem tchar_unbroken : Within tchar unbroken := by unfold tchar DIGIT ALPHA; within
theorem token_unbroken : Within token unbroken := by unfold token; within [tchar_unbroken]
theorem ows_unbroken : Within OWS unbroken := by unfold OWS SP HTAB; within
theorem quotedString_unbroken : Within quotedString unbroken := by
  unfold quotedString qdtext quotedPair DQUOTE HTAB SP VCHAR obsText; within
theorem chunkExt_unbroken : Within chunkExt unbroken := by
  unfold chunkExt chunkExtName chunkExtVal BWS
  within [token_unbroken, ows_unbroken, quotedString_unbroken]

theorem hex_unbroken {bs : Bytes} (h : bs.all Byte.isHex = true) : ∀ b ∈ bs, unbroken b = true := by
  have all : ∀ b : Byte, b.isHex = true → unbroken b = true := by decide
  exact fun b hb => all b (List.all_eq_true.1 h b hb)

/-- A chunk extension is empty or starts with a byte that is not a hexadecimal digit. -/
theorem chunkExt_head {ext : Bytes} (h : opt chunkExt ext) :
    ∀ b, ext.head? = some b → b.isHex = false := by
  have blank : ∀ b : Byte, b.isBlank = true → b.isHex = false := by decide
  rcases h with rfl | h
  · simp
  · refine many_induction (P := fun ext => ∀ b, ext.head? = some b → b.isHex = false) (by simp) ?_ h
    rintro part rest ⟨p1, o, rfl, ⟨p2, name, rfl, ⟨p3, bws2, rfl, ⟨bws1, semi, rfl, hb1, hsemi⟩, -⟩,
      -⟩, -⟩ - - b hb
    rw [show semi = [59] from by
      rw [(text_eq ";" semi).1 hsemi]; decide] at hb
    cases bws1 with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.head?_cons, Option.some.injEq] at hb
      subst hb; decide
    | cons c bws1 =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hb
      subst hb
      exact blank c (List.all_eq_true.1 ((ows_iff _).1 hb1) c (by simp))

/-- The first line of a chunk or of a last chunk: its digits and its extension. -/
theorem chunkLine_plain {digits ext : Bytes} (hd : digits.all Byte.isHex = true)
    (he : opt chunkExt ext) : Plain (digits ++ ext) := by
  refine unbroken_plain fun b hb => ?_
  rcases List.mem_append.1 hb with hb | hb
  · exact hex_unbroken hd b hb
  · rcases he with rfl | he
    · simp at hb
    · exact chunkExt_unbroken ext he b hb

end Wandler
