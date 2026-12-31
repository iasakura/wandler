/-
The functions of `Wandler/Http/Uri.lean` decide the rules of RFC 3986 (`Wandler/Http/Rfc3986.lean`),
for hosts that are not in brackets.

The results that the proofs about messages use are at the end: `isHostPort_iff` and
`isTarget_iff`.
-/
module

public import Wandler.Http.AbnfFacts
public import Wandler.Http.Rfc9112
public import Wandler.Http.Cut

@[expose] public section

set_option maxRecDepth 100000

namespace Wandler

open Rule Rfc5234

/-! ## Texts -/

theorem text_percent (bs : Bytes) : (text "%") bs ↔ bs = [37] := by
  rw [text_eq "%" bs, show ascii "%" = [37] from by decide]
theorem text_slash (bs : Bytes) : (text "/") bs ↔ bs = [47] := by
  rw [text_eq "/" bs, show ascii "/" = [47] from by decide]
theorem text_slashes (bs : Bytes) : (text "//") bs ↔ bs = [47, 47] := by
  rw [text_eq "//" bs, show ascii "//" = [47, 47] from by decide]
theorem text_colon (bs : Bytes) : (text ":") bs ↔ bs = [58] := by
  rw [text_eq ":" bs, show ascii ":" = [58] from by decide]
theorem text_question (bs : Bytes) : (text "?") bs ↔ bs = [63] := by
  rw [text_eq "?" bs, show ascii "?" = [63] from by decide]
theorem text_at (bs : Bytes) : (text "@") bs ↔ bs = [64] := by
  rw [text_eq "@" bs, show ascii "@" = [64] from by decide]
theorem text_open (bs : Bytes) : (text "[") bs ↔ bs = [91] := by
  rw [text_eq "[" bs, show ascii "[" = [91] from by decide]

/-! ## Core rules -/

theorem digit_iff (bs : Bytes) : DIGIT bs ↔ ∃ b, bs = [b] ∧ Byte.isDigit b = true := by
  refine byte_iff (by unfold DIGIT; single) ?_ bs
  unfold DIGIT
  simp only [range_single]
  decide

theorem alpha_iff (bs : Bytes) : ALPHA bs ↔ ∃ b, bs = [b] ∧ Byte.isAlpha b = true := by
  refine byte_iff (by unfold ALPHA; single) ?_ bs
  unfold ALPHA
  simp only [alt_apply, range_single]
  decide

theorem hexdig_iff (bs : Bytes) : HEXDIG bs ↔ ∃ b, bs = [b] ∧ Byte.isHex b = true := by
  refine byte_iff (by unfold HEXDIG DIGIT; single) ?_ bs
  unfold HEXDIG DIGIT
  simp only [alt_apply, range_single, text_single]
  decide

theorem digits_iff (bs : Bytes) : many DIGIT bs ↔ bs.all Byte.isDigit = true :=
  many_byte digit_iff bs

namespace Rfc3986

/-! ## Characters -/

theorem pctEncoded_iff (bs : Bytes) :
    pctEncoded bs ↔ ∃ high low, bs = [37, high, low] ∧ high.isHex = true ∧ low.isHex = true := by
  unfold pctEncoded
  simp only [cat_apply, text_percent, hexdig_iff]
  constructor
  · rintro ⟨_, _, rfl, ⟨_, _, rfl, rfl, high, rfl, hh⟩, low, rfl, hl⟩
    exact ⟨high, low, rfl, hh, hl⟩
  · rintro ⟨high, low, rfl, hh, hl⟩
    exact ⟨[37, high], [low], rfl, ⟨[37], [high], rfl, rfl, high, rfl, hh⟩, low, rfl, hl⟩

/-- The bytes that `isEncoded extra` accepts outside a percent-encoding. -/
def uriByte (extra : Bytes) (b : Byte) : Bool := b.isUnreserved || b.isSubDelim || extra.contains b

/-- The bytes of a string that `isEncoded extra` accepts. -/
def uriClass (extra : Bytes) (b : Byte) : Bool := b == 37 || uriByte extra b

/-- One step of `isEncoded extra`: a percent-encoding, or one byte. -/
def unit (extra : Bytes) : Rule := fun bs =>
  pctEncoded bs ∨ ∃ b, bs = [b] ∧ uriByte extra b = true

theorem isEncoded_iff {extra : Bytes} (h37 : uriByte extra 37 = false) (bs : Bytes) :
    isEncoded extra bs = true ↔ many (unit extra) bs := by
  constructor
  · intro h
    fun_induction isEncoded extra bs with
    | case1 => exact many_nil _
    | case2 high low rest ih =>
      simp only [Bool.and_eq_true] at h
      exact many_cons (part := [37, high, low])
        (.inl ((pctEncoded_iff _).2 ⟨high, low, rfl, h.1.1, h.1.2⟩)) (ih h.2)
    | case3 bs hbs => cases h
    | case4 b bs hb ih =>
      simp only [Bool.and_eq_true] at h
      exact many_cons (part := [b]) (.inr ⟨b, rfl, h.1⟩) (ih h.2)
  · intro h
    refine many_induction (P := fun bs => isEncoded extra bs = true) rfl ?_ h
    intro part rest hpart _ ih
    rcases hpart with hpart | ⟨b, rfl, hb⟩
    · obtain ⟨high, low, rfl, hh, hl⟩ := (pctEncoded_iff _).1 hpart
      simp [isEncoded, hh, hl, ih]
    · have : b ≠ 37 := by rintro rfl; rw [h37] at hb; cases hb
      show isEncoded extra (b :: rest) = true
      rw [isEncoded.eq_def]
      simp only [this, ↓reduceIte, Bool.and_eq_true]
      exact ⟨hb, ih⟩

theorem uriByte_mono {e e' : Bytes} (h : ∀ c ∈ e, c ∈ e') {b : Byte} (hb : uriByte e b = true) :
    uriByte e' b = true := by
  simp only [uriByte, Bool.or_eq_true, List.contains_iff_mem] at hb ⊢
  rcases hb with hb | hb
  · exact .inl hb
  · exact .inr (h b hb)

theorem unit_mono {e e' : Bytes} (h : ∀ c ∈ e, c ∈ e') {bs : Bytes} (hbs : unit e bs) :
    unit e' bs :=
  hbs.imp id fun ⟨b, hb, hu⟩ => ⟨b, hb, uriByte_mono h hu⟩

/-- A larger set of extra bytes accepts more. -/
theorem isEncoded_mono {e e' : Bytes} (h : ∀ c ∈ e, c ∈ e') (h37 : uriByte e' 37 = false)
    {bs : Bytes} (hbs : isEncoded e bs = true) : isEncoded e' bs = true := by
  have h37' : uriByte e 37 = false := by
    cases hu : uriByte e 37 with
    | false => rfl
    | true => rw [uriByte_mono h hu] at h37; cases h37
  exact (isEncoded_iff h37 bs).2 (many_mono (fun _ => unit_mono h) ((isEncoded_iff h37' bs).1 hbs))

theorem isEncoded_append {e : Bytes} (h37 : uriByte e 37 = false) {a b : Bytes}
    (ha : isEncoded e a = true) (hb : isEncoded e b = true) : isEncoded e (a ++ b) = true :=
  (isEncoded_iff h37 _).2 (many_append ((isEncoded_iff h37 a).1 ha) ((isEncoded_iff h37 b).1 hb))

/-- The bytes of a string that `isEncoded` accepts. -/
theorem isEncoded_bytes {e bs : Bytes} (h : isEncoded e bs = true) :
    ∀ b ∈ bs, uriClass e b = true := by
  have hex : ∀ b : Byte, b.isHex = true → b.isUnreserved = true := by decide
  fun_induction isEncoded e bs with
  | case1 => simp
  | case2 high low rest ih =>
    simp only [Bool.and_eq_true] at h
    intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl | hb
    · rfl
    · simp [uriClass, uriByte, hex _ h.1.1]
    · simp [uriClass, uriByte, hex _ h.1.2]
    · exact ih h.2 b hb
  | case3 bs hbs => cases h
  | case4 c bs hc ih =>
    simp only [Bool.and_eq_true] at h
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · simp only [uriClass, Bool.or_eq_true]; exact .inr h.1
    · exact ih h.2 b hb

/-- A string without percent signs is accepted if its bytes are. -/
theorem isEncoded_of_all {e bs : Bytes} (h37 : uriByte e 37 = false)
    (h : ∀ b ∈ bs, uriByte e b = true) : isEncoded e bs = true := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := h b (by simp)
    have : b ≠ 37 := by rintro rfl; rw [h37] at hb; cases hb
    rw [isEncoded.eq_def]
    simp only [this, ↓reduceIte, Bool.and_eq_true]
    exact ⟨hb, ih fun c hc => h c (by simp [hc])⟩

/-- A rule of single bytes and percent-encodings is a step of `isEncoded`. -/
theorem unit_iff {r r' : Rule} {extra : Bytes} (split : ∀ bs, r bs ↔ pctEncoded bs ∨ r' bs)
    (single : Single r') (h : ∀ b, r' [b] ↔ uriByte extra b = true) (bs : Bytes) :
    r bs ↔ unit extra bs := by
  rw [split, unit, byte_iff single h]

theorem regNameUnit (bs : Bytes) : (unreserved ||| pctEncoded ||| subDelims) bs ↔ unit [] bs :=
  unit_iff (r' := unreserved ||| subDelims) (fun bs => by simp only [alt_apply]; grind)
    (by unfold unreserved subDelims ALPHA DIGIT; single)
    (by unfold unreserved subDelims ALPHA DIGIT
        simp only [alt_apply, range_single, text_single]; decide) bs

theorem userinfoUnit (bs : Bytes) :
    (unreserved ||| pctEncoded ||| subDelims ||| ":") bs ↔ unit (ascii ":") bs :=
  unit_iff (r' := unreserved ||| subDelims ||| ":") (fun bs => by simp only [alt_apply]; grind)
    (by unfold unreserved subDelims ALPHA DIGIT; single)
    (by unfold unreserved subDelims ALPHA DIGIT
        simp only [alt_apply, range_single, text_single]; decide) bs

theorem pchar_iff (bs : Bytes) : pchar bs ↔ unit (ascii ":@") bs :=
  unit_iff (r' := unreserved ||| subDelims ||| ":" ||| "@")
    (fun bs => by simp only [pchar, alt_apply]; grind)
    (by unfold unreserved subDelims ALPHA DIGIT; single)
    (by unfold unreserved subDelims ALPHA DIGIT
        simp only [alt_apply, range_single, text_single]; decide) bs

theorem queryUnit (bs : Bytes) : (pchar ||| "/" ||| "?") bs ↔ unit (ascii ":@/?") bs :=
  unit_iff (r' := unreserved ||| subDelims ||| ":" ||| "@" ||| "/" ||| "?")
    (fun bs => by simp only [pchar, alt_apply]; grind)
    (by unfold unreserved subDelims ALPHA DIGIT; single)
    (by unfold unreserved subDelims ALPHA DIGIT
        simp only [alt_apply, range_single, text_single]; decide) bs

/-! ## Names, user information, queries, schemes, ports -/

theorem regName_iff (bs : Bytes) : regName bs ↔ isEncoded [] bs = true :=
  (many_congr regNameUnit bs).trans (isEncoded_iff (by decide) bs).symm

theorem userinfo_iff (bs : Bytes) : userinfo bs ↔ isEncoded (ascii ":") bs = true :=
  (many_congr userinfoUnit bs).trans (isEncoded_iff (by decide) bs).symm

theorem segment_iff (bs : Bytes) : segment bs ↔ isEncoded (ascii ":@") bs = true :=
  (many_congr pchar_iff bs).trans (isEncoded_iff (by decide) bs).symm

theorem query_iff (bs : Bytes) : query bs ↔ isEncoded (ascii ":@/?") bs = true :=
  (many_congr queryUnit bs).trans (isEncoded_iff (by decide) bs).symm

theorem port_iff (bs : Bytes) : port bs ↔ bs.all Byte.isDigit = true := digits_iff bs

theorem scheme_iff (bs : Bytes) : scheme bs ↔ Wandler.isScheme bs = true := by
  have hrest : ∀ bs, (ALPHA ||| DIGIT ||| "+" ||| "-" ||| ".") bs ↔
      ∃ b, bs = [b] ∧ Byte.isScheme b = true :=
    byte_iff (by unfold ALPHA DIGIT; single)
      (by unfold ALPHA DIGIT; simp only [alt_apply, range_single, text_single]; decide)
  unfold scheme
  simp only [cat_apply, alpha_iff, many_byte hrest]
  constructor
  · rintro ⟨_, rest, rfl, ⟨b, rfl, hb⟩, hrest⟩
    simp [Wandler.isScheme, hb, hrest]
  · intro h
    cases bs with
    | nil => cases h
    | cons b rest =>
      simp only [Wandler.isScheme, Bool.and_eq_true] at h
      exact ⟨[b], rest, rfl, ⟨b, rfl, h.1⟩, h.2⟩

theorem isScheme_bytes {bs : Bytes} (h : Wandler.isScheme bs = true) :
    ∀ b ∈ bs, uriByte [] b = true := by
  have alpha : ∀ b : Byte, b.isAlpha = true → uriByte [] b = true := by decide
  have rest : ∀ b : Byte, b.isScheme = true → uriByte [] b = true := by decide
  cases bs with
  | nil => cases h
  | cons c bs =>
    simp only [Wandler.isScheme, Bool.and_eq_true, List.all_eq_true] at h
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact alpha _ h.1
    · exact rest _ (h.2 b hb)

/-! ## Hosts -/

theorem ipv4address_unreserved : Within ipv4address Byte.isUnreserved := by
  unfold ipv4address decOctet DIGIT
  within

theorem ipLiteral_open {bs : Bytes} (h : ipLiteral bs) : (91 : Byte) ∈ bs := by
  unfold ipLiteral at h
  simp only [cat_apply, text_open] at h
  obtain ⟨_, _, rfl, ⟨_, _, rfl, rfl, _⟩, _⟩ := h
  simp

theorem not_open_of_class {e : Bytes} (he : uriClass e 91 = false) {bs : Bytes}
    (h : ∀ b ∈ bs, uriClass e b = true) : (91 : Byte) ∉ bs :=
  fun hm => by rw [h 91 hm] at he; cases he

/-- A host that is not in brackets is a string that `isEncoded []` accepts. -/
theorem host_iff (bs : Bytes) : (host bs ∧ (91 : Byte) ∉ bs) ↔ isEncoded [] bs = true := by
  rw [show host bs ↔ (ipLiteral bs ∨ ipv4address bs) ∨ regName bs from Iff.rfl]
  constructor
  · rintro ⟨(h | h) | h, hno⟩
    · exact absurd (ipLiteral_open h) hno
    · exact isEncoded_of_all (by decide) fun b hb => by
        simp [uriByte, ipv4address_unreserved bs h b hb]
    · exact (regName_iff bs).1 h
  · intro h
    exact ⟨.inr ((regName_iff bs).2 h), not_open_of_class (by decide) (isEncoded_bytes h)⟩

theorem hostPort_iff (bs : Bytes) :
    ((host ++ opt (":" ++ port)) bs ∧ (91 : Byte) ∉ bs) ↔ isHostPort bs = true := by
  have colon : ∀ {h : Bytes}, isEncoded [] h = true → (58 : Byte) ∉ h := fun hh hm => by
    have := isEncoded_bytes hh 58 hm
    revert this; decide
  have digit : ∀ {p : Bytes}, p.all Byte.isDigit = true → (91 : Byte) ∉ p := fun hp hm => by
    have := List.all_eq_true.1 hp 91 hm
    revert this; decide
  constructor
  · rintro ⟨⟨h, rest, rfl, hh, hrest⟩, hno⟩
    have hE : isEncoded [] h = true := (host_iff h).1 ⟨hh, fun hm => hno (List.mem_append_left _ hm)⟩
    rcases hrest with rfl | ⟨c, p, rfl, hc, hp⟩
    · rw [List.append_nil, isHostPort, cutByte_eq_none.2 (colon hE)]
      exact hE
    · rw [(text_colon c).1 hc, isHostPort, List.singleton_append, cutByte_append (colon hE)]
      simp [hE, (port_iff p).1 hp]
  · intro h
    unfold isHostPort at h
    cases hc : cutByte 58 bs with
    | none =>
      rw [hc] at h
      obtain ⟨hh, hno⟩ := (host_iff bs).2 h
      exact ⟨⟨bs, [], by simp, hh, .inl rfl⟩, hno⟩
    | some x =>
      obtain ⟨h', p⟩ := x
      rw [hc] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
      obtain ⟨hh, hno⟩ := (host_iff h').2 h.1
      refine ⟨⟨h', 58 :: p, rfl, hh, .inr ⟨[58], p, rfl, (text_colon _).2 rfl, (port_iff p).2 h.2⟩⟩, ?_⟩
      simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨hno, by decide, digit h.2⟩

theorem isHostPort_bytes {bs : Bytes} (h : isHostPort bs = true) :
    ∀ b ∈ bs, uriClass (ascii ":") b = true := by
  have wider : ∀ b : Byte, uriClass [] b = true → uriClass (ascii ":") b = true := by decide
  have digit : ∀ b : Byte, b.isDigit = true → uriClass (ascii ":") b = true := by decide
  unfold isHostPort at h
  cases hc : cutByte 58 bs with
  | none =>
    rw [hc] at h
    exact fun b hb => wider b (isEncoded_bytes h b hb)
  | some x =>
    obtain ⟨h', p⟩ := x
    rw [hc] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
    intro b hb
    simp only [List.mem_append, List.mem_cons] at hb
    rcases hb with hb | rfl | hb
    · exact wider b (isEncoded_bytes h.1 b hb)
    · rfl
    · exact digit b (List.all_eq_true.1 h.2 b hb)

theorem authority_iff (bs : Bytes) :
    (authority bs ∧ (91 : Byte) ∉ bs) ↔ isAuthority bs = true := by
  have noAt : ∀ {e bs : Bytes}, uriClass e 64 = false → (∀ b ∈ bs, uriClass e b = true) →
      (64 : Byte) ∉ bs := fun he h hm => by rw [h 64 hm] at he; cases he
  unfold authority
  rw [cat_assoc]
  constructor
  · rintro ⟨⟨u, hp, rfl, hu, hhp⟩, hno⟩
    have hHP : isHostPort hp = true := (hostPort_iff hp).1 ⟨hhp, fun hm => hno (List.mem_append_right _ hm)⟩
    have h64 : (64 : Byte) ∉ hp := noAt (by decide) (isHostPort_bytes hHP)
    rcases hu with rfl | ⟨ui, a, rfl, hui, ha⟩
    · rw [List.nil_append, isAuthority, cutByte_eq_none.2 h64]
      exact hHP
    · have hE := (userinfo_iff ui).1 hui
      rw [(text_at a).1 ha, isAuthority, List.append_assoc, List.singleton_append,
        cutByte_append (noAt (by decide) (isEncoded_bytes hE))]
      simp [hE, hHP]
  · intro h
    unfold isAuthority at h
    cases hc : cutByte 64 bs with
    | none =>
      rw [hc] at h
      obtain ⟨hhp, hno⟩ := (hostPort_iff bs).2 h
      exact ⟨⟨[], bs, rfl, .inl rfl, hhp⟩, hno⟩
    | some x =>
      obtain ⟨ui, hp⟩ := x
      rw [hc] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
      obtain ⟨hhp, hno⟩ := (hostPort_iff hp).2 h.2
      refine ⟨⟨ui ++ [64], hp, by simp, .inr ⟨ui, [64], rfl, (userinfo_iff ui).2 h.1,
        (text_at _).2 rfl⟩, hhp⟩, ?_⟩
      simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨not_open_of_class (by decide) (isEncoded_bytes h.1), by decide, hno⟩

theorem isAuthority_bytes {bs : Bytes} (h : isAuthority bs = true) :
    ∀ b ∈ bs, uriClass (ascii ":@") b = true := by
  have wider : ∀ b : Byte, uriClass (ascii ":") b = true → uriClass (ascii ":@") b = true := by
    decide
  unfold isAuthority at h
  cases hc : cutByte 64 bs with
  | none =>
    rw [hc] at h
    exact fun b hb => wider b (isHostPort_bytes h b hb)
  | some x =>
    obtain ⟨ui, hp⟩ := x
    rw [hc] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
    intro b hb
    simp only [List.mem_append, List.mem_cons] at hb
    rcases hb with hb | rfl | hb
    · exact wider b (isEncoded_bytes h.1 b hb)
    · rfl
    · exact wider b (isHostPort_bytes h.2 b hb)

/-! ## Paths -/

theorem isEncoded_cons {e : Bytes} {b : Byte} (hb : uriByte e b = true)
    (h37 : uriByte e 37 = false) (bs : Bytes) : isEncoded e (b :: bs) = isEncoded e bs := by
  have : b ≠ 37 := by rintro rfl; rw [h37] at hb; cases hb
  rw [isEncoded.eq_def]
  simp only [this, ↓reduceIte]
  rw [show (b.isUnreserved || b.isSubDelim || e.contains b) = true from hb, Bool.true_and]

/-- A step of a path that is not a slash is a step of a segment. -/
theorem unit_not_slash {part : Bytes} (h : unit (ascii ":@/") part) (hs : part ≠ [47]) :
    unit (ascii ":@") part := by
  have all : ∀ b : Byte, uriByte (ascii ":@/") b = true → b ≠ 47 → uriByte (ascii ":@") b = true := by
    decide
  rcases h with h | ⟨b, rfl, hb⟩
  · exact .inl h
  · exact .inr ⟨b, rfl, all b hb fun e => hs (by rw [e])⟩

theorem unit_ne_nil {e part : Bytes} (h : unit e part) : part ≠ [] := by
  rcases h with h | ⟨b, rfl, -⟩
  · obtain ⟨_, _, rfl, -⟩ := (pctEncoded_iff _).1 h
    simp
  · simp

theorem slashSegment {seg : Bytes} (h : isEncoded (ascii ":@") seg = true) :
    (("/" : Rule) ++ segment) ([47] ++ seg) :=
  ⟨[47], seg, rfl, (text_slash _).2 rfl, (segment_iff seg).2 h⟩

theorem pathAbempty_iff (bs : Bytes) :
    pathAbempty bs ↔
      isEncoded (ascii ":@/") bs = true ∧ (bs = [] ∨ bs.head? = some 47) := by
  constructor
  · intro h
    refine many_induction
      (P := fun bs => isEncoded (ascii ":@/") bs = true ∧ (bs = [] ∨ bs.head? = some 47))
      ⟨rfl, .inl rfl⟩ ?_ h
    rintro part rest ⟨s, seg, rfl, hs, hseg⟩ - ⟨ih, -⟩
    rw [(text_slash s).1 hs]
    have hE : isEncoded (ascii ":@/") seg = true :=
      isEncoded_mono (by decide) (by decide) ((segment_iff seg).1 hseg)
    refine ⟨?_, .inr rfl⟩
    rw [List.append_assoc, List.singleton_append, isEncoded_cons (by decide) (by decide)]
    exact isEncoded_append (by decide) hE ih
  · rintro ⟨h, hhead⟩
    have claim : ∀ {rest : Bytes}, many (unit (ascii ":@/")) rest →
        ∀ seg : Bytes, isEncoded (ascii ":@") seg = true →
          many (("/" : Rule) ++ segment) ([47] ++ seg ++ rest) := by
      intro rest hrest
      refine many_induction (P := fun rest => ∀ seg : Bytes,
        isEncoded (ascii ":@") seg = true →
          many (("/" : Rule) ++ segment) ([47] ++ seg ++ rest)) ?_ ?_ hrest
      · intro seg hseg
        rw [List.append_nil]
        exact many_single (slashSegment hseg)
      · intro part rest hpart _ ih seg hseg
        by_cases hslash : part = [47]
        · subst hslash
          have := many_cons (slashSegment hseg) (ih [] rfl)
          simpa using this
        · have hp : isEncoded (ascii ":@") part = true :=
            (isEncoded_iff (by decide) part).2 (many_single (unit_not_slash hpart hslash))
          have := ih (seg ++ part) (isEncoded_append (by decide) hseg hp)
          simpa [List.append_assoc] using this
    cases bs with
    | nil => exact many_nil _
    | cons b rest =>
      rcases hhead with h0 | h0
      · cases h0
      · simp only [List.head?_cons, Option.some.injEq] at h0
        subst h0
        rw [isEncoded_cons (by decide) (by decide)] at h
        have := claim ((isEncoded_iff (by decide) rest).1 h) [] rfl
        exact (by simpa using this : many (("/" : Rule) ++ segment) (47 :: rest))

theorem absolutePath_iff (bs : Bytes) :
    Rfc9110.absolutePath bs ↔ isEncoded (ascii ":@/") bs = true ∧ bs.head? = some 47 := by
  have hne : ¬ (("/" : Rule) ++ segment) [] := by
    rintro ⟨x, y, h, hx, -⟩
    rw [(text_slash x).1 hx] at h
    cases h
  unfold Rfc9110.absolutePath
  rw [many1_iff_many hne, show many (("/" : Rule) ++ segment) bs ↔ _ from pathAbempty_iff bs]
  cases bs <;> simp

theorem segmentNz_iff (bs : Bytes) :
    segmentNz bs ↔ isEncoded (ascii ":@") bs = true ∧ bs ≠ [] := by
  have hne : ¬ pchar [] := fun h => unit_ne_nil ((pchar_iff _).1 h) rfl
  unfold segmentNz
  rw [many1_iff_many hne, show many pchar bs ↔ _ from segment_iff bs]

theorem segment_head {seg : Bytes} (h : isEncoded (ascii ":@") seg = true) :
    seg.head? ≠ some 47 := by
  cases seg with
  | nil => simp
  | cons b seg =>
    have := isEncoded_bytes h b (by simp)
    simp only [List.head?_cons, ne_eq, Option.some.injEq]
    rintro rfl
    revert this; decide

/-- A path is a segment, then segments that each start with a slash. -/
theorem path_split {bs : Bytes} (h : isEncoded (ascii ":@/") bs = true) :
    ∃ seg tail, bs = seg ++ tail ∧ isEncoded (ascii ":@") seg = true ∧ pathAbempty tail ∧
      (bs.head? ≠ some 47 → bs ≠ [] → seg ≠ []) := by
  refine many_induction (P := fun bs => ∃ seg tail, bs = seg ++ tail ∧
    isEncoded (ascii ":@") seg = true ∧ pathAbempty tail ∧
      (bs.head? ≠ some 47 → bs ≠ [] → seg ≠ [])) ⟨[], [], rfl, rfl, many_nil _, by simp⟩ ?_
    ((isEncoded_iff (by decide) bs).1 h)
  rintro part rest hpart - ⟨seg, tail, rfl, hseg, htail, -⟩
  by_cases hslash : part = [47]
  · subst hslash
    refine ⟨[], [47] ++ seg ++ tail, by simp, rfl, many_cons (slashSegment hseg) htail, ?_⟩
    simp
  · have hp : isEncoded (ascii ":@") part = true :=
      (isEncoded_iff (by decide) part).2 (many_single (unit_not_slash hpart hslash))
    refine ⟨part ++ seg, tail, by simp, isEncoded_append (by decide) hp hseg, htail, ?_⟩
    intro _ _
    simp [unit_ne_nil hpart]

theorem pathEmpty_iff (bs : Bytes) : pathEmpty bs ↔ bs = [] := by
  constructor
  · rintro ⟨parts, rfl, -, hmax, -⟩
    have := hmax 0 rfl
    match parts, this with
    | [], _ => rfl
  · rintro rfl
    exact ⟨[], rfl, Nat.le_refl _, by simp, by simp⟩

/-- The paths of a `hier-part` without an authority are the paths that do not start with two
slashes. -/
theorem pathOther_iff (bs : Bytes) :
    (pathAbsolute bs ∨ pathRootless bs ∨ pathEmpty bs) ↔
      isEncoded (ascii ":@/") bs = true ∧ ¬ [47, 47] <+: bs := by
  have wide : ∀ {seg : Bytes}, isEncoded (ascii ":@") seg = true →
      isEncoded (ascii ":@/") seg = true := isEncoded_mono (by decide) (by decide)
  have rootless : ∀ {nz ab : Bytes}, segmentNz nz → pathAbempty ab →
      isEncoded (ascii ":@/") (nz ++ ab) = true ∧ (nz ++ ab).head? ≠ some 47 ∧ nz ++ ab ≠ [] := by
    intro nz ab hnz hab
    obtain ⟨hE, hne⟩ := (segmentNz_iff nz).1 hnz
    refine ⟨isEncoded_append (by decide) (wide hE) ((pathAbempty_iff ab).1 hab).1, ?_, by simp [hne]⟩
    cases nz with
    | nil => exact absurd rfl hne
    | cons b nz => simpa using segment_head hE
  constructor
  · rintro (h | h | h)
    · obtain ⟨s, o, rfl, hs, ho⟩ := h
      rw [(text_slash s).1 hs]
      rcases ho with rfl | ⟨nz, ab, rfl, hnz, hab⟩
      · exact ⟨by decide, by decide⟩
      · obtain ⟨hE, hhead, hne⟩ := rootless hnz hab
        refine ⟨by rw [List.singleton_append, isEncoded_cons (by decide) (by decide)]; exact hE, ?_⟩
        rintro ⟨t, ht⟩
        cases hx : nz ++ ab with
        | nil => exact hne hx
        | cons b x =>
          rw [hx] at ht hhead
          simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at ht
          exact hhead (by rw [← ht.1]; rfl)
    · obtain ⟨nz, ab, rfl, hnz, hab⟩ := h
      obtain ⟨hE, hhead, hne⟩ := rootless hnz hab
      refine ⟨hE, ?_⟩
      rintro ⟨t, ht⟩
      rw [← ht] at hhead
      exact hhead rfl
    · rw [(pathEmpty_iff bs).1 h]
      exact ⟨rfl, by decide⟩
  · rintro ⟨h, hpre⟩
    cases bs with
    | nil => exact .inr (.inr ((pathEmpty_iff _).2 rfl))
    | cons b rest =>
      by_cases hb : b = 47
      · subst hb
        rw [isEncoded_cons (by decide) (by decide)] at h
        obtain ⟨seg, tail, rfl, hseg, htail, hnz⟩ := path_split h
        refine .inl ⟨[47], seg ++ tail, rfl, (text_slash _).2 rfl, ?_⟩
        by_cases hrest : seg ++ tail = []
        · exact .inl hrest
        · refine .inr ⟨seg, tail, rfl, (segmentNz_iff seg).2 ⟨hseg, hnz ?_ hrest⟩, htail⟩
          intro hhead
          apply hpre
          cases hx : seg ++ tail with
          | nil => exact absurd hx hrest
          | cons c x =>
            rw [hx] at hhead
            simp only [List.head?_cons, Option.some.injEq] at hhead
            exact ⟨x, by rw [hhead]; rfl⟩
      · obtain ⟨seg, tail, e, hseg, htail, hnz⟩ := path_split h
        rw [e]
        exact .inr (.inl ⟨seg, tail, rfl, (segmentNz_iff seg).2
          ⟨hseg, hnz (by simpa using hb) (by simp)⟩, htail⟩)

/-! ## Absolute URIs -/

theorem isHierPart_slashes (rest : Bytes) :
    isHierPart (47 :: 47 :: rest) = match cutByte 47 rest with
      | none => isAuthority rest
      | some (authority, path) => isAuthority authority && isEncoded (ascii ":@/") path := by
  rfl

theorem isHierPart_other {bs : Bytes} (h : ¬ [47, 47] <+: bs) :
    isHierPart bs = isEncoded (ascii ":@/") bs := by
  unfold isHierPart
  split
  · exact absurd ⟨_, rfl⟩ h
  · rfl

theorem slashes_iff (rest : Bytes) :
    ((("//" : Rule) ++ authority ++ pathAbempty) (47 :: 47 :: rest) ∧ (91 : Byte) ∉ rest) ↔
      isHierPart (47 :: 47 :: rest) = true := by
  have noSlash : ∀ {a : Bytes}, isAuthority a = true → (47 : Byte) ∉ a := fun ha hm => by
    have := isAuthority_bytes ha 47 hm
    revert this; decide
  rw [isHierPart_slashes]
  constructor
  · rintro ⟨⟨sa, p, e, ⟨s, a, rfl, hs, ha⟩, hp⟩, hno⟩
    rw [(text_slashes s).1 hs] at e
    obtain rfl : rest = a ++ p := by simpa using e
    have hA : isAuthority a = true :=
      (authority_iff a).1 ⟨ha, fun hm => hno (List.mem_append_left _ hm)⟩
    obtain ⟨hE, hhead⟩ := (pathAbempty_iff p).1 hp
    cases p with
    | nil =>
      rw [List.append_nil, cutByte_eq_none.2 (noSlash hA)]
      exact hA
    | cons c p =>
      rcases hhead with h0 | h0
      · cases h0
      · simp only [List.head?_cons, Option.some.injEq] at h0
        subst h0
        rw [isEncoded_cons (by decide) (by decide)] at hE
        rw [cutByte_append (noSlash hA)]
        simp [hA, hE]
  · intro h
    cases hc : cutByte 47 rest with
    | none =>
      rw [hc] at h
      obtain ⟨ha, hno⟩ := (authority_iff rest).2 h
      exact ⟨⟨[47, 47] ++ rest, [], by simp, ⟨[47, 47], rest, rfl, (text_slashes _).2 rfl, ha⟩,
        many_nil _⟩, hno⟩
    | some x =>
      obtain ⟨a, path⟩ := x
      rw [hc] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
      obtain ⟨ha, hno⟩ := (authority_iff a).2 h.1
      refine ⟨⟨[47, 47] ++ a, 47 :: path, by simp,
        ⟨[47, 47], a, rfl, (text_slashes _).2 rfl, ha⟩, (pathAbempty_iff _).2 ⟨?_, .inr rfl⟩⟩, ?_⟩
      · rw [isEncoded_cons (by decide) (by decide)]
        exact h.2
      · simp only [List.mem_append, List.mem_cons, not_or]
        exact ⟨hno, by decide, not_open_of_class (by decide) (isEncoded_bytes h.2)⟩

theorem hierPart_iff (bs : Bytes) :
    (hierPart bs ∧ (91 : Byte) ∉ bs) ↔ isHierPart bs = true := by
  rw [show hierPart bs ↔ ((((("//" : Rule) ++ authority ++ pathAbempty) bs ∨ pathAbsolute bs) ∨
    pathRootless bs) ∨ pathEmpty bs) from Iff.rfl]
  constructor
  · rintro ⟨((h | h) | h) | h, hno⟩
    · obtain ⟨sa, p, rfl, ⟨s, a, rfl, hs, -⟩, -⟩ := id h
      rw [(text_slashes s).1 hs] at h hno ⊢
      exact (slashes_iff (a ++ p)).1 ⟨by simpa using h, fun hm => hno (by
        rw [List.append_assoc]; exact List.mem_append_right _ hm)⟩
    all_goals
      obtain ⟨hE, hpre⟩ := (pathOther_iff bs).1 (by simp [h])
      rw [isHierPart_other hpre]
      exact hE
  · intro h
    by_cases hpre : [47, 47] <+: bs
    · obtain ⟨rest, rfl⟩ := hpre
      obtain ⟨hh, hno⟩ := (slashes_iff rest).2 h
      exact ⟨.inl (.inl (.inl hh)), by simpa using hno⟩
    · rw [isHierPart_other hpre] at h
      refine ⟨?_, not_open_of_class (by decide) (isEncoded_bytes h)⟩
      rcases (pathOther_iff bs).2 ⟨h, hpre⟩ with h | h | h
      · exact .inl (.inl (.inr h))
      · exact .inl (.inr h)
      · exact .inr h

theorem isHierPart_bytes {bs : Bytes} (h : isHierPart bs = true) :
    ∀ b ∈ bs, uriClass (ascii ":@/") b = true := by
  have wider : ∀ b : Byte, uriClass (ascii ":@") b = true → uriClass (ascii ":@/") b = true := by
    decide
  by_cases hpre : [47, 47] <+: bs
  · obtain ⟨rest, rfl⟩ := hpre
    rw [show [47, 47] ++ rest = 47 :: 47 :: rest from rfl, isHierPart_slashes] at h
    have hrest : ∀ b ∈ rest, uriClass (ascii ":@/") b = true := by
      cases hc : cutByte 47 rest with
      | none =>
        rw [hc] at h
        exact fun b hb => wider b (isAuthority_bytes h b hb)
      | some x =>
        obtain ⟨a, path⟩ := x
        rw [hc] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
        intro b hb
        simp only [List.mem_append, List.mem_cons] at hb
        rcases hb with hb | rfl | hb
        · exact wider b (isAuthority_bytes h.1 b hb)
        · rfl
        · exact isEncoded_bytes h.2 b hb
    intro b hb
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · rfl
    · rfl
    · exact hrest b hb
  · rw [isHierPart_other hpre] at h
    exact isEncoded_bytes h

theorem absoluteURI_iff (bs : Bytes) :
    (absoluteURI bs ∧ (91 : Byte) ∉ bs) ↔ isAbsoluteURI bs = true := by
  have noColon : ∀ {s : Bytes}, Wandler.isScheme s = true → (58 : Byte) ∉ s := fun hs hm => by
    have := isScheme_bytes hs 58 hm
    revert this; decide
  have noQuestion : ∀ {h : Bytes}, isHierPart h = true → (63 : Byte) ∉ h := fun hh hm => by
    have := isHierPart_bytes hh 63 hm
    revert this; decide
  constructor
  · rintro ⟨⟨shc, q, rfl, ⟨sc, hier, rfl, ⟨s, c, rfl, hs, hc⟩, hh⟩, hq⟩, hno⟩
    rw [(text_colon c).1 hc] at hno ⊢
    have hS := (scheme_iff s).1 hs
    have hH : isHierPart hier = true :=
      (hierPart_iff hier).1
        ⟨hh, fun hm => hno (List.mem_append_left _ (List.mem_append_right _ hm))⟩
    rcases hq with rfl | ⟨qm, qq, rfl, hqm, hqq⟩
    · rw [List.append_nil, isAbsoluteURI, List.append_assoc, List.singleton_append,
        cutByte_append (noColon hS)]
      simp only [cutByte_eq_none.2 (noQuestion hH), hS, hH, Bool.and_self]
    · rw [(text_question qm).1 hqm, isAbsoluteURI,
        show s ++ [58] ++ hier ++ ([63] ++ qq) = s ++ 58 :: (hier ++ 63 :: qq) by simp,
        cutByte_append (noColon hS)]
      simp only [cutByte_append (noQuestion hH), hS, hH, (query_iff qq).1 hqq, Bool.and_self]
  · intro h
    unfold isAbsoluteURI at h
    cases hc : cutByte 58 bs with
    | none => rw [hc] at h; cases h
    | some x =>
      obtain ⟨s, rest⟩ := x
      rw [hc] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
      obtain ⟨hS, h⟩ := h
      have hs91 : (91 : Byte) ∉ s := fun hm => by
        have := isScheme_bytes hS 91 hm
        revert this; decide
      cases hq : cutByte 63 rest with
      | none =>
        rw [hq] at h
        obtain ⟨hh, hno⟩ := (hierPart_iff rest).2 h
        refine ⟨⟨s ++ [58] ++ rest, [], by simp, ⟨s ++ [58], rest, rfl,
          ⟨s, [58], rfl, (scheme_iff s).2 hS, (text_colon _).2 rfl⟩, hh⟩, .inl rfl⟩, ?_⟩
        simp only [List.mem_append, List.mem_cons, not_or]
        exact ⟨hs91, by decide, hno⟩
      | some y =>
        obtain ⟨hier, qq⟩ := y
        rw [hq] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hq
        obtain ⟨hh, hno⟩ := (hierPart_iff hier).2 h.1
        refine ⟨⟨s ++ [58] ++ hier, 63 :: qq, by simp, ⟨s ++ [58], hier, rfl,
          ⟨s, [58], rfl, (scheme_iff s).2 hS, (text_colon _).2 rfl⟩, hh⟩,
          .inr ⟨[63], qq, rfl, (text_question _).2 rfl, (query_iff qq).2 h.2⟩⟩, ?_⟩
        simp only [List.mem_append, List.mem_cons, not_or]
        exact ⟨hs91, by decide, hno, by decide, not_open_of_class (by decide) (isEncoded_bytes h.2)⟩

theorem isAbsoluteURI_bytes {bs : Bytes} (h : isAbsoluteURI bs = true) :
    ∀ b ∈ bs, uriClass (ascii ":@/?") b = true := by
  have scheme : ∀ b : Byte, uriByte [] b = true → uriClass (ascii ":@/?") b = true := by decide
  have wider : ∀ b : Byte, uriClass (ascii ":@/") b = true → uriClass (ascii ":@/?") b = true := by
    decide
  unfold isAbsoluteURI at h
  cases hc : cutByte 58 bs with
  | none => rw [hc] at h; cases h
  | some x =>
    obtain ⟨s, rest⟩ := x
    rw [hc] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
    obtain ⟨hS, h⟩ := h
    have hrest : ∀ b ∈ rest, uriClass (ascii ":@/?") b = true := by
      cases hq : cutByte 63 rest with
      | none =>
        rw [hq] at h
        exact fun b hb => wider b (isHierPart_bytes h b hb)
      | some y =>
        obtain ⟨hier, qq⟩ := y
        rw [hq] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hq
        intro b hb
        simp only [List.mem_append, List.mem_cons] at hb
        rcases hb with hb | rfl | hb
        · exact wider b (isHierPart_bytes h.1 b hb)
        · rfl
        · exact isEncoded_bytes h.2 b hb
    intro b hb
    simp only [List.mem_append, List.mem_cons] at hb
    rcases hb with hb | rfl | hb
    · exact scheme b (isScheme_bytes hS b hb)
    · rfl
    · exact hrest b hb

/-! ## Origin form -/

theorem isOriginForm_iff (bs : Bytes) :
    isOriginForm bs = true ↔
      Rfc9110.absolutePath bs ∨
        ∃ path q, bs = path ++ [63] ++ q ∧ Rfc9110.absolutePath path ∧ query q := by
  have noQuestion : ∀ {p : Bytes}, isEncoded (ascii ":@/") p = true → (63 : Byte) ∉ p :=
    fun hp hm => by
      have := isEncoded_bytes hp 63 hm
      revert this; decide
  constructor
  · intro h
    unfold isOriginForm at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hhead, h⟩ := h
    cases hc : cutByte 63 bs with
    | none =>
      rw [hc] at h
      exact .inl ((absolutePath_iff bs).2 ⟨h, hhead⟩)
    | some x =>
      obtain ⟨path, q⟩ := x
      rw [hc] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
      refine .inr ⟨path, q, by simp, (absolutePath_iff path).2 ⟨h.1, ?_⟩, (query_iff q).2 h.2⟩
      cases path with
      | nil => simp at hhead
      | cons b path => simpa using hhead
  · rintro (h | ⟨path, q, rfl, hpath, hq⟩)
    · obtain ⟨hE, hhead⟩ := (absolutePath_iff bs).1 h
      unfold isOriginForm
      rw [cutByte_eq_none.2 (noQuestion hE)]
      simp [hhead, hE]
    · obtain ⟨hE, hhead⟩ := (absolutePath_iff path).1 hpath
      unfold isOriginForm
      rw [show path ++ [63] ++ q = path ++ 63 :: q by simp, cutByte_append (noQuestion hE)]
      cases path with
      | nil => simp at hhead
      | cons b path =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        simp only [List.cons_append, List.head?_cons, decide_true, Bool.true_and,
          (query_iff q).1 hq, Bool.and_true]
        exact hE

theorem isOriginForm_bytes {bs : Bytes} (h : isOriginForm bs = true) :
    ∀ b ∈ bs, uriClass (ascii ":@/?") b = true := by
  have wider : ∀ b : Byte, uriClass (ascii ":@/") b = true → uriClass (ascii ":@/?") b = true := by
    decide
  unfold isOriginForm at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  cases hc : cutByte 63 bs with
  | none =>
    rw [hc] at h
    exact fun b hb => wider b (isEncoded_bytes h b hb)
  | some x =>
    obtain ⟨path, q⟩ := x
    rw [hc] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
    intro b hb
    simp only [List.mem_append, List.mem_cons] at hb
    rcases hb with hb | rfl | hb
    · exact wider b (isEncoded_bytes h.1 b hb)
    · rfl
    · exact isEncoded_bytes h.2 b hb

end Rfc3986

/-! ## What the request parser asks -/

open Rfc3986 Rfc9112

/-- `isHostPort` decides the values of `Host` without brackets. -/
theorem isHostPort_iff (value : Bytes) :
    isHostPort value = true ↔ Rfc9110.host value ∧ (91 : Byte) ∉ value :=
  (hostPort_iff value).symm

/-- `isTarget` decides the targets without brackets, for a method that is not `CONNECT`. -/
theorem isTarget_iff {method target : Bytes} (hm : method ≠ ascii "CONNECT") :
    isTarget method target = true ↔
      (∃ tree, IsTarget method target tree) ∧ (91 : Byte) ∉ target := by
  have narrow : ∀ {bs : Bytes}, (∀ b ∈ bs, uriClass (ascii ":@/?") b = true) → (91 : Byte) ∉ bs :=
    not_open_of_class (by decide)
  constructor
  · intro h
    unfold isTarget at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (⟨rfl, rfl⟩ | h) | h
    · exact ⟨⟨_, .asterisk rfl⟩, by decide⟩
    · refine ⟨?_, narrow (isOriginForm_bytes h)⟩
      rcases (isOriginForm_iff target).1 h with hp | ⟨path, q, rfl, hp, hq⟩
      · exact ⟨_, .origin hm hp⟩
      · exact ⟨_, .originQuery hm hp hq⟩
    · exact ⟨⟨_, .absolute hm ((absoluteURI_iff target).2 h).1⟩, ((absoluteURI_iff target).2 h).2⟩
  · rintro ⟨⟨tree, h⟩, hno⟩
    unfold isTarget
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    cases h with
    | origin _ hp => exact .inl (.inr ((isOriginForm_iff _).2 (.inl hp)))
    | originQuery _ hp hq =>
      exact .inl (.inr ((isOriginForm_iff _).2 (.inr ⟨_, _, rfl, hp, hq⟩)))
    | absolute _ hu => exact .inr ((absoluteURI_iff _).1 ⟨hu, hno⟩)
    | authority hc _ _ => exact absurd hc hm
    | asterisk ho => exact .inl (.inl ⟨ho, rfl⟩)

/-- The bytes of a target that `isTarget` accepts. -/
theorem isTarget_bytes {method target : Bytes} (h : isTarget method target = true) :
    ∀ b ∈ target, uriClass (ascii ":@/?") b = true := by
  unfold isTarget at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (⟨-, rfl⟩ | h) | h
  · decide
  · exact isOriginForm_bytes h
  · exact isAbsoluteURI_bytes h

end Wandler
