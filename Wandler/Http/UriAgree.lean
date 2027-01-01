/-
The functions of `Wandler/Http/Uri.lean` decide the rules of RFC 3986 (`Wandler/Http/Rfc3986.lean`).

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

/-! ## Addresses in brackets -/

theorem text_dot (bs : Bytes) : (text ".") bs ↔ bs = [46] := by
  rw [text_eq "." bs, show ascii "." = [46] from by decide]
theorem text_close (bs : Bytes) : (text "]") bs ↔ bs = [93] := by
  rw [text_eq "]" bs, show ascii "]" = [93] from by decide]
theorem text_colons (bs : Bytes) : (text "::") bs ↔ bs = [58, 58] := by
  rw [text_eq "::" bs, show ascii "::" = [58, 58] from by decide]
theorem text_one (bs : Bytes) : (text "1") bs ↔ bs = [49] := by
  rw [text_eq "1" bs, show ascii "1" = [49] from by decide]
theorem text_two (bs : Bytes) : (text "2") bs ↔ bs = [50] := by
  rw [text_eq "2" bs, show ascii "2" = [50] from by decide]
theorem text_twentyFive (bs : Bytes) : (text "25") bs ↔ bs = [50, 53] := by
  rw [text_eq "25" bs, show ascii "25" = [50, 53] from by decide]

theorem cat_assoc_eq (a b c : Rule) : a ++ b ++ c = a ++ (b ++ c) :=
  funext fun bs => propext (cat_assoc a b c bs)

theorem decOctet_iff (bs : Bytes) : decOctet bs ↔ isDecOctet bs = true := by
  have byte : ∀ {a : Byte} {n : Nat} (_ : n < 256), a = BitVec.ofNat 8 n ↔ a.toNat = n := by
    intro a n hn
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have b48 {a : Byte} : a = 48 ↔ a.toNat = 48 := byte (by decide)
  have b49 {a : Byte} : a = 49 ↔ a.toNat = 49 := byte (by decide)
  have b50 {a : Byte} : a = 50 ↔ a.toNat = 50 := byte (by decide)
  have b53 {a : Byte} : a = 53 ↔ a.toNat = 53 := byte (by decide)
  rw [show decOctet bs ↔ (((DIGIT bs ∨ (range 0x31 0x39 ++ DIGIT) bs) ∨
    (("1" : Rule) ++ times 2 DIGIT) bs) ∨ (("2" : Rule) ++ range 0x30 0x34 ++ DIGIT) bs) ∨
    (("25" : Rule) ++ range 0x30 0x35) bs from Iff.rfl]
  simp only [cat_apply, digit_iff, times_byte digit_iff, text_one, text_two, text_twentyFive]
  constructor
  · rintro ((((⟨a, rfl, ha⟩ | ⟨_, _, rfl, ⟨a, rfl, ha⟩, b, rfl, hb⟩) | ⟨_, t, rfl, rfl, ht, hall⟩) |
      ⟨_, _, rfl, ⟨_, _, rfl, rfl, b, rfl, hb⟩, c, rfl, hc⟩) | ⟨_, _, rfl, rfl, c, rfl, hc⟩)
    · exact ha
    · simp only [Byte.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hb
      simp only [List.singleton_append, isDecOctet, Byte.isDigit, Bool.and_eq_true,
        decide_eq_true_eq, ne_eq, b48]
      omega
    · match t, ht, hall with
      | [b, c], _, hall =>
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hall
        show (Byte.isDigit 49 && b.isDigit && c.isDigit && (_ || _)) = true
        rw [hall.1, hall.2]; rfl
    · have hb' : b.isDigit = true := by
        simp only [Byte.isDigit, Bool.and_eq_true, decide_eq_true_eq]; omega
      show (Byte.isDigit 50 && b.isDigit && c.isDigit && (_ || _ && (decide (b.toNat < 53) || _))) = true
      rw [hb', hc, decide_eq_true (show b.toNat < 53 by omega)]; rfl
    · have hc' : c.isDigit = true := by
        simp only [Byte.isDigit, Bool.and_eq_true, decide_eq_true_eq]; omega
      show (Byte.isDigit 50 && Byte.isDigit 53 && c.isDigit &&
        (_ || _ && (_ || _ && decide (c.toNat ≤ 53)))) = true
      rw [hc', decide_eq_true (show c.toNat ≤ 53 by omega)]; rfl
  · intro h
    match bs, h with
    | [a], h => exact .inl (.inl (.inl (.inl ⟨a, rfl, h⟩)))
    | [a, b], h =>
      simp only [isDecOctet, Bool.and_eq_true, decide_eq_true_eq, ne_eq, b48] at h
      obtain ⟨⟨ha, hb⟩, h0⟩ := h
      simp only [Byte.isDigit, Bool.and_eq_true, decide_eq_true_eq] at ha
      exact .inl (.inl (.inl (.inr ⟨[a], [b], rfl, ⟨a, rfl, by omega, by omega⟩, b, rfl, hb⟩)))
    | [a, b, c], h =>
      simp only [isDecOctet, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨-, hb⟩, hc⟩, rfl | ⟨rfl, h | ⟨rfl, h⟩⟩⟩ := h
      · exact .inl (.inl (.inr ⟨[49], [b, c], rfl, rfl, rfl, by simp [hb, hc]⟩))
      · simp only [Byte.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hb
        exact .inl (.inr ⟨[50, b], [c], rfl, ⟨[50], [b], rfl, rfl, b, rfl, by omega, by omega⟩,
          c, rfl, hc⟩)
      · simp only [Byte.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact .inr ⟨[50, 53], [c], rfl, rfl, c, rfl, by omega, h⟩

theorem decOctet_digits : Within decOctet Byte.isDigit := by
  unfold decOctet DIGIT
  within

/-- One step of `isDotted`. -/
theorem isDotted_succ {dots : Nat} {rule : Rule} (h : ∀ bs, rule bs ↔ isDotted dots bs = true)
    (bs : Bytes) : (decOctet ++ ("." ++ rule)) bs ↔ isDotted (dots + 1) bs = true := by
  rw [isDotted]
  constructor
  · rintro ⟨octet, _, rfl, ho, dot, rest, rfl, hdot, hrest⟩
    have h46 : (46 : Byte) ∉ octet := fun hm => absurd (decOctet_digits _ ho _ hm) (by decide)
    rw [(text_dot dot).1 hdot, List.singleton_append, cutByte_append h46]
    simp [(decOctet_iff _).1 ho, (h _).1 hrest]
  · intro hb
    cases hc : cutByte 46 bs with
    | none => rw [hc] at hb; cases hb
    | some x =>
      obtain ⟨octet, rest⟩ := x
      rw [hc] at hb
      simp only [Bool.and_eq_true] at hb
      obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
      exact ⟨octet, 46 :: rest, rfl, (decOctet_iff _).2 hb.1, [46], rest, rfl, (text_dot _).2 rfl,
        (h _).2 hb.2⟩

theorem ipv4address_iff (bs : Bytes) : ipv4address bs ↔ isIPv4 bs = true := by
  unfold ipv4address
  simp only [cat_assoc_eq]
  exact isDotted_succ (isDotted_succ (isDotted_succ decOctet_iff)) bs

theorem h16_iff (bs : Bytes) : h16 bs ↔ isH16 bs = true := by
  unfold h16 between
  rw [rep_byte hexdig_iff]
  cases bs <;> simp [isH16]

theorem isH16_bytes {bs : Bytes} (h : isH16 bs = true) :
    bs ≠ [] ∧ (58 : Byte) ∉ bs ∧ (46 : Byte) ∉ bs := by
  simp only [isH16, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, fun hm => absurd (h.2 _ hm) (by decide), fun hm => absurd (h.2 _ hm) (by decide)⟩

theorem isIPv4_bytes {bs : Bytes} (h : isIPv4 bs = true) :
    bs ≠ [] ∧ (58 : Byte) ∉ bs ∧ (46 : Byte) ∈ bs := by
  have within : Within ipv4address fun b => b.isDigit || b == 46 := by
    unfold ipv4address decOctet DIGIT
    within
  have noColon : (58 : Byte) ∉ bs := fun hm =>
    absurd (within _ ((ipv4address_iff bs).2 h) _ hm) (by decide)
  have hg := (ipv4address_iff bs).2 h
  have hdot : (46 : Byte) ∈ bs := by
    unfold ipv4address at hg
    obtain ⟨_, _, rfl, ⟨_, dot, rfl, -, hdot⟩, -⟩ := hg
    simp [(text_dot dot).1 hdot]
  exact ⟨List.ne_nil_of_mem hdot, noColon, hdot⟩

/-! ### Parts of an IPv6 address -/

/-- `h16 ":"`. -/
def group : Rule := h16 ++ ":"

theorem times_zero (r : Rule) (bs : Bytes) : times 0 r bs ↔ bs = [] := by
  constructor
  · rintro ⟨parts, rfl, -, hmax, -⟩
    match parts, hmax 0 rfl with
    | [], _ => rfl
  · rintro rfl
    exact ⟨[], rfl, Nat.le_refl _, by simp, by simp⟩

theorem times_zero_cat (r a : Rule) : times 0 r ++ a = a := by
  funext bs
  refine propext ⟨?_, fun h => ⟨[], bs, rfl, (times_zero r _).2 rfl, h⟩⟩
  rintro ⟨x, y, rfl, hx, hy⟩
  rw [(times_zero r x).1 hx]
  exact hy

theorem times_succ (n : Nat) (r : Rule) : times (n + 1) r = r ++ times n r := by
  funext bs
  refine propext ⟨?_, ?_⟩
  · rintro ⟨parts, rfl, hmin, hmax, hparts⟩
    match parts, hmin with
    | part :: parts, hmin =>
      have := hmax (n + 1) rfl
      simp only [List.length_cons] at hmin this
      exact ⟨part, parts.flatten, by simp, hparts part (by simp), parts, rfl, by omega,
        fun m hm => by cases hm; omega, fun q hq => hparts q (by simp [hq])⟩
  · rintro ⟨part, rest, rfl, hpart, parts, rfl, hmin, hmax, hparts⟩
    have := hmax n rfl
    refine ⟨part :: parts, by simp, by simp only [List.length_cons]; omega,
      fun m hm => by cases hm; simp only [List.length_cons]; omega, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hpart
    · exact hparts q hq

theorem times_succ_cat (n : Nat) (r a : Rule) : times (n + 1) r ++ a = r ++ (times n r ++ a) := by
  rw [times_succ, cat_assoc_eq]

theorem times_succ_cat' (n : Nat) (r a : Rule) : times n r ++ (r ++ a) = times (n + 1) r ++ a := by
  induction n with
  | zero => rw [times_zero_cat, times_succ_cat, times_zero_cat]
  | succ n ih => rw [times_succ_cat, ih, ← times_succ_cat]

theorem upTo_iff (n : Nat) (r : Rule) (bs : Bytes) : upTo n r bs ↔ ∃ k ≤ n, times k r bs := by
  constructor
  · rintro ⟨parts, rfl, -, hmax, hparts⟩
    exact ⟨parts.length, hmax n rfl, parts, rfl, Nat.le_refl _, fun m hm => by cases hm; exact Nat.le_refl _,
      hparts⟩
  · rintro ⟨k, hk, parts, rfl, -, hmax, hparts⟩
    exact ⟨parts, rfl, Nat.zero_le _, fun m hm => by cases hm; exact Nat.le_trans (hmax k rfl) hk, hparts⟩

theorem countH16_last {dotted : Bool} {bs : Bytes} (h : (58 : Byte) ∉ bs) :
    countH16 dotted bs =
      if isH16 bs then some 1 else if dotted && isIPv4 bs then some 2 else none := by
  rw [countH16]
  split
  · rfl
  · next hc => rw [cutByte_eq_none.2 h] at hc; cases hc

theorem countH16_group {dotted : Bool} {first : Bytes} (h : isH16 first = true) (rest : Bytes) :
    countH16 dotted (first ++ 58 :: rest) = (countH16 dotted rest).map (· + 1) := by
  have hc := cutByte_append (isH16_bytes h).2.1 rest
  rw [countH16]
  split
  · next hc' => rw [hc] at hc'; cases hc'
  · next hc' => rw [hc] at hc'; cases hc'; rw [ite_eq_left h]

theorem countH16_times {dotted : Bool} {last : Rule} {n : Nat}
    (hlast : ∀ bs, last bs → countH16 dotted bs = some n) (k : Nat) {bs : Bytes}
    (h : (times k group ++ last) bs) : countH16 dotted bs = some (k + n) := by
  induction k generalizing bs with
  | zero => rw [times_zero_cat] at h; rw [hlast bs h, Nat.zero_add]
  | succ k ih =>
    rw [times_succ_cat] at h
    obtain ⟨_, rest, rfl, ⟨first, colon, rfl, hfirst, hcolon⟩, hrest⟩ := h
    rw [(text_colon colon).1 hcolon, List.append_assoc, List.singleton_append,
      countH16_group ((h16_iff _).1 hfirst), ih hrest, Option.map_some,
      show k + n + 1 = k + 1 + n by omega]

theorem countH16_of_h16 {dotted : Bool} (bs : Bytes) (h : h16 bs) : countH16 dotted bs = some 1 := by
  have h := (h16_iff bs).1 h
  rw [countH16_last (isH16_bytes h).2.1, ite_eq_left h]

theorem countH16_of_ipv4 (bs : Bytes) (h : ipv4address bs) : countH16 true bs = some 2 := by
  have h := (ipv4address_iff bs).1 h
  have hn : ¬ isH16 bs = true := fun h' => (isH16_bytes h').2.2 (isIPv4_bytes h).2.2
  rw [countH16_last (isIPv4_bytes h).2.1, ite_eq_right hn, h]
  rfl

theorem countH16_some {dotted : Bool} {bs : Bytes} {n : Nat} (h : countH16 dotted bs = some n) :
    (∃ k, n = k + 1 ∧ (times k group ++ h16) bs) ∨
      (dotted = true ∧ ∃ k, n = k + 2 ∧ (times k group ++ ipv4address) bs) := by
  fun_induction countH16 dotted bs generalizing n with
  | case1 bs _ hh =>
    cases h
    exact .inl ⟨0, rfl, by rw [times_zero_cat]; exact (h16_iff bs).2 hh⟩
  | case2 bs _ _ hv =>
    cases h
    simp only [Bool.and_eq_true] at hv
    exact .inr ⟨hv.1, 0, rfl, by rw [times_zero_cat]; exact (ipv4address_iff bs).2 hv.2⟩
  | case3 => cases h
  | case4 bs first rest hc hh ih =>
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
    have step : ∀ {k : Nat} {last : Rule}, (times k group ++ last) rest →
        (times (k + 1) group ++ last) (first ++ 58 :: rest) := by
      intro k last hk
      rw [times_succ_cat]
      exact ⟨first ++ [58], rest, by simp, ⟨first, [58], rfl, (h16_iff _).2 hh, (text_colon _).2 rfl⟩, hk⟩
    rcases ih hm with ⟨k, rfl, hk⟩ | ⟨hd, k, rfl, hk⟩
    · exact .inl ⟨k + 1, rfl, step hk⟩
    · exact .inr ⟨hd, k + 1, by omega, step hk⟩
  | case5 => cases h

/-- `k( h16 ":" ) ls32`. -/
theorem countH16_ls32 (k : Nat) (bs : Bytes) :
    (times k group ++ ls32) bs ↔ countH16 true bs = some (k + 2) := by
  have split : (times k group ++ ls32) bs ↔
      (times (k + 1) group ++ h16) bs ∨ (times k group ++ ipv4address) bs := by
    rw [← times_succ_cat']
    constructor
    · rintro ⟨x, y, rfl, hx, hy | hy⟩
      · exact .inl ⟨x, y, rfl, hx, hy⟩
      · exact .inr ⟨x, y, rfl, hx, hy⟩
    · rintro (⟨x, y, rfl, hx, hy⟩ | ⟨x, y, rfl, hx, hy⟩)
      · exact ⟨x, y, rfl, hx, .inl hy⟩
      · exact ⟨x, y, rfl, hx, .inr hy⟩
  rw [split]
  constructor
  · rintro (h | h)
    · exact countH16_times countH16_of_h16 (k + 1) h
    · exact countH16_times countH16_of_ipv4 k h
  · intro h
    rcases countH16_some h with ⟨k', e, hk⟩ | ⟨-, k', e, hk⟩
    · obtain rfl : k' = k + 1 := by omega
      exact .inl hk
    · obtain rfl : k' = k := by omega
      exact .inr hk

theorem countH16_ne_nil {dotted : Bool} {bs : Bytes} {n : Nat} (h : countH16 dotted bs = some n) :
    ∃ b rest, bs = b :: rest ∧ b ≠ 58 := by
  have head : ∀ {x : Bytes} (rest : Bytes), x ≠ [] → (58 : Byte) ∉ x →
      ∃ b r, x ++ rest = b :: r ∧ b ≠ 58 := by
    intro x rest hx h58
    cases x with
    | nil => exact absurd rfl hx
    | cons b x => exact ⟨b, x ++ rest, rfl, fun e => h58 (by rw [e]; simp)⟩
  fun_induction countH16 dotted bs generalizing n with
  | case1 bs _ hh => simpa using head [] (isH16_bytes hh).1 (isH16_bytes hh).2.1
  | case2 bs _ _ hv =>
    simp only [Bool.and_eq_true] at hv
    simpa using head [] (isIPv4_bytes hv.2).1 (isIPv4_bytes hv.2).2.1
  | case3 => cases h
  | case4 bs first rest hc hh _ =>
    obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
    exact head _ (isH16_bytes hh).1 (isH16_bytes hh).2.1
  | case5 => cases h

/-- `[ *m( h16 ":" ) h16 ]`. -/
theorem countPart_left (m : Nat) (bs : Bytes) :
    opt (upTo m group ++ h16) bs ↔ ∃ n ≤ m + 1, countPart false bs = some n := by
  unfold countPart
  constructor
  · rintro (rfl | ⟨x, y, rfl, hx, hy⟩)
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨k, hk, hx⟩ := (upTo_iff _ _ _).1 hx
      have h := countH16_times (dotted := false) countH16_of_h16 k ⟨x, y, rfl, hx, hy⟩
      refine ⟨k + 1, by omega, ?_⟩
      split
      · next e => rw [e] at h; obtain ⟨_, _, e', -⟩ := countH16_ne_nil h; cases e'
      · exact h
  · rintro ⟨n, hn, h⟩
    split at h
    · next e => exact .inl e
    · rcases countH16_some h with ⟨k, rfl, x, y, rfl, hx, hy⟩ | ⟨hd, -⟩
      · exact .inr ⟨x, y, rfl, (upTo_iff _ _ _).2 ⟨k, by omega, hx⟩, hy⟩
      · cases hd

/-! ### The `::` of an IPv6 address -/

theorem cutColons_some {bs left right : Bytes} (h : cutColons bs = some (left, right)) :
    bs = left ++ 58 :: 58 :: right := by
  induction bs generalizing left with
  | nil => cases h
  | cons b bs ih =>
    rw [cutColons] at h
    split at h
    · next hb =>
      cases h
      obtain ⟨rfl, hhead⟩ := hb
      cases bs with
      | nil => cases hhead
      | cons c bs => cases hhead; rfl
    · obtain ⟨⟨left', right'⟩, h', e⟩ := Option.map_eq_some_iff.1 h
      cases e
      rw [ih h']; rfl

theorem cutColons_skip {b : Byte} {bs : Bytes} (h : ¬ (b = 58 ∧ bs.head? = some 58)) :
    cutColons (b :: bs) = (cutColons bs).map fun (before, after) => (b :: before, after) := by
  rw [cutColons, ite_eq_right h]

theorem cutColons_colon {b : Byte} (h : b ≠ 58) (bs : Bytes) :
    cutColons (58 :: b :: bs) =
      (cutColons (b :: bs)).map fun (before, after) => (58 :: before, after) :=
  cutColons_skip fun h' => h (Option.some.inj h'.2)

theorem cutColons_text {x : Bytes} (h : (58 : Byte) ∉ x) (bs : Bytes) :
    cutColons (x ++ bs) = (cutColons bs).map fun (before, after) => (x ++ before, after) := by
  induction x with
  | nil => rw [List.nil_append]; cases cutColons bs <;> rfl
  | cons b x ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, cutColons_skip fun hb => h.1 hb.1.symm, ih h.2, Option.map_map]
    rfl

/-- After a part without an empty group, the first `::` is the next one. -/
theorem cutColons_left {bs : Bytes} {n : Nat} (h : countPart false bs = some n) (right : Bytes) :
    cutColons (bs ++ 58 :: 58 :: right) = some (bs, right) := by
  have here : cutColons (58 :: 58 :: right) = some ([], right) := by simp [cutColons]
  unfold countPart at h
  split at h
  · next e => rw [e]; exact here
  generalize false = dotted at h
  fun_induction countH16 dotted bs generalizing n with
  | case1 bs _ hh => rw [cutColons_text (isH16_bytes hh).2.1, here]; simp
  | case2 bs _ _ hv =>
    simp only [Bool.and_eq_true] at hv
    rw [cutColons_text (isIPv4_bytes hv.2).2.1, here]; simp
  | case3 => cases h
  | case4 bs first rest hc hh ih =>
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
    obtain ⟨b, tail, rfl, hb⟩ := countH16_ne_nil hm
    rw [List.append_assoc, cutColons_text (isH16_bytes hh).2.1, List.cons_append,
      List.cons_append,
      cutColons_colon hb, ← List.cons_append, ih (by simp) hm]
    rfl
  | case5 => cases h

/-- An address without an empty group has no `::`. -/
theorem cutColons_none {bs : Bytes} {n : Nat} (h : countH16 true bs = some n) :
    cutColons bs = none := by
  have alone : ∀ {x : Bytes}, (58 : Byte) ∉ x → cutColons x = none := fun hx => by
    have := cutColons_text hx []
    rwa [List.append_nil] at this
  generalize true = dotted at h
  fun_induction countH16 dotted bs generalizing n with
  | case1 bs _ hh => exact alone (isH16_bytes hh).2.1
  | case2 bs _ _ hv =>
    simp only [Bool.and_eq_true] at hv
    exact alone (isIPv4_bytes hv.2).2.1
  | case3 => cases h
  | case4 bs first rest hc hh ih =>
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
    obtain ⟨b, tail, rfl, hb⟩ := countH16_ne_nil hm
    rw [cutColons_text (isH16_bytes hh).2.1, cutColons_colon hb, ih hm]
    rfl
  | case5 => cases h

theorem doubleColon_iff (left right : Rule) (bs : Bytes) :
    (left ++ ("::" ++ right)) bs ↔ ∃ l r, bs = l ++ 58 :: 58 :: r ∧ left l ∧ right r := by
  constructor
  · rintro ⟨l, _, rfl, hl, colons, r, rfl, hc, hr⟩
    exact ⟨l, r, by rw [(text_colons colons).1 hc]; rfl, hl, hr⟩
  · rintro ⟨l, r, rfl, hl, hr⟩
    exact ⟨l, 58 :: 58 :: r, rfl, hl, [58, 58], r, rfl, (text_colons _).2 rfl, hr⟩

/-- The parts on both sides of a `::`, with the number of groups on each. -/
def Sides (a b : Nat) (bs : Bytes) : Prop :=
  ∃ l r, bs = l ++ 58 :: 58 :: r ∧ (∃ n ≤ a, countPart false l = some n) ∧ countPart true r = some b

theorem sides_iff {left right : Rule} {a b : Nat}
    (hleft : ∀ l, left l ↔ ∃ n ≤ a, countPart false l = some n)
    (hright : ∀ r, right r ↔ countPart true r = some b) (bs : Bytes) :
    (left ++ ("::" ++ right)) bs ↔ Sides a b bs := by
  rw [doubleColon_iff]
  simp only [hleft, hright]
  rfl

theorem countPart_ls32 (k : Nat) (bs : Bytes) :
    (times k group ++ ls32) bs ↔ countPart true bs = some (k + 2) := by
  rw [countH16_ls32, countPart]
  split
  · next e => subst e; rw [countH16_last (by simp)]; simp [isH16, isIPv4, isDotted, cutByte]
  · rfl

theorem countPart_h16 (bs : Bytes) : h16 bs ↔ countPart true bs = some 1 := by
  rw [countPart]
  constructor
  · intro h
    rw [ite_eq_right (isH16_bytes ((h16_iff bs).1 h)).1, countH16_of_h16 bs h]
  · intro h
    split at h
    · cases h
    · rcases countH16_some h with ⟨k, e, hk⟩ | ⟨-, k, e, -⟩
      · obtain rfl : k = 0 := by omega
        rwa [times_zero_cat] at hk
      · omega

theorem countPart_nil (bs : Bytes) : countPart true bs = some 0 ↔ bs = [] := by
  rw [countPart]
  constructor
  · intro h
    split at h
    · assumption
    · rcases countH16_some h with ⟨k, e, -⟩ | ⟨-, k, e, -⟩ <;> omega
  · rintro rfl; rfl

theorem countPart_zero (bs : Bytes) : bs = [] ↔ ∃ n ≤ 0, countPart false bs = some n := by
  constructor
  · rintro rfl; exact ⟨0, Nat.le_refl _, rfl⟩
  · rintro ⟨n, hn, h⟩
    obtain rfl : n = 0 := by omega
    rw [countPart] at h
    split at h
    · assumption
    · rcases countH16_some h with ⟨k, e, -⟩ | ⟨hd, -⟩
      · omega
      · cases hd

/-- The rule that only the empty string matches. -/
def empty : Rule := fun bs => bs = []

theorem empty_cat (a : Rule) : empty ++ a = a := by
  funext bs
  refine propext ⟨?_, fun h => ⟨[], bs, rfl, rfl, h⟩⟩
  rintro ⟨x, y, rfl, rfl, hy⟩
  exact hy

theorem cat_empty (a : Rule) : a ++ empty = a := by
  funext bs
  refine propext ⟨?_, fun h => ⟨bs, [], by simp, h, rfl⟩⟩
  rintro ⟨x, y, rfl, hx, rfl⟩
  rwa [List.append_nil]

/-- The nine alternatives of `IPv6address`: 8 groups, or a `::` with at most 7 groups around it. -/
theorem ipv6address_iff (bs : Bytes) : ipv6address bs ↔ isIPv6 bs = true := by
  have h16_left (l : Bytes) : opt h16 l ↔ ∃ n ≤ 1, countPart false l = some n := by
    rw [← countPart_left 0, show upTo 0 group ++ h16 = times 0 group ++ h16 from rfl, times_zero_cat]
  have l1 : (times 6 (h16 ++ ":") ++ ls32) bs ↔ countH16 true bs = some 8 := countH16_ls32 6 bs
  have l2 : (("::" : Rule) ++ times 5 (h16 ++ ":") ++ ls32) bs ↔ Sides 0 7 bs := by
    rw [cat_assoc_eq, ← empty_cat (_ ++ _)]
    exact sides_iff countPart_zero (countPart_ls32 5) bs
  have l3 : (opt h16 ++ "::" ++ times 4 (h16 ++ ":") ++ ls32) bs ↔ Sides 1 6 bs := by
    simp only [cat_assoc_eq _ ("::" : Rule), cat_assoc_eq _ (("::" : Rule) ++ _), cat_assoc_eq "::"]
    exact sides_iff h16_left (countPart_ls32 4) bs
  have l4 : (opt (upTo 1 (h16 ++ ":") ++ h16) ++ "::" ++ times 3 (h16 ++ ":") ++ ls32) bs ↔
      Sides 2 5 bs := by
    simp only [cat_assoc_eq _ ("::" : Rule), cat_assoc_eq _ (("::" : Rule) ++ _), cat_assoc_eq "::"]
    exact sides_iff (countPart_left 1) (countPart_ls32 3) bs
  have l5 : (opt (upTo 2 (h16 ++ ":") ++ h16) ++ "::" ++ times 2 (h16 ++ ":") ++ ls32) bs ↔
      Sides 3 4 bs := by
    simp only [cat_assoc_eq _ ("::" : Rule), cat_assoc_eq _ (("::" : Rule) ++ _), cat_assoc_eq "::"]
    exact sides_iff (countPart_left 2) (countPart_ls32 2) bs
  have l6 : (opt (upTo 3 (h16 ++ ":") ++ h16) ++ "::" ++ h16 ++ ":" ++ ls32) bs ↔ Sides 4 3 bs := by
    have one : h16 ++ (":" ++ ls32) = times 1 group ++ ls32 := by
      rw [times_succ_cat, times_zero_cat, group, cat_assoc_eq]
    simp only [cat_assoc_eq _ ("::" : Rule), cat_assoc_eq _ (("::" : Rule) ++ _), cat_assoc_eq "::",
      cat_assoc_eq h16]
    rw [one]
    exact sides_iff (countPart_left 3) (countPart_ls32 1) bs
  have l7 : (opt (upTo 4 (h16 ++ ":") ++ h16) ++ "::" ++ ls32) bs ↔ Sides 5 2 bs := by
    rw [cat_assoc_eq]
    exact sides_iff (countPart_left 4) (fun r => by rw [← countPart_ls32 0, times_zero_cat]) bs
  have l8 : (opt (upTo 5 (h16 ++ ":") ++ h16) ++ "::" ++ h16) bs ↔ Sides 6 1 bs := by
    rw [cat_assoc_eq]
    exact sides_iff (countPart_left 5) countPart_h16 bs
  have l9 : (opt (upTo 6 (h16 ++ ":") ++ h16) ++ "::") bs ↔ Sides 7 0 bs := by
    rw [← cat_empty "::"]
    exact sides_iff (countPart_left 6) (fun r => (countPart_nil r).symm) bs
  unfold ipv6address
  simp only [alt_apply]
  rw [l1, l2, l3, l4, l5, l6, l7, l8, l9]
  have double {a b : Nat} (hab : a + b ≤ 7) (h : Sides a b bs) : isIPv6 bs = true := by
    obtain ⟨l, r, rfl, ⟨n, hn, hl⟩, hr⟩ := h
    rw [isIPv6, cutColons_left hl]
    simp only [hl, hr, decide_eq_true_eq]
    omega
  constructor
  · rintro ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
    · rw [isIPv6, cutColons_none h]
      simp [h]
    all_goals exact double (by decide) h
  · intro h
    rw [isIPv6] at h
    split at h
    · simp only [decide_eq_true_eq] at h
      simp [h]
    · next l r hc =>
      obtain rfl := cutColons_some hc
      split at h
      · next a b ha hb =>
        simp only [decide_eq_true_eq] at h
        have sides : Sides (7 - b) b (l ++ 58 :: 58 :: r) := ⟨l, r, rfl, ⟨a, by omega, ha⟩, hb⟩
        clear l1 l2 l3 l4 l5 l6 l7 l8 l9 hb
        have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by omega
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [Nat.sub_zero, Nat.reduceSub] at sides <;>
          simp only [sides, or_true, true_or]
      · cases h

/-! ### IP literals -/

theorem ipvFuture_iff (bs : Bytes) : ipvFuture bs ↔ isIPvFuture bs = true := by
  have byte : ∀ bs, (unreserved ||| subDelims ||| ":") bs ↔
      ∃ b, bs = [b] ∧ uriByte (ascii ":") b = true :=
    byte_iff (by unfold unreserved subDelims ALPHA DIGIT; single)
      (by unfold unreserved subDelims ALPHA DIGIT
          simp only [alt_apply, range_single, text_single]; decide)
  have hex46 : ∀ {bs : Bytes}, bs.all Byte.isHex = true → (46 : Byte) ∉ bs := fun h hm =>
    absurd (List.all_eq_true.1 h _ hm) (by decide)
  have v_iff (bs : Bytes) : (text "v") bs ↔ ∃ b, bs = [b] ∧ b.toLower = 118 := by
    refine (byte_iff (p := fun b => decide (b.toLower = 118)) (.text "v") (fun b => ?_) bs).trans
      (by simp)
    rw [text_single, show Bytes.toLower (ascii "v") = [118] by decide]
    simp
  have address_iff (bs : Bytes) : bs.all (uriByte (ascii ":")) = true ↔
      (!bs.contains 37 && isEncoded (ascii ":") bs) = true := by
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      List.contains_iff_mem]
    constructor
    · intro h
      exact ⟨fun hm => absurd (h 37 hm) (by decide), isEncoded_of_all (by decide) h⟩
    · rintro ⟨hno, h⟩ b hb
      have := isEncoded_bytes h b hb
      simp only [uriClass, Bool.or_eq_true, beq_iff_eq] at this
      exact this.resolve_left fun e => hno (e ▸ hb)
  unfold ipvFuture
  simp only [cat_assoc_eq]
  constructor
  · rintro ⟨v, _, rfl, hv, version, _, rfl, hversion, dot, address, rfl, hdot, haddress⟩
    obtain ⟨b, rfl, hb⟩ := (v_iff v).1 hv
    obtain ⟨hne, hall⟩ := (many1_byte hexdig_iff _).1 hversion
    obtain ⟨hne', hall'⟩ := (many1_byte byte _).1 haddress
    have := (address_iff address).1 hall'
    rw [(text_dot dot).1 hdot, List.singleton_append, List.singleton_append, isIPvFuture,
      cutByte_append (hex46 hall)]
    simp only [Bool.and_eq_true] at this
    simp only [hb, hne, hall, hne', this.1, this.2, decide_true, Bool.and_true, ne_eq,
      not_false_eq_true]
  · intro h
    cases bs with
    | nil => cases h
    | cons v bs =>
      simp only [isIPvFuture, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hv, h⟩ := h
      cases hc : cutByte 46 bs with
      | none => rw [hc] at h; cases h
      | some x =>
        obtain ⟨version, address⟩ := x
        rw [hc] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
        obtain ⟨hne, hall, hne', hno, henc⟩ := h
        obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
        exact ⟨[v], version ++ 46 :: address, rfl, (v_iff _).2 ⟨v, rfl, hv⟩, version, 46 :: address,
          rfl, (many1_byte hexdig_iff _).2 ⟨hne, hall⟩, [46], address, rfl, (text_dot _).2 rfl,
          (many1_byte byte _).2 ⟨hne', (address_iff address).2 (by rw [hno, henc]; rfl)⟩⟩

/-- What may be between the brackets of a host. -/
theorem address_iff (bs : Bytes) :
    (ipv6address ||| ipvFuture) bs ↔ (isIPv6 bs || isIPvFuture bs) = true := by
  rw [alt_apply, ipv6address_iff, ipvFuture_iff, Bool.or_eq_true]

theorem address_bytes {bs : Bytes} (h : (isIPv6 bs || isIPvFuture bs) = true) :
    ∀ b ∈ bs, uriByte (ascii ":") b = true := by
  have within : Within (ipv6address ||| ipvFuture) (uriByte (ascii ":")) := by
    unfold ipv6address ipvFuture ls32 ipv4address decOctet h16 unreserved subDelims HEXDIG ALPHA DIGIT
    within
  exact within bs ((address_iff bs).2 h)

/-! ## Hosts -/

theorem ipv4address_unreserved : Within ipv4address Byte.isUnreserved := by
  unfold ipv4address decOctet DIGIT
  within

theorem ipLiteral_iff (bs : Bytes) :
    ipLiteral bs ↔
      ∃ address, bs = 91 :: address ++ [93] ∧ (isIPv6 address || isIPvFuture address) = true := by
  unfold ipLiteral
  constructor
  · rintro ⟨_, close, rfl, ⟨opening, address, rfl, ho, ha⟩, hc⟩
    rw [(text_open opening).1 ho, (text_close close).1 hc]
    exact ⟨address, rfl, (address_iff address).1 ha⟩
  · rintro ⟨address, rfl, ha⟩
    exact ⟨91 :: address, [93], rfl, ⟨[91], address, rfl, (text_open _).2 rfl,
      (address_iff address).2 ha⟩, (text_close _).2 rfl⟩

theorem not_mem_of_class {e : Bytes} {b : Byte} (he : uriClass e b = false) {bs : Bytes}
    (h : ∀ b ∈ bs, uriClass e b = true) : b ∉ bs :=
  fun hm => by rw [h b hm] at he; cases he

/-- A host is an address in brackets or a string that `isEncoded []` accepts. -/
theorem host_iff (bs : Bytes) : host bs ↔ ipLiteral bs ∨ isEncoded [] bs = true := by
  rw [show host bs ↔ (ipLiteral bs ∨ ipv4address bs) ∨ regName bs from Iff.rfl, regName_iff]
  constructor
  · rintro ((h | h) | h)
    · exact .inl h
    · exact .inr (isEncoded_of_all (by decide) fun b hb => by
        simp [uriByte, ipv4address_unreserved bs h b hb])
    · exact .inr h
  · rintro (h | h)
    · exact .inl (.inl h)
    · exact .inr h

theorem optPort_iff (bs : Bytes) :
    opt (":" ++ port) bs ↔ bs = [] ∨ ∃ p, bs = 58 :: p ∧ p.all Byte.isDigit = true := by
  constructor
  · rintro (h | ⟨c, p, rfl, hc, hp⟩)
    · exact .inl h
    · exact .inr ⟨p, by rw [(text_colon c).1 hc]; rfl, (port_iff p).1 hp⟩
  · rintro (h | ⟨p, rfl, hp⟩)
    · exact .inl h
    · exact .inr ⟨[58], p, rfl, (text_colon _).2 rfl, (port_iff p).2 hp⟩

theorem isHostPort_open (address rest : Bytes) (h : (93 : Byte) ∉ address) :
    isHostPort (91 :: address ++ 93 :: rest) =
      ((isIPv6 address || isIPvFuture address) &&
        (rest = [] || rest.head? = some 58 && rest.tail.all Byte.isDigit)) := by
  unfold isHostPort
  rw [ite_eq_left (show (91 :: address ++ 93 :: rest).head? = some 91 from rfl),
    show (91 :: address ++ 93 :: rest).tail = address ++ 93 :: rest from rfl,
    cutByte_append h]

theorem hostPort_iff (bs : Bytes) : (host ++ opt (":" ++ port)) bs ↔ isHostPort bs = true := by
  have colon : ∀ {h : Bytes}, isEncoded [] h = true → (58 : Byte) ∉ h := fun hh =>
    not_mem_of_class (by decide) (isEncoded_bytes hh)
  constructor
  · rintro ⟨h, rest, rfl, hh, hrest⟩
    rw [optPort_iff] at hrest
    rcases (host_iff h).1 hh with hl | hE
    · obtain ⟨address, rfl, ha⟩ := (ipLiteral_iff h).1 hl
      have h93 : (93 : Byte) ∉ address := fun hm => absurd (address_bytes ha 93 hm) (by decide)
      rw [List.append_assoc, List.singleton_append, isHostPort_open address rest h93, ha]
      rcases hrest with rfl | ⟨p, rfl, hp⟩
      · rfl
      · simp [hp]
    · have h91 : (h ++ rest).head? ≠ some 91 := by
        cases h with
        | nil => rcases hrest with rfl | ⟨p, rfl, -⟩ <;> simp
        | cons b h =>
          intro e
          exact not_mem_of_class (b := 91) (by decide) (isEncoded_bytes hE)
            (by rw [← Option.some.inj e]; exact List.mem_cons_self)
      rw [isHostPort, ite_eq_right h91]
      rcases hrest with rfl | ⟨p, rfl, hp⟩
      · rw [List.append_nil, cutByte_eq_none.2 (colon hE)]
        exact hE
      · rw [cutByte_append (colon hE)]
        simp [hE, hp]
  · intro h
    by_cases h91 : bs.head? = some 91
    · cases bs with
      | nil => cases h91
      | cons b bs =>
        cases h91
        cases hc : cutByte 93 bs with
        | none => rw [isHostPort, ite_eq_left List.head?_cons, List.tail_cons, hc] at h; cases h
        | some x =>
          obtain ⟨address, rest⟩ := x
          obtain ⟨rfl, h93⟩ := cutByte_eq_some.1 hc
          rw [← List.cons_append, isHostPort_open address rest h93] at h
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
          refine ⟨91 :: address ++ [93], rest, by simp,
            (host_iff _).2 (.inl ((ipLiteral_iff _).2 ⟨address, rfl, by simpa using h.1⟩)),
            (optPort_iff rest).2 ?_⟩
          rcases h.2 with h | ⟨h58, hp⟩
          · exact .inl h
          · cases rest with
            | nil => cases h58
            | cons c p => cases h58; exact .inr ⟨p, rfl, hp⟩
    · rw [isHostPort, ite_eq_right h91] at h
      cases hc : cutByte 58 bs with
      | none =>
        rw [hc] at h
        exact ⟨bs, [], by simp, (host_iff bs).2 (.inr h), .inl rfl⟩
      | some x =>
        obtain ⟨h', p⟩ := x
        rw [hc] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
        exact ⟨h', 58 :: p, rfl, (host_iff h').2 (.inr h.1), (optPort_iff _).2 (.inr ⟨p, rfl, h.2⟩)⟩

theorem isHostPort_bytes {bs : Bytes} (h : isHostPort bs = true) :
    ∀ b ∈ bs, uriClass (ascii ":[]") b = true := by
  have wider : ∀ b : Byte, uriClass [] b = true → uriClass (ascii ":[]") b = true := by decide
  have inside : ∀ b : Byte, uriByte (ascii ":") b = true → uriClass (ascii ":[]") b = true := by
    decide
  have digit : ∀ b : Byte, b.isDigit = true → uriClass (ascii ":[]") b = true := by decide
  obtain ⟨h', rest, rfl, hh, hrest⟩ := (hostPort_iff bs).2 h
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · rcases (host_iff h').1 hh with hl | hE
    · obtain ⟨address, rfl, ha⟩ := (ipLiteral_iff h').1 hl
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | hb | rfl
      · decide
      · exact inside b (address_bytes ha b hb)
      · decide
    · exact wider b (isEncoded_bytes hE b hb)
  · rcases (optPort_iff rest).1 hrest with rfl | ⟨p, rfl, hp⟩
    · cases hb
    · rcases List.mem_cons.1 hb with rfl | hb
      · decide
      · exact digit b (List.all_eq_true.1 hp b hb)

theorem authority_iff (bs : Bytes) : authority bs ↔ isAuthority bs = true := by
  unfold authority
  rw [cat_assoc]
  constructor
  · rintro ⟨u, hp, rfl, hu, hhp⟩
    have hHP : isHostPort hp = true := (hostPort_iff hp).1 hhp
    have h64 : (64 : Byte) ∉ hp := not_mem_of_class (by decide) (isHostPort_bytes hHP)
    rcases hu with rfl | ⟨ui, a, rfl, hui, ha⟩
    · rw [List.nil_append, isAuthority, cutByte_eq_none.2 h64]
      exact hHP
    · have hE := (userinfo_iff ui).1 hui
      rw [(text_at a).1 ha, isAuthority, List.append_assoc, List.singleton_append,
        cutByte_append (not_mem_of_class (by decide) (isEncoded_bytes hE))]
      simp [hE, hHP]
  · intro h
    unfold isAuthority at h
    cases hc : cutByte 64 bs with
    | none =>
      rw [hc] at h
      exact ⟨[], bs, rfl, .inl rfl, (hostPort_iff bs).2 h⟩
    | some x =>
      obtain ⟨ui, hp⟩ := x
      rw [hc] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
      exact ⟨ui ++ [64], hp, by simp, .inr ⟨ui, [64], rfl, (userinfo_iff ui).2 h.1,
        (text_at _).2 rfl⟩, (hostPort_iff hp).2 h.2⟩

theorem isAuthority_bytes {bs : Bytes} (h : isAuthority bs = true) :
    ∀ b ∈ bs, uriClass (ascii ":@[]") b = true := by
  have wider : ∀ b : Byte, uriClass (ascii ":") b = true → uriClass (ascii ":@[]") b = true := by
    decide
  have wider' : ∀ b : Byte, uriClass (ascii ":[]") b = true → uriClass (ascii ":@[]") b = true := by
    decide
  unfold isAuthority at h
  cases hc : cutByte 64 bs with
  | none =>
    rw [hc] at h
    exact fun b hb => wider' b (isHostPort_bytes h b hb)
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
    · exact wider' b (isHostPort_bytes h.2 b hb)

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
    (("//" : Rule) ++ authority ++ pathAbempty) (47 :: 47 :: rest) ↔
      isHierPart (47 :: 47 :: rest) = true := by
  have noSlash : ∀ {a : Bytes}, isAuthority a = true → (47 : Byte) ∉ a := fun ha =>
    not_mem_of_class (by decide) (isAuthority_bytes ha)
  rw [isHierPart_slashes]
  constructor
  · rintro ⟨sa, p, e, ⟨s, a, rfl, hs, ha⟩, hp⟩
    rw [(text_slashes s).1 hs] at e
    obtain rfl : rest = a ++ p := by simpa using e
    have hA : isAuthority a = true := (authority_iff a).1 ha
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
      exact ⟨[47, 47] ++ rest, [], by simp, ⟨[47, 47], rest, rfl, (text_slashes _).2 rfl,
        (authority_iff rest).2 h⟩, many_nil _⟩
    | some x =>
      obtain ⟨a, path⟩ := x
      rw [hc] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
      refine ⟨[47, 47] ++ a, 47 :: path, by simp, ⟨[47, 47], a, rfl, (text_slashes _).2 rfl,
        (authority_iff a).2 h.1⟩, (pathAbempty_iff _).2 ⟨?_, .inr rfl⟩⟩
      rw [isEncoded_cons (by decide) (by decide)]
      exact h.2

theorem hierPart_iff (bs : Bytes) : hierPart bs ↔ isHierPart bs = true := by
  rw [show hierPart bs ↔ ((((("//" : Rule) ++ authority ++ pathAbempty) bs ∨ pathAbsolute bs) ∨
    pathRootless bs) ∨ pathEmpty bs) from Iff.rfl]
  constructor
  · rintro (((h | h) | h) | h)
    · obtain ⟨sa, p, rfl, ⟨s, a, rfl, hs, -⟩, -⟩ := id h
      rw [(text_slashes s).1 hs] at h ⊢
      exact (slashes_iff (a ++ p)).1 (by simpa using h)
    all_goals
      obtain ⟨hE, hpre⟩ := (pathOther_iff bs).1 (by simp [h])
      rw [isHierPart_other hpre]
      exact hE
  · intro h
    by_cases hpre : [47, 47] <+: bs
    · obtain ⟨rest, rfl⟩ := hpre
      exact .inl (.inl (.inl ((slashes_iff rest).2 h)))
    · rw [isHierPart_other hpre] at h
      rcases (pathOther_iff bs).2 ⟨h, hpre⟩ with h | h | h
      · exact .inl (.inl (.inr h))
      · exact .inl (.inr h)
      · exact .inr h

theorem isHierPart_bytes {bs : Bytes} (h : isHierPart bs = true) :
    ∀ b ∈ bs, uriClass (ascii ":@/[]") b = true := by
  have wider : ∀ b : Byte, uriClass (ascii ":@[]") b = true → uriClass (ascii ":@/[]") b = true := by
    decide
  have wider' : ∀ b : Byte, uriClass (ascii ":@/") b = true → uriClass (ascii ":@/[]") b = true := by
    decide
  by_cases hpre : [47, 47] <+: bs
  · obtain ⟨rest, rfl⟩ := hpre
    rw [show [47, 47] ++ rest = 47 :: 47 :: rest from rfl, isHierPart_slashes] at h
    have hrest : ∀ b ∈ rest, uriClass (ascii ":@/[]") b = true := by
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
        · exact wider' b (isEncoded_bytes h.2 b hb)
    intro b hb
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · rfl
    · rfl
    · exact hrest b hb
  · rw [isHierPart_other hpre] at h
    exact fun b hb => wider' b (isEncoded_bytes h b hb)

theorem absoluteURI_iff (bs : Bytes) : absoluteURI bs ↔ isAbsoluteURI bs = true := by
  have noColon : ∀ {s : Bytes}, Wandler.isScheme s = true → (58 : Byte) ∉ s := fun hs hm => by
    have := isScheme_bytes hs 58 hm
    revert this; decide
  have noQuestion : ∀ {h : Bytes}, isHierPart h = true → (63 : Byte) ∉ h := fun hh hm => by
    have := isHierPart_bytes hh 63 hm
    revert this; decide
  constructor
  · rintro ⟨shc, q, rfl, ⟨sc, hier, rfl, ⟨s, c, rfl, hs, hc⟩, hh⟩, hq⟩
    rw [(text_colon c).1 hc]
    have hS := (scheme_iff s).1 hs
    have hH : isHierPart hier = true := (hierPart_iff hier).1 hh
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
      cases hq : cutByte 63 rest with
      | none =>
        rw [hq] at h
        exact ⟨s ++ [58] ++ rest, [], by simp, ⟨s ++ [58], rest, rfl,
          ⟨s, [58], rfl, (scheme_iff s).2 hS, (text_colon _).2 rfl⟩, (hierPart_iff rest).2 h⟩,
          .inl rfl⟩
      | some y =>
        obtain ⟨hier, qq⟩ := y
        rw [hq] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hq
        exact ⟨s ++ [58] ++ hier, 63 :: qq, by simp, ⟨s ++ [58], hier, rfl,
          ⟨s, [58], rfl, (scheme_iff s).2 hS, (text_colon _).2 rfl⟩, (hierPart_iff hier).2 h.1⟩,
          .inr ⟨[63], qq, rfl, (text_question _).2 rfl, (query_iff qq).2 h.2⟩⟩

theorem isAbsoluteURI_bytes {bs : Bytes} (h : isAbsoluteURI bs = true) :
    ∀ b ∈ bs, uriClass (ascii ":@/?[]") b = true := by
  have scheme : ∀ b : Byte, uriByte [] b = true → uriClass (ascii ":@/?[]") b = true := by decide
  have wider : ∀ b : Byte, uriClass (ascii ":@/[]") b = true → uriClass (ascii ":@/?[]") b = true := by
    decide
  have query : ∀ b : Byte, uriClass (ascii ":@/?") b = true → uriClass (ascii ":@/?[]") b = true := by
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
    have hrest : ∀ b ∈ rest, uriClass (ascii ":@/?[]") b = true := by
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
        · exact query b (isEncoded_bytes h.2 b hb)
    intro b hb
    simp only [List.mem_append, List.mem_cons] at hb
    rcases hb with hb | rfl | hb
    · exact scheme b (isScheme_bytes hS b hb)
    · rfl
    · exact hrest b hb

/-- The components of an `absolute-URI` are parts of it, and every one has them. -/
theorem absoluteURI_components (bs : Bytes) :
    absoluteURI bs ↔ ∃ scheme authority path query, IsAbsoluteURI bs scheme authority path query := by
  have hier_iff : ∀ hier, hierPart hier ↔ ∃ authority path, IsHierPart hier authority path := by
    intro hier
    constructor
    · rintro (((⟨sa, p, rfl, ⟨s, a, rfl, hs, ha⟩, hp⟩ | h) | h) | h)
      · rw [(text_slashes s).1 hs]
        exact ⟨_, _, .authority ha hp⟩
      · exact ⟨_, _, .path (.inl (.inl h))⟩
      · exact ⟨_, _, .path (.inl (.inr h))⟩
      · exact ⟨_, _, .path (.inr h)⟩
    · rintro ⟨_, p, h⟩
      cases h with
      | @authority a _ ha hp =>
        exact .inl (.inl (.inl ⟨_, p, rfl, ⟨_, a, rfl, (text_slashes _).2 (by decide), ha⟩, hp⟩))
      | path h =>
        rcases h with (h | h) | h
        · exact .inl (.inl (.inr h))
        · exact .inl (.inr h)
        · exact .inr h
  constructor
  · rintro ⟨shc, q, rfl, ⟨sc, hier, rfl, ⟨s, c, rfl, hs, hc⟩, hh⟩, hq⟩
    obtain ⟨authority, path, hh⟩ := (hier_iff hier).1 hh
    rw [(text_colon c).1 hc]
    rcases hq with rfl | ⟨qm, qq, rfl, hqm, hqq⟩
    · rw [List.append_nil]
      exact ⟨_, _, _, _, .noQuery hs hh⟩
    · rw [(text_question qm).1 hqm, ← List.append_assoc]
      exact ⟨_, _, _, _, .query hs hh hqq⟩
  · rintro ⟨s, authority, path, _, h⟩
    cases h with
    | @noQuery _ hier _ _ hs hh =>
      exact ⟨_, [], by simp, ⟨_, hier, rfl, ⟨s, ascii ":", rfl, hs, (text_colon _).2 (by decide)⟩,
        (hier_iff hier).2 ⟨_, _, hh⟩⟩, .inl rfl⟩
    | @query _ hier _ q _ hs hh hq =>
      exact ⟨_, ascii "?" ++ q, by simp, ⟨_, hier, rfl, ⟨s, ascii ":", rfl, hs, (text_colon _).2 (by decide)⟩,
        (hier_iff hier).2 ⟨_, _, hh⟩⟩, .inr ⟨ascii "?", q, rfl, (text_question _).2 (by decide), hq⟩⟩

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

/-- `isHostPort` decides the values of `Host`. -/
theorem isHostPort_iff (value : Bytes) : isHostPort value = true ↔ Rfc9110.host value :=
  (hostPort_iff value).symm

/-- `isTarget` decides the targets, for a method that is not `CONNECT`. -/
theorem isTarget_iff {method target : Bytes} (hm : method ≠ ascii "CONNECT") :
    isTarget method target = true ↔ ∃ tree, IsTarget method target tree := by
  constructor
  · intro h
    unfold isTarget at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (⟨rfl, rfl⟩ | h) | h
    · exact ⟨_, .asterisk rfl⟩
    · rcases (isOriginForm_iff target).1 h with hp | ⟨path, q, rfl, hp, hq⟩
      · exact ⟨_, .origin hm hp⟩
      · exact ⟨_, .originQuery hm hp hq⟩
    · obtain ⟨_, _, _, _, h⟩ := (absoluteURI_components target).1 ((absoluteURI_iff target).2 h)
      exact ⟨_, .absolute hm h⟩
  · rintro ⟨tree, h⟩
    unfold isTarget
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    cases h with
    | origin _ hp => exact .inl (.inr ((isOriginForm_iff _).2 (.inl hp)))
    | originQuery _ hp hq =>
      exact .inl (.inr ((isOriginForm_iff _).2 (.inr ⟨_, _, rfl, hp, hq⟩)))
    | absolute _ hu =>
      exact .inr ((absoluteURI_iff _).1 ((absoluteURI_components _).2 ⟨_, _, _, _, hu⟩))
    | authority hc _ _ => exact absurd hc hm
    | asterisk ho => exact .inl (.inl ⟨ho, rfl⟩)

/-- The bytes of a target that `isTarget` accepts. -/
theorem isTarget_bytes {method target : Bytes} (h : isTarget method target = true) :
    ∀ b ∈ target, uriClass (ascii ":@/?[]") b = true := by
  have wider : ∀ b : Byte, uriClass (ascii ":@/?") b = true → uriClass (ascii ":@/?[]") b = true := by
    decide
  unfold isTarget at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (⟨-, rfl⟩ | h) | h
  · decide
  · exact fun b hb => wider b (isOriginForm_bytes h b hb)
  · exact isAbsoluteURI_bytes h

end Wandler
