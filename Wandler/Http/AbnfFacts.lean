/-
Facts about the notation of `Wandler/Http/Abnf.lean`, for the proofs that the parsers decide the
rules of the RFCs. Nothing here is part of a specification.

* A rule that only single bytes match is decided byte by byte (`byte_iff`, `rep_byte`).
* `Within rule p`: every byte of every match of `rule` satisfies `p`. This is how a proof learns
  that a part of a message has no delimiter in it.
-/
module

public import Wandler.Http.Abnf

@[expose] public section

namespace Wandler

/-! ## Statements about all bytes are decidable -/

theorem Byte.forall {p : Byte → Prop} (h : ∀ n : Fin 256, p (BitVec.ofFin n)) : ∀ b, p b :=
  fun b => h b.toFin

instance {p : Byte → Prop} [DecidablePred p] : Decidable (∀ b, p b) :=
  decidable_of_iff (∀ n : Fin 256, p (BitVec.ofFin n)) ⟨Byte.forall, fun h _ => h _⟩

set_option maxRecDepth 100000 in
/-- Lower case changes letters only. -/
theorem Byte.toLower_eq {b c : Byte} (h : Byte.toLower b = c) (hc : Byte.isAlpha c = false) :
    b = c := by
  have all : ∀ b : Byte, Byte.isAlpha (Byte.toLower b) = false → b = Byte.toLower b := by decide
  subst h
  exact all b hc

theorem Bytes.toLower_eq {bs cs : Bytes} (h : Bytes.toLower bs = cs)
    (hc : cs.all (fun c => !Byte.isAlpha c) = true) : bs = cs := by
  induction bs generalizing cs with
  | nil => simpa [Bytes.toLower] using h.symm
  | cons b bs ih =>
    cases cs with
    | nil => simp [Bytes.toLower] at h
    | cons c cs =>
      simp only [Bytes.toLower, List.map_cons, List.cons.injEq] at h
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      rw [Byte.toLower_eq h.1 hc.1, ih h.2 hc.2]

namespace Rule

/-! ## What the operators say -/

@[simp] theorem alt_apply (a b : Rule) (bs : Bytes) : (a ||| b) bs ↔ a bs ∨ b bs := Iff.rfl

@[simp] theorem cat_apply (a b : Rule) (bs : Bytes) :
    (a ++ b) bs ↔ ∃ x y : Bytes, bs = x ++ y ∧ a x ∧ b y := Iff.rfl

@[simp] theorem opt_apply (a : Rule) (bs : Bytes) : opt a bs ↔ bs = [] ∨ a bs := Iff.rfl

theorem range_single (lo hi : Nat) (b : Byte) : range lo hi [b] ↔ lo ≤ b.toNat ∧ b.toNat ≤ hi := by
  simp [range]

theorem text_single (s : String) (b : Byte) :
    (text s) [b] ↔ [Byte.toLower b] = Bytes.toLower (ascii s) := by
  simp [text, Bytes.toLower]

/-- A text without letters matches itself only. -/
theorem text_eq (s : String) (bs : Bytes)
    (h : (Bytes.toLower (ascii s)).all (fun c => !Byte.isAlpha c) = true := by decide) :
    (text s) bs ↔ bs = ascii s := by
  constructor
  · intro hbs
    rw [Bytes.toLower_eq hbs h]
    exact (Bytes.toLower_eq rfl h).symm
  · rintro rfl; rfl

theorem cat_assoc (a b c : Rule) (bs : Bytes) : (a ++ b ++ c) bs ↔ (a ++ (b ++ c)) bs := by
  simp only [cat_apply]
  constructor
  · rintro ⟨xy, z, rfl, ⟨x, y, rfl, ha, hb⟩, hc⟩
    exact ⟨x, y ++ z, by simp, ha, y, z, rfl, hb, hc⟩
  · rintro ⟨x, yz, rfl, ha, y, z, rfl, hb, hc⟩
    exact ⟨x ++ y, z, by simp, ⟨x, y, rfl, ha, hb⟩, hc⟩

/-! ## Rules that match single bytes -/

/-- Only single bytes match `r`. -/
def Single (r : Rule) : Prop := ∀ bs, r bs → ∃ b, bs = [b]

theorem Single.range (lo hi : Nat) : Single (range lo hi) := fun _ ⟨b, h, _⟩ => ⟨b, h⟩

theorem Single.alt {a b : Rule} (ha : Single a) (hb : Single b) : Single (a ||| b) :=
  fun bs h => h.elim (ha bs) (hb bs)

theorem Single.text (s : String) (h : (ascii s).length = 1 := by decide) : Single (text s) := by
  intro bs hbs
  have := congrArg List.length hbs
  simp only [Bytes.toLower, List.length_map, h] at this
  match bs, this with
  | [b], _ => exact ⟨b, rfl⟩

/-- A rule for single bytes is the set of the bytes that match it. -/
theorem byte_iff {r : Rule} {p : Byte → Bool} (single : Single r) (h : ∀ b, r [b] ↔ p b = true)
    (bs : Bytes) : r bs ↔ ∃ b, bs = [b] ∧ p b = true := by
  constructor
  · intro hr
    obtain ⟨b, rfl⟩ := single bs hr
    exact ⟨b, rfl, (h b).1 hr⟩
  · rintro ⟨b, rfl, hb⟩
    exact (h b).2 hb

theorem flatten_singletons (bs : Bytes) : (bs.map fun b => [b]).flatten = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih]

/-- A repetition of a rule for single bytes is a string of such bytes, of the right length. -/
theorem rep_byte {r : Rule} {p : Byte → Bool} (h : ∀ bs, r bs ↔ ∃ b, bs = [b] ∧ p b = true)
    (min : Nat) (max : Option Nat) (bs : Bytes) :
    rep min max r bs ↔ min ≤ bs.length ∧ (∀ m ∈ max, bs.length ≤ m) ∧ bs.all p = true := by
  have key : ∀ parts : List Bytes, (∀ part ∈ parts, r part) →
      parts.flatten.length = parts.length ∧ parts.flatten.all p = true := by
    intro parts
    induction parts with
    | nil => simp
    | cons part parts ih =>
      intro hparts
      obtain ⟨b, rfl, hb⟩ := (h part).1 (hparts part (by simp))
      have := ih fun q hq => hparts q (by simp [hq])
      simp [this.1, this.2, hb]
  constructor
  · rintro ⟨parts, rfl, hmin, hmax, hparts⟩
    obtain ⟨hlen, hall⟩ := key parts hparts
    exact ⟨by omega, fun m hm => by have := hmax m hm; omega, hall⟩
  · rintro ⟨hmin, hmax, hall⟩
    refine ⟨bs.map fun b => [b], (flatten_singletons bs).symm, by simpa using hmin,
      by simpa using hmax, ?_⟩
    intro part hpart
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hpart
    exact (h [b]).2 ⟨b, rfl, List.all_eq_true.1 hall b hb⟩

theorem many_byte {r : Rule} {p : Byte → Bool} (h : ∀ bs, r bs ↔ ∃ b, bs = [b] ∧ p b = true)
    (bs : Bytes) : many r bs ↔ bs.all p = true := by
  simp [many, rep_byte h]

theorem many1_byte {r : Rule} {p : Byte → Bool} (h : ∀ bs, r bs ↔ ∃ b, bs = [b] ∧ p b = true)
    (bs : Bytes) : many1 r bs ↔ bs ≠ [] ∧ bs.all p = true := by
  simp only [many1, rep_byte h, Option.mem_def, reduceCtorEq, false_imp_iff, implies_true, true_and,
    and_congr_left_iff]
  intro _
  cases bs <;> simp

theorem times_byte {r : Rule} {p : Byte → Bool} (h : ∀ bs, r bs ↔ ∃ b, bs = [b] ∧ p b = true)
    (n : Nat) (bs : Bytes) : times n r bs ↔ bs.length = n ∧ bs.all p = true := by
  simp only [times, rep_byte h]
  constructor
  · rintro ⟨hmin, hmax, hall⟩
    exact ⟨by have := hmax n rfl; omega, hall⟩
  · rintro ⟨rfl, hall⟩
    exact ⟨Nat.le_refl _, fun m hm => by cases hm; exact Nat.le_refl _, hall⟩

/-! ## Repetitions -/

theorem many_nil (r : Rule) : many r [] := ⟨[], rfl, Nat.zero_le _, by simp, by simp⟩

theorem many_cons {r : Rule} {part rest : Bytes} (hpart : r part) (hrest : many r rest) :
    many r (part ++ rest) := by
  obtain ⟨parts, rfl, -, -, hparts⟩ := hrest
  refine ⟨part :: parts, by simp, Nat.zero_le _, by simp, fun q hq => ?_⟩
  rcases List.mem_cons.1 hq with rfl | hq
  · exact hpart
  · exact hparts q hq

theorem many_single {r : Rule} {part : Bytes} (hpart : r part) : many r part := by
  simpa using many_cons hpart (many_nil r)

theorem many_append {r : Rule} {a b : Bytes} (ha : many r a) (hb : many r b) : many r (a ++ b) := by
  obtain ⟨parts, rfl, -, -, hparts⟩ := ha
  obtain ⟨parts', rfl, -, -, hparts'⟩ := hb
  refine ⟨parts ++ parts', by simp, Nat.zero_le _, by simp, ?_⟩
  intro part hpart
  rcases List.mem_append.1 hpart with h | h
  · exact hparts part h
  · exact hparts' part h

theorem many_mono {r r' : Rule} (h : ∀ bs, r bs → r' bs) {bs : Bytes} (hbs : many r bs) :
    many r' bs := by
  obtain ⟨parts, rfl, hmin, hmax, hparts⟩ := hbs
  exact ⟨parts, rfl, hmin, hmax, fun part hpart => h part (hparts part hpart)⟩

theorem many_congr {r r' : Rule} (h : ∀ bs, r bs ↔ r' bs) (bs : Bytes) : many r bs ↔ many r' bs :=
  ⟨many_mono fun bs => (h bs).1, many_mono fun bs => (h bs).2⟩

/-- `*rule`, by induction on the matches. -/
theorem many_induction {r : Rule} {P : Bytes → Prop} (nil : P [])
    (cons : ∀ part rest, r part → many r rest → P rest → P (part ++ rest)) {bs : Bytes}
    (h : many r bs) : P bs := by
  obtain ⟨parts, rfl, -, -, hparts⟩ := h
  induction parts with
  | nil => exact nil
  | cons part parts ih =>
    have hrest : ∀ q ∈ parts, r q := fun q hq => hparts q (by simp [hq])
    rw [List.flatten_cons]
    exact cons part parts.flatten (hparts part (by simp))
      ⟨parts, rfl, Nat.zero_le _, by simp, hrest⟩ (ih hrest)

theorem many1_iff {r : Rule} (bs : Bytes) :
    many1 r bs ↔ ∃ part rest, bs = part ++ rest ∧ r part ∧ many r rest := by
  constructor
  · rintro ⟨parts, rfl, hmin, -, hparts⟩
    match parts, hmin with
    | part :: parts, _ =>
      exact ⟨part, parts.flatten, by simp, hparts part (by simp),
        parts, rfl, Nat.zero_le _, by simp, fun q hq => hparts q (by simp [hq])⟩
  · rintro ⟨part, rest, rfl, hpart, parts, rfl, -, -, hparts⟩
    refine ⟨part :: parts, by simp, by simp, by simp, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hpart
    · exact hparts q hq

/-- At least one match is any number of matches that is not empty, for a rule that the empty
string does not match. -/
theorem many1_iff_many {r : Rule} (hne : ¬ r []) (bs : Bytes) :
    many1 r bs ↔ many r bs ∧ bs ≠ [] := by
  constructor
  · rintro ⟨parts, rfl, hmin, -, hparts⟩
    refine ⟨⟨parts, rfl, Nat.zero_le _, by simp, hparts⟩, ?_⟩
    match parts, hmin, hparts with
    | part :: parts, _, hparts =>
      intro h
      have : part = [] := by
        rw [List.flatten_cons, List.append_eq_nil_iff] at h
        exact h.1
      exact hne (this ▸ hparts part (by simp))
  · rintro ⟨⟨parts, rfl, -, -, hparts⟩, hbs⟩
    refine ⟨parts, rfl, ?_, by simp, hparts⟩
    cases parts with
    | nil => exact absurd rfl hbs
    | cons _ _ => simp

/-! ## The bytes of a rule -/

/-- Every byte of every match of `r` satisfies `p`. -/
def Within (r : Rule) (p : Byte → Bool) : Prop := ∀ bs, r bs → ∀ b ∈ bs, p b = true

namespace Within
variable {a b r : Rule} {p q : Byte → Bool}

theorem mono (h : Within r p) (hpq : ∀ b, p b = true → q b = true) : Within r q :=
  fun bs hbs b hb => hpq b (h bs hbs b hb)

theorem cat (ha : Within a p) (hb : Within b p) : Within (a ++ b) p := by
  rintro bs ⟨x, y, rfl, hx, hy⟩ c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact ha x hx c hc
  · exact hb y hy c hc

theorem alt (ha : Within a p) (hb : Within b p) : Within (a ||| b) p :=
  fun bs h => h.elim (ha bs) (hb bs)

theorem rep {min : Nat} {max : Option Nat} (h : Within r p) : Within (rep min max r) p := by
  rintro bs ⟨parts, rfl, -, -, hparts⟩ c hc
  obtain ⟨part, hpart, hc⟩ := List.mem_flatten.1 hc
  exact h part (hparts part hpart) c hc

theorem opt (h : Within r p) : Within (opt r) p := by
  rintro bs (rfl | hbs) c hc
  · simp at hc
  · exact h bs hbs c hc

theorem range {lo hi : Nat} (h : ∀ c : Byte, lo ≤ c.toNat ∧ c.toNat ≤ hi → p c = true) :
    Within (range lo hi) p := by
  rintro bs ⟨c, rfl, hc⟩ d hd
  rw [List.mem_singleton.1 hd]
  exact h c hc

theorem text {s : String}
    (h : ∀ c : Byte, Byte.toLower c ∈ Bytes.toLower (ascii s) → p c = true) :
    Within (text s) p := by
  intro bs hbs c hc
  refine h c ?_
  rw [← show Bytes.toLower bs = Bytes.toLower (ascii s) from hbs]
  exact List.mem_map.2 ⟨c, hc, rfl⟩

theorem exact {s : String} (h : (ascii s).all p = true) : Within (exact s) p := by
  intro bs hbs c hc
  rw [show bs = ascii s from hbs] at hc
  exact List.all_eq_true.1 h c hc

theorem of_byte {q : Byte → Bool} (h : ∀ bs, r bs ↔ ∃ c, bs = [c] ∧ q c = true)
    (hqp : ∀ c, q c = true → p c = true) : Within r p := by
  intro bs hbs c hc
  obtain ⟨d, rfl, hd⟩ := (h bs).1 hbs
  rw [List.mem_singleton.1 hc]
  exact hqp d hd

end Within

end Rule

/-- Proves `Single rule` for a rule made of ranges, single characters and `|||`. -/
macro "single" : tactic =>
  `(tactic| repeat (first
    | exact Rule.Single.range _ _ | exact Rule.Single.text _ | apply Rule.Single.alt))

/-- Proves `Within rule p` by the structure of the rule. The rules at the leaves are ranges, texts,
and rules with a lemma among the given ones. -/
syntax "within" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| within) => `(tactic| within [])
  | `(tactic| within [$ts,*]) => do
    let exacts ← ts.getElems.mapM fun t => `(tactic| exact $t)
    let first ← exacts.foldrM (fun t acc => `(tactic| first | $t:tactic | $acc:tactic))
      (← `(tactic| fail "within: no lemma for this rule"))
    `(tactic| repeat (first
      | $first:tactic
      | apply Rule.Within.opt | apply Rule.Within.rep
      | apply Rule.Within.cat | apply Rule.Within.alt
      | (apply Rule.Within.range; decide) | (apply Rule.Within.text; decide)
      | (apply Rule.Within.exact; decide)))

end Wandler
