/-
The Go functions that check a request target and `Host` compute the Lean ones
(`Wandler/Http/Uri.lean`).
-/
module

public import Wandler.Http.Cut
public import Wandler.Framework.Contract
public import Wandler.Proof.Chars

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-! ## The steps of `isEncoded` -/

/-- A byte that is not `%` is checked by itself. -/
theorem isEncoded_other {extra : GoString} {b : w8} (h : ¬ b = W8 37) (rest : GoString) :
    Wandler.isEncoded extra (b :: rest) =
      (((Byte.isUnreserved b).or (Byte.isSubDelim b)).or (extra.contains b) &&
        Wandler.isEncoded extra rest) := by
  have h : ¬ b = 37#8 := h
  cases rest with
  | nil => simp [Wandler.isEncoded, h]
  | cons c rest => cases rest <;> simp [Wandler.isEncoded, h]

/-- After `%` come two hexadecimal digits. -/
theorem isEncoded_percent (extra : GoString) (high low : w8) (rest : GoString) :
    Wandler.isEncoded extra (W8 37 :: high :: low :: rest) =
      (Byte.isHex high && Byte.isHex low && Wandler.isEncoded extra rest) := by
  simp [Wandler.isEncoded]

theorem isEncoded_percent_short (extra : GoString) {rest : GoString} (h : ¬ 2 ≤ rest.length) :
    Wandler.isEncoded extra (W8 37 :: rest) = false := by
  match rest, h with
  | [], _ => simp [Wandler.isEncoded]
  | [_], _ => simp [Wandler.isEncoded]
  | _ :: _ :: _, h => exact absurd (by simp) h

/-! ## The steps of `isScheme` -/

theorem isScheme_snoc {pre : GoString} (h : Wandler.isScheme pre = true) (c : w8) :
    Wandler.isScheme (pre ++ [c]) = Byte.isScheme c := by
  cases pre with
  | nil => cases h
  | cons b pre =>
    simp only [Wandler.isScheme, Bool.and_eq_true] at h
    simp [Wandler.isScheme, h.1, h.2]

theorem isScheme_bad {pre : GoString} (h : Wandler.isScheme pre = true) {c : w8}
    (hc : Byte.isScheme c = false) (post : GoString) :
    Wandler.isScheme (pre ++ c :: post) = false := by
  cases pre with
  | nil => cases h
  | cons b pre => simp [Wandler.isScheme, hc]

/-! ## The steps of `cutColons` and `countH16` -/

theorem cutColons_here (right : GoString) :
    Wandler.cutColons (W8 58 :: W8 58 :: right) = some ([], right) := by
  simp [Wandler.cutColons]

theorem cutColons_next {b : w8} {post : GoString} (h : ¬ (b = W8 58 ∧ post.head? = some (W8 58))) :
    Wandler.cutColons (b :: post) =
      (Wandler.cutColons post).map fun (before, after) => (b :: before, after) :=
  ite_eq_right h

theorem cutColons_some {bs left right : GoString}
    (h : Wandler.cutColons bs = some (left, right)) : bs = left ++ W8 58 :: W8 58 :: right := by
  induction bs generalizing left with
  | nil => cases h
  | cons b bs ih =>
    rw [Wandler.cutColons] at h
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

theorem countH16_eq (dotted : Bool) (bs : GoString) :
    Wandler.countH16 dotted bs =
      match Wandler.cutByte 58 bs with
      | none =>
        if Wandler.isH16 bs then some 1
        else if dotted && Wandler.isIPv4 bs then some 2
        else none
      | some (first, rest) =>
        if Wandler.isH16 first then (Wandler.countH16 dotted rest).map (· + 1) else none := by
  rw [Wandler.countH16]
  split <;> next h => rw [h]

/-! ## The two cases of `isHierPart` -/

theorem isHierPart_slashes (rest : GoString) :
    Wandler.isHierPart (W8 47 :: W8 47 :: rest) =
      match Wandler.cutByte 47 rest with
      | none => Wandler.isAuthority rest
      | some (authority, path) =>
        Wandler.isAuthority authority && Wandler.isEncoded go!":@/" path := by
  rw [show (go!":@/" : GoString) = ascii ":@/" by decide]
  rfl

theorem isHierPart_other {s : GoString} (h : ∀ rest, ¬ s = W8 47 :: W8 47 :: rest) :
    Wandler.isHierPart s = Wandler.isEncoded go!":@/" s := by
  rw [show (go!":@/" : GoString) = ascii ":@/" by decide]
  unfold Wandler.isHierPart
  split
  · exact absurd rfl (h _)
  · rfl

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

namespace github_com.iasakura.wandler

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

/-! ## Cutting -/

theorem wp_cutByte (s : GoString) (sep : w8) :
    {{ (True : IProp GF) }} (App (App (Val (@! cutByte)) (Val #s)) (Val #sep))
    {{ (before after : GoString) (ok : Bool), RET (PairV (PairV #before #after) #ok);
        ⌜Wandler.cutByte sep s = if ok then some (before, after) else none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_string_len as %Hl
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hs" ∷ ⌜s = pre ++ post⌝ ∗
      "%Hcut" ∷ ⌜Wandler.cutByte sep s =
        (Wandler.cutByte sep post).map fun (before, after) => (pre ++ before, after)⌝ :
      IProp GF) $$ [i]
  · iexists [], s
    iframe i
    ipureintro; simp
  wp_for HI
  subst Hs
  cases post with
  | nil =>
    rw [loop_off (not_index_lt pre)]
    wp_auto
    iapply HΦ
    ipureintro
    rw [Hcut]; rfl
  | cons b post =>
    rw [loop_on (index_lt Hl)]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_if_destruct
    · rw [slice_to Hl]
      wp_auto
      wp_apply wp_string_len as %-
      rw [next_index, List.append_cons pre b post, slice_from (by simpa using Hl)]
      wp_auto
      wp_for_post
      iapply HΦ
      ipureintro
      simp_all [Wandler.cutByte]
    · wp_for_post
      iframe
      iexists pre ++ [b], post
      rw [next_index]
      iframe
      ipureintro
      refine ⟨by simp, ?_⟩
      rw [Hcut, Wandler.cutByte, ite_eq_right (by assumption), Option.map_map]
      congr 1; funext x; simp


theorem wp_isEncoded (s extra : GoString) :
    {{ (True : IProp GF) }} (App (App (Val (@! isEncoded)) (Val #s)) (Val #extra))
    {{ RET #(Wandler.isEncoded extra s); True }} := by
  wp_start
  generalize Hr : Wandler.isEncoded extra s = r
  wp_auto
  wp_apply wp_string_len as %Hl
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hs" ∷ ⌜s = pre ++ post⌝ ∗
      "%Hpost" ∷ ⌜Wandler.isEncoded extra post = r⌝ : IProp GF) $$ [i]
  · iexists [], s
    iframe i
    ipureintro; simp [Hr]
  wp_for HI
  subst Hs
  cases post with
  | nil =>
    rw [loop_off (not_index_lt pre)]
    wp_auto
    obtain rfl : true = r := by rw [← Hpost]; rfl
    iapply HΦ; itrivial
  | cons b post =>
    rw [loop_on (index_lt Hl)]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_if_destruct
    · by_cases hlen : 2 ≤ post.length
      · obtain ⟨high, low, post, rfl⟩ : ∃ high low rest, post = high :: low :: rest := by
          match post, hlen with
          | high :: low :: rest, _ => exact ⟨high, low, rest, rfl⟩
        have Hlen : pre.length + post.length + 3 < 2 ^ 63 := by simp at Hl; omega
        rw [decide_false_of (by
          simp only [List.length_append, List.length_cons]; clear Hpost Hr Hl; word)]
        wp_auto
        rw [byte_at_word (k := pre.length + 1) (b := high) (by clear Hpost Hr Hl; word) (by simp)]
        wp_auto
        wp_apply wp_isHex
        cases hh : Byte.isHex high with
        | false =>
          wp_auto
          wp_for_post
          obtain rfl : false = r := by rw [← Hpost, isEncoded_percent, hh]; rfl
          iapply HΦ; itrivial
        | true =>
        wp_auto
        rw [byte_at_word (k := pre.length + 2) (b := low) (by clear Hpost Hr Hl; word) (by simp)]
        wp_auto
        wp_apply wp_isHex
        cases hl : Byte.isHex low with
        | false =>
          wp_auto
          wp_for_post
          obtain rfl : false = r := by rw [← Hpost, isEncoded_percent, hh, hl]; rfl
          iapply HΦ; itrivial
        | true =>
        wp_auto
        wp_for_post
        iframe
        iexists pre ++ [W8 37, high, low], post
        rw [show W64 (pre.length : Int) + W64 3 = W64 ((pre ++ [W8 37, high, low]).length : Int) by
          simp only [List.length_append, List.length_cons, List.length_nil]; clear Hpost Hr Hl; word]
        iframe
        ipureintro
        exact ⟨by simp, by rw [← Hpost, isEncoded_percent, hh, hl]; rfl⟩
      · rw [decide_true_of (by
          simp only [List.length_append, List.length_cons] at Hl ⊢; clear Hpost Hr; word)]
        wp_auto
        wp_for_post
        obtain rfl : false = r := by rw [← Hpost, isEncoded_percent_short extra hlen]
        iapply HΦ; itrivial
    · rw [isEncoded_other Hif] at Hpost
      wp_apply wp_isUnreserved
      cases hu : Byte.isUnreserved b with
      | true =>
        wp_auto
        wp_for_post
        iframe
        iexists pre ++ [b], post
        rw [next_index]
        iframe
        ipureintro
        exact ⟨by simp, by rw [← Hpost, hu]; rfl⟩
      | false =>
      wp_auto
      wp_apply wp_isSubDelim
      cases hs : Byte.isSubDelim b with
      | true =>
        wp_auto
        wp_for_post
        iframe
        iexists pre ++ [b], post
        rw [next_index]
        iframe
        ipureintro
        exact ⟨by simp, by rw [← Hpost, hu, hs]; rfl⟩
      | false =>
      wp_auto
      wp_apply wp_hasByte
      cases hx : extra.contains b with
      | true =>
        wp_auto
        wp_for_post
        iframe
        iexists pre ++ [b], post
        rw [next_index]
        iframe
        ipureintro
        exact ⟨by simp, by rw [← Hpost, hu, hs, hx]; rfl⟩
      | false =>
        wp_auto
        wp_for_post
        obtain rfl : false = r := by rw [← Hpost, hu, hs, hx]; rfl
        iapply HΦ; itrivial

theorem wp_isScheme (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isScheme)) (Val #s))
    {{ RET #(Wandler.isScheme s); True }} := by
  wp_start
  generalize Hr : Wandler.isScheme s = r
  wp_auto
  by_cases Hempty : s = []
  · erw [decide_true_of Hempty]
    wp_auto
    obtain rfl : false = r := by rw [← Hr, Hempty]; rfl
    iapply HΦ; itrivial
  erw [decide_false_of Hempty]
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil Hempty
  wp_auto
  wp_apply wp_isAlpha
  cases Hfirst : Byte.isAlpha first with
  | false =>
    wp_auto
    obtain rfl : false = r := by rw [← Hr]; simp [Wandler.isScheme, Hfirst]
    iapply HΦ; itrivial
  | true =>
  wp_auto
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hs" ∷ ⌜first :: rest = pre ++ post⌝ ∗ "%Hpre" ∷ ⌜Wandler.isScheme pre = true⌝ :
      IProp GF) $$ [i]
  · iexists [first], rest
    iframe i
    ipureintro; simp [Wandler.isScheme, Hfirst]
  wp_for HI
  rw [Hs] at Hr ⊢
  clear Hs
  wp_apply wp_string_len as %Hl
  cases post with
  | nil =>
    rw [loop_end]
    wp_auto
    obtain rfl : true = r := by rw [← Hr, List.append_nil, Hpre]
    iapply HΦ; itrivial
  | cons b post =>
    rw [loop_body Hl]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_apply wp_isSchemeByte
    cases Hb : Byte.isScheme b
    · obtain rfl : false = r := by rw [← Hr, isScheme_bad Hpre Hb]
      wp_auto
      wp_for_post
      iapply HΦ; itrivial
    · wp_auto
      wp_for_post
      iframe
      iexists pre ++ [b], post
      rw [next_index]
      iframe
      ipureintro
      exact ⟨by simp, by rw [isScheme_snoc Hpre, Hb]⟩

/-! ## Addresses in brackets -/

theorem wp_isHexDigits (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isHexDigits)) (Val #s))
    {{ RET #(s.all Byte.isHex); True }} := by
  wp_start
  generalize Hr : s.all Byte.isHex = r
  wp_auto
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hs" ∷ ⌜s = pre ++ post⌝ ∗ "%Hpre" ∷ ⌜pre.all Byte.isHex⌝ : IProp GF) $$ [i]
  · iexists [], s
    iframe i
    ipureintro; simp
  wp_for HI
  subst Hs
  wp_apply wp_string_len as %Hl
  cases post with
  | nil =>
    rw [loop_end]
    wp_auto
    obtain rfl : true = r := by rw [← Hr]; simp [Hpre]
    iapply HΦ; itrivial
  | cons b post =>
    rw [loop_body Hl]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_apply wp_isHex
    cases Hb : Byte.isHex b
    · obtain rfl : false = r := by rw [← Hr]; simp [Hb]
      wp_auto
      wp_for_post
      iapply HΦ; itrivial
    · wp_auto
      wp_for_post
      iframe
      iexists pre ++ [b], post
      rw [next_index]
      iframe
      ipureintro
      simp_all

theorem wp_isDecOctet (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isDecOctet)) (Val #s))
    {{ RET #(Wandler.isDecOctet s); True }} := by
  wp_start
  generalize Hr : Wandler.isDecOctet s = r
  wp_auto
  wp_apply wp_string_len as %Hl
  match s, Hr, Hl with
  | [], Hr, Hl =>
    rw [decide_true_of (by rfl)]
    wp_auto
    obtain rfl : false = r := Hr
    iapply HΦ; itrivial
  | a :: b :: c :: d :: rest, Hr, Hl =>
    rw [decide_false_of (by simp only [List.length_cons] at Hl ⊢; word)]
    wp_auto
    rw [decide_true_of (by simp only [List.length_cons] at Hl ⊢; word)]
    wp_auto
    obtain rfl : false = r := Hr
    iapply HΦ; itrivial
  | [a], Hr, Hl =>
    rw [decide_false_of (by simp)]
    wp_auto
    rw [decide_false_of (by simp)]
    wp_auto
    wp_apply wp_isDigits
    rw [show List.all [a] Byte.isDigit = Byte.isDigit a by simp]
    obtain rfl : Byte.isDigit a = r := Hr
    cases Hd : Byte.isDigit a with
    | false => wp_auto; iapply HΦ; itrivial
    | true =>
      wp_auto
      rw [decide_true_of (by rfl)]
      wp_auto
      iapply HΦ; itrivial
  | [a, b], Hr, Hl =>
    rw [decide_false_of (by simp)]
    wp_auto
    rw [decide_false_of (by simp)]
    wp_auto
    wp_apply wp_isDigits
    rw [show List.all [a, b] Byte.isDigit = (Byte.isDigit a && Byte.isDigit b) by simp]
    cases Hd : Byte.isDigit a && Byte.isDigit b with
    | false =>
      wp_auto
      obtain rfl : false = r := by rw [← Hr, Wandler.isDecOctet, Hd, Bool.false_and]
      iapply HΦ; itrivial
    | true =>
      wp_auto
      rw [decide_false_of (by simp)]
      wp_auto
      rw [decide_true_of (by rfl)]
      wp_auto
      obtain rfl : (!decide (a = W8 48)) = r := by
        rw [← Hr, Wandler.isDecOctet, Hd, Bool.true_and]; exact (_root_.decide_not).symm
      iapply HΦ; itrivial
  | [a, b, c], Hr, Hl =>
    rw [decide_false_of (by simp)]
    wp_auto
    rw [decide_false_of (by simp)]
    wp_auto
    wp_apply wp_isDigits
    rw [show List.all [a, b, c] Byte.isDigit =
      (Byte.isDigit a && Byte.isDigit b && Byte.isDigit c) by simp [Bool.and_assoc]]
    cases Hd : Byte.isDigit a && Byte.isDigit b && Byte.isDigit c with
    | false =>
      wp_auto
      obtain rfl : false = r := by rw [← Hr, Wandler.isDecOctet, Hd, Bool.false_and]
      iapply HΦ; itrivial
    | true =>
    wp_auto
    rw [Wandler.isDecOctet, Hd, Bool.true_and] at Hr
    rw [decide_false_of (by simp)]
    wp_auto
    rw [decide_false_of (by simp)]
    wp_auto
    by_cases H1 : a = W8 49
    · rw [decide_true_of H1]
      wp_auto
      obtain rfl : true = r := by rw [← Hr, decide_true_of (show a = 49 from H1), Bool.true_or]
      iapply HΦ; itrivial
    rw [decide_false_of H1]
    wp_auto
    rw [decide_false_of (show ¬ a = 49 from H1), Bool.false_or] at Hr
    by_cases H2 : a = W8 50
    case neg =>
      rw [decide_false_of H2]
      wp_auto
      obtain rfl : false = r := by rw [← Hr, decide_false_of (show ¬ a = 50 from H2), Bool.false_and]
      iapply HΦ; itrivial
    rw [decide_true_of H2]
    wp_auto
    rw [decide_true_of (show a = 50 from H2), Bool.true_and] at Hr
    by_cases H3 : b.toNat < 53
    · rw [decide_true_of (by word)]
      wp_auto
      obtain rfl : true = r := by rw [← Hr, decide_true_of H3, Bool.true_or]
      iapply HΦ; itrivial
    rw [decide_false_of (by word)]
    wp_auto
    rw [decide_false_of H3, Bool.false_or] at Hr
    by_cases H4 : b = W8 53
    case neg =>
      rw [decide_false_of H4]
      wp_auto
      obtain rfl : false = r := by rw [← Hr, decide_false_of (show ¬ b = 53 from H4), Bool.false_and]
      iapply HΦ; itrivial
    rw [decide_true_of H4]
    wp_auto
    rw [decide_true_of (show b = 53 from H4), Bool.true_and] at Hr
    rw [show decide (uint.Z c ≤ uint.Z (W8 53)) = r by
      rw [← Hr]; exact decide_eq_decide.2 (by constructor <;> intro <;> word)]
    iapply HΦ; itrivial

theorem wp_isIPv4 (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isIPv4)) (Val #s))
    {{ RET #(Wandler.isIPv4 s); True }} := by
  wp_start
  generalize Hr : Wandler.isIPv4 s = r
  rw [Wandler.isIPv4] at Hr
  wp_auto
  ihave HI : (∃ (k : Nat) (left : GoString), "i" ∷ i_ptr ↦ W64 (k : Int) ∗
      "rest" ∷ rest_ptr ↦ left ∗ "%Hk" ∷ ⌜k ≤ 3⌝ ∗
      "%Hleft" ∷ ⌜Wandler.isDotted (3 - k) left = r⌝ : IProp GF) $$ [i rest]
  · iexists 0, s
    iframe
    ipureintro; exact ⟨by decide, Hr⟩
  wp_for HI
  by_cases Hthree : k = 3
  · subst Hthree
    rw [loop_off (by decide)]
    wp_auto
    wp_apply wp_isDecOctet
    obtain rfl : Wandler.isDecOctet left = r := Hleft
    iapply HΦ; itrivial
  · rw [loop_on (by word)]
    wp_auto
    wp_apply wp_cutByte as %octet %after %found %Hcut
    rw [show 3 - k = (3 - (k + 1)) + 1 by omega, Wandler.isDotted,
      show Wandler.cutByte 46 left = _ from Hcut] at Hleft
    cases found with
    | false =>
      wp_auto
      wp_for_post
      obtain rfl : false = r := Hleft
      iapply HΦ; itrivial
    | true =>
      replace Hleft : (Wandler.isDecOctet octet && Wandler.isDotted (3 - (k + 1)) after) = r := Hleft
      wp_auto
      wp_apply wp_isDecOctet
      cases Ho : Wandler.isDecOctet octet with
      | false =>
        wp_auto
        wp_for_post
        obtain rfl : false = r := by rw [← Hleft, Ho, Bool.false_and]
        iapply HΦ; itrivial
      | true =>
        wp_auto
        wp_for_post
        iframe
        iexists k + 1, after
        rw [show W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) by word]
        iframe
        ipureintro
        exact ⟨by omega, by rw [← Hleft, Ho, Bool.true_and]⟩

theorem wp_isH16 (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isH16)) (Val #s))
    {{ RET #(Wandler.isH16 s); True }} := by
  wp_start
  generalize Hr : Wandler.isH16 s = r
  rw [Wandler.isH16] at Hr
  wp_auto
  by_cases Hempty : s = []
  · erw [decide_true_of Hempty]
    wp_auto
    obtain rfl : false = r := by rw [← Hr, Hempty]; rfl
    iapply HΦ; itrivial
  erw [decide_false_of Hempty]
  wp_auto
  wp_apply wp_string_len as %Hl
  by_cases Hfour : s.length ≤ 4
  · rw [decide_true_of (by word)]
    wp_auto
    wp_apply wp_isHexDigits
    obtain rfl : s.all Byte.isHex = r := by rw [← Hr]; simp [Hempty, Hfour]
    iapply HΦ; itrivial
  · rw [decide_false_of (by word)]
    wp_auto
    obtain rfl : false = r := by rw [← Hr]; simp [Hfour]
    iapply HΦ; itrivial

theorem wp_countH16 (s : GoString) (dotted : Bool) :
    {{ (True : IProp GF) }} (App (App (Val (@! countH16)) (Val #s)) (Val #dotted))
    {{ (n : Nat) (ok : Bool), RET (PairV #(W64 (n : Int)) #ok);
        ⌜Wandler.countH16 dotted s = (if ok then some n else none) ∧ n ≤ s.length + 2⌝ }} := by
  wp_start
  wp_auto
  ihave HI : (∃ (k : Nat) (left : GoString), "n" ∷ n_ptr ↦ W64 (k : Int) ∗
      "rest" ∷ rest_ptr ↦ left ∗ "%Hk" ∷ ⌜k + left.length ≤ s.length⌝ ∗
      "%Hleft" ∷ ⌜Wandler.countH16 dotted s = (Wandler.countH16 dotted left).map (· + k)⌝ :
      IProp GF) $$ [n rest]
  · iexists 0, s
    iframe
    ipureintro; simp
  wp_for HI
  wp_apply wp_cutByte as %first %after %found %Hcut
  rw [countH16_eq dotted left, show Wandler.cutByte 58 left = _ from Hcut] at Hleft
  cases found with
  | false =>
    wp_auto
    wp_apply wp_isH16
    cases Hh : Wandler.isH16 left with
    | true =>
      wp_auto
      wp_for_post
      rw [show W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) by word]
      iapply HΦ
      ipureintro
      refine ⟨?_, by omega⟩
      rw [Hleft]; simp [Hh, Nat.add_comm]
    | false =>
      wp_auto
      cases dotted with
      | false =>
        wp_auto
        wp_for_post
        iapply HΦ
        ipureintro
        refine ⟨?_, Nat.zero_le _⟩
        rw [Hleft]; simp [Hh]
      | true =>
        wp_auto
        wp_apply wp_isIPv4
        cases Hv : Wandler.isIPv4 left with
        | true =>
          wp_auto
          wp_for_post
          rw [show W64 (k : Int) + W64 2 = W64 ((k + 2 : Nat) : Int) by word]
          iapply HΦ
          ipureintro
          refine ⟨?_, by omega⟩
          rw [Hleft]; simp [Hh, Hv, Nat.add_comm]
        | false =>
          wp_auto
          wp_for_post
          iapply HΦ
          ipureintro
          refine ⟨?_, Nat.zero_le _⟩
          rw [Hleft]; simp [Hh, Hv]
  | true =>
    wp_auto
    wp_apply wp_isH16
    cases Hh : Wandler.isH16 first with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ
      ipureintro
      refine ⟨?_, Nat.zero_le _⟩
      rw [Hleft]; simp [Hh]
    | true =>
      wp_auto
      wp_for_post
      iframe
      iexists k + 1, after
      rw [show W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) by word]
      iframe
      ipureintro
      have := Wandler.cutByte_rest_lt Hcut
      refine ⟨by omega, ?_⟩
      rw [Hleft]
      simp only [Hh, ↓reduceIte, Option.map_map]
      congr 1; funext x; simp; omega

theorem wp_countPart (s : GoString) (dotted : Bool) :
    {{ (True : IProp GF) }} (App (App (Val (@! countPart)) (Val #s)) (Val #dotted))
    {{ (n : Nat) (ok : Bool), RET (PairV #(W64 (n : Int)) #ok);
        ⌜Wandler.countPart dotted s = (if ok then some n else none) ∧ n ≤ s.length + 2⌝ }} := by
  wp_start
  wp_auto
  by_cases Hempty : s = []
  · erw [decide_true_of Hempty]
    wp_auto
    iapply HΦ
    ipureintro
    exact ⟨by rw [Hempty]; rfl, Nat.zero_le _⟩
  erw [decide_false_of Hempty]
  wp_auto
  wp_apply wp_countH16 as %n %ok %H
  iapply HΦ
  ipureintro
  rwa [Wandler.countPart, ite_eq_right Hempty]

theorem wp_cutColons (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! cutColons)) (Val #s))
    {{ (before after : GoString) (ok : Bool), RET (PairV (PairV #before #after) #ok);
        ⌜Wandler.cutColons s = (if ok then some (before, after) else none) ∧ s.length < 2 ^ 63⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_string_len as %Hl
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hs" ∷ ⌜s = pre ++ post⌝ ∗
      "%Hcut" ∷ ⌜Wandler.cutColons s =
        (Wandler.cutColons post).map fun (before, after) => (pre ++ before, after)⌝ :
      IProp GF) $$ [i]
  · iexists [], s
    iframe i
    ipureintro; simp
  wp_for HI
  subst Hs
  cases post with
  | nil =>
    rw [loop_off (not_index_lt pre)]
    wp_auto
    iapply HΦ
    ipureintro
    exact ⟨by rw [Hcut]; rfl, Hl⟩
  | cons b post =>
    have Hlen : pre.length + post.length + 1 < 2 ^ 63 := by
      simp only [List.length_append, List.length_cons] at Hl; omega
    rw [loop_on (index_lt Hl)]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_join (v := #(decide (b = W8 58 ∧ ¬ post = []))) at
      (if: #(decide (b = W8 58)) then _ else #false) with [i s n]
    · by_cases Hb : b = W8 58
      case neg =>
        rw [decide_false_of Hb, decide_false_of (fun h => Hb h.1)]
        wp_auto
        iframe; ipureintro; rfl
      rw [decide_true_of Hb]
      wp_auto
      iframe
      ipureintro
      refine congrArg _ (decide_eq_decide.2 ?_)
      simp only [Hb, true_and, ← List.length_pos_iff]
      simp only [List.length_append, List.length_cons]
      clear Hcut Hl Hb
      constructor <;> intro <;> word
    wp_join (v := #(decide (b = W8 58 ∧ post.head? = some (W8 58)))) at
      (if: #(decide (b = W8 58 ∧ ¬ post = [])) then _ else #false) with [i s n]
    · by_cases Hb : b = W8 58 ∧ ¬ post = []
      case neg =>
        rw [decide_false_of Hb, decide_false_of (fun h => Hb ⟨h.1, fun e => by
          rw [e] at h; cases h.2⟩)]
        wp_auto
        iframe; ipureintro; rfl
      obtain ⟨c, post, rfl⟩ := List.exists_cons_of_ne_nil Hb.2
      rw [decide_true_of Hb]
      wp_auto
      rw [byte_at_word (k := pre.length + 1) (b := c)
        (by simp only [List.length_cons] at Hlen; clear Hcut Hl Hb; word) (by simp)]
      wp_auto
      iframe
      ipureintro
      refine congrArg _ (decide_eq_decide.2 ?_)
      exact ⟨fun h => ⟨Hb.1, congrArg some h⟩, fun h => Option.some.inj h.2⟩
    by_cases Hhere : b = W8 58 ∧ post.head? = some (W8 58)
    · obtain ⟨rfl, Hhead⟩ := Hhere
      obtain ⟨post, rfl⟩ : ∃ rest, post = W8 58 :: rest := by
        cases post with
        | nil => cases Hhead
        | cons c post => cases Hhead; exact ⟨post, rfl⟩
      rw [decide_true_of ⟨rfl, rfl⟩]
      wp_auto
      rw [slice_to Hl]
      wp_auto
      wp_apply wp_string_len as %-
      rw [slice_from_word (k := pre.length + 2) (r := post) Hl
        (by simp only [List.length_cons] at Hlen; clear Hcut Hl; word)
        (by simp only [List.length_append, List.length_cons]; omega) (by simp)]
      wp_auto
      wp_for_post
      iapply HΦ
      ipureintro
      refine ⟨?_, Hl⟩
      rw [Hcut, cutColons_here]; simp
    · rw [decide_false_of Hhere]
      wp_auto
      wp_for_post
      iframe
      iexists pre ++ [b], post
      rw [next_index]
      iframe
      ipureintro
      refine ⟨by simp, ?_⟩
      rw [Hcut, cutColons_next Hhere, Option.map_map]
      congr 1; funext x; simp

theorem wp_isIPv6 (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isIPv6)) (Val #s))
    {{ RET #(Wandler.isIPv6 s); True }} := by
  wp_start
  generalize Hr : Wandler.isIPv6 s = r
  rw [Wandler.isIPv6] at Hr
  wp_auto
  wp_apply wp_cutColons as %left %right %found %Hcut
  obtain ⟨Hcut, Hl⟩ := Hcut
  rw [Hcut] at Hr
  cases found with
  | false =>
    wp_auto
    wp_apply wp_countH16 as %n %ok %Hn
    obtain ⟨Hn, Hle⟩ := Hn
    replace Hr : decide (Wandler.countH16 true s = some 8) = r := Hr
    cases ok with
    | false =>
      wp_auto
      obtain rfl : false = r := by rw [← Hr, Hn]; rfl
      iapply HΦ; itrivial
    | true =>
      wp_auto
      obtain rfl : decide (W64 (n : Int) = W64 8) = r := by
        rw [← Hr, Hn]
        refine decide_eq_decide.2 ?_
        simp only [↓reduceIte, Option.some.injEq]
        constructor
        · intro h; word
        · rintro rfl; rfl
      iapply HΦ; itrivial
  | true =>
    replace Hr : (match Wandler.countPart false left, Wandler.countPart true right with
      | some a, some b => decide (a + b ≤ 7)
      | _, _ => false) = r := Hr
    have Hlen := congrArg List.length (cutColons_some Hcut)
    simp only [List.length_append, List.length_cons] at Hlen
    wp_auto
    wp_apply wp_countPart as %a %ok %Ha
    obtain ⟨Ha, Hale⟩ := Ha
    rw [Ha] at Hr
    cases ok with
    | false =>
      wp_auto
      obtain rfl : false = r := Hr
      iapply HΦ; itrivial
    | true =>
    wp_auto
    wp_apply wp_countPart as %b %ok %Hb
    obtain ⟨Hb, Hble⟩ := Hb
    rw [Hb] at Hr
    cases ok with
    | false =>
      wp_auto
      obtain rfl : false = r := Hr
      iapply HΦ; itrivial
    | true =>
      replace Hr : decide (a + b ≤ 7) = r := Hr
      wp_auto
      rw [show decide (uint.Z (W64 (a : Int) + W64 (b : Int)) ≤ uint.Z (W64 7)) = r by
        rw [← Hr]; exact decide_eq_decide.2 (by constructor <;> intro <;> word)]
      iapply HΦ; itrivial

omit [GooseSemantics] [GooseInterp] in
/-- `s[1:]`. -/
theorem slice_from_one {b : w8} {s : GoString} {e : Expr} (h : (b :: s).length < 2 ^ 63) :
    (if 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z (W64 ((b :: s).length : Int)) ∧
        sint.Z (W64 ((b :: s).length : Int)) ≤ ((b :: s).length : Int) then
      Val #(((b :: s).drop 1).take (sint.nat (W64 ((b :: s).length : Int)) - 1))
      else e) = Val #s := by
  have hs : sint.Z (W64 ((b :: s).length : Int)) = ((b :: s).length : Int) := by word
  have h1 : sint.Z (W64 1) = 1 := by rfl
  rw [ite_eq_left (by simp only [List.length_cons] at hs ⊢; omega),
    show sint.nat (W64 ((b :: s).length : Int)) = (b :: s).length by word,
    List.take_of_length_le (by simp), List.drop_one, List.tail_cons]

theorem wp_isIPvFuture (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isIPvFuture)) (Val #s))
    {{ RET #(Wandler.isIPvFuture s); True }} := by
  wp_start
  generalize Hr : Wandler.isIPvFuture s = r
  wp_auto
  cases s with
  | nil =>
    erw [decide_true_of rfl]
    wp_auto
    obtain rfl : false = r := Hr
    iapply HΦ; itrivial
  | cons v rest =>
  erw [decide_false_of (by simp)]
  wp_auto
  wp_apply wp_toLower
  replace Hr : (decide (Byte.toLower v = W8 118) && match Wandler.cutByte 46 rest with
    | none => false
    | some (version, address) =>
      version ≠ [] && version.all Byte.isHex && address ≠ [] && !address.contains (W8 37) &&
        Wandler.isEncoded (ascii ":") address) = r := Hr
  by_cases Hv : Byte.toLower v = W8 118
  case neg =>
    rw [decide_false_of Hv]
    rw [decide_false_of Hv, Bool.false_and] at Hr
    wp_auto
    subst Hr
    iapply HΦ; itrivial
  rw [decide_true_of Hv]
  rw [decide_true_of Hv, Bool.true_and, show ascii ":" = go!":" by decide] at Hr
  wp_auto
  wp_apply wp_string_len as %Hl
  rw [slice_from_one Hl]
  wp_apply wp_cutByte as %version %address %found %Hcut
  rw [show Wandler.cutByte 46 rest = _ from Hcut] at Hr
  cases found with
  | false =>
    wp_auto
    obtain rfl : false = r := Hr
    iapply HΦ; itrivial
  | true =>
  replace Hr : (version ≠ [] && version.all Byte.isHex && address ≠ [] &&
    !address.contains (W8 37) && Wandler.isEncoded go!":" address) = r := Hr
  wp_auto
  by_cases Hne : version = []
  · erw [decide_true_of Hne]
    wp_auto
    obtain rfl : false = r := by rw [← Hr]; simp [Hne]
    iapply HΦ; itrivial
  erw [decide_false_of Hne]
  wp_auto
  wp_apply wp_isHexDigits
  cases Hh : version.all Byte.isHex with
  | false =>
    wp_auto
    obtain rfl : false = r := by rw [← Hr, Hh]; simp
    iapply HΦ; itrivial
  | true =>
  wp_auto
  by_cases Hne' : address = []
  · erw [decide_true_of Hne']
    wp_auto
    obtain rfl : false = r := by rw [← Hr]; simp [Hne']
    iapply HΦ; itrivial
  erw [decide_false_of Hne']
  wp_auto
  wp_apply wp_hasByte
  cases Hp : address.contains (W8 37) with
  | true =>
    wp_auto
    obtain rfl : false = r := by rw [← Hr, Hp]; simp
    iapply HΦ; itrivial
  | false =>
    wp_auto
    wp_apply wp_isEncoded
    obtain rfl : Wandler.isEncoded go!":" address = r := by
      rw [← Hr, Hh, Hp]; simp [Hne, Hne']
    iapply HΦ; itrivial

/-! ## Hosts and targets -/

theorem wp_isHostPort (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isHostPort)) (Val #s))
    {{ RET #(Wandler.isHostPort s); True }} := by
  wp_start
  generalize Hr : Wandler.isHostPort s = r
  rw [Wandler.isHostPort] at Hr
  wp_auto
  wp_join (v := #(decide (s.head? = some (W8 91)))) at
    (if: #(!decide (s = [])) then _ else #false) with [s]
  · cases s with
    | nil =>
      wp_auto
      iframe; ipureintro; rfl
    | cons b s =>
      wp_auto
      iframe
      ipureintro
      exact congrArg _ (decide_eq_decide.2 ⟨fun h => congrArg some h, Option.some.inj⟩)
  by_cases Hopen : s.head? = some (W8 91)
  · obtain ⟨s, rfl⟩ : ∃ rest, s = W8 91 :: rest := by
      cases s with
      | nil => cases Hopen
      | cons b s => cases Hopen; exact ⟨s, rfl⟩
    rw [decide_true_of Hopen]
    rw [ite_eq_left (show (W8 91 :: s).head? = some 91 from Hopen), List.tail_cons] at Hr
    wp_auto
    wp_apply wp_string_len as %Hl
    rw [slice_from_one Hl]
    wp_apply wp_cutByte as %address %rest %found %Hcut
    rw [show Wandler.cutByte 93 s = _ from Hcut] at Hr
    cases found with
    | false =>
      wp_auto
      obtain rfl : false = r := Hr
      iapply HΦ; itrivial
    | true =>
    replace Hr : (Bool.or (Wandler.isIPv6 address) (Wandler.isIPvFuture address) &&
      Bool.or (decide (rest = []))
        (decide (rest.head? = some (W8 58)) && rest.tail.all Byte.isDigit)) = r := Hr
    wp_auto
    wp_join (v := #(!Bool.or (Wandler.isIPv6 address) (Wandler.isIPvFuture address))) at
      (if: _ then _ else #false) with [address]
    · wp_apply wp_isIPv6
      cases Wandler.isIPv6 address with
      | true =>
        wp_auto
        iframe; ipureintro; rfl
      | false =>
        wp_auto
        wp_apply wp_isIPvFuture
        iframe; ipureintro; rfl
    cases Ha : Bool.or (Wandler.isIPv6 address) (Wandler.isIPvFuture address) with
    | false =>
      wp_auto
      obtain rfl : false = r := by rw [← Hr, Ha, Bool.false_and]
      iapply HΦ; itrivial
    | true =>
    rw [Ha, Bool.true_and] at Hr
    wp_auto
    cases rest with
    | nil =>
      erw [decide_true_of rfl]
      wp_auto
      obtain rfl : true = r := Hr
      iapply HΦ; itrivial
    | cons b rest =>
      erw [decide_false_of (by simp)]
      wp_auto
      replace Hr : (decide (b = W8 58) && rest.all Byte.isDigit) = r := by
        rw [← Hr]; simp
      by_cases Hb : b = W8 58
      · rw [decide_true_of Hb]
        rw [decide_true_of Hb, Bool.true_and] at Hr
        wp_auto
        wp_apply wp_string_len as %Hl'
        rw [slice_from_one Hl']
        wp_apply wp_isDigits
        subst Hr
        iapply HΦ; itrivial
      · rw [decide_false_of Hb]
        rw [decide_false_of Hb, Bool.false_and] at Hr
        wp_auto
        subst Hr
        iapply HΦ; itrivial
  rw [decide_false_of Hopen]
  rw [ite_eq_right (show ¬ s.head? = some 91 from Hopen)] at Hr
  wp_auto
  wp_apply wp_cutByte as %host %port %found %Hcut
  rw [show Wandler.cutByte 58 s = _ from Hcut] at Hr
  cases found with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at Hr
    wp_auto
    wp_apply wp_isEncoded
    subst Hr
    iapply HΦ; itrivial
  | true =>
    simp only [↓reduceIte] at Hr
    wp_auto
    wp_apply wp_isEncoded
    cases He : Wandler.isEncoded [] host with
    | false =>
      wp_auto
      obtain rfl : false = r := by rw [← Hr, He]
      iapply HΦ; itrivial
    | true =>
      wp_auto
      wp_apply wp_isDigits
      obtain rfl : port.all Byte.isDigit = r := by rw [← Hr, He]
      iapply HΦ; itrivial

theorem wp_isAuthority (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isAuthority)) (Val #s))
    {{ RET #(Wandler.isAuthority s); True }} := by
  wp_start
  generalize Hr : Wandler.isAuthority s = r
  rw [Wandler.isAuthority, show ascii ":" = go!":" by decide] at Hr
  wp_auto
  wp_apply wp_cutByte as %userinfo %rest %found %Hcut
  rw [show Wandler.cutByte 64 s = _ from Hcut] at Hr
  cases found with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at Hr
    wp_auto
    wp_apply wp_isHostPort
    subst Hr
    iapply HΦ; itrivial
  | true =>
    simp only [↓reduceIte] at Hr
    wp_auto
    wp_apply wp_isEncoded
    cases He : Wandler.isEncoded go!":" userinfo with
    | false =>
      wp_auto
      obtain rfl : false = r := by rw [← Hr, He]
      iapply HΦ; itrivial
    | true =>
      wp_auto
      wp_apply wp_isHostPort
      obtain rfl : Wandler.isHostPort rest = r := by rw [← Hr, He]
      iapply HΦ; itrivial

omit [GooseSemantics] [GooseInterp] in
/-- `s[2:]`. -/
theorem slice_from_two {s r : GoString} {e : Expr} (h : s.length < 2 ^ 63) (hk : 2 ≤ s.length)
    (hr : s.drop 2 = r) :
    (if 0 ≤ sint.Z (W64 2) ∧ sint.Z (W64 2) ≤ sint.Z (W64 (s.length : Int)) ∧
        sint.Z (W64 (s.length : Int)) ≤ (s.length : Int) then
      Val #((s.drop 2).take (sint.nat (W64 (s.length : Int)) - 2))
      else e) = Val #r := by
  have hs : sint.Z (W64 (s.length : Int)) = (s.length : Int) := by word
  have h2 : sint.Z (W64 2) = 2 := by rfl
  rw [ite_eq_left (by omega), show sint.nat (W64 (s.length : Int)) = s.length by word,
    List.take_of_length_le (by simp), hr]

theorem wp_isHierPart (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isHierPart)) (Val #s))
    {{ RET #(Wandler.isHierPart s); True }} := by
  wp_start
  generalize Hr : Wandler.isHierPart s = r
  wp_auto
  wp_apply wp_string_len as %Hl
  match s, Hr, Hl with
  | [], Hr, Hl =>
    rw [decide_false_of (by simp)]
    wp_auto
    wp_apply wp_isEncoded
    obtain rfl : Wandler.isEncoded go!":@/" [] = r := by
      rw [← Hr, isHierPart_other (by simp)]
    iapply HΦ; itrivial
  | [b], Hr, Hl =>
    rw [decide_false_of (by simp)]
    wp_auto
    wp_apply wp_isEncoded
    obtain rfl : Wandler.isEncoded go!":@/" [b] = r := by
      rw [← Hr, isHierPart_other (by simp)]
    iapply HΦ; itrivial
  | first :: second :: rest, Hr, Hl =>
    rw [decide_true_of (by simp only [List.length_cons] at Hl ⊢; word)]
    wp_auto
    by_cases H0 : first = W8 47
    case neg =>
      rw [decide_false_of H0]
      wp_auto
      wp_apply wp_isEncoded
      obtain rfl : Wandler.isEncoded go!":@/" (first :: second :: rest) = r := by
        rw [← Hr, isHierPart_other (fun _ h => H0 (List.cons.inj h).1)]
      iapply HΦ; itrivial
    rw [decide_true_of H0]
    wp_auto
    by_cases H1 : second = W8 47
    case neg =>
      rw [decide_false_of H1]
      wp_auto
      wp_apply wp_isEncoded
      obtain rfl : Wandler.isEncoded go!":@/" (first :: second :: rest) = r := by
        rw [← Hr, isHierPart_other (fun _ h => H1 (List.cons.inj (List.cons.inj h).2).1)]
      iapply HΦ; itrivial
    rw [decide_true_of H1]
    subst H0 H1
    rw [isHierPart_slashes] at Hr
    wp_auto
    wp_apply wp_string_len as %-
    rw [slice_from_two (r := rest) Hl (by simp) rfl]
    wp_apply wp_cutByte as %authority %path %found %Hcut
    rw [show Wandler.cutByte 47 rest = _ from Hcut] at Hr
    cases found with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at Hr
      wp_auto
      wp_apply wp_string_len as %-
      rw [slice_from_two (r := rest) Hl (by simp) rfl]
      wp_apply wp_isAuthority
      subst Hr
      iapply HΦ; itrivial
    | true =>
      simp only [↓reduceIte] at Hr
      wp_auto
      wp_apply wp_isAuthority
      cases Ha : Wandler.isAuthority authority with
      | false =>
        wp_auto
        obtain rfl : false = r := by rw [← Hr, Ha]
        iapply HΦ; itrivial
      | true =>
        wp_auto
        wp_apply wp_isEncoded
        obtain rfl : Wandler.isEncoded go!":@/" path = r := by rw [← Hr, Ha]
        iapply HΦ; itrivial

theorem wp_isAbsoluteURI (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isAbsoluteURI)) (Val #s))
    {{ RET #(Wandler.isAbsoluteURI s); True }} := by
  wp_start
  generalize Hr : Wandler.isAbsoluteURI s = r
  rw [Wandler.isAbsoluteURI, show ascii ":@/?" = go!":@/?" by decide] at Hr
  wp_auto
  wp_apply wp_cutByte as %scheme %rest %found %Hcut
  rw [show Wandler.cutByte 58 s = _ from Hcut] at Hr
  cases found with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at Hr
    wp_auto
    subst Hr
    iapply HΦ; itrivial
  | true =>
  simp only [↓reduceIte] at Hr
  wp_auto
  wp_apply wp_isScheme
  cases Hs : Wandler.isScheme scheme with
  | false =>
    wp_auto
    obtain rfl : false = r := by rw [← Hr, Hs]
    iapply HΦ; itrivial
  | true =>
  rw [Hs, Bool.true_and] at Hr
  wp_auto
  wp_apply wp_cutByte as %hier %query %found %Hcut'
  rw [show Wandler.cutByte 63 rest = _ from Hcut'] at Hr
  cases found with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at Hr
    wp_auto
    wp_apply wp_isHierPart
    subst Hr
    iapply HΦ; itrivial
  | true =>
    simp only [↓reduceIte] at Hr
    wp_auto
    wp_apply wp_isHierPart
    cases Hh : Wandler.isHierPart hier with
    | false =>
      wp_auto
      obtain rfl : false = r := by rw [← Hr, Hh]
      iapply HΦ; itrivial
    | true =>
      wp_auto
      wp_apply wp_isEncoded
      obtain rfl : Wandler.isEncoded go!":@/?" query = r := by rw [← Hr, Hh]
      iapply HΦ; itrivial

theorem wp_isOriginForm (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isOriginForm)) (Val #s))
    {{ RET #(Wandler.isOriginForm s); True }} := by
  wp_start
  generalize Hr : Wandler.isOriginForm s = r
  rw [Wandler.isOriginForm, show ascii ":@/" = go!":@/" by decide,
    show ascii ":@/?" = go!":@/?" by decide] at Hr
  wp_auto
  by_cases Hempty : s = []
  · erw [decide_true_of Hempty]
    wp_auto
    obtain rfl : false = r := by rw [← Hr, Hempty]; rfl
    iapply HΦ; itrivial
  erw [decide_false_of Hempty]
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil Hempty
  wp_auto
  wp_if_destruct
  · wp_apply wp_cutByte as %path %query %found %Hcut
    rw [show Wandler.cutByte 63 (W8 47 :: rest) = _ from Hcut,
      decide_true_of (show (W8 47 :: rest).head? = some 47 from rfl), Bool.true_and] at Hr
    cases found with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at Hr
      wp_auto
      wp_apply wp_isEncoded
      subst Hr
      iapply HΦ; itrivial
    | true =>
      simp only [↓reduceIte] at Hr
      wp_auto
      wp_apply wp_isEncoded
      cases He : Wandler.isEncoded go!":@/" path with
      | false =>
        wp_auto
        obtain rfl : false = r := by rw [← Hr, He]
        iapply HΦ; itrivial
      | true =>
        wp_auto
        wp_apply wp_isEncoded
        obtain rfl : Wandler.isEncoded go!":@/?" query = r := by rw [← Hr, He]
        iapply HΦ; itrivial
  · have Hne : ¬ (first :: rest).head? = some (47 : Wandler.Byte) :=
      fun h => Hif (Option.some.inj h)
    obtain rfl : false = r := by rw [← Hr, decide_false_of Hne, Bool.false_and]
    iapply HΦ; itrivial

theorem wp_isTarget (method s : GoString) :
    {{ (True : IProp GF) }} (App (App (Val (@! isTarget)) (Val #method)) (Val #s))
    {{ RET #(Wandler.isTarget method s); True }} := by
  wp_start
  generalize Hr : Wandler.isTarget method s = r
  rw [Wandler.isTarget, show ascii "OPTIONS" = go!"OPTIONS" by decide,
    show ascii "*" = go!"*" by decide] at Hr
  wp_auto
  wp_join (v := #(decide (method = go!"OPTIONS") && decide (s = go!"*"))) at
    (if: #(decide (method = go!"OPTIONS")) then _ else #false) with [s]
  · by_cases Hm : method = go!"OPTIONS"
    · erw [decide_true_of Hm]
      wp_auto
      iframe
      ipureintro
      rfl
    · erw [decide_false_of Hm]
      wp_auto
      iframe
      ipureintro
      rfl
  cases Hstar : (decide (method = go!"OPTIONS") && decide (s = go!"*")) with
  | true =>
    wp_auto
    obtain rfl : true = r := by rw [← Hr, Hstar]; rfl
    iapply HΦ; itrivial
  | false =>
    wp_auto
    wp_apply wp_isOriginForm
    cases Ho : Wandler.isOriginForm s with
    | true =>
      wp_auto
      obtain rfl : true = r := by rw [← Hr, Hstar, Ho]; rfl
      iapply HΦ; itrivial
    | false =>
      wp_auto
      wp_apply wp_isAbsoluteURI
      obtain rfl : Wandler.isAbsoluteURI s = r := by rw [← Hr, Hstar, Ho]; rfl
      iapply HΦ; itrivial

end github_com.iasakura.wandler

end proof

end Perennial
