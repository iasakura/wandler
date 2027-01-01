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

theorem wp_isHostPort (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isHostPort)) (Val #s))
    {{ RET #(Wandler.isHostPort s); True }} := by
  wp_start
  generalize Hr : Wandler.isHostPort s = r
  rw [Wandler.isHostPort] at Hr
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
