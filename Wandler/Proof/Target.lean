/-
The Go functions that give a handler the path and the host of a request compute the Lean ones
(`resolveTarget` of `Wandler/Http/Message.lean`).
-/
module

public import Wandler.Http.TargetAgree
public import Wandler.Proof.Uri

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

namespace github_com.iasakura.wandler

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

/-! ## The parts of a URL -/

theorem wp_cutPrefixLower (s pre : GoString) :
    {{ (True : IProp GF) }} (App (App (Val (@! cutPrefixLower)) (Val #s)) (Val #pre))
    {{ (rest : GoString) (ok : Bool), RET (PairV #rest #ok);
        ⌜dropPrefixLower pre s = if ok then some rest else none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_string_len as %Hpre
  wp_apply wp_string_len as %Hs
  rw [dropPrefixLower]
  by_cases Hshort : s.length < pre.length
  · rw [decide_true_of (by word)]
    wp_auto
    iapply HΦ $$ %_ %false
    ipureintro
    rw [ite_eq_right]
    · rfl
    · intro h; have := congrArg List.length h
      simp only [Bytes.toLower, List.length_map, List.length_take] at this; omega
  rw [decide_false_of (by word)]
  wp_auto
  obtain ⟨start, rest, rfl, Hstart⟩ : ∃ start rest : GoString,
      s = start ++ rest ∧ pre.length = start.length :=
    ⟨s.take pre.length, s.drop pre.length, by simp, by rw [List.length_take]; omega⟩
  rw [slice_to Hs Hstart]
  wp_auto
  wp_apply wp_equalLower
  rw [Hstart, List.take_left, List.drop_left]
  by_cases Hlower : Bytes.toLower start = pre
  · rw [decide_true_of Hlower, ite_eq_left Hlower]
    wp_auto
    wp_apply wp_string_len as -
    rw [slice_from Hs rfl]
    wp_auto
    iapply HΦ $$ %_ %true
    ipureintro; rfl
  · rw [decide_false_of Hlower, ite_eq_right Hlower]
    wp_auto
    iapply HΦ $$ %_ %false
    ipureintro; rfl

theorem wp_cutURL (url : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! cutURL)) (Val #url))
    {{ (authority resource : GoString) (ok : Bool),
        RET (PairV (PairV #authority #resource) #ok);
        ⌜Wandler.cutUrl url = if ok then some (authority, resource) else none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_cutPrefixLower as %rest %ok %Hhttp
  wp_join iprop(∃ (rest : GoString) (ok : Bool), "rest" ∷ rest_ptr ↦ rest ∗ "ok" ∷ ok_ptr ↦ ok ∗
      "%Hscheme" ∷ ⌜(dropPrefixLower (ascii "http://") url).or
        (dropPrefixLower (ascii "https://") url) = if ok = true then some rest else none⌝)
    at (if: _ then _ else _) with [rest ok url] as ⟨%rest, %ok, rest, ok, %Hscheme⟩
  · rw [show ascii "http://" = go!"http://" from rfl, Hhttp]
    cases ok with
    | true =>
      wp_auto
      wp_join_done
      iexists rest, true
      iframe
      ipureintro; rfl
    | false =>
      wp_auto
      wp_apply wp_cutPrefixLower as %rest %ok %Hhttps
      wp_join_done
      iexists rest, ok
      iframe
      ipureintro; exact Hhttps
  cases ok with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro
    rw [Wandler.cutUrl, Hscheme]; rfl
  | true =>
  wp_auto
  wp_apply wp_string_len as %Hl
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hsplit" ∷ ⌜rest = pre ++ post⌝ ∗
      "%Hpre" ∷ ⌜∀ b ∈ pre, b ≠ 47 ∧ b ≠ 63⌝ : IProp GF) $$ [i]
  · iexists [], rest
    iframe
    ipureintro; simp
  wp_for HI
  subst Hsplit
  -- Whether the loop goes on.
  let goesOn : Bool := post.head?.any fun b => b ≠ (47 : Wandler.Byte) && b ≠ (63 : Wandler.Byte)
  wp_join (v := #goesOn) at (if: _ then _ else #false) with [i n rest]
  · cases post with
    | nil =>
      rw [decide_false_of (not_index_lt pre)]
      wp_auto
      iframe; ipureintro; rfl
    | cons b post =>
      rw [decide_true_of (index_lt Hl)]
      wp_auto
      rw [byte_at Hl]
      wp_auto
      by_cases hslash : b = (47 : Wandler.Byte)
      · rw [decide_true_of (show b = W8 47 from hslash)]
        wp_auto
        iframe; ipureintro; subst hslash; rfl
      rw [decide_false_of (show ¬ b = W8 47 from hslash)]
      wp_auto
      rw [byte_at Hl]
      wp_auto
      iframe; ipureintro
      have : goesOn = !decide (b = (63 : Wandler.Byte)) := by
        simp only [goesOn, List.head?_cons, Option.any_some, ne_eq, _root_.decide_not,
          decide_false_of hslash, Bool.not_false, Bool.true_and]
      rw [this]; rfl
  cases Hgo : goesOn with
  | true =>
    obtain ⟨b, post, rfl⟩ : ∃ b rest, post = b :: rest := by
      cases post with
      | nil => simp [goesOn] at Hgo
      | cons b post => exact ⟨b, post, rfl⟩
    have Hb : b ≠ 47 ∧ b ≠ 63 := by
      simp only [goesOn, List.head?_cons, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at Hgo
      exact Hgo
    rw [loop_true]
    wp_auto
    wp_for_post
    iframe
    iexists pre ++ [b], post
    rw [next_index]
    iframe
    ipureintro
    refine ⟨by simp, fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact Hpre a ha
    · rw [List.mem_singleton.1 ha]; exact Hb
  | false =>
    rw [loop_false]
    wp_auto
    rw [slice_to Hl rfl]
    wp_auto
    wp_apply wp_string_len as -
    rw [slice_from Hl rfl]
    wp_auto
    have Hcut := cut_authority (name := pre) (resource := post)
      (fun b hb => by
        rw [Wandler.Byte.inAuthority, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        exact Hpre b hb)
      (fun b hb => by
        have : goesOn = Wandler.Byte.inAuthority b := by simp only [goesOn, hb, Option.any_some]; rfl
        rw [← this, Hgo])
    iapply HΦ $$ %_ %_ %true
    ipureintro
    rw [Wandler.cutUrl, Hscheme]
    simp only [↓reduceIte, Option.map_some, Hcut.1, Hcut.2]

theorem wp_isHTTPScheme (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isHTTPScheme)) (Val #s))
    {{ RET #(Wandler.isHttpScheme s); True }} := by
  wp_start
  generalize Hr : Wandler.isHttpScheme s = r
  rw [Wandler.isHttpScheme, show ascii "http" = go!"http" by decide,
    show ascii "https" = go!"https" by decide] at Hr
  wp_auto
  wp_apply wp_equalLower
  cases Hhttp : decide (Bytes.toLower s = go!"http") with
  | true =>
    wp_auto
    obtain rfl : true = r := by rw [← Hr, Hhttp, Bool.true_or]
    iapply HΦ; itrivial
  | false =>
    wp_auto
    wp_apply wp_equalLower
    obtain rfl : decide (Bytes.toLower s = go!"https") = r := by rw [← Hr, Hhttp, Bool.false_or]
    iapply HΦ; itrivial

theorem wp_hasHost (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! hasHost)) (Val #s))
    {{ RET #(Wandler.hasHost s); True }} := by
  wp_start
  generalize Hr : Wandler.hasHost s = r
  rw [Wandler.hasHost] at Hr
  wp_auto
  cases s with
  | nil =>
    wp_auto
    obtain rfl : false = r := Hr
    iapply HΦ; itrivial
  | cons b s =>
  rw [decide_false_of (List.cons_ne_nil b s)]
  wp_auto
  by_cases Hcolon : b = W8 58
  · rw [decide_true_of Hcolon]
    wp_auto
    obtain rfl : false = r := by rw [← Hr, Hcolon]; rfl
    iapply HΦ; itrivial
  rw [decide_false_of Hcolon]
  wp_auto
  wp_apply wp_isHostPort
  obtain rfl : Wandler.isHostPort (b :: s) = r := by
    have Hhead : decide ((b :: s).head? ≠ some (58 : Wandler.Byte)) = true :=
      _root_.decide_eq_true fun h => Hcolon (Option.some.inj h)
    rw [← Hr, Hhead, decide_true_of (List.cons_ne_nil b s)]; rfl
  iapply HΦ; itrivial

/-! ## The fields and the target that a handler gets -/

theorem wp_withHost (authority : GoString) (s : GoSlice) (fields : List Wandler.Field)
    (dq : DFrac) :
    {{ (s ↦*{dq} fields.map Wandler.Field.toGo : IProp GF) }}
      (App (App (Val (@! withHost)) (Val #authority)) (Val #s))
    {{ (out : GoSlice), RET #out;
        out ↦* (Wandler.Fields.withHost authority fields).map Wandler.Field.toGo }} := by
  wp_start as Hs
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %out₀ ⟨Hout, Hcap⟩
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : fields.length = sint.nat s.len ∧ fields.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  ihave HI : (∃ (before after : List Wandler.Field) (f : Field) (out : GoSlice),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "f" ∷ f_ptr ↦ f ∗ "out" ∷ out_ptr ↦ out ∗
      "Hout" ∷ out ↦* (Wandler.Fields.withHost authority before).map Wandler.Field.toGo ∗
      "Hcap" ∷ ownSliceCap Field out (DFrac.own 1) ∗
      "%Hsplit" ∷ ⌜fields = before ++ after⌝ : IProp GF) $$ [i f out Hout Hcap]
  · iexists [], fields, _, _
    rw [show (Wandler.Fields.withHost authority []).map Wandler.Field.toGo =
      [(⟨go!"host", authority⟩ : Field)] from rfl]
    iframe
    ipureintro; rfl
  wp_for HI
  cases after with
  | nil =>
    rw [List.append_nil] at Hsplit
    rw [loop_off (by rw [← Hsplit]; word)]
    wp_auto
    rw [Hsplit]
    iapply HΦ $$ Hout
  | cons field after =>
    have Hlt : before.length + after.length + 1 = fields.length := by simp [Hsplit]; omega
    rw [loop_on (by word)]
    wp_auto
    have Hi : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by word
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index s _ _ _ field.toGo (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hi, Hsplit]; simp
    wp_apply wp_equalLower
    by_cases Hname : Bytes.toLower field.name = go!"host"
    · have Hsame : Wandler.Fields.withHost authority (before ++ [field]) =
          Wandler.Fields.withHost authority before := by
        simp [Wandler.Fields.withHost, show Bytes.toLower field.name = ascii "host" from Hname]
      rw [decide_true_of Hname]
      wp_auto
      wp_for_post
      iframe
      iexists before ++ [field], after, field.toGo, out
      rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
        simp only [List.length_append, List.length_singleton]; word, Hsame]
      iframe
      ipureintro
      simp [Hsplit]
    · have Hmore : Wandler.Fields.withHost authority (before ++ [field]) =
          Wandler.Fields.withHost authority before ++ [field] := by
        simp [Wandler.Fields.withHost, show ¬ Bytes.toLower field.name = ascii "host" from Hname]
      rw [decide_false_of Hname]
      wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %new ⟨Hnew, -⟩
      wp_auto
      wp_apply wp_slice_append $$ [$Hout $Hcap $Hnew] as %out' ⟨Hout, Hcap, -⟩
      wp_for_post
      iframe
      iexists before ++ [field], after, field.toGo, out'
      rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
        simp only [List.length_append, List.length_singleton]; word, Hmore, List.map_append]
      iframe
      ipureintro
      simp [Hsplit]


theorem wp_resolveTarget (method target : GoString) (s : GoSlice) (fields : List Wandler.Field) :
    {{ (s ↦* fields.map Wandler.Field.toGo : IProp GF) }}
      (App (App (App (Val (@! resolveTarget)) (Val #method)) (Val #target)) (Val #s))
    {{ (path : GoString) (out : GoSlice) (ok : Bool), RET (PairV (PairV #path #out) #ok);
        if ok then ∃ fields', ⌜Wandler.resolveTarget method target fields = some (path, fields')⌝ ∗
          out ↦* fields'.map Wandler.Field.toGo
        else ⌜Wandler.resolveTarget method target fields = none⌝ }} := by
  wp_start as Hs
  wp_auto
  have star : ascii "*" = go!"*" := by decide
  wp_join (v := #(decide (target = go!"*") || decide (target.head? = some (47 : Wandler.Byte)))) at
    (if: _ then #true else _) with [target]
  · by_cases Hstar : target = go!"*"
    · erw [decide_true_of Hstar]
      wp_auto
      iframe; ipureintro; rfl
    erw [decide_false_of Hstar]
    wp_auto
    cases target with
    | nil => wp_auto; iframe; ipureintro; rfl
    | cons b target =>
      rw [decide_false_of (List.cons_ne_nil b target)]
      wp_auto
      iframe; ipureintro; simp
  by_cases Hpath : target.head? = some 47 ∨ target = ascii "*"
  · rw [show (decide (target = go!"*") || decide (target.head? = some (47 : Wandler.Byte))) = true by
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, ← star]; exact Hpath.symm]
    wp_auto
    iapply HΦ $$ %_ %_ %true
    simp only [↓reduceIte]
    iexists fields
    iframe
    ipureintro
    rw [Wandler.resolveTarget, ite_eq_left Hpath]
  rw [show (decide (target = go!"*") || decide (target.head? = some (47 : Wandler.Byte))) = false by
    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not, ← star]
    exact ⟨fun h => Hpath (.inr h), fun h => Hpath (.inl h)⟩]
  wp_auto
  rw [Wandler.resolveTarget, ite_eq_right Hpath]
  wp_apply wp_cutURL as %authority %resource %ok %Hcut
  rw [Hcut]
  cases ok with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %_ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipureintro; trivial
  | true =>
  simp only [↓reduceIte]
  wp_auto
  wp_apply wp_hasHost
  cases Hhost : Wandler.hasHost authority with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %_ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipureintro; trivial
  | true =>
  wp_auto
  rw [ite_eq_right (by decide)]
  -- the path
  generalize Hresult : (if resource = [] ∧ method = ascii "OPTIONS" then ascii "*"
    else if resource.head? = some 47 then resource else 47 :: resource) = result
  wp_join iprop("resource" ∷ resource_ptr ↦ (result : GoString)) at (if: _ then _ else _)
    with [resource method]
  · cases resource with
    | nil =>
      wp_auto
      by_cases Hmethod : method = go!"OPTIONS"
      · rw [decide_true_of Hmethod]
        wp_auto
        wp_join_done
        rw [← Hresult, ite_eq_left ⟨rfl, Hmethod⟩]
        iframe
      · rw [decide_false_of Hmethod]
        wp_auto
        wp_join_done
        rw [← Hresult, ite_eq_right fun h => Hmethod h.2]
        iframe
    | cons c resource =>
      rw [decide_false_of (List.cons_ne_nil c resource)]
      wp_auto
      by_cases Hslash : c = W8 47
      · rw [decide_true_of Hslash]
        wp_auto
        wp_join_done
        rw [← Hresult, ite_eq_right fun h => List.cons_ne_nil _ _ h.1,
          ite_eq_left (show (c :: resource).head? = some (47 : Wandler.Byte) from congrArg some Hslash)]
        iframe
      · rw [decide_false_of Hslash]
        wp_auto
        wp_join_done
        rw [← Hresult, ite_eq_right fun h => List.cons_ne_nil _ _ h.1,
          ite_eq_right fun h : (c :: resource).head? = some (47 : Wandler.Byte) =>
            Hslash (Option.some.inj h)]
        iframe
  iintro resource
  wp_auto
  wp_apply wp_withHost $$ Hs as %out Hout
  iapply HΦ $$ %_ %_ %true
  simp only [↓reduceIte]
  iexists _
  iframe
  ipureintro; rfl

end github_com.iasakura.wandler

end proof

end Perennial
