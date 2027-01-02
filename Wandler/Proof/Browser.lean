/-
The functions of package browser compute what `Wandler/Http/Browser.lean` defines: `wp_SeeOther`, `wp_SetCookie`,
`wp_IsFromOtherSite` and `wp_Guard`.
-/
module

public import Wandler.App.RouteTable
public import Wandler.Http.Browser
public import Wandler.Proof.AppSteps
public import Wandler.Proof.Init
public import Wandler.Proof.Input
public import Wandler.Proof.Number
public import Wandler.Proof.Program
public import Wandler.Proof.Url
public import Wandler.Proof.Writer
public import Wandler.GeneratedProof.github_com.iasakura.wandler.browser

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

namespace github_com.iasakura.wandler.browser

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.browser.Assumptions]

package_initialization pkg_id.github_com.iasakura.wandler.browser

variable [HasExt tcpExt]

/-! ## Moving on -/

theorem answer_same (Φ : val → IProp GF) {is other : Bool} (same : is = other) : ⊢ (True -∗ Φ #is) -∗ Φ #other := by
  subst same
  iintro HΦ
  iapply HΦ; itrivial

theorem answer_text (Φ : val → IProp GF) {is other : GoString} (same : is = other) : ⊢ (True -∗ Φ #is) -∗ Φ #other := by
  subst same
  iintro HΦ
  iapply HΦ; itrivial

theorem wp_isVisible (b : w8) :
    {{ (True : IProp GF) }} (App (Val (@! isVisible)) (Val #b)) {{ RET #(decide (Byte.IsVisible b)); True }} := by
  wp_start
  have same : Byte.IsVisible b ↔ uint.Z (W8 32) < uint.Z b ∧ uint.Z b ≤ uint.Z (W8 126) := by
    unfold Byte.IsVisible; constructor <;> intro h <;> word
  generalize Hr : decide (Byte.IsVisible b) = r
  wp_auto
  repeat' wp_if_destruct
  all_goals cases r
  all_goals
    first
    | iapply HΦ; itrivial
    | have is := same.1 (of_decide_eq_true Hr)
      grind
    | have isNot := mt same.2 (of_decide_eq_false Hr)
      grind

theorem wp_isCookieByte (b : w8) :
    {{ (True : IProp GF) }} (App (Val (@! isCookieByte)) (Val #b))
    {{ RET #(decide (Byte.IsVisible b ∧ b ∉ ascii "\",;\\")); True }} := by
  wp_start
  obtain ⟨is, same⟩ : ∃ is, is = decide (Byte.IsVisible b ∧ b ∉ ascii "\",;\\") := ⟨_, rfl⟩
  rw [← same]
  replace same : is = decide ((((Byte.IsVisible b ∧ b ≠ W8 34) ∧ b ≠ W8 44) ∧ b ≠ W8 59) ∧ b ≠ W8 92) :=
    same.trans (decide_eq_decide.2 (by simp [ascii, _root_.and_assoc]))
  simp only [Bool.decide_and, decide_not, ne_eq] at same
  wp_auto
  wp_apply wp_isVisible
  cases isVisible : decide (Byte.IsVisible b)
  · wp_auto
    iapply answer_same Φ ?_ $$ HΦ
    rw [same, isVisible]; rfl
  wp_auto
  cases quote : decide (b = W8 34)
  · wp_auto
    cases comma : decide (b = W8 44)
    · wp_auto
      cases semicolon : decide (b = W8 59)
      · wp_auto
        iapply answer_same Φ ?_ $$ HΦ
        rw [same, isVisible, quote, comma, semicolon]; rfl
      · wp_auto
        iapply answer_same Φ ?_ $$ HΦ
        rw [same, isVisible, quote, comma, semicolon]; rfl
    · wp_auto
      iapply answer_same Φ ?_ $$ HΦ
      rw [same, isVisible, quote, comma]; rfl
  · wp_auto
    iapply answer_same Φ ?_ $$ HΦ
    rw [same, isVisible, quote]; rfl

theorem wp_IsCookieValue (text : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! IsCookieValue)) (Val #text))
    {{ RET #(decide (Wandler.IsCookieValue text)); True }} := by
  wp_start
  obtain ⟨is, same⟩ : ∃ is, is = decide (Wandler.IsCookieValue text) := ⟨_, rfl⟩
  rw [← same]
  wp_auto
  wp_apply wp_string_len as %Hl
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗ "%Hs" ∷ ⌜text = pre ++ post⌝ ∗
      "%Hpre" ∷ ⌜Wandler.IsCookieValue pre⌝ : IProp GF) $$ [i]
  · iexists [], text
    iframe i
    ipureintro; exact ⟨rfl, nofun⟩
  wp_for HI
  subst Hs
  cases post with
  | nil =>
    rw [loop_off (not_index_lt pre)]
    wp_auto
    simp only [List.append_nil] at same
    iapply answer_same Φ ?_ $$ HΦ
    rw [same]; exact decide_true_of Hpre
  | cons b post =>
    rw [loop_on (index_lt Hl)]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_apply wp_isCookieByte
    by_cases Hb : Byte.IsVisible b ∧ b ∉ ascii "\",;\\"
    · wp_if Hb
      wp_for_post
      iframe
      iexists pre ++ [b], post
      rw [next_index]
      iframe
      ipureintro
      refine ⟨by simp, fun byte mem => ?_⟩
      rcases List.mem_append.1 mem with mem | mem
      · exact Hpre byte mem
      · rw [List.mem_singleton.1 mem]; exact Hb
    · wp_if Hb
      wp_for_post
      iapply answer_same Φ ?_ $$ HΦ
      rw [same]; exact decide_false_of fun isValue => Hb (isValue b (by simp))

theorem wp_areVisible (text : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! areVisible)) (Val #text))
    {{ RET #(decide (∀ byte ∈ text, Byte.IsVisible byte)); True }} := by
  wp_start
  obtain ⟨is, same⟩ : ∃ is, is = decide (∀ byte ∈ text, Byte.IsVisible byte) := ⟨_, rfl⟩
  rw [← same]
  wp_auto
  wp_apply wp_string_len as %Hl
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗ "%Hs" ∷ ⌜text = pre ++ post⌝ ∗
      "%Hpre" ∷ ⌜∀ byte ∈ pre, Byte.IsVisible byte⌝ : IProp GF) $$ [i]
  · iexists [], text
    iframe i
    ipureintro; exact ⟨rfl, nofun⟩
  wp_for HI
  subst Hs
  cases post with
  | nil =>
    rw [loop_off (not_index_lt pre)]
    wp_auto
    simp only [List.append_nil] at same
    iapply answer_same Φ ?_ $$ HΦ
    rw [same]; exact decide_true_of Hpre
  | cons b post =>
    rw [loop_on (index_lt Hl)]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_apply wp_isVisible
    by_cases Hb : Byte.IsVisible b
    · wp_if Hb
      wp_for_post
      iframe
      iexists pre ++ [b], post
      rw [next_index]
      iframe
      ipureintro
      refine ⟨by simp, fun byte mem => ?_⟩
      rcases List.mem_append.1 mem with mem | mem
      · exact Hpre byte mem
      · rw [List.mem_singleton.1 mem]; exact Hb
    · wp_if Hb
      wp_for_post
      iapply answer_same Φ ?_ $$ HΦ
      rw [same]; exact decide_false_of fun isValue => Hb (isValue b (by simp))

theorem wp_IsPath (path : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! IsPath)) (Val #path)) {{ RET #(decide (Wandler.IsPath path)); True }} := by
  wp_start
  obtain ⟨is, same⟩ : ∃ is, is = decide (Wandler.IsPath path) := ⟨_, rfl⟩
  rw [← same]
  wp_auto
  wp_apply wp_string_len as %Hl
  cases path with
  | nil =>
    wp_auto
    iapply answer_same Φ ?_ $$ HΦ
    rw [same]; decide
  | cons first rest =>
  have some : ¬ W64 ((first :: rest).length : Int) = W64 0 := by
    rw [List.length_cons] at Hl ⊢; word
  rw [decide_false_of some]
  wp_auto
  by_cases slash : first = W8 47
  case neg =>
    wp_if slash
    iapply answer_same Φ ?_ $$ HΦ
    rw [same]
    refine decide_false_of fun isPath => slash ?_
    obtain ⟨_, same⟩ := isPath.1
    exact (List.cons.inj same).1.symm
  wp_if slash
  subst slash
  cases rest with
  | nil =>
    obtain ⟨path, isPath⟩ : ∃ path : GoString, path = [W8 47] := ⟨_, rfl⟩
    wp_auto
    rw [← isPath]
    wp_apply wp_areVisible path
    iapply answer_same Φ ?_ $$ HΦ
    rw [same, isPath]; decide +kernel
  | cons second rest =>
  have long : uint.Z (W64 1) < uint.Z (W64 ((W8 47 :: second :: rest).length : Int)) := by
    simp only [List.length_cons] at Hl ⊢; word
  rw [decide_true_of long]
  wp_auto
  have here : (if 0 ≤ sint.Z (W64 1) then (W8 47 :: second :: rest : GoString)[sint.nat (W64 1)]? else none) =
      .some second := byte_at (pre := [W8 47]) Hl
  have starts (other : w8) : [W8 47, other] <+: (W8 47 :: second :: rest : GoString) ↔ second = other := by
    simp [eq_comm]
  by_cases slash : second = W8 47
  · wp_if slash
    iapply answer_same Φ ?_ $$ HΦ
    rw [same]; exact decide_false_of fun isPath => isPath.2.1 ((starts _).2 slash)
  wp_if slash
  by_cases backslash : second = W8 92
  · wp_if backslash
    iapply answer_same Φ ?_ $$ HΦ
    rw [same]; exact decide_false_of fun isPath => isPath.2.2.1 ((starts _).2 backslash)
  wp_if backslash
  wp_apply wp_areVisible
  iapply answer_same Φ ?_ $$ HΦ
  rw [same]
  exact decide_eq_decide.2 ⟨fun isPath => isPath.2.2.2,
    fun visible => ⟨⟨_, rfl⟩, mt (starts _).1 slash, mt (starts _).1 backslash, visible⟩⟩

theorem wp_here (path : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! here)) (Val #path))
    {{ RET #(if Wandler.IsPath path then path else ascii "/" : GoString); True }} := by
  wp_start
  wp_auto
  wp_apply wp_IsPath
  by_cases isPath : Wandler.IsPath path
  · wp_if isPath
    rw [ite_eq_left isPath]
    iapply HΦ; itrivial
  · wp_if isPath
    rw [ite_eq_right isPath, show ascii "/" = go!"/" from rfl]
    iapply HΦ; itrivial

/-- `SeeOther(w, path)`, in a handler that has written nothing else. -/
theorem wp_SeeOther (w : Loc) (path : GoString) :
    {{ (ownWriter w .initial : IProp GF) }} (App (App (Val (@! SeeOther)) (Val #w)) (Val #path))
    {{ RET #(); ownWriter w (Response.seeOther path) }} := by
  wp_start as Hw
  wp_auto
  wp_apply wp_ResponseWriter_WriteHeader w _ 303 (by omega) $$ [$Hw] as Hw
  wp_apply wp_here
  have valid := (Response.seeOther_valid path).2 _ List.mem_cons_self
  have field : (⟨go!"Location", if Wandler.IsPath path then path else ascii "/"⟩ : Wandler.Field).Addable :=
    (Wandler.Field.addable_lower _).1 valid.1
  wp_apply wp_ResponseWriter_AddHeader w _ ⟨go!"Location", if Wandler.IsPath path then path else ascii "/"⟩ field
    $$ [$Hw] as Hw
  have same : Response.seeOther path = { status := 303, fields := [] ++
      [⟨Bytes.toLower go!"Location", if Wandler.IsPath path then path else ascii "/"⟩], body := [] } := by
    rw [Response.seeOther, show ascii "location" = Bytes.toLower go!"Location" by decide +kernel]; rfl
  rw [same]
  iapply HΦ $$ Hw

/-! ## Cookies -/

/-- The Go value of a cookie. -/
def goCookie (cookie : Wandler.Cookie) : Cookie :=
  ⟨cookie.name, cookie.value, W64 (cookie.maxAge.getD 0 : Int), cookie.maxAge.isSome, cookie.isSecure, cookie.isLax⟩

theorem wp_Cookie_Encode (cookie : Wandler.Cookie) (fits : cookie.maxAge.getD 0 < 2 ^ 64) :
    {{ (True : IProp GF) }} (App (Val ((goCookie cookie) @!! Cookie.ty @!! go!"Encode")) (Val #()))
    {{ RET #(cookie.encode : GoString); True }} := by
  obtain ⟨name, value, maxAge, isSecure, isLax⟩ := cookie
  wp_start
  rw [goCookie]
  wp_auto
  iStructNamed c
  cases isLax <;> wp_auto <;> cases isSecure <;> wp_auto <;> cases maxAge
  all_goals simp only [Option.isSome_none, Option.isSome_some]
  all_goals wp_auto
  all_goals try wp_apply wp_FormatUint
  all_goals
    iapply answer_text Φ ?_ $$ HΦ
    simp [Cookie.encode, Cookie.attributes, writeAttribute, ascii, Bytes.ofNat_ne_nil]
  all_goals exact (congrArg Bytes.ofNat (Nat.mod_eq_of_lt fits)).symm

/-- `SetCookie(w, cookie)` -/
theorem wp_SetCookie (w : Loc) (response : Response) (cookie : Wandler.Cookie) (valid : cookie.Valid)
    (fits : cookie.maxAge.getD 0 < 2 ^ 64) :
    {{ (ownWriter w response : IProp GF) }} (App (App (Val (@! SetCookie)) (Val #w)) (Val #(goCookie cookie)))
    {{ RET #(); ownWriter w { response with
        fields := response.fields ++ [⟨ascii "set-cookie", cookie.encode⟩] } }} := by
  wp_start as Hw
  wp_auto
  wp_apply input.wp_IsName
  wp_if valid.name
  wp_apply wp_IsCookieValue
  wp_if valid.value
  wp_apply wp_Cookie_Encode cookie fits
  have field := (Wandler.Field.addable_lower ⟨go!"Set-Cookie", cookie.encode⟩).1 (Wandler.Cookie.field_valid valid)
  wp_apply wp_ResponseWriter_AddHeader w _ ⟨go!"Set-Cookie", cookie.encode⟩ field $$ [$Hw] as Hw
  rw [show ascii "set-cookie" = Bytes.toLower go!"Set-Cookie" by decide +kernel]
  iapply HΦ $$ Hw

/-! ## Requests from pages of other sites -/

theorem wp_IsFromOtherSite (p : Loc) (r : Wandler.Request) :
    {{ (ownRequest p r : IProp GF) }} (App (Val (@! IsFromOtherSite)) (Val #p))
    {{ RET #(r.isFromOtherSite); ownRequest p r }} := by
  wp_start as Hr
  wp_auto
  wp_apply wp_Request_Header p r go!"Sec-Fetch-Site" $$ [$Hr] as ⟨Hr, %sites⟩
  unfold Wandler.Request.isFromOtherSite
  rw [show ascii "Sec-Fetch-Site" = go!"Sec-Fetch-Site" from rfl]
  generalize r.header go!"Sec-Fetch-Site" = found at sites ⊢
  cases found with
  | cons site more =>
    rw [show (site :: more).headD [] = site from rfl]
    have some : uint.Z (W64 0) < uint.Z (W64 ((site :: more).length : Int)) := by
      rw [List.length_cons] at sites ⊢; word
    rw [decide_true_of some]
    wp_auto
    dsimp only
    by_cases own : site = go!"same-origin"
    · wp_if own
      rw [decide_false_of fun h => h.1 own]
      iapply HΦ $$ Hr
    · wp_if own
      rw [show decide (site ≠ ascii "same-origin" ∧ site ≠ ascii "none") = !decide (site = go!"none") by
        rw [← decide_not]; exact decide_eq_decide.2 ⟨fun h => h.2, fun h => ⟨own, h⟩⟩]
      iapply HΦ $$ Hr
  | nil =>
    wp_auto
    wp_apply wp_Request_Header p r go!"Origin" $$ [$Hr] as ⟨Hr, %origins⟩
    dsimp only
    rw [show ascii "Origin" = go!"Origin" from rfl]
    generalize r.header go!"Origin" = found at origins ⊢
    cases found with
    | nil =>
      wp_auto
      iapply HΦ $$ Hr
    | cons origin more =>
      rw [show (origin :: more).headD [] = origin from rfl]
      have some : ¬ W64 ((origin :: more).length : Int) = W64 0 := by
        rw [List.length_cons] at origins ⊢; word
      rw [decide_false_of some]
      wp_auto
      wp_apply wp_Request_Header p r go!"Host" $$ [$Hr] as ⟨Hr, -⟩
      dsimp only
      rw [show (r.header go!"Host").headD [] = r.host from rfl]
      by_cases plain : origin = go!"http://" ++ r.host
      · wp_if plain
        rw [decide_false_of fun h => h.1 plain]
        iapply HΦ $$ Hr
      · wp_if plain
        rw [show decide (origin ≠ ascii "http://" ++ r.host ∧ origin ≠ ascii "https://" ++ r.host) =
          !decide (origin = go!"https://" ++ r.host) by
            rw [← decide_not]; exact decide_eq_decide.2 ⟨fun h => h.2, fun h => ⟨plain, h⟩⟩]
        iapply HΦ $$ Hr

/-- `Guard(next)` does what `guarded` says, if `next` does `procedure`. -/
theorem wp_Guard (A : Wandler.App) [Pos.Countable A.State] [Pos.Countable A.Result] (names : AppNames) (next : GoFunc)
    (procedure : RouteProcedure A.Action A.Result) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.browser ∗ A.does names next procedure }}
      (App (Val (@! Guard)) (Val #next))
    {{ (f : GoFunc), RET #f; A.does names f (guarded procedure) }} := by
  wp_start as #Hnext
  iapply wp_fupd
  wp_auto
  ipersist next
  imodintro
  iapply HΦ
  unfold App.does
  iintro !> %w %r %requestId %request %vs %values %Ψ !> ⟨Hr, Hw, Hvalues, Hleft⟩ HΨ
  rw [← recv_eq_func_mk BAnon (BNamed "w")]
  wp_call
  wp_auto
  wp_apply wp_IsFromOtherSite $$ [$Hr] as Hr
  unfold guarded
  cases request.isFromOtherSite with
  | true =>
    simp only [↓reduceIte]
    wp_auto
    wp_apply wandler.wp_ResponseWriter_WriteHeader w _ 403 (by omega) $$ [$Hw] as Hw
    wp_apply wandler.wp_ResponseWriter_Write $$ [$Hw] as Hw
    iapply HΨ $$ %crossSite
    iframe Hleft
    rw [show crossSite = { status := 403, body := [] ++ go!"This request was not made on a page of this site.\n" } from rfl]
    iframe Hw
    ipureintro; decide
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply Hnext $$ %w %r %requestId %request %vs %values [$Hr $Hw $Hvalues $Hleft] as %response Hanswer
    iapply HΨ $$ Hanswer

end proof

end github_com.iasakura.wandler.browser

end Perennial
