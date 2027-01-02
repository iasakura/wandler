/-
The functions of package static give the responses of `Wandler/Http/Static.lean`, for a file with any content.
-/
module

public import Wandler.App.RouteTable
public import Wandler.Http.Static
public import Wandler.Proof.AppSteps
public import Wandler.Proof.Init
public import Wandler.Proof.Input
public import Wandler.Proof.Number
public import Wandler.Proof.Program
public import Wandler.Proof.Secret
public import Wandler.Proof.Url
public import Wandler.Proof.Writer
public import Wandler.GeneratedProof.github_com.iasakura.wandler.static

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

namespace github_com.iasakura.wandler.static

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.static.Assumptions]

package_initialization pkg_id.github_com.iasakura.wandler.static

variable [HasExt tcpExt] [HasExt secretExt]

/-! ## Tags in a request -/

theorem wp_contains (text part : GoString) :
    {{ (True : IProp GF) }} (App (App (Val (@! contains)) (Val #text)) (Val #part))
    {{ RET #(decide (part <:+: text)); True }} := by
  wp_start
  generalize Hr : decide (part <:+: text) = r
  wp_auto
  wp_apply wp_string_len as %partFits
  ihave HI : (∃ n : Nat, "i" ∷ i_ptr ↦ W64 (n : Int) ∗
      "%Hn" ∷ ⌜n ≤ text.length + 1 ∧ ∀ before rest, text = before ++ part ++ rest → n ≤ before.length⌝ :
      IProp GF) $$ [i]
  · iexists 0
    iframe i
    ipureintro; exact ⟨Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩
  wp_for HI
  wp_apply wp_string_len as %textFits
  by_cases more : n + part.length ≤ text.length
  · have inText : uint.Z (W64 (n : Int) + W64 (part.length : Int)) ≤ uint.Z (W64 (text.length : Int)) := by word
    rw [decide_true_of inText, loop_true]
    wp_auto
    rw [ite_eq_left (by refine ⟨?_, ?_, ?_⟩ <;> word)]
    rw [show sint.nat (W64 (n : Int)) = n by word,
      show sint.nat (W64 (n : Int) + W64 (part.length : Int)) - n = part.length by word]
    by_cases found : (text.drop n).take part.length = part
    · wp_auto
      rw [decide_true_of found]
      wp_auto
      wp_for_post
      have isIn : text.take n ++ part ++ text.drop (n + part.length) = text := by
        conv => lhs; arg 1; arg 2; rw [← found]
        rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
      obtain rfl : true = r := by rw [← Hr, decide_true_of ⟨_, _, isIn⟩]
      iapply HΦ; itrivial
    · wp_auto
      rw [decide_false_of found]
      wp_auto
      wp_for_post
      iframe
      iexists n + 1
      rw [show W64 ((n + 1 : Nat) : Int) = W64 (n : Int) + W64 1 by word]
      iframe
      ipureintro
      refine ⟨by omega, fun before rest same => ?_⟩
      refine Nat.lt_of_le_of_ne (Hn.2 before rest same) fun isHere => found ?_
      rw [same, isHere, List.append_assoc, List.drop_left, List.take_left]
  · have beyond : ¬ uint.Z (W64 (n : Int) + W64 (part.length : Int)) ≤ uint.Z (W64 (text.length : Int)) := by word
    rw [decide_false_of beyond, loop_false]
    wp_auto
    obtain rfl : false = r := by
      rw [← Hr, decide_false_of]
      rintro ⟨before, rest, same⟩
      have here := Hn.2 before rest same.symm
      have := congrArg List.length same
      simp only [List.length_append] at this
      omega
    iapply HΦ; itrivial

/-- `names(r, tag)` -/
theorem wp_names (p : Loc) (request : Wandler.Request) (tag : GoString) :
    {{ (ownRequest p request : IProp GF) }} (App (App (Val (@! names)) (Val #p)) (Val #tag))
    {{ RET #(decide (request.Names tag)); ownRequest p request }} := by
  wp_start as Hr
  wp_auto
  wp_apply wp_Request_Header $$ [$Hr] as ⟨Hr, -⟩
  generalize isValue : (request.header go!"if-none-match").headD [] = value
  have same : decide (request.Names tag) = (decide (value = go!"*") || decide (tag <:+: value)) := by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.or_eq_true]
    rw [← isValue]
    exact Iff.rfl
  rw [same]
  by_cases any : value = go!"*"
  · simp only [any, decide_true, Bool.true_or]
    wp_auto
    iapply HΦ $$ Hr
  · simp only [any, decide_false, Bool.false_or]
    wp_auto
    wp_apply wp_contains
    iapply HΦ $$ Hr

/-! ## Files -/

/-- The Go value of a file. -/
def goFile (file : StaticFile) : File :=
  ⟨file.contentType, file.content, file.tag.getD [], ascii "max-age=" ++ Bytes.ofNat file.maxAge⟩

/-- `f` is the file `file`, which never changes. -/
def isFile (file : StaticFile) (f : Loc) : IProp GF :=
  iprop("#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.static ∗
    "#Hf" ∷ f ↦□ goFile file ∗ "%HhasType" ∷ ⌜file.HasType⌝)

instance isFile_persistent (file : StaticFile) (f : Loc) : Persistent (isFile (GF := GF) file f) := by
  unfold isFile named; infer_instance

theorem isFile_parts (file : StaticFile) (f : Loc) : isFile (GF := GF) file f ⊢
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.static ∗ ⌜file.HasType⌝ := by
  unfold isFile
  iintro ⟨#Hpkg, -, %hasType⟩
  iframe #
  ipureintro; exact hasType

/-- `New(contentType, content, maxAge)`, for a type that may be the value of a field. -/
theorem wp_New (contentType content : GoString) (maxAge : w64)
    (hasType : StaticFile.HasType ⟨contentType, content, uint.nat maxAge⟩) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.static }}
      (App (App (App (Val (@! New)) (Val #contentType)) (Val #content)) (Val #maxAge))
    {{ (f : Loc), RET #f; isFile ⟨contentType, content, uint.nat maxAge⟩ f }} := by
  obtain ⟨file, isFile⟩ : ∃ file : StaticFile, file = ⟨contentType, content, uint.nat maxAge⟩ := ⟨_, rfl⟩
  rw [← isFile] at hasType ⊢
  obtain rfl : contentType = file.contentType := by rw [isFile]
  obtain rfl : content = file.content := by rw [isFile]
  have isMaxAge : uint.nat maxAge = file.maxAge := by rw [isFile]
  clear isFile
  wp_start
  wp_auto
  wp_apply wp_ValidHeader ⟨go!"Content-Type", file.contentType⟩
  rw [decide_true_of (show (⟨go!"Content-Type", file.contentType⟩ : Wandler.Field).Addable from
    (Wandler.Field.addable_lower _).1 hasType)]
  wp_auto
  wp_apply secret.wp_Digest
  wp_apply input.wp_IsName
  have same (tag : GoString) (isTag : file.tag.getD [] = tag) :
      (⟨file.contentType, file.content, tag, go!"max-age=" ++ Bytes.ofNat (uint.nat maxAge)⟩ : File) = goFile file := by
    rw [goFile, isTag, isMaxAge]; rfl
  iapply wp_fupd
  by_cases isName : Wandler.IsName (Secret.digest file.content)
  · wp_if isName
    wp_apply wp_FormatUint
    rw [same _ (by rw [StaticFile.tag, ite_eq_left isName]; rfl)]
    irename «$r0» => Hf
    ipersist Hf
    imodintro
    iapply HΦ
    unfold isFile
    iframe #
    ipureintro; exact hasType
  · wp_if isName
    wp_apply wp_FormatUint
    rw [same _ (by rw [StaticFile.tag, ite_eq_right isName]; rfl)]
    irename «$r0» => Hf
    ipersist Hf
    imodintro
    iapply HΦ
    unfold isFile
    iframe #
    ipureintro; exact hasType

/-- `f.Serve(w, r)` gives the response of the model. -/
theorem wp_File_Serve (file : StaticFile) (f w p : Loc) (request : Wandler.Request) :
    {{ (isFile file f ∗ ownWriter w .initial ∗ ownRequest p request : IProp GF) }}
      (App (App (Val (f @!! go.GoType.PointerType File.ty @!! go!"Serve")) (Val #w)) (Val #p))
    {{ RET #(); ownWriter w (file.response request) ∗ ownRequest p request }} := by
  wp_start as ⟨#Hfile, Hw, Hr⟩
  unfold isFile
  iNamed Hfile
  iStructNamed Hf
  wp_auto
  wp_apply wp_ResponseWriter_AddHeader w _ ⟨go!"Cache-Control", ascii "max-age=" ++ Bytes.ofNat file.maxAge⟩
    ((Wandler.Field.addable_lower _).1 file.cacheField_valid) $$ [$Hw] as Hw
  have cacheControl : Bytes.toLower go!"Cache-Control" = ascii "cache-control" := by decide +kernel
  have etag : Bytes.toLower go!"ETag" = ascii "etag" := by decide +kernel
  have contentType : Bytes.toLower go!"Content-Type" = ascii "content-type" := by decide +kernel
  have options : Bytes.toLower go!"X-Content-Type-Options" = ascii "x-content-type-options" := by decide +kernel
  cases isTag : file.tag with
  | none =>
    have isResponse : file.response request = ⟨200,
        [⟨ascii "cache-control", ascii "max-age=" ++ Bytes.ofNat file.maxAge⟩,
          ⟨ascii "content-type", file.contentType⟩, ⟨ascii "x-content-type-options", ascii "nosniff"⟩],
        file.content⟩ := by
      have isNotHad : ¬ file.IsHadBy request := fun ⟨_, has, _⟩ => by rw [isTag] at has; cases has
      rw [StaticFile.response, ite_eq_right isNotHad, StaticFile.cacheFields, isTag]
      rfl
    rw [Option.getD_none, decide_true_of rfl]
    wp_auto
    wp_apply wp_ResponseWriter_AddHeader w _ ⟨go!"Content-Type", file.contentType⟩
      ((Wandler.Field.addable_lower _).1 HhasType) $$ [$Hw] as Hw
    wp_apply wp_ResponseWriter_AddHeader w _ ⟨go!"X-Content-Type-Options", go!"nosniff"⟩ (by decide +kernel)
      $$ [$Hw] as Hw
    wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
    simp only [List.nil_append, List.cons_append, cacheControl, contentType, options]
    rw [isResponse]
    iapply HΦ
    iframe
  | some tag =>
    obtain ⟨isName, isQuoted⟩ := StaticFile.tag_eq isTag
    have isThere : ¬ tag = [] := by rw [isQuoted]; exact List.cons_ne_nil _ _
    rw [Option.getD_some]
    wp_if isThere
    have fields : file.cacheFields =
        [⟨ascii "cache-control", ascii "max-age=" ++ Bytes.ofNat file.maxAge⟩, ⟨ascii "etag", tag⟩] := by
      rw [StaticFile.cacheFields, isTag]; rfl
    have isHad : file.IsHadBy request ↔ request.Names tag :=
      ⟨fun ⟨_, has, named⟩ => by rw [isTag] at has; cases has; exact named, fun named => ⟨tag, isTag, named⟩⟩
    rw [isTag, Option.getD_some]
    wp_apply wp_ResponseWriter_AddHeader w _ ⟨go!"ETag", tag⟩
      ((Wandler.Field.addable_lower _).1 (by rw [isQuoted]; exact quoted_valid isName)) $$ [$Hw] as Hw
    rw [isTag, Option.getD_some]
    wp_apply wp_names $$ [$Hr] as Hr
    by_cases named : request.Names tag
    · wp_if named
      wp_apply wp_ResponseWriter_WriteHeader w _ 304 (by omega) $$ [$Hw] as Hw
      simp only [List.nil_append, List.cons_append, cacheControl, etag]
      rw [StaticFile.response, ite_eq_left (isHad.2 named), fields]
      iapply HΦ
      iframe
    · wp_if named
      wp_apply wp_ResponseWriter_AddHeader w _ ⟨go!"Content-Type", file.contentType⟩
        ((Wandler.Field.addable_lower _).1 HhasType) $$ [$Hw] as Hw
      wp_apply wp_ResponseWriter_AddHeader w _ ⟨go!"X-Content-Type-Options", go!"nosniff"⟩ (by decide +kernel)
        $$ [$Hw] as Hw
      wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
      simp only [List.nil_append, List.cons_append, cacheControl, etag, contentType, options]
      rw [StaticFile.response, ite_eq_right fun had => named (isHad.1 had), fields]
      iapply HΦ
      iframe

/-- The function of a route that serves the file. -/
theorem ServeRoute_does (A : Wandler.App) [Pos.Countable A.State] [Pos.Countable A.Result] (names : AppNames)
    (file : StaticFile) (f : Loc) :
    isFile (GF := GF) file f ⊢ A.does names (methods (go.GoType.PointerType File.ty) go!"ServeRoute" #f)
      fun request _ => .respond (file.response request) := by
  iintro #Hfile
  ihave ⟨#Hpkg, %hasType⟩ := isFile_parts file f $$ Hfile
  wp_route
  wp_apply wp_File_Serve file f w r request $$ [$Hfile $Hw $Hr] as ⟨Hw, -⟩
  iapply HΦ $$ %(file.response request)
  iframe Hw Hleft
  ipureintro; exact StaticFile.response_valid hasType request

end proof

end github_com.iasakura.wandler.static

end Perennial
