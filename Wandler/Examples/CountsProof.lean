/-
The handlers of examples/counts/counts.go follow the model of `Wandler/Examples/Counts.lean`.

* `wp_count`: the function that reads a file returns the numbers of its whole content, or says that it is
  too long when it has read more than `maxFile`, or that the end does not come.
* A `PUT` takes its action when it has read the whole file and its transaction commits. If it is refused
  before, the model refuses every request that begins so.
* A `GET` takes its action when its view begins.

`putFile_does`, `getFile_does` and `getHealth_does` say for each route that its function does what the model
says, and `wp_New` that the handler that `New` makes follows the model.
-/
module

public import Wandler.App.Stored
public import Wandler.App.UploadMux
public import Wandler.Examples.CountsHistory
public import Wandler.Examples.CountsStores
public import Wandler.Proof.AppSteps
public import Wandler.Proof.Health
public import Wandler.Proof.Json.Access
public import Wandler.Proof.Json.Http
public import Wandler.Proof.Json.Init
public import Wandler.Proof.Json.Lists
public import Wandler.Proof.Kv
public import Wandler.Proof.KvView
public import Wandler.Proof.Number
public import Wandler.Proof.Program
public import Wandler.Proof.Request
public import Wandler.Proof.Retry
public import Wandler.Proof.Url
public import Wandler.GeneratedProof.github_com.iasakura.wandler.examples.counts

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Wandler.Counts

open Perennial

/-- A result as numbers, to show that there are countably many. -/
def Result.code : Result → Nat × Nat × Nat
  | .numbers counted => (0, counted.lines, counted.bytes)
  | .missing => (1, 0, 0)
  | .healthy => (2, 0, 0)
  | .unavailable => (3, 0, 0)

instance : Pos.Countable Result :=
  .ofInjective (fun result => Pos.Countable.encode result.code) fun s t h => by
    have h := Pos.encode_inj h
    cases s with
    | numbers n => cases t with
      | numbers m => cases n; cases m; simp_all [Result.code]
      | _ => simp_all [Result.code]
    | _ => cases t <;> simp_all [Result.code]

instance : Pos.Countable app.State := inferInstanceAs (Pos.Countable (List (Bytes × Bytes)))
instance : Pos.Countable app.Result := inferInstanceAs (Pos.Countable Result)

/-- The application, with its state in the database. -/
abbrev stored : StoredApp where
  app := app
  Stores := Stores
  response _ result := result.response
  response_valid _ result := by cases result <;> exact Response.json_valid (by omega) (by omega)
  unavailable := .unavailable
  refuses _ _ := .unavailable

/-- The result of a `GET` when these files are there. -/
def look (files : Files) (name : FileName) : Result :=
  match files.lookup name with
  | some content => .numbers (numbersOf content)
  | none => .missing

theorem step_look (files : Files) (name : FileName) : Step files (.get name) (look files name) files := by
  unfold look
  cases found : files.lookup name with
  | none => exact .getMissing found
  | some _ => exact .get found

end Wandler.Counts

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

namespace github_com.iasakura.wandler.examples.counts

open json (isValue areElements areMembers Value)

/-- `ParseUint` reads the number that is there, if it is not more than the limit. -/
theorem parsed_number {digits : GoString} {number max : w64} {ok : Bool}
    (parsed : if ok then digits ≠ [] ∧ digits.all Byte.isDigit = true ∧
        uint.nat number = decimalOf digits ∧ uint.nat number ≤ uint.nat max
      else digits = [] ∨ digits.all Byte.isDigit = false ∨ uint.nat max < decimalOf digits)
    {n : Nat} (isNumber : digits = Bytes.ofNat n) (fits : n ≤ uint.nat max) :
    number = W64 (n : Int) := by
  subst isNumber
  rw [decimalOf_ofNat, ofNat_all_digits] at parsed
  cases ok with
  | true => have := parsed.2.2.1; word
  | false =>
    rcases parsed with none | notDigits | over
    · exact absurd none (Bytes.ofNat_ne_nil n)
    · cases notDigits
    · omega

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.counts.Assumptions]

package_initialization pkg_id.github_com.iasakura.wandler.examples.counts

/-! ## Names -/

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] go_gctx hG sem package_sem in
/-- The bytes of a name, as the comparisons in `isNameByte`. -/
theorem isNameByte_iff (b : w8) : (Byte.isAlpha b ∨ Byte.isDigit b ∨ b ∈ ascii "-_") ↔
    (uint.Z (W8 65) ≤ uint.Z b ∧ uint.Z b ≤ uint.Z (W8 90)) ∨
      (uint.Z (W8 97) ≤ uint.Z b ∧ uint.Z b ≤ uint.Z (W8 122)) ∨
      (uint.Z (W8 48) ≤ uint.Z b ∧ uint.Z b ≤ uint.Z (W8 57)) ∨ b = W8 45 ∨ b = W8 95 := by
  rw [show b ∈ ascii "-_" ↔ b = W8 45 ∨ b = W8 95 by simp [ascii]]
  simp only [Byte.isAlpha, Byte.isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> intro h <;> rcases h with h | h | h <;> word

theorem wp_isNameByte (b : w8) :
    {{ (True : IProp GF) }} (App (Val (@! isNameByte)) (Val #b))
    {{ RET #(decide (Byte.isAlpha b ∨ Byte.isDigit b ∨ b ∈ ascii "-_")); True }} := by
  wp_start
  generalize h : decide (Byte.isAlpha b ∨ Byte.isDigit b ∨ b ∈ ascii "-_") = r
  wp_auto
  repeat' wp_if_destruct
  all_goals cases r
  all_goals
    first
    | iapply HΦ; itrivial
    | have isByte := (isNameByte_iff _).1 (of_decide_eq_true h)
      grind
    | have notByte := mt (isNameByte_iff _).2 (of_decide_eq_false h)
      grind

theorem wp_isName (name : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isName)) (Val #name))
    {{ RET #(decide (Counts.IsName name)); True }} := by
  wp_start
  generalize Hr : decide (Counts.IsName name) = r
  wp_auto
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hs" ∷ ⌜name = pre ++ post⌝ ∗
      "%Hpre" ∷ ⌜∀ byte ∈ pre, Byte.isAlpha byte ∨ Byte.isDigit byte ∨ byte ∈ ascii "-_"⌝ :
      IProp GF) $$ [i]
  · iexists [], name
    iframe i
    ipureintro; simp
  wp_for HI
  subst Hs
  wp_apply wp_string_len as %Hl
  cases post with
  | nil =>
    rw [loop_end]
    simp only [List.append_nil] at Hr Hl ⊢
    wp_auto
    by_cases isEmpty : pre = []
    · obtain rfl : false = r := by
        rw [← Hr, isEmpty]; rfl
      wp_if isEmpty
      iapply HΦ; itrivial
    · have isSome : 1 ≤ pre.length := List.length_pos_iff.2 isEmpty
      wp_if isEmpty
      wp_apply wp_string_len as %_
      obtain rfl : decide (uint.Z (W64 (pre.length : Int)) ≤ uint.Z (W64 64)) = r := by
        rw [← Hr]
        exact decide_eq_decide.2 ⟨fun h => ⟨isSome, by word, Hpre⟩, fun h => by have := h.2.1; word⟩
      iapply HΦ; itrivial
  | cons b post =>
    rw [loop_body Hl]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_apply wp_isNameByte
    by_cases Hb : Byte.isAlpha b ∨ Byte.isDigit b ∨ b ∈ ascii "-_"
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
    · obtain rfl : false = r := by
        rw [← Hr]; exact (decide_false_of fun isName => Hb (isName.2.2 b (by simp))).symm
      wp_if Hb
      wp_for_post
      iapply HΦ; itrivial

/-! ## Rows and JSON -/

/-- The Go value of the numbers of a file. -/
def goNumbers [GooseExts] [GoGlobalContext] (n : Counts.Numbers) : numbers :=
  ⟨W64 (n.lines : Int), W64 (n.bytes : Int)⟩

theorem wp_numbers_row (n : Counts.Numbers) (lines : n.lines < 2 ^ 64) (bytes : n.bytes < 2 ^ 64) :
    {{ (True : IProp GF) }}
      (App (Val (goNumbers n @!! numbers.ty @!! go!"row")) (Val #()))
    {{ RET #(n.row : GoString); True }} := by
  wp_start
  wp_auto
  wp_apply wp_FormatUint
  wp_apply wp_FormatUint
  rw [show uint.nat (W64 (n.lines : Int)) = n.lines by word,
    show uint.nat (W64 (n.bytes : Int)) = n.bytes by word,
    show Bytes.ofNat n.lines ++ [32#8] ++ Bytes.ofNat n.bytes = n.row from rfl]
  iapply HΦ
  itrivial

/-- `numbersIn` reads what `row` has written. -/
theorem wp_numbersIn (n : Counts.Numbers) (lines : n.lines ≤ Counts.maxFile)
    (bytes : n.bytes ≤ Counts.maxFile) :
    {{ (True : IProp GF) }} (App (Val (@! numbersIn)) (Val #(n.row : GoString)))
    {{ RET #(goNumbers n); True }} := by
  wp_start
  wp_auto
  wp_apply wp_Cut as %first %second %found %cut
  rw [show Wandler.cutByte (W8 32) _ = _ from Counts.cut_row n] at cut
  cases found with
  | false => cases cut
  | true =>
  cases cut
  wp_apply wp_ParseUint as %a %ok %parsed
  wp_apply wp_ParseUint as %b %ok' %parsed'
  have limit : uint.nat (W64 1099511627776) = Counts.maxFile := by decide
  rw [parsed_number parsed rfl (by omega), parsed_number parsed' rfl (by omega),
    show numbers.mk (W64 (n.lines : Int)) (W64 (n.bytes : Int)) = goNumbers n from rfl]
  iapply HΦ
  itrivial

/-- `value()` is the numbers in JSON. -/
theorem wp_numbers_value (n : Counts.Numbers) (lines : n.lines < 2 ^ 63) (bytes : n.bytes < 2 ^ 63) :
    {{ (True : IProp GF) }}
      (App (Val (goNumbers n @!! numbers.ty @!! go!"value")) (Val #()))
    {{ (v : Value), RET #v; isValue v n.toJson }} := by
  wp_start
  wp_auto
  wp_apply json.wp_Int as %first #Hfirst
  rw [show sint.Z (W64 (n.lines : Int)) = (n.lines : Int) by word]
  wp_apply json.wp_Int as %second #Hsecond
  rw [show sint.Z (W64 (n.bytes : Int)) = (n.bytes : Int) by word]
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply json.wp_Object _ _ _ [(go!"lines", .int n.lines), (go!"bytes", .int n.bytes)]
    $$ [$Hsl] as %v #Hv
  · rw [show ∀ a b z : json.Member, [a, z].set (sint.nat (W64 (0 + 1))) b = [a, b] from
      fun _ _ _ => rfl]
    iapply json.areMembers_cons
    iframe Hfirst
    iapply json.areMembers_cons
    iframe Hsecond
    iapply json.areMembers_nil
  rw [show n.toJson = .object [(go!"lines", .int n.lines), (go!"bytes", .int n.bytes)] from rfl]
  iapply HΦ
  iexact Hv

/-! ## Reading a file -/

theorem wp_newlines (s : GoString) (fits : s.length < 2 ^ 64) :
    {{ (True : IProp GF) }} (App (Val (@! newlines)) (Val #s))
    {{ RET #(W64 (s.count 0x0a : Int)); (True : IProp GF) }} := by
  wp_start
  wp_auto
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "n" ∷ n_ptr ↦ W64 (pre.count 0x0a : Int) ∗ "%Hs" ∷ ⌜s = pre ++ post⌝ : IProp GF) $$ [i n]
  · iexists [], s
    iframe
    ipureintro; rfl
  wp_for HI
  subst Hs
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
  cases post with
  | nil =>
    rw [loop_end]
    wp_auto
    rw [List.append_nil]
    iapply HΦ; itrivial
  | cons b post =>
    rw [loop_body Hl]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_join iprop("n" ∷ n_ptr ↦ W64 ((pre ++ [b]).count 0x0a : Int) ∗
        "s" ∷ s_ptr ↦ (pre ++ b :: post) ∗ "i" ∷ i_ptr ↦ W64 (pre.length : Int))
      with [n s i] as ⟨n, s, i⟩
    · rw [show W64 (pre.count 0x0a : Int) + W64 1 = W64 ((pre ++ [W8 10]).count 0x0a : Int) by
        rw [List.count_append, show [W8 10].count 0x0a = 1 from rfl]; word]
      iframe
    · have other : ¬ b = 10#8 := ‹¬ b = W8 10›
      rw [show (pre ++ [b]).count 0x0a = pre.count 0x0a by
        rw [List.count_append, List.count_singleton]; simp [other]]
      iframe
    wp_for_post
    iframe
    iexists pre ++ [b], post
    rw [next_index]
    iframe
    ipureintro; simp

/-- `count(body)` reads the file, for any contract with the server. If it returns numbers, they are those of the
whole content, and the caller has all that it needs to answer. If it returns that the file is too long, it has
read more than `maxFile` bytes. -/
theorem wp_count (C : UploadContract GF) (i : ReqId) (r : Wandler.Request)
    (reading : Bytes → IProp GF) (taken : Bytes → Option Response → IProp GF) (lost : IProp GF)
    (w body : Loc) :
    {{ canRead C i r reading taken lost w body ∗ reading [] }}
      (App (Val (@! count)) (Val #body))
    {{ (n : numbers) (fits ok : Bool), RET (PairV (PairV #n #fits) #ok);
        (∃ got : Bytes, ⌜ok = true ∧ fits = true ∧ n = goNumbers (Counts.numbersOf got) ∧
            got.length ≤ Counts.maxFile⌝ ∗ C.pre i { r with body := got } ∗ taken got none) ∨
        (⌜ok = true ∧ fits = false⌝ ∗ ∃ got : Bytes, ⌜Counts.maxFile < got.length⌝ ∗ reading got) ∨
        (⌜ok = false⌝ ∗ lost) }} := by
  wp_start as ⟨#Hread, Hreading⟩
  wp_auto
  ihave HI : (∃ got : Bytes, "lines" ∷ lines_ptr ↦ W64 (got.count 0x0a : Int) ∗
      "size" ∷ size_ptr ↦ W64 (got.length : Int) ∗ "Hreading" ∷ reading got ∗
      "%Hgot" ∷ ⌜got.length ≤ 2 ^ 40⌝ : IProp GF) $$ [lines size Hreading]
  · iexists []
    iframe
    ipureintro; decide
  wp_for HI
  iunfold canRead at Hread
  ihave #Hread' := Hread $$ %got
  wp_apply Hread' $$ Hreading as %part %more Hpart
  icases Hpart with (⟨⟨%Hok, %some, %fits⟩, Hreading⟩ | ⟨⟨%Hok, %ended⟩, Hpre, Htaken, -⟩ |
    ⟨%Hok, Hlost⟩)
  · -- a part of the file
    subst Hok
    wp_auto
    rw [decide_false_of some]
    wp_auto
    wp_apply wp_string_len as %small
    have len : uint.nat (W64 (part.length : Int)) = part.length := by word
    wp_if_destruct
    · wp_for_post
      iapply HΦ
      iright; ileft
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      iexists got ++ part
      iframe
      ipureintro
      rw [List.length_append]; unfold Counts.maxFile; word
    · wp_apply wp_newlines part (by rw [List.length_append] at fits; omega)
      wp_apply wp_string_len as -
      wp_for_post
      iframe
      iexists got ++ part
      rw [show W64 (got.count 0x0a : Int) + W64 (part.count 0x0a : Int) =
          W64 ((got ++ part).count 0x0a : Int) by rw [List.count_append]; word,
        show W64 (got.length : Int) + W64 (part.length : Int) = W64 ((got ++ part).length : Int) by
          rw [List.length_append]; word]
      iframe
      ipureintro
      rw [List.length_append]; word
  · -- the end of the file
    subst Hok ended
    wp_auto
    wp_for_post
    have lines : got.count 0x0a ≤ got.length := List.count_le_length
    iapply HΦ
    ileft
    iexists got
    iframe
    ipureintro; exact ⟨rfl, rfl, rfl, Hgot⟩
  · -- the end does not come
    subst Hok
    wp_auto
    wp_for_post
    iapply HΦ
    iright; iright
    iframe Hlost
    ipureintro; rfl

/-! ## Errors -/

theorem wp_respondError (w : Loc) (status : Nat) (message : GoString)
    (hstatus : 200 ≤ status ∧ status ≤ 599) :
    {{ (ownWriter w .initial : IProp GF) }}
      (App (App (App (Val (@! respondError)) (Val #w)) (Val #(W64 (status : Int)))) (Val #message))
    {{ RET #(); ownWriter w (Counts.errorResponse status message) }} := by
  wp_start as Hw
  wp_auto
  wp_apply json.wp_String as %text #Htext
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply json.wp_Object _ _ _ [(go!"error", .string message)] $$ [$Hsl] as %v #Hv
  · iapply json.areMembers_cons
    iframe Htext
    iapply json.areMembers_nil
  wp_apply json.wp_Respond w status v _ hstatus $$ [$Hw $Hv] as Hw
  iapply HΦ
  rw [Counts.errorResponse, show ascii "error" = go!"error" from rfl]
  iframe Hw

theorem wp_unavailable (w : Loc) :
    {{ (ownWriter w .initial : IProp GF) }} (App (Val (@! unavailable)) (Val #w))
    {{ RET #(); ownWriter w Counts.Result.unavailable.response }} := by
  wp_start as Hw
  wp_auto
  wp_apply wp_respondError w 503 _ (by omega) $$ [$Hw] as Hw
  iapply HΦ
  rw [show Counts.Result.unavailable.response = Counts.errorResponse 503 go!"try again" from rfl]
  iexact Hw

/-! ## The functions of the routes -/

variable (names : AppNames)

/-- The functions of the server at `s` may be called. -/
def isServer (s : Loc) : IProp GF :=
  iprop(∃ (server : server),
    "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.counts ∗
    "#Hs" ∷ s ↦□ server ∗
    "#Hstop" ∷ isStop server.stop' ∗
    "#Hhealth" ∷ wandler.isHealth server.health' ∗
    "#Hdb" ∷ Counts.stored.inDatabase names)

instance isServer_persistent (s : Loc) : Persistent (isServer (GF := GF) names s) := by
  unfold isServer named; infer_instance

/-- A transaction that writes the row of a file does what the model says of the `PUT`. -/
theorem put_commits (name : GoString) (content : Bytes) (short : content.length ≤ Counts.maxFile) :
    Counts.stored.Commits
      (({} : KvTxn).write (go!"files", name) (some (Counts.numbersOf content).row))
      (.put name content) (.numbers (Counts.numbersOf content)) := by
  intro store files stores _
  refine ⟨(name, content) :: files, .put, ?_⟩
  rw [KvTxn.apply_put, KvTxn.apply_of_writes_nil rfl]
  exact stores.put short

/-- `PUT /files/NAME`. The function reads the file before it takes its action. -/
theorem putFile_does (s : Loc) :
    isServer (GF := GF) names s ⊢
      Counts.app.doesUpload names (methods (go.GoType.PointerType server.ty) go!"putFile" #s)
        fun request values =>
          if ¬ Counts.IsName (segmentOf values (ascii "name")) then .respond Counts.badName
          else if request.body.length ≤ Counts.maxFile then
            Counts.act (.put (segmentOf values (ascii "name")) request.body)
          else .respond Counts.tooLong := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iStructNamed Hs
  unfold App.doesUpload
  iintro !> %w %p %body %requestId %request %vs %values %reading %taken %lost %Φ !>
    ⟨%model, Hr, %noBody, Hw, Hvalues, Hreading, #Hread⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
  rw [show (Param.values values go!"name").headD [] = segmentOf values (ascii "name") from rfl]
  obtain ⟨name, isSegment⟩ : ∃ name, segmentOf values (ascii "name") = name := ⟨_, rfl⟩
  rw [isSegment]
  dsimp only
  wp_apply wp_isName
  by_cases isName : Counts.IsName name
  case neg =>
    wp_if isName
    wp_apply wp_respondError w 400 _ (by omega) $$ [$Hw] as Hw
    iapply HΦ
    iright; ileft
    iexists [], Counts.badName
    iframe
    ipureintro
    exact ⟨Response.json_valid (by omega) (by omega), fun _ _ => by rw [isSegment, ite_eq_left isName]⟩
  wp_if isName
  wp_apply wp_count _ requestId request reading taken lost w body $$ [$Hread $Hreading]
    as %n %fits %ok Hcount
  icases Hcount with (⟨%got, ⟨%isOk, %isFits, %same, %short⟩, Hleft, Htaken⟩ |
    ⟨⟨%isOk, %isLong⟩, %got, %long, Hreading⟩ | ⟨%isOk, Hlost⟩)
  · -- the whole file
    subst isOk isFits same
    have lines : got.count 0x0a ≤ got.length := List.count_le_length
    have small : got.length ≤ 2 ^ 40 := short
    have does : routedProcedure Counts.routes { request with body := got } = Counts.act (.put name got) := by
      refine (model _ ⟨rfl, by rw [noBody]; exact List.nil_prefix⟩).trans ?_
      dsimp only
      rw [isSegment, ite_eq_right (not_not_intro isName), ite_eq_left short]
    rw [does]
    wp_auto
    ipersist n
    ipersist name
    wp_apply Counts.stored.wp_Do names requestId (.put name got) _ _ iprop(True)
      (fun result => iprop(⌜result = .numbers (Counts.numbersOf got)⌝))
      (fun result => by iintro -; itrivial) $$ [$Hdb $Hleft] as %outcome Hout
    · isplitr
      · itrivial
      iintro !> %t %Ψ !> ⟨-, Ht⟩ HΨ
      rw [← recv_eq_func_mk BAnon (BNamed "t")]
      wp_call
      wp_auto
      wp_apply wp_numbers_row _ (by show got.count 0x0a < _; omega) (by show got.length < _; omega)
      wp_apply kv.wp_Put $$ [$Ht] as Ht
      iapply HΨ $$ %true
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro; exact put_commits name got short
      · ipureintro; rfl
    have notUnknown : decide (kvCommitted = W64 2) = false ∧ decide (kvFailed = W64 2) = false ∧
        decide (retryRefused = W64 2) = false ∧ decide (kvUnknown = W64 2) = true := by decide
    have notCommitted : decide (kvFailed = W64 1) = false ∧
        decide (retryRefused = W64 1) = false := by decide
    icases Hout with (⟨%isCommitted, %result, Hleft, %isResult⟩ | ⟨%failed, Hleft, -⟩ | %unknown)
    · subst isCommitted isResult
      rw [notUnknown.1]
      wp_auto
      wp_apply wp_numbers_value _ (by show got.count 0x0a < _; omega)
        (by show got.length < _; omega) as %value #Hvalue
      wp_apply json.wp_Respond w 200 value _ (by omega) $$ [$Hw $Hvalue] as Hw
      iapply HΦ
      ileft
      iexists got, _, false
      iframe Hleft
      isplitl
      · iapply (ownStreamWriter_false _ _ _).2
        iframe
      ipureintro; exact Counts.stored.response_valid (.put name got) (.numbers (Counts.numbersOf got))
    · have other : decide (outcome = W64 2) = false ∧ decide (outcome = W64 1) = false := by
        rcases failed with rfl | rfl
        · exact ⟨notUnknown.2.1, notCommitted.1⟩
        · exact ⟨notUnknown.2.2.1, notCommitted.2⟩
      rw [other.1]
      wp_auto
      rw [other.2]
      wp_auto
      wp_apply wp_unavailable $$ [$Hw] as Hw
      iapply HΦ
      ileft
      iexists got, _, false
      iframe Hleft
      isplitl
      · iapply (ownStreamWriter_false _ _ _).2
        iframe
      ipureintro; exact Counts.stored.response_valid (.put name got) .unavailable
    · subst unknown
      rw [notUnknown.2.2.2]
      wp_auto
      unfold isStop
      wp_apply Hstop as %Hfalse
      exact Hfalse.elim
  · -- too long
    subst isOk isLong
    wp_auto
    wp_apply wp_respondError w 413 _ (by omega) $$ [$Hw] as Hw
    iapply HΦ
    iright; ileft
    iexists got, Counts.tooLong
    iframe
    ipureintro
    refine ⟨Response.json_valid (by omega) (by omega), fun whole begins => ?_⟩
    have := begins.2.length_le
    dsimp only at this
    rw [isSegment, ite_eq_right (not_not_intro isName), ite_eq_right (by omega)]
  · -- the end does not come
    subst isOk
    wp_auto
    iapply HΦ
    iright; iright
    iexact Hlost

/-- `GET /files/NAME` -/
theorem getFile_does (s : Loc) :
    isServer (GF := GF) names s ⊢
      Counts.app.does names (methods (go.GoType.PointerType server.ty) go!"getFile" #s)
        fun _ values => Counts.act (.get (segmentOf values (ascii "name"))) := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  wp_route
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
  rw [show (Param.values values go!"name").headD [] = segmentOf values (ascii "name") from rfl]
  generalize segmentOf values (ascii "name") = name
  wp_apply Counts.stored.wp_BeginView names requestId (.get name) (Counts.look · name)
    (fun files => Counts.step_look files name) $$ [$Hdb $Hleft] as %v %sees ⟨Hv, Hleft⟩
  wp_apply kv.wp_View_Get $$ [$Hv] as %row ⟨Hv, %isRow⟩
  wp_apply kv.wp_View_End $$ [$Hv]
  cases sees with
  | none =>
    rw [Option.isSome_none]
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    stored_answer Counts.stored (.get name) .unavailable
  | some store =>
  icases Hleft with ⟨%files, %stores, Hleft⟩
  have isRow := isRow store rfl
  rw [show (go!"files", name) = (ascii "files", name) from rfl, stores.row] at isRow
  rw [Option.isSome_some]
  wp_auto
  unfold Counts.look
  cases found : files.lookup name with
  | none =>
    rw [found] at isRow
    subst isRow
    rw [Option.map_none, Option.isSome_none]
    wp_auto
    wp_apply wp_respondError w 404 _ (by omega) $$ [$Hw] as Hw
    stored_answer Counts.stored (.get name) .missing
  | some content =>
    rw [found] at isRow
    subst isRow
    have short : content.length ≤ 2 ^ 40 := stores.length_le found
    have lines : content.count 0x0a ≤ content.length := List.count_le_length
    rw [Option.map_some, Option.isSome_some, Option.getD_some]
    wp_auto
    wp_apply wp_numbersIn _ (Nat.le_trans lines short) short
    wp_apply wp_numbers_value _ (by show content.count 0x0a < _; omega)
      (by show content.length < _; omega) as %value #Hvalue
    wp_apply json.wp_Respond w 200 value _ (by omega) $$ [$Hw $Hvalue] as Hw
    stored_answer Counts.stored (.get name) (.numbers (Counts.numbersOf content))

/-- `getHealth` answers 200 or 503, as `Serving` says. The model allows both. -/
theorem getHealth_does (s : Loc) :
    isServer (GF := GF) names s ⊢
      Counts.app.does names (methods (go.GoType.PointerType server.ty) go!"getHealth" #s)
        fun _ _ => Counts.act .health := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iStructNamed Hs
  wp_route
  wp_apply wandler.wp_Health_Serving $$ [$Hhealth] as %serving _
  cases serving with
  | false =>
    wp_auto
    iapply wp_fupd
    wp_apply wp_unavailable $$ [$Hw] as Hw
    imod Counts.stored.take names requestId .health .unavailable (fun _ => .unavailable)
      $$ Hdb Hleft with Hleft
    imodintro
    stored_answer Counts.stored .health .unavailable
  | true =>
    wp_auto
    wp_apply json.wp_Bool as %yes #Hyes
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply json.wp_Object _ _ _ [(go!"healthy", .bool true)] $$ [$Hsl] as %object #Hobject
    · iapply json.areMembers_cons
      iframe Hyes
      iapply json.areMembers_nil
    iapply wp_fupd
    wp_apply json.wp_Respond w 200 object _ (by omega) $$ [$Hw $Hobject] as Hw
    imod Counts.stored.take names requestId .health .healthy (fun _ => .health)
      $$ Hdb Hleft with Hleft
    imodintro
    stored_answer Counts.stored .health .healthy

/-! ## The handler -/

/-- `New` makes a handler that follows the model, if the database holds its state. -/
theorem wp_New (stop : GoFunc) (health : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.counts ∗
        isStop stop ∗ wandler.isHealth health ∗ Counts.stored.inDatabase names }}
      (App (App (Val (@! New)) (Val #stop)) (Val #health))
    {{ (m : Loc), RET #m; Counts.app.servesUploads names m }} := by
  wp_start as ⟨#Hstop, #Hhealth, #Hdb⟩
  wp_auto
  irename «$r0» => Hs
  generalize «$r0_ptr» = s at *
  ipersist Hs
  iapply wp_fupd
  wp_apply wandler.wp_NewUploadMux as %m Hmux
  let method (name : GoString) : GoFunc := methods (go.GoType.PointerType server.ty) name #s
  let functions : List RouteFunc := [.upload (method go!"putFile"), .whole (method go!"getFile"),
    .whole (method go!"getHealth")]
  wp_add_upload_routes m (W64 1024) functions Counts.routes
  imod Counts.app.servesUploads_of_routes names m _ functions Counts.routes rfl (isServer names s)
    ⟨putFile_does names s, ⟨_, rfl, getFile_does names s⟩, ⟨_, rfl, getHealth_does names s⟩, trivial⟩
    $$ Hmux [] with #Hserves
  · unfold isServer
    iexists _
    iframe #
  imodintro
  iapply HΦ $$ Hserves

end proof

end github_com.iasakura.wandler.examples.counts

end Perennial
