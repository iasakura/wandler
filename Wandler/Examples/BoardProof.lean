/-
The handlers of examples/board/board.go follow the model of `Wandler/Examples/Board.lean`.

The server keeps nothing in memory. The state of the model is in the database (`StoredApp.inDatabase`), and
`Board.Stores` says how the two agree. Each request takes its action at the step at which its transaction commits, or at
which its view begins.
-/
module

public import Wandler.App.Stored
public import Wandler.Examples.BoardPagesProof
public import Wandler.Examples.BoardStores
public import Wandler.Proof.Account
public import Wandler.Proof.Init
public import Wandler.Proof.Json.Http
public import Wandler.Proof.Static

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.iasakura.wandler.html (goContent goDocument)
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

namespace github_com.iasakura.wandler.examples.board

/-! ## The application -/

instance : Pos.Countable Board.Post :=
  .ofInjective (fun post => Pos.Countable.encode (post.number, post.author, post.time, post.text)) fun s t h => by
    have h := Pos.encode_inj h
    cases s; cases t; cases h; rfl

instance : Pos.Countable Board.State :=
  .ofInjective (fun state => Pos.Countable.encode (state.accounts, state.posts, state.written)) fun s t h => by
    have h := Pos.encode_inj h
    cases s; cases t; cases h; rfl

/-- A result as a value of a type that is known to be countable. -/
def coded : Board.Result → (Account.Result ⊕ (Option Bytes × List Board.Post)) ⊕ Nat
  | .account result => .inl (.inl result)
  | .listed viewer posts => .inl (.inr (viewer, posts))
  | .posted => .inr 0
  | .deleted => .inr 1
  | .missing => .inr 2
  | .notOwn => .inr 3
  | .noSession => .inr 4
  | .healthy true => .inr 5
  | .healthy false => .inr 6

instance : Pos.Countable Board.Result :=
  .ofInjective (fun result => Pos.Countable.encode (coded result)) fun s t h => by
    have h := Pos.encode_inj h
    rcases s with _ | _ | _ | _ | _ | _ | _ | (_ | _) <;> rcases t with _ | _ | _ | _ | _ | _ | _ | (_ | _) <;>
      simp_all [coded]

theorem accountResponse_valid (isSecure : Bool) (action : Account.Action) (result : Account.Result) :
    (Board.accountResponse isSecure action result).Valid := by
  have toList : Board.toList.Valid := Response.seeOther_valid _
  cases result with
  | issued token isToken now =>
    refine ⟨⟨show 200 ≤ 303 by omega, show 303 ≤ 599 by omega, fun _ => rfl⟩, fun field mem => ?_⟩
    rcases List.mem_append.1 mem with mem | mem
    · exact toList.2 field mem
    · obtain rfl := List.mem_singleton.1 mem
      exact ⟨Account.sessionCookie_valid isSecure isToken, rfl⟩
  | refused =>
    cases action with
    | login => exact Response.html_valid (by omega) (by omega)
    | _ => exact toList
  | loggedOut | changed => exact toList
  | _ => exact Response.html_valid (by omega) (by omega)

theorem response_valid (isSecure : Bool) (action : Board.Action) (result : Board.Result) :
    (Board.response isSecure action result).Valid := by
  cases result with
  | account result =>
    cases action with
    | account action => exact accountResponse_valid isSecure action result
    | _ => exact Response.html_valid (by omega) (by omega)
  | posted => exact Response.seeOther_valid _
  | deleted => exact Response.seeOther_valid _
  | healthy isServing => cases isServing <;> simp only [Board.response] <;> decide +kernel
  | _ => exact Response.html_valid (by omega) (by omega)

variable (isSecure : Bool) (lifetime : Nat) (sheet : StaticFile)

instance : Pos.Countable (Board.app isSecure lifetime sheet).State := inferInstanceAs (Pos.Countable Board.State)
instance : Pos.Countable (Board.app isSecure lifetime sheet).Result := inferInstanceAs (Pos.Countable Board.Result)

/-- The application, with its state in the database. -/
abbrev stored : StoredApp where
  app := Board.app isSecure lifetime sheet
  Stores := Board.Stores
  response := Board.response isSecure
  response_valid := response_valid isSecure
  unavailable := .account .unavailable
  refuses _ _ := .unavailable

/-- It has the accounts of package account. -/
def keepsAccounts : (stored isSecure lifetime sheet).KeepsAccounts lifetime where
  app := Board.hasAccounts isSecure lifetime sheet
  commits := Board.commits_account
  unavailable := rfl

section initialization
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt secretExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.board.Assumptions]

package_initialization pkg_id.github_com.iasakura.wandler.examples.board

end initialization

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt secretExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.board.Assumptions]

variable (names : AppNames)

/-! ## The rows -/

theorem key_sum {rest : w64} (small : uint.nat rest ≤ Board.numbers) :
    uint.nat (W64 10000000000000000 + rest) = 10 ^ 16 + uint.nat rest := by
  change rest.toNat ≤ 10 ^ 16 at small
  show (BitVec.ofInt 64 10000000000000000 + rest).toNat = 10 ^ 16 + rest.toNat
  rw [BitVec.toNat_add, show (BitVec.ofInt 64 10000000000000000).toNat = 10 ^ 16 by decide]
  exact Nat.mod_eq_of_lt (by omega)

/-- `postIn` finds the number of a post again. -/
theorem key_number {number : Nat} (small : number ≤ Board.numbers) :
    (W64 2 * W64 10000000000000000 - W64 ((10 ^ 16 + (Board.numbers - number) : Nat) : Int)) = W64 (number : Int) := by
  rw [show W64 2 * W64 10000000000000000 = W64 20000000000000000 by decide]
  unfold Board.numbers at *
  apply BitVec.eq_of_toNat_eq
  have a : (W64 20000000000000000 : w64).toNat = 20000000000000000 := by decide
  have b : (W64 ((10 ^ 16 + (10 ^ 16 - number) : Nat) : Int) : w64).toNat = 10 ^ 16 + (10 ^ 16 - number) :=
    number_word (by omega)
  have c : (W64 (number : Int) : w64).toNat = number := number_word (by omega)
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [a, b]; omega)), a, b, c]
  omega

theorem wp_postKey (number : w64) (small : uint.nat number ≤ Board.numbers) :
    {{ (True : IProp GF) }} (App (Val (@! postKey)) (Val #number))
    {{ RET #(Board.postKey (uint.nat number)); True }} := by
  wp_start
  wp_auto
  wp_apply wandler.wp_FormatUint
  have less : uint.nat (W64 10000000000000000 - number) = Board.numbers - uint.nat number :=
    BitVec.toNat_sub_of_le (x := W64 10000000000000000) (BitVec.le_def.2 small)
  have small' : uint.nat (W64 10000000000000000 - number) ≤ Board.numbers := by omega
  rw [Board.postKey, numberKey, ← less]
  generalize W64 10000000000000000 - number = rest at small'
  rw [key_sum small']
  iapply HΦ; itrivial

theorem wp_postRow (number : Nat) (author text : GoString) (now : w64) :
    {{ (True : IProp GF) }}
      (App (App (App (Val (@! postRow)) (Val #author)) (Val #now)) (Val #text))
    {{ RET #(Board.postRow ⟨number, author, uint.nat now, text⟩); ⌜author.length < 2 ^ 64⌝ }} := by
  wp_start
  wp_auto
  wp_apply wandler.wp_FormatUint
  wp_apply wp_string_len as %inMemory
  wp_apply wandler.wp_FormatUint
  rw [show uint.nat (W64 (author.length : Int)) = author.length by word]
  rw [show (Bytes.ofNat (uint.nat now) ++ go!" " ++ Bytes.ofNat author.length ++ go!" " ++ author ++ text : GoString) =
    Board.postRow ⟨number, author, uint.nat now, text⟩ from rfl]
  iapply HΦ
  ipureintro; omega

/-- `postIn` reads the row of a post. For any other row it returns something. -/
theorem wp_postIn (key value : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! postIn)) (Val #(⟨key, value⟩ : kv.Row)))
    {{ (read : post), RET #read; ⌜∀ is : Board.Post, Board.Fits is → value = Board.postRow is →
        read.author' = is.author ∧ (key = Board.postKey is.number → read = goPost is)⌝ }} := by
  wp_start
  wp_auto
  wp_apply wandler.wp_ParseUint as %k %isKey %keyRead
  wp_apply wandler.wp_Cut as %first %afterTime %found %cut
  wp_apply wandler.wp_Cut as %second %rest %found' %cut'
  wp_apply wandler.wp_ParseUint as %time %isTime %timeRead
  wp_apply wp_string_len as %inMemory
  wp_apply wandler.wp_ParseUint as %length %isLength %lengthRead
  cases isLength with
  | false =>
    wp_auto
    iapply HΦ
    ipureintro
    intro is fits isRow
    exfalso
    obtain ⟨isCut, isCut'⟩ := Board.postRow_cut is
    rw [isRow, show Wandler.cutByte (W8 32) (Board.postRow is) = _ from isCut] at cut
    cases found with
    | false => cases cut
    | true =>
      cases cut
      rw [show Wandler.cutByte (W8 32) _ = _ from isCut'] at cut'
      cases found' with
      | false => cases cut'
      | true =>
        cases cut'
        simp only [Bool.false_eq_true, ↓reduceIte] at lengthRead
        rcases lengthRead with none | noDigit | long
        · exact Bytes.ofNat_ne_nil _ none
        · rw [ofNat_all_digits] at noDigit; cases noDigit
        · rw [decimalOf_ofNat, List.length_append] at long
          rw [List.length_append] at inMemory
          rw [number_word (by omega)] at long
          omega
  | true =>
    simp only [↓reduceIte] at lengthRead
    obtain ⟨-, -, isLength, small⟩ := lengthRead
    rw [number_word (by omega)] at small
    wp_auto
    rw [ite_eq_left (by refine ⟨?_, ?_, ?_⟩ <;> word)]
    wp_auto
    wp_apply wp_string_len as %inMemory'
    rw [ite_eq_left (by refine ⟨?_, ?_, ?_⟩ <;> word)]
    wp_auto
    have whole : sint.nat length = uint.nat length := by word
    have all : sint.nat (W64 (rest.length : Int)) = rest.length := by word
    rw [whole, all]
    iapply HΦ
    ipureintro
    intro is fits isRow
    obtain ⟨isCut, isCut'⟩ := Board.postRow_cut is
    rw [isRow, show Wandler.cutByte (W8 32) (Board.postRow is) = _ from isCut] at cut
    cases found with
    | false => cases cut
    | true =>
      cases cut
      rw [show Wandler.cutByte (W8 32) _ = _ from isCut'] at cut'
      cases found' with
      | false => cases cut'
      | true =>
        cases cut'
        rw [decimalOf_ofNat] at isLength
        have isAuthor : List.take (uint.nat length - 0) (List.drop 0 (is.author ++ is.text)) = is.author := by
          rw [isLength]; simp
        have isText : List.take ((is.author ++ is.text).length - uint.nat length)
            (List.drop (uint.nat length) (is.author ++ is.text)) = is.text := by
          rw [isLength]; simp
        refine ⟨isAuthor, fun sameKey => ?_⟩
        rw [isAuthor, isText, goPost]
        have isTime' : time = W64 (is.time : Int) := by
          cases isTime with
          | true =>
            simp only [↓reduceIte] at timeRead
            have same := timeRead.2.2.1
            rw [decimalOf_ofNat] at same
            exact BitVec.eq_of_toNat_eq (same.trans (number_word fits.2.1).symm)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at timeRead
            rcases timeRead with none | noDigit | long
            · exact absurd none (Bytes.ofNat_ne_nil _)
            · rw [ofNat_all_digits] at noDigit; cases noDigit
            · rw [decimalOf_ofNat, show uint.nat (W64 18446744073709551615) = 18446744073709551615 by decide] at long
              exact absurd long (Nat.not_lt.2 (Nat.le_of_lt_succ fits.2.1))
        have isNumber : W64 2 * W64 10000000000000000 - k = W64 (is.number : Int) := by
          have limit : uint.nat (W64 2 * W64 10000000000000000) = 2 * 10 ^ 16 := by decide
          subst sameKey
          unfold Board.postKey numberKey at keyRead
          cases isKey with
          | true =>
            simp only [↓reduceIte] at keyRead
            have same := keyRead.2.2.1
            rw [decimalOf_ofNat] at same
            rw [← key_number fits.1]
            congr 1
            exact BitVec.eq_of_toNat_eq (same.trans (number_word (by unfold Board.numbers; omega)).symm)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at keyRead
            rcases keyRead with none | noDigit | long
            · exact absurd none (Bytes.ofNat_ne_nil _)
            · rw [ofNat_all_digits] at noDigit; cases noDigit
            · rw [decimalOf_ofNat, limit] at long
              unfold Board.numbers at long
              omega
        rw [isTime', isNumber]

/-! ## The responses -/

/-- The response that was written is the one of the model. -/
theorem written (w : Loc) {is other : Response} (same : is = other) (Φ : val → IProp GF) :
    ⊢ (ownWriter w other -∗ Φ #()) -∗ ownWriter w is -∗ Φ #() := by
  subst same; iintro HΦ Hw; iapply HΦ $$ Hw

theorem ownSame (w : Loc) {is other : Response} (same : is = other) :
    ownWriter (GF := GF) w is ⊢ ownWriter w other := by
  subst same; exact BIBase.Entails.rfl

theorem wp_noPage (w : Loc) :
    {{ (ownWriter w .initial : IProp GF) }} (App (Val (@! noPage)) (Val #w))
    {{ RET #(); ownWriter w Board.badAddress }} := by
  wp_start as Hw
  wp_auto
  wp_apply wp_messagePage
  wp_apply html.wp_Respond w 400 _ (by omega) $$ [$Hw] as Hw
  iapply written w ?_ Φ $$ HΦ Hw
  rfl

theorem wp_noPost (w : Loc) :
    {{ (ownWriter w .initial : IProp GF) }} (App (Val (@! noPost)) (Val #w))
    {{ RET #(); ownWriter w Board.noPost }} := by
  wp_start as Hw
  wp_auto
  wp_apply wp_messagePage
  wp_apply html.wp_Respond w 404 _ (by omega) $$ [$Hw] as Hw
  iapply written w ?_ Φ $$ HΦ Hw
  rfl

/-- The response if nobody has logged in. -/
theorem wp_noSession (w : Loc) :
    {{ (ownWriter w .initial : IProp GF) }} (App (Val (@! noSession)) (Val #w))
    {{ RET #(); ownWriter w (.html 403 (Board.entrancePage (ascii "Log in first."))) }} := by
  wp_start as Hw
  wp_auto
  wp_apply wp_entrancePage
  wp_apply html.wp_Respond w 403 _ (by omega) $$ [$Hw] as Hw
  iapply written w ?_ Φ $$ HΦ Hw
  rfl

theorem wp_unavailable (w : Loc) :
    {{ (ownWriter w .initial : IProp GF) }} (App (Val (@! unavailable)) (Val #w))
    {{ RET #(); ownWriter w (.html 503 (Board.messagePage (ascii "This did not work. Please try again."))) }} := by
  wp_start as Hw
  wp_auto
  wp_apply wp_messagePage
  wp_apply html.wp_Respond w 503 _ (by omega) $$ [$Hw] as Hw
  iapply written w ?_ Φ $$ HΦ Hw
  rfl

/-- `formValue` is the value of a field of the form. -/
theorem wp_formValue (r : Loc) (request : Wandler.Request) (name : GoString) :
    {{ (ownRequest r request : IProp GF) }} (App (App (Val (@! formValue)) (Val #r)) (Val #name))
    {{ RET #(Board.formValue request name); ownRequest r request }} := by
  wp_start as Hr
  wp_auto
  wp_apply wandler.wp_Request_Form $$ [$Hr] as %params %isForm ⟨Hr, Hparams⟩
  cases isForm with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hparams with %noForm
    wp_auto
    rw [show Board.formValue request name = [] by unfold Board.formValue; rw [noForm]; rfl]
    iapply HΦ $$ Hr
  | true =>
    simp only [↓reduceIte]
    icases Hparams with ⟨%values, %isForm, Hparams⟩
    wp_auto
    wp_apply wandler.wp_Lookup $$ [$Hparams] as -
    rw [show (Param.values values name).headD [] = Board.formValue request name by
      unfold Board.formValue; rw [isForm]; rfl]
    iapply HΦ $$ Hr

/-! ## The server -/

def isServer (s : Loc) : IProp GF :=
  iprop(∃ (server : server),
    "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.board ∗
    "#Hs" ∷ s ↦□ server ∗
    "#Haccounts" ∷ account.isAccounts isSecure lifetime server.accounts' ∗
    "#Hstop" ∷ isStop server.stop' ∗
    "#Hhealth" ∷ wandler.isHealth server.health' ∗
    "#Hdb" ∷ (stored isSecure lifetime sheet).inDatabase names)

instance isServer_persistent (s : Loc) : Persistent (isServer (GF := GF) isSecure lifetime sheet names s) := by
  unfold isServer named; infer_instance

/-! ## The transactions -/

/-- `list` answers with the page as the database has it when the view begins. -/
theorem wp_list (s w : Loc) (token : GoString) (before : w64) (small : uint.nat before ≤ Board.numbers)
    (requestId : ReqId) :
    {{ isServer (GF := GF) isSecure lifetime sheet names s ∗ ownWriter w .initial ∗
        (stored isSecure lifetime sheet).left names requestId (.list token (uint.nat before)) }}
      (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"list")) (Val #w)) (Val #token)) (Val #before))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        (stored isSecure lifetime sheet).app.remaining names requestId (.respond response) }} := by
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  unfold isServer
  iNamed Hserver
  iStructNamed Hs
  wp_auto
  wp_apply clock.wp_Unix as %now -
  wp_apply (stored isSecure lifetime sheet).wp_BeginView names requestId (.list token (uint.nat before))
    (fun state => .listed (state.accounts.userAt token (uint.nat now)) (state.page (uint.nat before)))
    (fun _ => .list) $$ [$Hdb $Hleft] as %v %sees ⟨Hv, Hleft⟩
  wp_apply account.wp_UserIn v sees token now $$ [$Hv] as %viewer ⟨Hv, %isViewer⟩
  wp_apply wp_postKey before small
  wp_apply kv.wp_View_List v sees _ _ _ $$ [$Hv] as %found %rows ⟨Hrows, Hv, %few, %isPage⟩
  wp_apply kv.wp_View_End v sees $$ [$Hv]
  cases sees with
  | none =>
    simp only [Option.isSome_none]
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    stored_answer (stored isSecure lifetime sheet) (.list token (uint.nat before)) (.account .unavailable)
  | some store =>
    simp only [Option.isSome_some]
    icases Hleft with ⟨%state, %stores, Hleft⟩
    wp_auto
    obtain rfl := isViewer store state.accounts rfl stores.accounts
    have isFound := stores.page small (isPage store rfl)
    generalize isPosts : state.page (uint.nat before) = page at isFound
    have inState : ∀ post ∈ page, post ∈ state.posts := fun post mem => by
      rw [← isPosts] at mem; exact (List.mem_filter.1 (List.mem_of_mem_take mem)).1
    have fits : ∀ post ∈ page, Board.Fits post := fun post mem => stores.sound.allFit (inState post mem)
    subst isFound
    ihave %lengths := ownSlice_len $$ Hrows
    rw [List.length_map, List.length_map] at lengths
    have length := lengths.1
    have natural := lengths.2
    ihave HI : (∃ (done : Nat) (out : GoSlice),
        "i" ∷ i_ptr ↦ W64 (done : Int) ∗ "posts" ∷ posts_ptr ↦ out ∗
        "Hposts" ∷ out ↦* (page.take done).map goPost ∗
        "Hcap" ∷ ownSliceCap post out (DFrac.own 1) ∗
        "Hrows" ∷ rows ↦* (page.map fun post => (Board.postKey post.number, Board.postRow post)).map KvRow.toGo ∗
        "%Hdone" ∷ ⌜done ≤ page.length⌝ : IProp GF) $$ [i posts Hrows]
    · iexists 0, slice.nil
      rw [List.take_zero, List.map_nil, show (zero_val GoSlice) = slice.nil from rfl]
      iframe i posts Hrows
      isplitr
      · unfold named; iapply ownSlice_nil
      isplitr
      · iapply ownSliceCap_empty _ rfl (by decide)
      ipureintro; exact Nat.zero_le _
    wp_for HI
    by_cases more : done < page.length
    · rw [decide_true_of (by word), ite_eq_left rfl]
      wp_auto
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index rows _ _ _
        (⟨Board.postKey page[done].number, Board.postRow page[done]⟩ : kv.Row) (by word) $$ [$Hrows] as Hrows
      · ipureintro
        rw [show (sint.Z (W64 (done : Int))).toNat = done by word, List.getElem?_map, List.getElem?_map,
          List.getElem?_eq_getElem more]
        rfl
      wp_apply wp_postIn (Board.postKey page[done].number) (Board.postRow page[done]) as %read %isRead
      obtain rfl := (isRead page[done] (fits _ (List.getElem_mem more)) rfl).2 rfl
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %one ⟨Hone, -⟩
      wp_auto
      wp_apply wp_slice_append $$ [$Hposts $Hcap $Hone] as %out' ⟨Hposts, Hcap, -⟩
      wp_for_post
      iframe
      iexists done + 1, out'
      rw [show W64 ((done + 1 : Nat) : Int) = W64 (done : Int) + W64 1 by word, ← List.take_append_getElem more,
        List.map_append]
      iframe
      ipureintro; exact more
    · obtain rfl : done = page.length := by omega
      rw [decide_false_of (by word), ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      wp_auto
      rw [List.take_length]
      wp_apply wp_listPage _ _ page _ (fun post mem => ⟨by
        have := (fits post mem).1; unfold Board.numbers at this; omega, (fits post mem).2.1⟩) $$ [$Hposts]
      wp_apply html.wp_Respond w 200 _ (by omega) $$ [$Hw] as Hw
      stored_answer (stored isSecure lifetime sheet) (.list token (uint.nat before)) (.listed _ page)

/-- `write` writes the post, if the token is that of a user when the transaction commits. -/
theorem wp_write (s w : Loc) (token text : GoString) (requestId : ReqId) :
    {{ isServer (GF := GF) isSecure lifetime sheet names s ∗ ownWriter w .initial ∗
        (stored isSecure lifetime sheet).left names requestId (.post token text) }}
      (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"write")) (Val #w)) (Val #token)) (Val #text))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        (stored isSecure lifetime sheet).app.remaining names requestId (.respond response) }} := by
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  unfold isServer
  iNamed Hserver
  iStructNamed Hs
  wp_auto
  wp_apply clock.wp_Unix as %now -
  ipersist token
  ipersist text
  ipersist now
  ihave Hfound : (∃ isUser : Bool, isUser_ptr ↦ isUser : IProp GF) $$ [isUser]
  · iexists _
    iframe
  wp_apply (stored isSecure lifetime sheet).wp_DoOrStop names requestId (.post token text) _ _ _
    iprop(∃ isUser : Bool, isUser_ptr ↦ isUser)
    (fun result => iprop(∃ isUser : Bool, isUser_ptr ↦ isUser ∗
      ⌜result = if isUser then .posted else .noSession⌝))
    (fun result => by iintro ⟨%isUser, Hr, -⟩; iexists isUser; iframe)
    $$ [$Hdb $Hstop $Hleft $Hfound] as %committed Hout
  · iintro !> %t %Ψ !> ⟨⟨%before, isUser⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply account.wp_UserOf (stored isSecure lifetime sheet) names t token now {} $$ [$Hdb $Ht]
      as %user %txn ⟨Ht, %finds⟩
    cases user with
    | none =>
      simp only [Option.isSome_none]
      wp_auto
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro; exact Board.commits_noSession finds (.inl ⟨text, rfl⟩)
      iexists false
      iframe isUser
      ipureintro; rfl
    | some user =>
      simp only [Option.isSome_some, Option.getD_some]
      wp_auto
      wp_apply (stored isSecure lifetime sheet).wp_GetForUpdate names t _ _ txn $$ [$Hdb $Ht] as %seen Ht
      obtain ⟨counted, isCounted⟩ : ∃ counted, counted = seen.join.isSome := ⟨_, rfl⟩
      rw [← isCounted]
      wp_join iprop(∃ last : w64, last_ptr ↦ last ∗ ⌜Board.IsLast (uint.nat last) seen.join⌝) with [last value]
        as ⟨%last, last, %isLast⟩
      · iexists _
        iframe last
        ipureintro
        rw [Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 isCounted.symm)]
        rfl
      · obtain ⟨digits, isDigits⟩ := Option.isSome_iff_exists.1 isCounted.symm
        rw [isDigits, Option.getD_some]
        wp_apply wandler.wp_ParseUint as %last %ok %parsed
        isplitr
        · ipureintro; rfl
        iexists _
        iframe last
        ipureintro
        intro written small same
        subst same
        rw [decimalOf_ofNat, ofNat_all_digits] at parsed
        cases ok with
        | true => exact parsed.2.2.1
        | false =>
          rcases parsed with none | noDigit | long
          · exact absurd none (Bytes.ofNat_ne_nil _)
          · cases noDigit
          · rw [show uint.nat (W64 10000000000000000) = Board.numbers by decide] at long
            omega
      by_cases few : uint.nat last + 1 < Board.numbers
      · rw [decide_false_of (by unfold Board.numbers at few; word)]
        wp_auto
        have next : uint.nat (last + W64 1) = uint.nat last + 1 := by unfold Board.numbers at few; word
        wp_apply wandler.wp_FormatUint
        rw [next]
        wp_apply kv.wp_Put $$ [$Ht] as Ht
        wp_apply wp_postKey (last + W64 1) (by rw [next]; exact Nat.le_of_lt few)
        rw [next]
        wp_apply wp_postRow (uint.nat last + 1) user text now as %inMemory
        wp_apply kv.wp_Put $$ [$Ht] as Ht
        iapply HΨ $$ %true %_
        iframe Ht
        simp only [↓reduceIte]
        iexists _
        isplitr
        · ipureintro
          exact Board.commits_posted finds isLast few ⟨now.isLt, inMemory⟩ text
        iexists true
        iframe isUser
        ipureintro; rfl
      · rw [decide_true_of (by unfold Board.numbers at few; word)]
        wp_auto
        iapply HΨ $$ %false %_
        iframe Ht
        simp only [Bool.false_eq_true, ↓reduceIte]
        iexists _
        iframe isUser
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hout with ⟨Hleft, -⟩
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    stored_answer (stored isSecure lifetime sheet) (.post token text) (.account .unavailable)
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %isUser, isUser, %isResult⟩
    subst isResult
    cases isUser with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      wp_apply wp_noSession $$ [$Hw] as Hw
      stored_answer (stored isSecure lifetime sheet) (.post token text) .noSession
    | true =>
      simp only [↓reduceIte]
      wp_auto
      wp_apply browser.wp_SeeOther $$ [$Hw] as Hw
      stored_answer (stored isSecure lifetime sheet) (.post token text) .posted

/-- What `erase` returns for each result. -/
def found : Board.Result → w64
  | .deleted => W64 1
  | .missing => W64 2
  | .notOwn => W64 3
  | _ => W64 4

theorem wp_erase (t : w64) (token : GoString) (now number : w64) (small : uint.nat number ≤ Board.numbers) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.board ∗
        (stored isSecure lifetime sheet).inDatabase names ∗ kvTxn t {} }}
      (App (App (App (App (Val (@! erase)) (Val #t)) (Val #token)) (Val #now)) (Val #number))
    {{ (result : Board.Result) (txn : KvTxn), RET #(found result); kvTxn t txn ∗
        ⌜(result = .deleted ∨ result = .missing ∨ result = .notOwn ∨ result = .noSession) ∧
          (stored isSecure lifetime sheet).Commits txn (.delete token (uint.nat number)) result⌝ }} := by
  wp_start as ⟨#Hdb, Ht⟩
  wp_auto
  wp_apply account.wp_UserOf (stored isSecure lifetime sheet) names t token now {} $$ [$Hdb $Ht]
    as %user %txn ⟨Ht, %finds⟩
  cases user with
  | none =>
    simp only [Option.isSome_none]
    wp_auto
    rw [show W64 4 = found Board.Result.noSession from rfl]
    iapply HΦ $$ %Board.Result.noSession %txn
    iframe Ht
    ipureintro
    exact ⟨by simp, Board.commits_noSession finds (.inr ⟨_, rfl⟩)⟩
  | some user =>
    simp only [Option.isSome_some, Option.getD_some]
    wp_auto
    wp_apply wp_postKey number small
    wp_apply (stored isSecure lifetime sheet).wp_Get names t _ _ txn $$ [$Hdb $Ht] as %seen Ht
    obtain isMissing | ⟨value, isRow⟩ : seen.join = none ∨ ∃ value, seen.join = some value := by
      cases seen.join with
      | none => exact .inl rfl
      | some value => exact .inr ⟨value, rfl⟩
    · rw [isMissing, Option.isSome_none]
      wp_auto
      rw [show W64 2 = found Board.Result.missing from rfl]
      iapply HΦ $$ %Board.Result.missing %_
      iframe Ht
      ipureintro
      exact ⟨by simp, Board.commits_missing finds small isMissing⟩
    · rw [isRow, Option.isSome_some, Option.getD_some]
      wp_auto
      wp_apply wp_postIn as %read %isRead
      by_cases isOwn : read.author' = user
      · rw [decide_true_of isOwn]
        wp_auto
        wp_apply kv.wp_Delete $$ [$Ht] as Ht
        rw [show W64 1 = found Board.Result.deleted from rfl]
        iapply HΦ $$ %Board.Result.deleted %_
        iframe Ht
        ipureintro
        exact ⟨by simp, Board.commits_deleted finds small isRow fun post fits same =>
          (isRead post fits same).1.symm.trans isOwn⟩
      · rw [decide_false_of isOwn]
        wp_auto
        rw [show W64 3 = found Board.Result.notOwn from rfl]
        iapply HΦ $$ %Board.Result.notOwn %_
        iframe Ht
        ipureintro
        exact ⟨by simp, Board.commits_notOwn finds small isRow fun post fits same isAuthor =>
          isOwn ((isRead post fits same).1.trans isAuthor)⟩

/-- `remove` deletes the post, if the token is that of its author when the transaction commits. -/
theorem wp_remove (s w : Loc) (token : GoString) (number : w64) (small : uint.nat number ≤ Board.numbers)
    (requestId : ReqId) :
    {{ isServer (GF := GF) isSecure lifetime sheet names s ∗ ownWriter w .initial ∗
        (stored isSecure lifetime sheet).left names requestId (.delete token (uint.nat number)) }}
      (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"remove")) (Val #w)) (Val #token))
        (Val #number))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        (stored isSecure lifetime sheet).app.remaining names requestId (.respond response) }} := by
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  unfold isServer
  iNamed Hserver
  iStructNamed Hs
  wp_auto
  wp_apply clock.wp_Unix as %now -
  ipersist token
  ipersist number
  ipersist now
  ihave Hfound : (∃ how : w64, result_ptr ↦ how : IProp GF) $$ [result]
  · iexists _
    iframe
  wp_apply (stored isSecure lifetime sheet).wp_DoOrStop names requestId (.delete token (uint.nat number)) _ _ _
    iprop(∃ how : w64, result_ptr ↦ how)
    (fun result => iprop(result_ptr ↦ found result ∗
      ⌜result = .deleted ∨ result = .missing ∨ result = .notOwn ∨ result = .noSession⌝))
    (fun result => by iintro ⟨Hr, -⟩; iexists _; iframe)
    $$ [$Hdb $Hstop $Hleft $Hfound] as %committed Hout
  · iintro !> %t %Ψ !> ⟨⟨%before, result⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply wp_erase isSecure lifetime sheet names t token now number small $$ [$Hpkg $Hdb $Ht]
      as %result %txn ⟨Ht, %isResult, %commits⟩
    iapply HΨ $$ %true %_
    iframe Ht
    simp only [↓reduceIte]
    iexists result
    isplitr
    · ipureintro; exact commits
    iframe result
    ipureintro; exact isResult
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hout with ⟨Hleft, -⟩
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    stored_answer (stored isSecure lifetime sheet) (.delete token (uint.nat number)) (.account .unavailable)
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, result, %isResult⟩
    rcases isResult with rfl | rfl | rfl | rfl <;> simp only [found]
    · wp_auto
      wp_apply browser.wp_SeeOther $$ [$Hw] as Hw
      stored_answer (stored isSecure lifetime sheet) (.delete token (uint.nat number)) .deleted
    · wp_auto
      wp_apply wp_noPost $$ [$Hw] as Hw
      stored_answer (stored isSecure lifetime sheet) (.delete token (uint.nat number)) .missing
    · wp_auto
      wp_apply wp_messagePage
      wp_apply html.wp_Respond w 403 _ (by omega) $$ [$Hw] as Hw
      stored_answer (stored isSecure lifetime sheet) (.delete token (uint.nat number)) .notOwn
    · wp_auto
      wp_apply wp_noSession $$ [$Hw] as Hw
      stored_answer (stored isSecure lifetime sheet) (.delete token (uint.nat number)) .noSession

/-! ## The routes -/

section routes
variable (s : Loc)

/-- What is left to do, as the functions of package account want it. -/
theorem accountLeft (requestId : ReqId) (did : Account.Action) :
    (Board.app isSecure lifetime sheet).remaining (GF := GF) names requestId (Board.act isSecure (.account did)) ⊢
      (stored isSecure lifetime sheet).left names requestId ((keepsAccounts isSecure lifetime sheet).app.action did) :=
  BIBase.Entails.rfl

theorem _root_.Wandler.Board.beforeOf_small {request : Wandler.Request} {before : Nat}
    (isBefore : Board.beforeOf request = some before) : before ≤ Board.numbers := by
  unfold Board.beforeOf at isBefore
  cases query : request.query with
  | none => rw [query] at isBefore; cases isBefore
  | some params =>
    rw [query] at isBefore
    change Wandler.numberOf params (ascii "before") Board.numbers Board.numbers = some before at isBefore
    unfold Wandler.numberOf at isBefore
    split at isBefore
    · cases isBefore; exact Nat.le_refl _
    · exact of_decide_eq_true (Option.filter_eq_some_iff.1 isBefore).2
    · cases isBefore

theorem serveList_does :
    isServer (GF := GF) isSecure lifetime sheet names s ⊢
      (stored isSecure lifetime sheet).app.does names (methods (go.GoType.PointerType server.ty) go!"serveList" #s)
        fun request _ =>
          match Board.beforeOf request with
          | some before => Board.act isSecure (.list (Account.tokenOf request) before)
          | none => .respond Board.badAddress := by
  iintro #Hserver
  wp_route
  wp_apply wandler.wp_Request_Query $$ [$Hr] as %params %isQuery ⟨Hr, Hparams⟩
  cases isQuery with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hparams with %noQuery
    wp_auto
    wp_apply wp_noPage $$ [$Hw] as Hw
    rw [show Board.beforeOf request = none by unfold Board.beforeOf; rw [noQuery]; rfl]
    iapply HΦ $$ %Board.badAddress
    iframe Hw Hleft
    ipureintro; exact Response.html_valid (by omega) (by omega)
  | true =>
    simp only [↓reduceIte]
    icases Hparams with ⟨%query, %isQuery, Hparams⟩
    wp_auto
    wp_apply input.wp_Number $$ [$Hparams] as %before %isNumber ⟨-, %read⟩
    have read : Board.beforeOf request = if isNumber then some (uint.nat before) else none := by
      unfold Board.beforeOf
      rw [isQuery, ← read]
      rfl
    cases isNumber with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at read
      wp_auto
      wp_apply wp_noPage $$ [$Hw] as Hw
      rw [read]
      iapply HΦ $$ %Board.badAddress
      iframe Hw Hleft
      ipureintro; exact Response.html_valid (by omega) (by omega)
    | true =>
      simp only [↓reduceIte] at read
      wp_auto
      wp_apply account.wp_Token $$ [$Hr] as -
      rw [read]
      wp_apply wp_list isSecure lifetime sheet names s w _ before (Board.beforeOf_small read) requestId
        $$ [$Hserver $Hw $Hleft] as %response Hanswer
      iapply HΦ $$ Hanswer

theorem serveEntrance_does :
    isServer (GF := GF) isSecure lifetime sheet names s ⊢
      (stored isSecure lifetime sheet).app.does names (methods (go.GoType.PointerType server.ty) go!"serveEntrance" #s)
        fun _ _ => .respond (.html 200 (Board.entrancePage [])) := by
  iintro #Hserver
  wp_route
  wp_apply wp_entrancePage
  wp_apply html.wp_Respond w 200 _ (by omega) $$ [$Hw] as Hw
  iapply HΦ $$ %(Response.html 200 (Board.entrancePage []))
  iframe Hw Hleft
  ipureintro; exact Response.html_valid (by omega) (by omega)

theorem serveLogin_does :
    isServer (GF := GF) isSecure lifetime sheet names s ⊢
      (stored isSecure lifetime sheet).app.does names (methods (go.GoType.PointerType server.ty) go!"serveLogin" #s)
        fun request _ => Board.act isSecure
          (.account (.login (Board.formValue request (ascii "name")) (Board.formValue request (ascii "password")))) := by
  rw [show ascii "name" = go!"name" from rfl, show ascii "password" = go!"password" from rfl]
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iStructNamed Hs
  wp_route
  ihave #Hinit := account.isAccounts_init _ $$ Haccounts
  wp_apply wp_formValue $$ [$Hr] as Hr
  wp_apply wp_formValue $$ [$Hr] as -
  ihave Hleft := accountLeft isSecure lifetime sheet names requestId _ $$ Hleft
  wp_apply account.wp_Login names (keepsAccounts isSecure lifetime sheet) _ _ _ requestId
    $$ [$Hinit $Hdb $Haccounts $Hleft] as %token %ends %got ⟨%is, Hleft⟩
  rcases is with ⟨isToken, now, rfl, -⟩ | rfl | rfl | rfl
  · rw [show W64 ((Account.Result.issued token isToken now).status : Int) = W64 200 from rfl]
    wp_auto
    wp_apply browser.wp_SeeOther $$ [$Hw] as Hw
    wp_apply account.wp_SetCookie (isSecure := isSecure) (lifetime := lifetime) _ w _ token isToken
      $$ [$Hinit $Haccounts $Hw] as Hw
    stored_answer (stored isSecure lifetime sheet)
      (.account (.login (Board.formValue request go!"name") (Board.formValue request go!"password")))
      (.account (.issued token isToken now))
  · rw [show W64 (Account.Result.refused.status : Int) = W64 403 from rfl]
    wp_auto
    wp_apply wp_entrancePage
    wp_apply html.wp_Respond w 403 _ (by omega) $$ [$Hw] as Hw
    stored_answer (stored isSecure lifetime sheet)
      (.account (.login (Board.formValue request go!"name") (Board.formValue request go!"password")))
      (.account .refused)
  · rw [show W64 (Account.Result.limited.status : Int) = W64 429 from rfl]
    wp_auto
    wp_apply wp_entrancePage
    wp_apply html.wp_Respond w 429 _ (by omega) $$ [$Hw] as Hw
    stored_answer (stored isSecure lifetime sheet)
      (.account (.login (Board.formValue request go!"name") (Board.formValue request go!"password")))
      (.account .limited)
  · rw [show W64 (Account.Result.unavailable.status : Int) = W64 503 from rfl]
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    stored_answer (stored isSecure lifetime sheet)
      (.account (.login (Board.formValue request go!"name") (Board.formValue request go!"password")))
      (.account .unavailable)

theorem serveRegister_does :
    isServer (GF := GF) isSecure lifetime sheet names s ⊢
      (stored isSecure lifetime sheet).app.does names (methods (go.GoType.PointerType server.ty) go!"serveRegister" #s)
        fun request _ =>
          if Account.IsAccount (Board.formValue request (ascii "name")) (Board.formValue request (ascii "password")) then
            Board.act isSecure
              (.account (.register (Board.formValue request (ascii "name")) (Board.formValue request (ascii "password"))))
          else .respond Board.badAccount := by
  rw [show ascii "name" = go!"name" from rfl, show ascii "password" = go!"password" from rfl]
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iStructNamed Hs
  wp_route
  ihave #Hinit := account.isAccounts_init _ $$ Haccounts
  wp_apply wp_formValue $$ [$Hr] as Hr
  wp_apply wp_formValue $$ [$Hr] as -
  wp_apply account.wp_IsAccount
  by_cases isAccount : Account.IsAccount (Board.formValue request go!"name") (Board.formValue request go!"password")
  · rw [ite_eq_left isAccount, decide_true_of isAccount]
    wp_auto
    ihave Hleft := accountLeft isSecure lifetime sheet names requestId _ $$ Hleft
    wp_apply account.wp_Register names (keepsAccounts isSecure lifetime sheet) _ _ _ requestId
      $$ [$Hinit $Hdb $Haccounts $Hleft] as %got ⟨%is, Hleft⟩
    rcases is with rfl | rfl | rfl
    · rw [show W64 (Account.Result.registered.status : Int) = W64 201 from rfl]
      wp_auto
      wp_apply wp_entrancePage
      wp_apply html.wp_Respond w 201 _ (by omega) $$ [$Hw] as Hw
      stored_answer (stored isSecure lifetime sheet)
        (.account (.register (Board.formValue request go!"name") (Board.formValue request go!"password")))
        (.account .registered)
    · rw [show W64 (Account.Result.taken.status : Int) = W64 409 from rfl]
      wp_auto
      wp_apply wp_entrancePage
      wp_apply html.wp_Respond w 409 _ (by omega) $$ [$Hw] as Hw
      stored_answer (stored isSecure lifetime sheet)
        (.account (.register (Board.formValue request go!"name") (Board.formValue request go!"password")))
        (.account .taken)
    · rw [show W64 (Account.Result.unavailable.status : Int) = W64 503 from rfl]
      wp_auto
      wp_apply wp_unavailable $$ [$Hw] as Hw
      stored_answer (stored isSecure lifetime sheet)
        (.account (.register (Board.formValue request go!"name") (Board.formValue request go!"password")))
        (.account .unavailable)
  · rw [ite_eq_right isAccount, decide_false_of isAccount]
    wp_auto
    wp_apply wp_entrancePage
    wp_apply html.wp_Respond w 400 _ (by omega) $$ [$Hw] as Hw
    iapply HΦ $$ %Board.badAccount
    iframe Hleft
    isplitl [Hw]
    · iapply ownSame w ?_ $$ Hw; rfl
    ipureintro; exact Response.html_valid (by omega) (by omega)

theorem serveLogout_does :
    isServer (GF := GF) isSecure lifetime sheet names s ⊢
      (stored isSecure lifetime sheet).app.does names (methods (go.GoType.PointerType server.ty) go!"serveLogout" #s)
        fun request _ => Board.act isSecure (.account (.logout (Account.tokenOf request))) := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iStructNamed Hs
  wp_route
  ihave #Hinit := account.isAccounts_init _ $$ Haccounts
  wp_apply account.wp_Token $$ [$Hr] as -
  ihave Hleft := accountLeft isSecure lifetime sheet names requestId _ $$ Hleft
  wp_apply account.wp_Logout names (keepsAccounts isSecure lifetime sheet) _ _ requestId
    $$ [$Hinit $Hdb $Haccounts $Hleft] as %got ⟨%is, Hleft⟩
  rcases is with rfl | rfl | rfl
  · rw [show W64 (Account.Result.loggedOut.status : Int) = W64 200 from rfl]
    wp_auto
    wp_apply browser.wp_SeeOther $$ [$Hw] as Hw
    stored_answer (stored isSecure lifetime sheet) (.account (.logout (Account.tokenOf request))) (.account .loggedOut)
  · rw [show W64 (Account.Result.refused.status : Int) = W64 403 from rfl]
    wp_auto
    wp_apply browser.wp_SeeOther $$ [$Hw] as Hw
    stored_answer (stored isSecure lifetime sheet) (.account (.logout (Account.tokenOf request))) (.account .refused)
  · rw [show W64 (Account.Result.unavailable.status : Int) = W64 503 from rfl]
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    stored_answer (stored isSecure lifetime sheet) (.account (.logout (Account.tokenOf request))) (.account .unavailable)

theorem servePost_does :
    isServer (GF := GF) isSecure lifetime sheet names s ⊢
      (stored isSecure lifetime sheet).app.does names (methods (go.GoType.PointerType server.ty) go!"servePost" #s)
        fun request _ =>
          if Board.IsPostText (Board.formValue request (ascii "text")) then
            Board.act isSecure (.post (Account.tokenOf request) (Board.formValue request (ascii "text")))
          else .respond Board.badText := by
  iintro #Hserver
  wp_route
  wp_apply wp_formValue $$ [$Hr] as Hr
  rw [show (Board.formValue request go!"text") = Board.formValue request (ascii "text") from rfl]
  generalize Board.formValue request (ascii "text") = text
  by_cases isEmpty : text = []
  · subst isEmpty
    wp_auto
    wp_apply wp_messagePage
    wp_apply html.wp_Respond w 400 _ (by omega) $$ [$Hw] as Hw
    rw [ite_eq_right (show ¬ Board.IsPostText [] from fun is => is.1 rfl)]
    iapply HΦ $$ %Board.badText
    iframe Hleft
    isplitl [Hw]
    · iapply ownSame w ?_ $$ Hw; rfl
    ipureintro; exact Response.html_valid (by omega) (by omega)
  · rw [decide_false_of isEmpty]
    wp_auto
    wp_apply wp_string_len as %inMemory
    by_cases small : text.length ≤ 3000
    · rw [decide_false_of (by word), ite_eq_left (show Board.IsPostText text from ⟨isEmpty, small⟩)]
      wp_auto
      wp_apply account.wp_Token $$ [$Hr] as -
      wp_apply wp_write isSecure lifetime sheet names s w _ text requestId $$ [$Hserver $Hw $Hleft] as %response Hanswer
      iapply HΦ $$ Hanswer
    · rw [decide_true_of (by word), ite_eq_right (show ¬ Board.IsPostText text from fun is => small is.2)]
      wp_auto
      wp_apply wp_messagePage
      wp_apply html.wp_Respond w 400 _ (by omega) $$ [$Hw] as Hw
      iapply HΦ $$ %Board.badText
      iframe Hleft
      isplitl [Hw]
      · iapply ownSame w ?_ $$ Hw; rfl
      ipureintro; exact Response.html_valid (by omega) (by omega)

theorem serveDelete_does :
    isServer (GF := GF) isSecure lifetime sheet names s ⊢
      (stored isSecure lifetime sheet).app.does names (methods (go.GoType.PointerType server.ty) go!"serveDelete" #s)
        fun request values =>
          match (segmentOf values (ascii "number")).toNat?.filter (· ≤ Board.numbers) with
          | some number => Board.act isSecure (.delete (Account.tokenOf request) number)
          | none => .respond Board.noPost := by
  iintro #Hserver
  wp_route
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as ⟨Hvalues, -⟩
  rw [show (Param.values values go!"number").headD [] = segmentOf values (ascii "number") from rfl]
  wp_apply wandler.wp_ParseUint as %number %isNumber %parsed
  have read := input.numberOf_parsed parsed
  rw [show uint.nat (W64 10000000000000000) = Board.numbers by decide] at read parsed
  cases isNumber with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at read
    wp_auto
    wp_apply wp_noPost $$ [$Hw] as Hw
    rw [read]
    iapply HΦ $$ %Board.noPost
    iframe Hw Hleft
    ipureintro; exact Response.html_valid (by omega) (by omega)
  | true =>
    simp only [↓reduceIte] at read parsed
    wp_auto
    wp_apply account.wp_Token $$ [$Hr] as -
    rw [read]
    wp_apply wp_remove isSecure lifetime sheet names s w _ number parsed.2.2.2 requestId $$ [$Hserver $Hw $Hleft]
      as %response Hanswer
    iapply HΦ $$ Hanswer

theorem serveHealth_does :
    isServer (GF := GF) isSecure lifetime sheet names s ⊢
      (stored isSecure lifetime sheet).app.does names (methods (go.GoType.PointerType server.ty) go!"serveHealth" #s)
        fun _ _ => Board.act isSecure .health := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iStructNamed Hs
  wp_route
  iapply wp_fupd
  wp_apply json.wp_RespondHealth $$ [$Hhealth $Hw] as %serving Hw
  imod (stored isSecure lifetime sheet).take names requestId .health (.healthy serving) (fun _ => .health)
    $$ Hdb Hleft with Hleft
  imodintro
  stored_answer (stored isSecure lifetime sheet) .health (.healthy serving)

end routes

/-- One more call of `Handle`. -/
theorem wp_Handle (m : Loc) (routes : List (Route GoFunc)) (method text : GoString) (f : GoFunc) (pattern : Pattern)
    (parses : Pattern.parse text = some pattern) (unambiguous : Unambiguous (routes ++ [⟨method, pattern, f⟩]))
    (tokens : MethodsAreTokens [(⟨method, pattern, f⟩ : Route GoFunc)]) :
    {{ (wandler.ownMux m routes : IProp GF) }}
      (App (App (App (Val (m @!! go.GoType.PointerType wandler.Mux.ty @!! go!"Handle")) (Val #method)) (Val #text)) (Val #f))
    {{ RET #(); wandler.ownMux m (routes ++ [⟨method, pattern, f⟩]) }} :=
  wandler.wp_Mux_Handle m routes text ⟨method, pattern, f⟩ parses unambiguous tokens

/-- `New` makes a handler that follows the model. -/
theorem wp_New (accounts file : Loc) (stop : GoFunc) (health : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.board ∗
        account.isAccounts isSecure lifetime accounts ∗ static.isFile sheet file ∗ isStop stop ∗ wandler.isHealth health ∗
        (stored isSecure lifetime sheet).inDatabase names }}
      (App (App (App (App (Val (@! New)) (Val #accounts)) (Val #file)) (Val #stop)) (Val #health))
    {{ (m : Loc), RET #m; (stored isSecure lifetime sheet).app.serves names m }} := by
  wp_start as ⟨#Haccounts, #Hfile, #Hstop, #Hhealth, #Hdb⟩
  wp_auto
  iapply wp_fupd
  wp_apply wandler.wp_NewMux as %m Hmux
  irename «$r0» => Hs
  generalize «$r0_ptr» = s at *
  ipersist Hs
  let S := stored isSecure lifetime sheet
  ihave #Hserver : isServer isSecure lifetime sheet names s $$ []
  · unfold isServer
    iexists _
    iframe #
  wp_apply wp_Handle m _ go!"GET" go!"/" (methods (go.GoType.PointerType server.ty) go!"serveList" #s) [.constant []] rfl
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  wp_apply wp_Handle m _ go!"GET" go!"/login" (methods (go.GoType.PointerType server.ty) go!"serveEntrance" #s)
    [.constant (ascii "login")] rfl
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  ihave #Hdoesf₁ := serveLogin_does isSecure lifetime sheet names s $$ Hserver
  wp_apply browser.wp_Guard S.app names _ _ $$ [$Hdoesf₁] as %f₁ #Hf₁
  wp_apply wp_Handle m _ go!"POST" go!"/login" f₁ [.constant (ascii "login")] rfl
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  ihave #Hdoesf₂ := serveRegister_does isSecure lifetime sheet names s $$ Hserver
  wp_apply browser.wp_Guard S.app names _ _ $$ [$Hdoesf₂] as %f₂ #Hf₂
  wp_apply wp_Handle m _ go!"POST" go!"/register" f₂ [.constant (ascii "register")] rfl
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  ihave #Hdoesf₃ := serveLogout_does isSecure lifetime sheet names s $$ Hserver
  wp_apply browser.wp_Guard S.app names _ _ $$ [$Hdoesf₃] as %f₃ #Hf₃
  wp_apply wp_Handle m _ go!"POST" go!"/logout" f₃ [.constant (ascii "logout")] rfl
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  ihave #Hdoesf₄ := servePost_does isSecure lifetime sheet names s $$ Hserver
  wp_apply browser.wp_Guard S.app names _ _ $$ [$Hdoesf₄] as %f₄ #Hf₄
  wp_apply wp_Handle m _ go!"POST" go!"/posts" f₄ [.constant (ascii "posts")] rfl
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  ihave #Hdoesf₅ := serveDelete_does isSecure lifetime sheet names s $$ Hserver
  wp_apply browser.wp_Guard S.app names _ _ $$ [$Hdoesf₅] as %f₅ #Hf₅
  wp_apply wp_Handle m _ go!"POST" go!"/posts/{number}/delete" f₅
    [.constant (ascii "posts"), .named (ascii "number"), .constant (ascii "delete")] rfl
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  wp_apply wp_Handle m _ go!"GET" go!"/style.css" (methods (go.GoType.PointerType static.File.ty) go!"ServeRoute" #file)
    [.constant (ascii "style.css")] rfl
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  wp_apply wp_Handle m _ go!"GET" go!"/health" (methods (go.GoType.PointerType server.ty) go!"serveHealth" #s)
    [.constant (ascii "health")] rfl
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  let does (f : GoFunc) (n : Nat) (isRoute : n < 9) := S.app.does (GF := GF) names f
    ((Board.routes isSecure sheet).get ⟨n, isRoute⟩).handler
  imod S.app.serves_of_routes names m
    [(methods (go.GoType.PointerType server.ty) go!"serveList" #s),
      (methods (go.GoType.PointerType server.ty) go!"serveEntrance" #s), f₁, f₂, f₃, f₄, f₅,
      (methods (go.GoType.PointerType static.File.ty) go!"ServeRoute" #file),
      (methods (go.GoType.PointerType server.ty) go!"serveHealth" #s)]
    (Board.routes isSecure sheet) rfl
    iprop(isServer isSecure lifetime sheet names s ∗ static.isFile sheet file ∗ does f₁ 2 (by omega) ∗ does f₂ 3 (by omega) ∗
      does f₃ 4 (by omega) ∗ does f₄ 5 (by omega) ∗ does f₅ 6 (by omega))
    (each_does [sep_elim_left.trans (serveList_does isSecure lifetime sheet names s),
      sep_elim_left.trans (serveEntrance_does isSecure lifetime sheet names s),
      sep_elim_right.trans (sep_elim_right.trans sep_elim_left),
      sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left)),
      sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))),
      sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans
        sep_elim_left)))),
      sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans
        sep_elim_right)))),
      sep_elim_right.trans (sep_elim_left.trans (static.ServeRoute_does S.app names sheet file)),
      sep_elim_left.trans (serveHealth_does isSecure lifetime sheet names s)]) $$ [Hmux] [] with #Hserves
  · iapply BIBase.Entails.of_eq ?_ $$ Hmux; rfl
  · iframe Hserver Hfile
    isplitl []
    · iapply BIBase.Entails.of_eq ?_ $$ Hf₁; rfl
    isplitl []
    · iapply BIBase.Entails.of_eq ?_ $$ Hf₂; rfl
    isplitl []
    · iapply BIBase.Entails.of_eq ?_ $$ Hf₃; rfl
    isplitl []
    · iapply BIBase.Entails.of_eq ?_ $$ Hf₄; rfl
    · iapply BIBase.Entails.of_eq ?_ $$ Hf₅; rfl
  imodintro
  iapply HΦ $$ Hserves

end proof
end github_com.iasakura.wandler.examples.board
end Perennial
