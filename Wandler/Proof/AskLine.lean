/-
`AskLine` of `lineclient.go` is the call of another server that a model makes with `Procedure.ask`.

`wp_AskLine` is the rule for programs that ask another server for a line. It is for whoever may ask
(`mayAsk`, `Wandler/Dial/Asker.lean`): a handler calls `AskLine` for its request
(`App.mayAsk_request`), and a goroutine that runs a job for that (`App.mayAsk_job`).
-/
module

public import Wandler.Proof.Chars
public import Wandler.Proof.Dial
public import Wandler.GeneratedProof.github_com.iasakura.wandler

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt dialExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]
variable {State Action Result : Type} [Pos.Countable State]
variable (names : CallNames)

namespace github_com.iasakura.wandler

theorem wp_readAnswerLine (c : w64) (call : Call) (number : Nat) (sent : Bytes) :
    {{ callsInv (GF := GF) State names ∗ onCall names c call number sent [] }}
      (App (Val (@! readAnswerLine)) (Val #c))
    {{ (line : GoString) (ok : Bool), RET (PairV #line #ok);
        ∃ received : Bytes, ⌜line = if ok then received else []⌝ ∗
          onCall names c call number sent received }} := by
  wp_start as ⟨#Hcalls, Hcall⟩
  wp_auto
  ihave HI : (∃ line : GoString, "line" ∷ line_ptr ↦ line ∗
      "Hcall" ∷ onCall names c call number sent line : IProp GF) $$ [line Hcall]
  · iexists []
    iframe
  wp_for HI
  wp_apply wp_string_len as %Hl
  by_cases short : line.length < 100
  · rw [decide_true_of (P := uint.Z (W64 (line.length : Int)) < uint.Z (W64 100)) (by word),
      loop_true]
    wp_auto
    wp_apply tcp.wp_ReadDialed names c (W64 100) call number sent line $$ [$Hcalls $Hcall]
      as %data %ok Hread
    cases ok with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ $$ %(go!"") %false
      iexists line
      simp only [Bool.false_eq_true, ↓reduceIte]
      iframe Hread
    | true =>
    simp only [↓reduceIte]
    icases Hread with ⟨%got, Hcall⟩
    wp_auto
    wp_apply wp_string_len as %Hdata
    obtain ⟨before, last, rfl⟩ : ∃ before last, data = before ++ [last] :=
      ⟨data.dropLast, data.getLast got.1, (List.dropLast_concat_getLast got.1).symm⟩
    have Hlength : before.length + 1 ≤ 100 := by simpa using got.2
    rw [byte_at_word (k := before.length) (b := last)
      (by simp only [List.length_append, List.length_cons, List.length_nil]; word) (by simp)]
    wp_auto
    wp_if_destruct
    · wp_for_post
      iapply HΦ $$ %(line ++ (before ++ [W8 10])) %true
      iexists line ++ (before ++ [W8 10])
      iframe Hcall
      ipureintro; rfl
    · wp_for_post
      iframe
      iexists line ++ (before ++ [last])
      iframe
  · rw [decide_false_of (P := uint.Z (W64 (line.length : Int)) < uint.Z (W64 100)) (by word),
      loop_false]
    wp_auto
    iapply HΦ $$ %(go!"") %false
    iexists line
    iframe Hcall
    ipureintro; rfl

/-- **The rule for `AskLine`.** It is one step of a procedure, of a request or of a job: what is left
to do after it is what the model does with the answer. Without an answer, `AskLine` returns the
empty string and false. -/
theorem wp_AskLine (Left : Procedure (CallAction Action) (CallResult Result) → IProp GF)
    (address message : GoString)
    (next : Option Bytes → Procedure (CallAction Action) (CallResult Result)) :
    {{ mayAsk State names Left ∗ Left (.ask ⟨address, message⟩ next) }}
      (App (App (Val (@! AskLine)) (Val #address)) (Val #message))
    {{ (answer : Option Bytes), RET (PairV #(answer.getD []) #answer.isSome);
        Left (next answer) }} := by
  wp_start as ⟨#Hasks, Hleft⟩
  have noAnswer : (PairV #(go!"") #false : val) =
      PairV #((none : Option Bytes).getD []) #(none : Option Bytes).isSome := rfl
  wp_auto
  wp_apply tcp.wp_DialAs (State := State) names Left ⟨address, message⟩ next $$ [$Hasks $Hleft]
    as %c %ok Hleft
  unfold mayAsk
  icases Hasks with ⟨#Hcalls, -, -, #Hanswer, #Hfail⟩
  cases ok with
  | false =>
    wp_auto
    rw [noAnswer]
    iapply HΦ $$ %none
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hleft
  | true =>
  simp only [↓reduceIte]
  icases Hleft with ⟨%number, Hcall, Hleft⟩
  wp_auto
  wp_apply tcp.wp_WriteDialed names c message ⟨address, message⟩ number [] [] (by simp)
    $$ [$Hcalls $Hcall] as %ok ⟨%sent, %whole, Hcall⟩
  cases ok with
  | false =>
    wp_auto
    imod Hfail $$ Hcall Hleft with Hleft
    wp_apply tcp.wp_CloseDialed names c $$ [$Hcalls]
    rw [noAnswer]
    iapply HΦ $$ %none
    iexact Hleft
  | true =>
  rw [show sent = message from whole rfl]
  wp_auto
  wp_apply wp_readAnswerLine names c ⟨address, message⟩ number _ $$ [$Hcalls $Hcall]
    as %line %ok ⟨%received, %same, Hcall⟩
  subst same
  cases ok with
  | false =>
    imod Hfail $$ Hcall Hleft with Hleft
    wp_apply tcp.wp_CloseDialed names c $$ [$Hcalls]
    rw [noAnswer]
    iapply HΦ $$ %none
    iexact Hleft
  | true =>
    imod Hanswer $$ %(⟨address, message⟩ : Call) Hcall Hleft with Hleft
    wp_apply tcp.wp_CloseDialed names c $$ [$Hcalls]
    rw [show (PairV #received #true : val) =
      PairV #((some received).getD []) #(some received).isSome from rfl]
    iapply HΦ $$ %(some received)
    iexact Hleft

end github_com.iasakura.wandler

end proof

end Perennial
