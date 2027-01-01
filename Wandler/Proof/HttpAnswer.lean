/-
The Go functions of `httpanswer.go` read what `readAnswer` of `Wandler/Http/Answer.lean` reads, when they
read something: a program may always go on without an answer (`Procedure.askHttp`), so nothing is said of
the cases in which they return false.

`ownAnswerReader` has the bytes that the reader has taken and those that it has not. Together they are all
that was received on the connection. A method that reads a part says which bytes it took.
-/
module

public import Wandler.Http.AnswerRead
public import Wandler.Proof.Dial
public import Wandler.Proof.Reader
public import Wandler.Proof.Render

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
variable {State : Type} [Pos.Countable State]

namespace github_com.iasakura.wandler

/-- The reader at `p` reads the answer to the call `number`, on the connection `c`. The whole message was
sent. Of what was received, the reader has taken the bytes `taken`, and `buf` is the rest. -/
def ownAnswerReader (names : CallNames) (c : w64) (call : Call) (number : Nat) (p : Loc)
    (taken buf : Bytes) : IProp GF :=
  iprop(∃ (s : GoSlice) (left : w64),
    p ↦ answerReader.mk c s left ∗ s ↦* buf ∗ ownSliceCap w8 s (DFrac.own 1) ∗
    onCall names c call number call.message (taken ++ buf))

variable (names : CallNames) (c : w64) (call : Call) (number : Nat)

theorem wp_answerReader_receive (p : Loc) (taken buf : Bytes) :
    {{ callsInv (GF := GF) State names ∗ ownAnswerReader names c call number p taken buf }}
      (App (Val (p @!! go.GoType.PointerType answerReader.ty @!! go!"receive")) (Val #()))
    {{ (ok : Bool), RET #ok; ∃ data : Bytes, ⌜ok = false → data = []⌝ ∗
        ownAnswerReader names c call number p taken (buf ++ data) }} := by
  wp_start as ⟨#Hcalls, Hp⟩
  iunfold ownAnswerReader at Hp
  icases Hp with ⟨%s, %left, Hp, Hs, Hcap, Hcall⟩
  wp_auto
  wp_apply tcp.wp_ReadDialed names c (W64 16384) call number call.message (taken ++ buf)
    $$ [$Hcalls $Hcall] as %data %ok Hread
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    iexists []
    rw [List.append_nil]
    unfold ownAnswerReader
    isplitr
    · ipureintro; exact fun _ => rfl
    iexists s, left
    iframe
  | true =>
    simp only [↓reduceIte]
    icases Hread with ⟨-, Hcall⟩
    wp_auto
    wp_apply wp_string_to_bytes as %bytes ⟨Hbytes, -⟩
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hbytes] as %s' ⟨Hs, Hcap, -⟩
    iapply HΦ
    iexists data
    unfold ownAnswerReader
    isplitr
    · ipureintro; exact fun h => nomatch h
    iexists s', left
    rw [List.append_assoc]
    iframe

theorem wp_answerReader_wait (p : Loc) (taken buf : Bytes) (n : w64) :
    {{ callsInv (GF := GF) State names ∗ ownAnswerReader names c call number p taken buf }}
      (App (Val (p @!! go.GoType.PointerType answerReader.ty @!! go!"wait")) (Val #n))
    {{ (ok : Bool), RET #ok; ∃ buf' : Bytes, ⌜ok = true → n.toNat ≤ buf'.length⌝ ∗
        ownAnswerReader names c call number p taken buf' }} := by
  wp_start as ⟨#Hcalls, Hp⟩
  wp_auto
  irename «in» => Hin
  ihave HI : (∃ buf : Bytes, "Hin" ∷ in_ptr ↦ p ∗
      "Hp" ∷ ownAnswerReader names c call number p taken buf : IProp GF) $$ [Hin Hp]
  · iexists buf; iframe
  clear buf
  wp_for HI
  iunfold ownAnswerReader at Hp
  icases Hp with ⟨%s, %left, Hp, Hs, Hcap, Hcall⟩
  icases ownSlice_len $$ Hs with %Hlen
  icases ownSlice_wf $$ Hs with %Hwf
  wp_auto
  by_cases short : buf.length < n.toNat
  · rw [decide_true_of (P := uint.Z s.len < uint.Z n) (by word), loop_true]
    wp_auto
    wp_apply wp_answerReader_receive names c call number p taken buf $$ [Hp Hs Hcap Hcall]
      as %ok ⟨%data, -, Hp⟩
    · unfold ownAnswerReader
      iframe #
      iexists s, left
      iframe
    cases ok with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ
      iexists buf ++ data
      iframe
      ipureintro; exact fun h => nomatch h
    | true =>
      wp_auto
      wp_for_post
      iframe
      iexists buf ++ data
      iframe
  · rw [decide_false_of (P := uint.Z s.len < uint.Z n) (by word), loop_false]
    wp_auto
    iapply HΦ
    iexists buf
    isplitr
    · ipureintro; intro _; omega
    unfold ownAnswerReader
    iexists s, left
    iframe

theorem wp_answerReader_readHead (p : Loc) (taken buf : Bytes) :
    {{ callsInv (GF := GF) State names ∗ ownAnswerReader names c call number p taken buf }}
      (App (Val (p @!! go.GoType.PointerType answerReader.ty @!! go!"readHead")) (Val #()))
    {{ (head : GoString) (ok : Bool), RET (PairV #head #ok);
        if ok then ∃ buf' : Bytes,
          ⌜∀ rest, splitHead (head ++ (crlf2 ++ rest)) = some (head, rest)⌝ ∗
          ownAnswerReader names c call number p (taken ++ (head ++ crlf2)) buf'
        else ∃ taken' buf' : Bytes, ownAnswerReader names c call number p taken' buf' }} := by
  wp_start as ⟨#Hcalls, Hp⟩
  wp_auto
  irename «in» => Hin
  ihave HI : (∃ (buf : Bytes) (searched : Nat), "Hin" ∷ in_ptr ↦ p ∗
      "searched" ∷ searched_ptr ↦ W64 (searched : Int) ∗
      "Hp" ∷ ownAnswerReader names c call number p taken buf ∗
      "%Hsearched" ∷ ⌜Searched buf searched⌝ : IProp GF) $$ [Hin searched Hp]
  · iexists buf, 0
    iframe
    ipureintro; exact searched_zero buf
  clear buf
  wp_for HI
  iunfold ownAnswerReader at Hp
  icases Hp with ⟨%s, %left, Hp, Hs, Hcap, Hcall⟩
  icases ownSlice_len $$ Hs with %Hlen
  icases ownSliceCap_wf $$ Hcap with %Hwf
  wp_auto
  wp_apply wp_headEnd s buf searched Hsearched $$ [$Hs] as %i %found ⟨Hs, %Hfound⟩
  cases found with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at Hfound
    wp_auto
    wp_if_destruct
    · wp_for_post
      iapply HΦ $$ %(go!"") %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexists taken, buf
      unfold ownAnswerReader
      iexists s, left
      iframe
    have Hshort := searched_all Hfound
    by_cases H3 : 3 < buf.length
    · rw [decide_true_of (by word)]
      wp_auto
      wp_apply wp_answerReader_receive names c call number p taken buf $$ [Hp Hs Hcap Hcall]
        as %ok ⟨%data, -, Hp⟩
      · unfold ownAnswerReader
        iframe #
        iexists s, left
        iframe
      cases ok with
      | false =>
        wp_auto
        wp_for_post
        iapply HΦ $$ %(go!"") %false
        simp only [Bool.false_eq_true, ↓reduceIte]
        iexists taken, buf ++ data
        iframe
      | true =>
        wp_auto
        wp_for_post
        iframe
        iexists buf ++ data, buf.length - 3
        rw [show s.len - W64 3 = W64 ((buf.length - 3 : Nat) : Int) by word]
        iframe
        ipureintro; exact Hshort.append data
    · rw [decide_false_of (by word)]
      wp_auto
      wp_apply wp_answerReader_receive names c call number p taken buf $$ [Hp Hs Hcap Hcall]
        as %ok ⟨%data, -, Hp⟩
      · unfold ownAnswerReader
        iframe #
        iexists s, left
        iframe
      cases ok with
      | false =>
        wp_auto
        wp_for_post
        iapply HΦ $$ %(go!"") %false
        simp only [Bool.false_eq_true, ↓reduceIte]
        iexists taken, buf ++ data
        iframe
      | true =>
        wp_auto
        wp_for_post
        iframe
        iexists buf ++ data, searched
        iframe
        ipureintro; exact Hsearched.append data
  | true =>
  simp only [↓reduceIte] at Hfound
  obtain ⟨head, rest, Hsplit, rfl, rfl⟩ := Hfound
  have Hlen' := Hlen
  simp only [List.length_append, show crlf2.length = 4 from rfl] at Hlen'
  wp_auto
  wp_if_destruct
  · wp_for_post
    iapply HΦ $$ %(go!"") %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists taken, head ++ (crlf2 ++ rest)
    unfold ownAnswerReader
    iexists s, left
    iframe
  rw [ite_eq_left (by word)]
  wp_apply wp_string_before s head _ (W64 (head.length : Int)) (by word) $$ [$Hs] as Hs
  rw [ite_eq_left (by word)]
  wp_auto
  wp_for_post
  rw [← List.append_assoc head]
  icases ownSlice_after s (head ++ crlf2) rest (W64 (head.length : Int) + W64 4)
    (by simp only [List.length_append, show crlf2.length = 4 from rfl]; word) $$ [$Hs $Hcap]
    with ⟨Hs, Hcap⟩
  iapply HΦ $$ %head %true
  simp only [↓reduceIte]
  iexists rest
  isplitr
  · ipureintro; exact splitHead_more Hsplit
  unfold ownAnswerReader
  iexists _, _
  rw [← List.append_assoc taken]
  iframe

theorem wp_answerReader_readLine (p : Loc) (taken buf : Bytes) :
    {{ callsInv (GF := GF) State names ∗ ownAnswerReader names c call number p taken buf }}
      (App (Val (p @!! go.GoType.PointerType answerReader.ty @!! go!"readLine")) (Val #()))
    {{ (line : GoString) (ok : Bool), RET (PairV #line #ok);
        if ok then ∃ buf' : Bytes,
          ownAnswerReader names c call number p (taken ++ (line ++ crlf)) buf'
        else ∃ taken' buf' : Bytes, ownAnswerReader names c call number p taken' buf' }} := by
  wp_start as ⟨#Hcalls, Hp⟩
  wp_auto
  irename «in» => Hin
  ihave HI : (∃ (buf : Bytes) (searched : Nat), "Hin" ∷ in_ptr ↦ p ∗
      "searched" ∷ searched_ptr ↦ W64 (searched : Int) ∗
      "Hp" ∷ ownAnswerReader names c call number p taken buf ∗
      "%Hsearched" ∷ ⌜LineSearched buf searched⌝ : IProp GF) $$ [Hin searched Hp]
  · iexists buf, 0
    iframe
    ipureintro; exact lineSearched_zero buf
  clear buf
  wp_for HI
  iunfold ownAnswerReader at Hp
  icases Hp with ⟨%s, %left, Hp, Hs, Hcap, Hcall⟩
  icases ownSlice_len $$ Hs with %Hlen
  icases ownSliceCap_wf $$ Hcap with %Hwf
  wp_auto
  wp_apply wp_lineEnd s buf searched Hsearched $$ [$Hs] as %i %found ⟨Hs, %Hfound⟩
  cases found with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at Hfound
    wp_auto
    wp_if_destruct
    · wp_for_post
      iapply HΦ $$ %(go!"") %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexists taken, buf
      unfold ownAnswerReader
      iexists s, left
      iframe
    have Hshort := lineSearched_all Hfound
    by_cases H1 : 1 < buf.length
    · rw [decide_true_of (by word)]
      wp_auto
      wp_apply wp_answerReader_receive names c call number p taken buf $$ [Hp Hs Hcap Hcall]
        as %ok ⟨%data, -, Hp⟩
      · unfold ownAnswerReader
        iframe #
        iexists s, left
        iframe
      cases ok with
      | false =>
        wp_auto
        wp_for_post
        iapply HΦ $$ %(go!"") %false
        simp only [Bool.false_eq_true, ↓reduceIte]
        iexists taken, buf ++ data
        iframe
      | true =>
        wp_auto
        wp_for_post
        iframe
        iexists buf ++ data, buf.length - 1
        rw [show s.len - W64 1 = W64 ((buf.length - 1 : Nat) : Int) by word]
        iframe
        ipureintro; exact Hshort.append data
    · rw [decide_false_of (by word)]
      wp_auto
      wp_apply wp_answerReader_receive names c call number p taken buf $$ [Hp Hs Hcap Hcall]
        as %ok ⟨%data, -, Hp⟩
      · unfold ownAnswerReader
        iframe #
        iexists s, left
        iframe
      cases ok with
      | false =>
        wp_auto
        wp_for_post
        iapply HΦ $$ %(go!"") %false
        simp only [Bool.false_eq_true, ↓reduceIte]
        iexists taken, buf ++ data
        iframe
      | true =>
        wp_auto
        wp_for_post
        iframe
        iexists buf ++ data, searched
        iframe
        ipureintro; exact Hsearched.append data
  | true =>
  simp only [↓reduceIte] at Hfound
  obtain ⟨line, rest, -, rfl, rfl⟩ := Hfound
  have Hlen' := Hlen
  simp only [List.length_append, show crlf.length = 2 from rfl] at Hlen'
  wp_auto
  wp_if_destruct
  · wp_for_post
    iapply HΦ $$ %(go!"") %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists taken, line ++ (crlf ++ rest)
    unfold ownAnswerReader
    iexists s, left
    iframe
  rw [ite_eq_left (by word)]
  wp_apply wp_string_before s line _ (W64 (line.length : Int)) (by word) $$ [$Hs] as Hs
  rw [ite_eq_left (by word)]
  wp_auto
  wp_for_post
  rw [← List.append_assoc line]
  icases ownSlice_after s (line ++ crlf) rest (W64 (line.length : Int) + W64 2)
    (by simp only [List.length_append, show crlf.length = 2 from rfl]; word) $$ [$Hs $Hcap]
    with ⟨Hs, Hcap⟩
  iapply HΦ $$ %line %true
  simp only [↓reduceIte]
  iexists rest
  unfold ownAnswerReader
  iexists _, _
  rw [← List.append_assoc taken]
  iframe

end github_com.iasakura.wandler

end proof

end Perennial
