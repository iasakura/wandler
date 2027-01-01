/-
The rest of `httpanswer.go`: bodies, the head of a response, and the whole answer.
`wp_answerReader_readAnswer` says that the function returns what the Lean `readAnswer` finds in all that was
received, and that the connection can be used again (`LeavesOpen`) if the function says so.
-/
module

public import Wandler.Http.KeepAlive
public import Wandler.Proof.HttpAnswer
public import Wandler.Proof.Url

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

namespace github_com.iasakura.wandler.tcp
variable [package_sem : github_com.iasakura.wandler.tcp.Assumptions]

omit [HasExt dialExt] in
/-- `EndedDialed(c)` may say anything: the history does not have the end of what another server sends. -/
theorem wp_EndedDialed (c : w64) :
    {{ (True : IProp GF) }} (App (Val (@! EndedDialed)) (Val #c)) {{ (ended : Bool), RET #ended; True }} := by
  wp_start
  wp_apply wp_ArbitraryInt as %x _
  iapply HΦ; itrivial

omit [HasExt dialExt] in
/-- `LimitDialed(c, seconds)` is no action of the model: `ReadDialed` and `WriteDialed` may always fail. -/
theorem wp_LimitDialed (c seconds : w64) :
    {{ (True : IProp GF) }} (App (App (Val (@! LimitDialed)) (Val #c)) (Val #seconds))
    {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

end github_com.iasakura.wandler.tcp

variable [package_sem : github_com.iasakura.wandler.Assumptions]
variable {State : Type} [Pos.Countable State]

namespace github_com.iasakura.wandler

/-- `p` points to the response `v` of another server. -/
def ownAnswer (p : Loc) (v : Response) : IProp GF :=
  iprop(∃ fields : GoSlice, p ↦ Answer.mk (W64 (v.status : Int)) fields v.body ∗
    fields ↦* v.fields.map Wandler.Field.toGo ∗ ⌜v.status < 1000⌝)

variable (names : CallNames) (c : w64) (call : Call) (number : Nat)

/-! ## Bodies -/

theorem wp_answerReader_readTrailers (p : Loc) (taken buf : Bytes) :
    {{ callsInv (GF := GF) State names ∗ ownAnswerReader names c call number p taken buf }}
      (App (Val (p @!! go.GoType.PointerType answerReader.ty @!! go!"readTrailers")) (Val #()))
    {{ (ok : Bool), RET #ok;
        if ok then ∃ lines buf' : Bytes, ⌜FieldsBefore lines⌝ ∗
          ownAnswerReader names c call number p (taken ++ (lines ++ crlf)) buf'
        else ∃ taken' buf' : Bytes, ownAnswerReader names c call number p taken' buf' }} := by
  wp_start as ⟨#Hcalls, Hp⟩
  wp_auto
  irename «in» => Hin
  ihave HI : (∃ lines buf : Bytes, "Hin" ∷ in_ptr ↦ p ∗
      "Hp" ∷ ownAnswerReader names c call number p (taken ++ lines) buf ∗
      "%Hlines" ∷ ⌜FieldsBefore lines⌝ : IProp GF) $$ [Hin Hp]
  · iexists [], buf
    rw [List.append_nil]
    iframe
    ipureintro; exact FieldsBefore.start
  clear buf
  wp_for HI
  wp_apply wp_answerReader_readLine names c call number p _ buf $$ [$Hcalls $Hp] as %line %ok Hline
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_for_post
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hline
  | true =>
  simp only [↓reduceIte]
  icases Hline with ⟨%buf', Hp⟩
  wp_auto
  by_cases Hempty : line = []
  · erw [decide_true_of Hempty]
    wp_auto
    wp_for_post
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iexists lines, buf'
    rw [Hempty, List.nil_append, List.append_assoc]
    iframe
    ipureintro; exact Hlines
  erw [decide_false_of Hempty]
  wp_auto
  wp_apply wp_parseField as %field %ok %Hfield
  cases ok with
  | false =>
    wp_auto
    wp_for_post
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists _, buf'
    iexact Hp
  | true =>
    simp only [↓reduceIte] at Hfield
    obtain ⟨field', Hfield, -⟩ := Hfield
    wp_auto
    wp_for_post
    iframe
    iexists lines ++ (line ++ crlf), buf'
    rw [List.append_assoc]
    iframe
    ipureintro; exact Hlines.field Hfield

theorem wp_answerReader_readChunks (p : Loc) (taken buf : Bytes) (maxBody : w64) :
    {{ callsInv (GF := GF) State names ∗ ownAnswerReader names c call number p taken buf }}
      (App (Val (p @!! go.GoType.PointerType answerReader.ty @!! go!"readChunks")) (Val #maxBody))
    {{ (data : GoString) (ok : Bool), RET (PairV #data #ok);
        if ok then ∃ bytes buf' : Bytes, ⌜∃ body, Rfc9112.IsChunkedBody bytes body ∧ body.data = data⌝ ∗
          ownAnswerReader names c call number p (taken ++ bytes) buf'
        else ∃ taken' buf' : Bytes, ownAnswerReader names c call number p taken' buf' }} := by
  wp_start as ⟨#Hcalls, Hp⟩
  wp_auto
  wp_apply wp_string_to_bytes as %body ⟨Hbody, Hbcap⟩
  irename «in» => Hin
  irename body => Hbodyptr
  ihave HI : (∃ (before data buf : Bytes) (body : GoSlice), "Hin" ∷ in_ptr ↦ p ∗
      "Hbodyptr" ∷ body_ptr ↦ body ∗ "Hbody" ∷ body ↦* data ∗
      "Hbcap" ∷ ownSliceCap w8 body (DFrac.own 1) ∗
      "Hp" ∷ ownAnswerReader names c call number p (taken ++ before) buf ∗
      "%Hchunks" ∷ ⌜ChunksBefore before data⌝ : IProp GF) $$ [Hin Hbodyptr Hbody Hbcap Hp]
  · iexists [], [], buf, body
    rw [List.append_nil]
    iframe
    ipureintro; exact ChunksBefore.start
  clear buf body
  wp_for HI
  wp_apply wp_answerReader_readLine names c call number p _ buf $$ [$Hcalls $Hp] as %line %ok Hline
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_for_post
    iapply HΦ $$ %(go!"") %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hline
  | true =>
  simp only [↓reduceIte]
  icases Hline with ⟨%buf', Hp⟩
  wp_auto
  wp_apply wp_chunkSize as %digits %ok %Hsize
  cases ok with
  | false =>
    wp_auto
    wp_for_post
    iapply HΦ $$ %(go!"") %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists _, buf'
    iexact Hp
  | true =>
  simp only [↓reduceIte] at Hsize
  obtain ⟨Hdigits, Hsize⟩ := Hsize
  wp_auto
  wp_apply wp_parseSize digits _ Hdigits as %n %ok %Hn
  cases ok with
  | false =>
    wp_auto
    wp_for_post
    iapply HΦ $$ %(go!"") %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists _, buf'
    iexact Hp
  | true =>
  simp only [↓reduceIte] at Hn
  obtain ⟨Hn, -⟩ := Hn
  rw [← Hn] at Hsize
  wp_auto
  by_cases Hzero : n = W64 0
  · subst Hzero
    rw [decide_true_of rfl]
    wp_auto
    wp_apply wp_bytes_to_string body data _ $$ [$Hbody] as Hbody
    wp_apply wp_answerReader_readTrailers names c call number p _ buf' $$ [$Hcalls $Hp] as %ok Hend
    wp_for_post
    iapply HΦ $$ %data %ok
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexact Hend
    | true =>
    simp only [↓reduceIte]
    icases Hend with ⟨%lines, %buf'', %Hlines, Hp⟩
    iexists before ++ (line ++ crlf) ++ (lines ++ crlf), buf''
    isplitr
    · ipureintro; exact Hchunks.last Hsize Hlines
    rw [show taken ++ (before ++ (line ++ crlf) ++ (lines ++ crlf)) =
      taken ++ before ++ (line ++ crlf) ++ (lines ++ crlf) by simp only [List.append_assoc]]
    iexact Hp
  rw [decide_false_of Hzero]
  wp_auto
  wp_apply wp_answerReader_wait names c call number p _ buf' n $$ [$Hcalls $Hp]
    as %ok ⟨%buf'', %Henough, Hp⟩
  cases ok with
  | false =>
    wp_auto
    wp_for_post
    iapply HΦ $$ %(go!"") %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists _, buf''
    iexact Hp
  | true =>
  replace Henough := Henough rfl
  obtain ⟨chunk, rest, rfl, Hchunk⟩ : ∃ chunk rest, buf'' = chunk ++ rest ∧ chunk.length = n.toNat :=
    ⟨buf''.take n.toNat, buf''.drop n.toNat, (List.take_append_drop _ _).symm, by simp; omega⟩
  iunfold ownAnswerReader at Hp
  icases Hp with ⟨%s, %left, Hp, Hs, Hcap, Hcall⟩
  icases ownSlice_len $$ Hs with %Hlen
  icases ownSliceCap_wf $$ Hcap with %Hwf
  icases ownSlice_wf $$ Hs with %Hswf
  rw [List.length_append] at Hlen
  have hsplit := ownSlice_split_all (GF := GF) n s (DFrac.own 1) (chunk ++ rest) (by word)
  rw [show sint.nat n = chunk.length by word, List.take_left, List.drop_left] at hsplit
  wp_auto
  rw [ite_eq_left (by word)]
  icases hsplit.1 $$ Hs with ⟨Hchunk, Hrest⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hbody $Hbcap $Hchunk] as %body' ⟨Hbody, Hbcap, Hchunk⟩
  ihave Hs := hsplit.2 $$ [$Hchunk $Hrest]
  rw [ite_eq_left (by word)]
  wp_auto
  icases ownSlice_after s chunk rest n (by word) $$ [$Hs $Hcap] with ⟨Hs, Hcap⟩
  ihave Hp : ownAnswerReader names c call number p
      (taken ++ (before ++ (line ++ crlf) ++ chunk)) rest $$ [Hp Hs Hcap Hcall]
  · unfold ownAnswerReader
    iexists _, left
    rw [show taken ++ (before ++ (line ++ crlf) ++ chunk) ++ rest =
      taken ++ before ++ (line ++ crlf) ++ (chunk ++ rest) by simp only [List.append_assoc]]
    iframe
  wp_apply wp_answerReader_readLine names c call number p _ rest $$ [$Hcalls $Hp] as %empty %ok Hline
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_for_post
    iapply HΦ $$ %(go!"") %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hline
  | true =>
  simp only [↓reduceIte]
  icases Hline with ⟨%buf'', Hp⟩
  wp_auto
  by_cases Hempty : empty = []
  · erw [decide_true_of Hempty]
    wp_auto
    wp_for_post
    iframe
    iexists before ++ (line ++ crlf) ++ chunk ++ crlf, data ++ chunk, buf'', body'
    rw [show taken ++ (before ++ (line ++ crlf) ++ chunk ++ crlf) =
      taken ++ (before ++ (line ++ crlf) ++ chunk) ++ (empty ++ crlf) by
        rw [Hempty]; simp only [List.append_assoc, List.nil_append]]
    iframe
    ipureintro
    refine Hchunks.chunk (by rw [Hchunk]; exact Hsize) ?_
    rintro rfl
    exact Hzero (by simp at Hchunk; word)
  · erw [decide_false_of Hempty]
    wp_auto
    wp_for_post
    iapply HΦ $$ %(go!"") %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists _, buf''
    iexact Hp

theorem wp_answerReader_readToEnd (p : Loc) (taken buf : Bytes) (maxBody : w64) :
    {{ callsInv (GF := GF) State names ∗ ownAnswerReader names c call number p taken buf }}
      (App (Val (p @!! go.GoType.PointerType answerReader.ty @!! go!"readToEnd")) (Val #maxBody))
    {{ (data : GoString) (ok : Bool), RET (PairV #data #ok);
        if ok then ownAnswerReader names c call number p taken data
        else ∃ taken' buf' : Bytes, ownAnswerReader names c call number p taken' buf' }} := by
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
  wp_auto
  by_cases more : uint.Z s.len ≤ uint.Z maxBody
  · rw [decide_true_of more, loop_true]
    wp_auto
    wp_apply wp_answerReader_receive names c call number p taken buf $$ [Hp Hs Hcap Hcall]
      as %ok ⟨%data, %Hnone, Hp⟩
    · unfold ownAnswerReader
      iframe #
      iexists s, left
      iframe
    cases ok with
    | false =>
      obtain rfl := Hnone rfl
      rw [List.append_nil]
      iunfold ownAnswerReader at Hp
      icases Hp with ⟨%s, %left, Hp, Hs, Hcap, Hcall⟩
      wp_auto
      wp_apply wp_bytes_to_string s buf _ $$ [$Hs] as Hs
      wp_apply tcp.wp_EndedDialed c as %ended _
      wp_for_post
      iapply HΦ $$ %buf %ended
      ihave Hp : ownAnswerReader names c call number p taken buf $$ [Hp Hs Hcap Hcall]
      · unfold ownAnswerReader
        iexists s, left
        iframe
      cases ended with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        iexists taken, buf
        iexact Hp
      | true =>
        simp only [↓reduceIte]
        iexact Hp
    | true =>
      wp_auto
      wp_for_post
      iframe
      iexists buf ++ data
      iframe
  · rw [decide_false_of more, loop_false]
    wp_auto
    iapply HΦ $$ %(go!"") %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists taken, buf
    unfold ownAnswerReader
    iexists s, left
    iframe

/-! ## Heads -/

/-- The version that the bytes of one of the two versions stand for. -/
def answerVersion (proto : Bytes) : Rfc9112.Version :=
  if proto = ascii "HTTP/1.1" then .http11 else .http10

omit [HasExt dialExt] in
theorem wp_parseStatusLine (line : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! parseStatusLine)) (Val #line))
    {{ (proto : GoString) (status : w64) (ok : Bool), RET (PairV (PairV #proto #status) #ok);
        ⌜ok = true → readVersionStatus line = some (answerVersion proto, status.toNat)⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_cutByte as %proto %rest %ok %Hcut
  cases ok with
  | false =>
    wp_auto; iapply HΦ $$ %_ %_ %false; ipureintro; exact fun h => nomatch h
  | true =>
  wp_auto
  by_cases Hversion : proto = go!"HTTP/1.1" ∨ proto = go!"HTTP/1.0"
  case neg =>
    rw [not_or] at Hversion
    erw [decide_false_of Hversion.1]
    wp_auto
    erw [decide_false_of Hversion.2]
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro; exact fun h => nomatch h
  wp_join (v := #false) at (if: _ then _ else #false) with [version]
  · rcases Hversion with h | h
    · erw [decide_true_of h]
      wp_auto
      iframe; ipureintro; rfl
    · erw [decide_false_of (P := proto = go!"HTTP/1.1") (by rw [h]; decide)]
      wp_auto
      erw [decide_true_of h]
      iframe; ipureintro; rfl
  wp_apply wp_cutByte as %digits %reason %ok %Hcut'
  cases ok with
  | false =>
    wp_auto; iapply HΦ $$ %_ %_ %false; ipureintro; exact fun h => nomatch h
  | true =>
  wp_auto
  wp_apply wp_string_len as %Hl
  by_cases H3 : digits.length = 3
  case neg =>
    rw [decide_false_of (by word)]
    wp_auto
    iapply HΦ $$ %_ %_ %false; ipureintro; exact fun h => nomatch h
  rw [decide_true_of (by word)]
  wp_auto
  wp_apply wp_isDigits
  cases Hdigits : digits.all Byte.isDigit with
  | false =>
    wp_auto; iapply HΦ $$ %_ %_ %false; ipureintro; exact fun h => nomatch h
  | true =>
  wp_auto
  wp_apply wp_isFieldValue
  cases Hreason : reason.all Byte.isFieldValue with
  | false =>
    wp_auto; iapply HΦ $$ %_ %_ %false; ipureintro; exact fun h => nomatch h
  | true =>
  wp_auto
  wp_apply wp_parseLength digits _ Hdigits as %status %ok %Hstatus
  iapply HΦ $$ %proto %status %ok
  ipureintro
  rintro rfl
  simp only [↓reduceIte] at Hcut Hcut' Hstatus
  unfold readVersionStatus
  rw [show Wandler.cutByte 32 line = _ from Hcut]
  simp only [show Wandler.cutByte 32 rest = _ from Hcut']
  rw [ite_eq_left ⟨Hversion, H3, Hdigits, Hreason⟩, Hstatus.1]
  rfl

omit [HasExt dialExt] in
theorem wp_parseAnswerHead (head : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! parseAnswerHead)) (Val #head))
    {{ (proto : GoString) (status : w64) (s : GoSlice) (ok : Bool),
        RET (PairV (PairV (PairV #proto #status) #s) #ok);
        if ok then ∃ (start : Bytes) (fields : List Wandler.Field),
          ⌜readLines head = some (start, fields) ∧
            readVersionStatus start = some (answerVersion proto, status.toNat)⌝ ∗
          s ↦* fields.map Wandler.Field.toGo
        else True }} := by
  wp_start
  wp_auto
  wp_apply wp_cutLine as %line %rest %more %ok %Hcut
  cases ok with
  | false =>
    wp_auto; iapply HΦ $$ %_ %_ %_ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  | true =>
  wp_auto
  wp_apply wp_parseStatusLine as %proto %status %ok %Hstatus
  cases ok with
  | false =>
    wp_auto; iapply HΦ $$ %_ %_ %_ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  | true =>
  replace Hstatus := Hstatus rfl
  wp_auto
  ihave Hnil : (slice.nil ↦* ([] : List Wandler.Field).map Wandler.Field.toGo : IProp GF) $$ []
  · rw [List.map_nil]; iapply ownSlice_nil
  ihave Hcap : (ownSliceCap Field slice.nil (DFrac.own 1) : IProp GF) $$ []
  · iapply ownSliceCap_empty _ rfl (by decide)
  ihave HI : (∃ (done : List Wandler.Field) (s : GoSlice) (line' rest' : GoString) (more' : Bool),
      "line" ∷ line_ptr ↦ line' ∗ "rest" ∷ rest_ptr ↦ rest' ∗ "more" ∷ more_ptr ↦ more' ∗
      "ok" ∷ ok_ptr ↦ true ∗ "fields" ∷ fields_ptr ↦ s ∗
      "Hs" ∷ s ↦* done.map Wandler.Field.toGo ∗ "Hcap" ∷ ownSliceCap Field s (DFrac.own 1) ∗
      "%Hread" ∷ ⌜readFields [] (if more = true then some rest else none) =
        readFields done (if more' = true then some rest' else none)⌝ : IProp GF)
      $$ [line rest more ok fields Hnil Hcap]
  · iexists [], slice.nil, line, rest, more
    iframe
    ipureintro; rfl
  wp_for HI
  cases more' with
  | false =>
    rw [loop_false]
    wp_auto
    replace Hread : readFields [] (if more = true then some rest else none) = some done := Hread
    iapply HΦ $$ %_ %_ %_ %true
    simp only [↓reduceIte]
    iexists line, done
    iframe Hs
    ipureintro
    refine ⟨?_, Hstatus⟩
    rw [readLines_eq, show Wandler.cutLine head = _ from Hcut, ite_eq_left rfl]
    exact congrArg (Option.map _) Hread
  | true =>
    rw [loop_true]
    simp only [↓reduceIte, readFields_some] at Hread
    wp_auto
    wp_apply wp_cutLine as %line %rest %more %ok %Hcut
    rw [Hcut] at Hread
    cases ok with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ $$ %_ %_ %_ %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    | true =>
    wp_auto
    wp_apply wp_parseField as %field %ok %Hfield
    simp only [↓reduceIte] at Hread
    cases ok with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ $$ %_ %_ %_ %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    | true =>
    simp only [↓reduceIte] at Hfield
    obtain ⟨field, Hfield, rfl⟩ := Hfield
    rw [Hfield] at Hread
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %s1 ⟨Hs1, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hs1] as %s' ⟨Hs, Hcap, -⟩
    wp_for_post
    iframe
    iexists done ++ [field], s', line, rest, more
    rw [List.map_append]
    iframe
    ipureintro; exact Hread

omit [HasExt dialExt] in
theorem wp_staysOpen (proto : GoString) (s : GoSlice) (fields : List Wandler.Field) :
    {{ (s ↦* fields.map Wandler.Field.toGo : IProp GF) }}
      (App (App (Val (@! staysOpen)) (Val #proto)) (Val #s))
    {{ (open_ : Bool), RET #open_; s ↦* fields.map Wandler.Field.toGo ∗
        ⌜open_ = true → answerVersion proto = .http11 ∧ fields.all Wandler.Field.staysOpen = true⌝ }} := by
  wp_start as Hs
  wp_auto
  by_cases Hversion : proto = go!"HTTP/1.1"
  case neg =>
    erw [decide_false_of Hversion]
    wp_auto
    iapply HΦ $$ %false
    iframe
    ipureintro; exact fun h => nomatch h
  erw [decide_true_of Hversion]
  wp_auto
  have Hversion : answerVersion proto = .http11 := by rw [Hversion]; rfl
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : fields.length = sint.nat s.len ∧ fields.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  ihave HI : (∃ (before after : List Wandler.Field) (f : Field),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "f" ∷ f_ptr ↦ f ∗
      "%Hsplit" ∷ ⌜fields = before ++ after⌝ ∗
      "%Hopen" ∷ ⌜before.all Wandler.Field.staysOpen = true⌝ : IProp GF) $$ [i f]
  · iexists [], fields, _
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  wp_for HI
  subst Hsplit
  cases after with
  | nil =>
    rw [List.append_nil] at *
    rw [decide_false_of (P := sint.Z (W64 (before.length : Int)) < sint.Z s.len) (by word)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ $$ %true
    iframe
    ipureintro; exact fun _ => ⟨Hversion, Hopen⟩
  | cons field after =>
    rw [decide_true_of (P := sint.Z (W64 (before.length : Int)) < sint.Z s.len)
      (by simp only [List.length_append, List.length_cons] at Hlen'; word)]
    simp only [↓reduceIte]
    wp_auto
    have Hlt : before.length + after.length + 1 < 2 ^ 63 := by simp at Hlen'; omega
    have Hi : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by clear Hlen'; word
    rw [ite_eq_left (by simp only [List.length_append, List.length_cons] at Hlen'; word)]
    wp_apply wp_load_slice_index s _ _ (DFrac.own 1) field.toGo (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hi]; simp
    have Hnext : W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) := by
      simp only [List.length_append, List.length_singleton]; word
    wp_apply wp_equalLower
    wp_join (v := #(!field.staysOpen)) at (if: _ then _ else #false) with [f]
    · rw [Wandler.Field.staysOpen, show ascii "connection" = go!"connection" by decide,
        show ascii "keep-alive" = go!"keep-alive" by decide]
      cases Hname : decide (Bytes.toLower field.name = go!"connection") with
      | false =>
        wp_auto
        iframe; ipureintro; rfl
      | true =>
        wp_auto
        wp_apply wp_equalLower
        iframe; ipureintro
        cases decide (Bytes.toLower field.value = go!"keep-alive") <;> rfl
    cases Hfield : field.staysOpen with
    | true =>
      wp_auto
      wp_for_post
      iframe
      iexists before ++ [field], after, field.toGo
      rw [Hnext]
      iframe
      ipureintro
      refine ⟨by simp, ?_⟩
      rw [List.all_append, Hopen]; simp [Hfield]
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ $$ %false
      iframe
      ipureintro; exact fun h => nomatch h

omit [HasExt dialExt] in
/-- `otherFields` drops the fields that `Rfc9112.Response.toResponse` drops. -/
theorem wp_otherFields (s : GoSlice) (fields : List Wandler.Field) :
    {{ (s ↦* fields.map Wandler.Field.toGo : IProp GF) }}
      (App (Val (@! otherFields)) (Val #s))
    {{ (s' : GoSlice), RET #s';
        s' ↦* (fields.filter (!·.isReserved)).map Wandler.Field.toGo }} := by
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : fields.length = sint.nat s.len ∧ fields.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  ihave Hnil : (slice.nil ↦* (([] : List Wandler.Field).filter (!·.isReserved)).map Wandler.Field.toGo
      : IProp GF) $$ []
  · rw [List.filter_nil, List.map_nil]; iapply ownSlice_nil
  ihave Hcap : (ownSliceCap Field slice.nil (DFrac.own 1) : IProp GF) $$ []
  · iapply ownSliceCap_empty _ rfl (by decide)
  ihave HI : (∃ (before after : List Wandler.Field) (f : Field) (s' : GoSlice),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "f" ∷ f_ptr ↦ f ∗ "others" ∷ others_ptr ↦ s' ∗
      "Hothers" ∷ s' ↦* (before.filter (!·.isReserved)).map Wandler.Field.toGo ∗
      "Hcap" ∷ ownSliceCap Field s' (DFrac.own 1) ∗
      "%Hsplit" ∷ ⌜fields = before ++ after⌝ : IProp GF) $$ [i f others Hnil Hcap]
  · iexists [], fields, _, _
    iframe
    ipureintro; exact rfl
  wp_for HI
  subst Hsplit
  cases after with
  | nil =>
    rw [List.append_nil] at *
    rw [decide_false_of (P := sint.Z (W64 (before.length : Int)) < sint.Z s.len) (by word)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    iframe
  | cons field after =>
    rw [decide_true_of (P := sint.Z (W64 (before.length : Int)) < sint.Z s.len)
      (by simp only [List.length_append, List.length_cons] at Hlen'; word)]
    simp only [↓reduceIte]
    wp_auto
    have Hlt : before.length + after.length + 1 < 2 ^ 63 := by simp at Hlen'; omega
    have Hi : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by clear Hlen'; word
    rw [ite_eq_left (by simp only [List.length_append, List.length_cons] at Hlen'; word)]
    wp_apply wp_load_slice_index s _ _ (DFrac.own 1) field.toGo (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hi]; simp
    wp_apply wp_isReserved
    have Hnext : W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) := by
      simp only [List.length_append, List.length_singleton]; word
    cases Hreserved : field.isReserved with
    | true =>
      rw [show reservedNames.contains (Bytes.toLower field.name) = true from Hreserved]
      wp_auto
      wp_for_post
      iframe
      iexists before ++ [field], after, field.toGo, s'
      rw [Hnext, show (before ++ [field]).filter (!·.isReserved) = before.filter (!·.isReserved) by
        simp [Hreserved]]
      iframe
      ipureintro; simp
    | false =>
      rw [show reservedNames.contains (Bytes.toLower field.name) = false from Hreserved]
      wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %s1 ⟨Hs1, -⟩
      wp_auto
      wp_apply wp_slice_append $$ [$Hothers $Hcap $Hs1] as %s'' ⟨Hothers, Hcap, -⟩
      wp_for_post
      iframe
      iexists before ++ [field], after, field.toGo, s''
      rw [Hnext, show (before ++ [field]).filter (!·.isReserved) =
        before.filter (!·.isReserved) ++ [field] by simp [Hreserved], List.map_append]
      iframe
      ipureintro; simp

/-! ## The whole answer -/

theorem wp_answerReader_readBody (p : Loc) (taken buf : Bytes) (method proto : GoString) (status : w64)
    (s : GoSlice) (fields : List Wandler.Field) (config : AskConfig)
    (final : ¬ (100 ≤ status.toNat ∧ status.toNat ≤ 199)) :
    {{ callsInv (GF := GF) State names ∗ ownAnswerReader names c call number p taken buf ∗
        s ↦* fields.map Wandler.Field.toGo }}
      (App (App (App (App (App (Val (p @!! go.GoType.PointerType answerReader.ty @!! go!"readBody"))
        (Val #method)) (Val #proto)) (Val #status)) (Val #s)) (Val #config))
    {{ (body : GoString) (ends ok : Bool), RET (PairV (PairV #body #ends) #ok);
        s ↦* fields.map Wandler.Field.toGo ∗
        ∃ taken' buf' : Bytes, ownAnswerReader names c call number p taken' buf' ∗
          ⌜ok = true → ∃ after framing, taken' ++ buf' = taken ++ after ∧
            answerFraming method (answerVersion proto) status.toNat fields = some framing ∧
            readAnswerBody framing after = some body ∧
            (ends = true → framing ≠ .close ∧
              ∃ bytes tree, after = bytes ++ buf' ∧ Rfc9112.IsBody framing bytes tree)⌝ }} := by
  wp_start as ⟨#Hcalls, Hp, Hs⟩
  wp_auto
  wp_join (v := #(decide (Bodiless method status.toNat))) at (if: _ then #true else _) with [status]
  · by_cases Hhead : method = go!"HEAD"
    · erw [decide_true_of Hhead]
      wp_auto
      iframe; ipureintro
      rw [decide_true_of (P := Bodiless method status.toNat)
        (.inl (by rw [Hhead]; decide))]
    · erw [decide_false_of Hhead]
      wp_auto
      wp_apply wp_noBody
      iframe; ipureintro
      congr 1
      rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · rintro (h | h)
        · exact .inr (.inr (.inl (by word)))
        · exact .inr (.inr (.inr (by word)))
      · rintro (h | h | h | h)
        · exact absurd (h.trans (by decide)) Hhead
        · exact absurd h final
        · left; word
        · right; word
  by_cases Hnone : Bodiless method status.toNat
  · rw [decide_true_of Hnone]
    wp_auto
    iapply HΦ $$ %(go!"") %true %true
    iframe Hs
    iexists taken, buf
    iframe Hp
    ipureintro; intro _
    exact ⟨buf, .none, rfl, answerFraming_bodiless Hnone, rfl, fun _ => ⟨nofun, [], _, rfl, .none⟩⟩
  rw [decide_false_of Hnone]
  wp_auto
  wp_apply wp_bodyLength s fields (DFrac.own 1) $$ [$Hs] as %digits %chunked %ok ⟨Hs, %Hkind⟩
  obtain ⟨Hdigits, -, Hkind⟩ := Hkind
  cases ok with
  | false =>
    wp_auto
    iapply HΦ $$ %(go!"") %false %false
    iframe Hs
    iexists taken, buf
    iframe Hp
    ipureintro; exact fun h => nomatch h
  | true =>
  simp only [↓reduceIte] at Hkind
  cases chunked with
  | true =>
    simp only [↓reduceIte] at Hkind
    wp_auto
    by_cases Hversion : proto = go!"HTTP/1.1"
    case neg =>
      erw [decide_false_of Hversion]
      wp_auto
      iapply HΦ $$ %(go!"") %false %false
      iframe Hs
      iexists taken, buf
      iframe Hp
      ipureintro; exact fun h => nomatch h
    erw [decide_true_of Hversion]
    iunfold ownAnswerReader at Hp
    icases Hp with ⟨%t, %left, Hp, Ht, Hcap, Hcall⟩
    wp_auto
    wp_apply wp_answerReader_readChunks names c call number p taken buf $$ [Hp Ht Hcap Hcall]
      as %data %ok Hread
    · unfold ownAnswerReader
      iframe #
      iexists t, _
      iframe
    iapply HΦ $$ %data %true %ok
    iframe Hs
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hread with ⟨%taken', %buf', Hp⟩
      iexists taken', buf'
      iframe Hp
      ipureintro; exact fun h => nomatch h
    | true =>
      simp only [↓reduceIte]
      icases Hread with ⟨%bytes, %buf', %Hbody, Hp⟩
      iexists taken ++ bytes, buf'
      iframe Hp
      ipureintro; intro _
      obtain ⟨body, Hbody, rfl⟩ := Hbody
      refine ⟨bytes ++ buf', .chunked, by rw [List.append_assoc], ?_, readAnswerBody_chunked Hbody buf',
        fun _ => ⟨nofun, bytes, body, rfl, .chunked Hbody⟩⟩
      rw [show answerVersion proto = .http11 by rw [Hversion]; rfl]
      exact answerFraming_chunked Hnone Hkind
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at Hkind
  wp_auto
  wp_apply wp_lookup s fields go!"content-length" (DFrac.own 1) $$ [$Hs] as ⟨Hs, %Hfields⟩
  have Hlengths := values_length fields go!"content-length"
  have Hname : ascii "content-length" = go!"content-length" := by decide
  by_cases Hclose : Fields.values fields go!"content-length" = []
  · rw [Hclose, decide_true_of (P := W64 ((([] : List Bytes).length : Nat) : Int) = W64 0) rfl]
    wp_auto
    wp_apply wp_answerReader_readToEnd names c call number p taken buf $$ [$Hcalls $Hp]
      as %data %ok Hread
    iapply HΦ $$ %data %false %ok
    iframe Hs
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hread with ⟨%taken', %buf', Hp⟩
      iexists taken', buf'
      iframe Hp
      ipureintro; exact fun h => nomatch h
    | true =>
      simp only [↓reduceIte]
      iexists taken, data
      iframe Hread
      ipureintro; intro _
      exact ⟨data, .close, rfl, answerFraming_close Hnone Hkind (by rw [Hname]; exact Hclose), rfl,
        nofun⟩
  have Hpos := List.length_pos_iff.2 Hclose
  rw [decide_false_of (by word)]
  wp_auto
  wp_apply wp_parseLength digits _ Hdigits as %n %ok %Hn
  cases ok with
  | false =>
    wp_auto
    iapply HΦ $$ %(go!"") %false %false
    iframe Hs
    iexists taken, buf
    iframe Hp
    ipureintro; exact fun h => nomatch h
  | true =>
  simp only [↓reduceIte] at Hn
  wp_auto
  wp_apply wp_answerReader_wait names c call number p taken buf n $$ [$Hcalls $Hp]
    as %ok ⟨%buf', %Henough, Hp⟩
  cases ok with
  | false =>
    wp_auto
    iapply HΦ $$ %(go!"") %false %false
    iframe Hs
    iexists taken, buf'
    iframe Hp
    ipureintro; exact fun h => nomatch h
  | true =>
  replace Henough := Henough rfl
  obtain ⟨body, rest, rfl, Hbody⟩ : ∃ body rest, buf' = body ++ rest ∧ body.length = n.toNat :=
    ⟨buf'.take n.toNat, buf'.drop n.toNat, (List.take_append_drop _ _).symm, by simp; omega⟩
  iunfold ownAnswerReader at Hp
  icases Hp with ⟨%t, %left, Hp, Ht, Hcap, Hcall⟩
  icases ownSlice_len $$ Ht with %Hlen
  icases ownSliceCap_wf $$ Hcap with %Hwf
  rw [List.length_append] at Hlen
  wp_auto
  rw [ite_eq_left (by word)]
  wp_apply wp_string_before t body _ n (by word) $$ [$Ht] as Ht
  rw [ite_eq_left (by word)]
  wp_auto
  icases ownSlice_after t body rest n (by word) $$ [$Ht $Hcap] with ⟨Ht, Hcap⟩
  iapply HΦ $$ %body %true %true
  iframe Hs
  iexists taken ++ body, rest
  isplitl [Hp Ht Hcap Hcall]
  · unfold ownAnswerReader
    iexists _, left
    rw [List.append_assoc]
    iframe
  ipureintro; intro _
  refine ⟨body ++ rest, .length body.length, by rw [List.append_assoc], ?_, ?_,
    fun _ => ⟨nofun, body, _, rfl, .length⟩⟩
  · rw [Hbody, Hn.1]
    exact answerFraming_length Hnone Hkind (by rw [Hname]; exact Hclose)
  · simp [readAnswerBody]

theorem wp_answerReader_readAnswer (p : Loc) (method : GoString) (config : AskConfig)
    (connect : method ≠ ascii "CONNECT") :
    {{ callsInv (GF := GF) State names ∗ ownAnswerReader names c call number p [] [] }}
      (App (App (Val (p @!! go.GoType.PointerType answerReader.ty @!! go!"readAnswer")) (Val #method))
        (Val #config))
    {{ (answer : Loc) (open_ ok : Bool), RET (PairV (PairV #answer #open_) #ok);
        ∃ received : Bytes, onCall names c call number call.message received ∗
          ⌜open_ = true → ok = true ∧ LeavesOpen method received⌝ ∗
          if ok then ∃ v, ⌜Wandler.readAnswer method received = some v⌝ ∗ ownAnswer answer v
          else True }} := by
  wp_start as ⟨#Hcalls, Hp⟩
  iunfold ownAnswerReader at Hp
  icases Hp with ⟨%s, %left, Hp, Hs, Hcap, Hcall⟩
  wp_auto
  irename «in» => Hin
  irename method => Hmethod
  ihave HI : (∃ taken buf : Bytes, "Hin" ∷ in_ptr ↦ p ∗ "Hmethod" ∷ method_ptr ↦ method ∗
      "Hp" ∷ ownAnswerReader names c call number p taken buf ∗
      "%Hbefore" ∷ ⌜∀ rest, Wandler.readAnswer method (taken ++ rest) = Wandler.readAnswer method rest⌝ ∗
      "%Hinterim" ∷ ⌜InterimBefore method taken⌝ : IProp GF) $$ [Hin Hmethod Hp Hs Hcap Hcall]
  · iexists [], []
    unfold ownAnswerReader
    iframe Hin Hmethod
    isplitl
    · iexists s, _
      iframe
    · ipureintro; exact ⟨fun _ => rfl, InterimBefore.start⟩
  clear s left
  wp_for HI
  wp_apply wp_answerReader_readHead names c call number p taken buf $$ [$Hcalls $Hp]
    as %head %ok Hhead
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hhead with ⟨%taken', %buf', Hp⟩
    iunfold ownAnswerReader at Hp
    icases Hp with ⟨%s, %left, -, -, -, Hcall⟩
    wp_auto
    wp_for_post
    iapply HΦ $$ %_ %false %false
    iexists taken' ++ buf'
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe
    ipureintro; simp
  | true =>
  simp only [↓reduceIte]
  icases Hhead with ⟨%buf', %Hsplit, Hp⟩
  wp_auto
  wp_apply wp_parseAnswerHead as %proto %status %fs %ok Hparsed
  cases ok with
  | false =>
    iunfold ownAnswerReader at Hp
    icases Hp with ⟨%s, %left, -, -, -, Hcall⟩
    wp_auto
    wp_for_post
    iapply HΦ $$ %_ %false %false
    iexists _
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe
    ipureintro; simp
  | true =>
  simp only [↓reduceIte]
  icases Hparsed with ⟨%start, %fields, %Hparsed, Hfields⟩
  obtain ⟨Hlines, Hstatus⟩ := Hparsed
  have Hread : ∀ rest, Wandler.readAnswer method (taken ++ (head ++ crlf2) ++ rest) = _ := fun rest =>
    (congrArg _ (by simp only [List.append_assoc])).trans ((Hbefore _).trans
      (readAnswer_eq (method := method) (Hsplit rest) Hlines Hstatus))
  by_cases Hfinal : 100 ≤ status.toNat ∧ status.toNat ≤ 199
  · simp only [ite_eq_left Hfinal] at Hread
    wp_auto
    rw [decide_false_of (P := uint.Z status < uint.Z (W64 100)) (by word)]
    wp_auto
    rw [decide_false_of (P := uint.Z (W64 199) < uint.Z status) (by word)]
    wp_auto
    wp_for_post
    iframe
    iexists taken ++ (head ++ crlf2), buf'
    iframe
    ipureintro; exact ⟨Hread, Hinterim.interim Hsplit Hlines Hstatus Hfinal⟩
  simp only [ite_eq_right Hfinal] at Hread
  wp_auto
  wp_join (v := #true) at (if: _ then #true else _) with [status]
  · by_cases Hlow : status.toNat < 100
    · rw [decide_true_of (P := uint.Z status < uint.Z (W64 100)) (by word)]
      wp_auto
      iframe; ipureintro; rfl
    · rw [decide_false_of (P := uint.Z status < uint.Z (W64 100)) (by word)]
      wp_auto
      rw [decide_true_of (P := uint.Z (W64 199) < uint.Z status) (by word)]
      iframe; ipureintro; rfl
  wp_apply wp_answerReader_readBody names c call number p _ buf' method proto status fs fields config
    Hfinal $$ [$Hcalls $Hp $Hfields] as %body %ends %ok ⟨Hfields, %taken', %buf'', Hp, %Hbody⟩
  iunfold ownAnswerReader at Hp
  icases Hp with ⟨%s, %left, Hp, Hs, -, Hcall⟩
  icases ownSlice_len $$ Hs with %Hlen
  cases ok with
  | false =>
    wp_auto
    wp_for_post
    iapply HΦ $$ %_ %false %false
    iexists _
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe
    ipureintro; simp
  | true =>
  obtain ⟨after, framing, Hall, Hframing, Hbody, Hends⟩ := Hbody rfl
  wp_auto
  wp_join (Q := fun v => iprop(∃ open_ : Bool, ⌜v = #open_⌝ ∗ ⌜open_ = true → ends = true ∧ buf'' = [] ∧
        answerVersion proto = .http11 ∧ fields.all Wandler.Field.staysOpen = true⌝ ∗
      "Hfields" ∷ fs ↦* fields.map Wandler.Field.toGo ∗ "fields" ∷ fields_ptr ↦ fs))
    at (if: _ then _ else _) with [Hfields fields Hin Hp version]
  · cases ends with
    | false =>
      wp_auto
      iexists false
      iframe
      ipureintro; simp
    | true =>
    wp_auto
    by_cases Hempty : buf'' = []
    · subst Hempty
      rw [decide_true_of (by simp only [List.length_nil] at Hlen; word)]
      wp_auto
      wp_apply wp_staysOpen proto fs fields $$ [$Hfields] as %stays ⟨Hfields, %Hstays⟩
      iexists stays
      iframe
      ipureintro
      exact ⟨rfl, fun h => ⟨rfl, rfl, Hstays h⟩⟩
    · have := List.length_pos_iff.2 Hempty
      rw [decide_false_of (by word)]
      wp_auto
      iexists false
      iframe
      ipureintro; simp
  rename_i v
  iintro ⟨%open_, %Hv, %Hopen, H⟩
  subst Hv
  iNamed H
  wp_auto
  wp_apply wp_otherFields fs fields $$ Hfields as %others Hothers
  wp_for_post
  iapply HΦ $$ %(«$r0_ptr») %open_ %true
  iexists taken' ++ buf''
  simp only [↓reduceIte]
  iframe Hcall
  isplitr
  · ipureintro
    intro isOpen
    obtain ⟨rfl, rfl, Hversion, Hstays⟩ := Hopen isOpen
    obtain ⟨Hclose, bytes, tree, rfl, HisBody⟩ := Hends rfl
    rw [Hversion] at Hstatus Hframing
    rw [Hall, List.append_nil]
    exact ⟨trivial, Hinterim.leavesOpen connect Hsplit Hlines Hstatus Hfinal Hframing Hclose HisBody Hstays⟩
  iexists ⟨status.toNat, fields.filter (!·.isReserved), body⟩
  isplitr
  · ipureintro
    rw [Hall, Hread, Hframing, Option.bind_some, Hbody, Option.map_some]
  unfold ownAnswer
  iexists others
  rw [show W64 (status.toNat : Int) = status by word]
  iframe
  ipureintro; exact readVersionStatus_lt Hstatus

end github_com.iasakura.wandler

end proof

end Perennial
