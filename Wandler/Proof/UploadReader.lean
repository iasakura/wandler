/-
The methods of `requestReader` for a server that reads a body while it arrives (`upload.go`): `head`,
`part`, `passes` and `end`.

`inParts config p bs r got` is the reader after `head`: of the bytes `bs`, which start with the head of
the request `r`, `part` has returned the beginning `got` of the body.
-/
module

public import Wandler.Proof.Reader
public import Wandler.Http.UploadsRead

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

namespace github_com.iasakura.wandler

/-- The reader at `p` has the bytes `buf`. Its other fields are as they are while a body is read in
parts: nothing is in `rest` and in `body`. -/
def rawReader (config : Config) (p request : Loc) (buf : Bytes) (searched length : w64)
    (chunked : Bool) (left : w64) (ended : Bool) (size : w64) : IProp GF :=
  iprop(∃ s body : GoSlice,
    p ↦ readerWith config s [] searched request length chunked body left ended size ∗
    s ↦* buf ∗ ownSliceCap w8 s (DFrac.own 1) ∗ body ↦* ([] : Bytes) ∗
    ownSliceCap w8 body (DFrac.own 1))

/-- `config`, where a body may be as much shorter as `got` is long. -/
def Config.without (config : Config) (got : Bytes) : Config :=
  { config with MaxBody' := W64 ((config.words.body - got.length : Nat) : Int) }

omit [GooseSemantics] [GooseInterp] go_gctx in
theorem Config.without_body (config : Config) (got : Bytes) :
    (config.without got).words.body = config.words.body - got.length := by
  have := config.MaxBody'.isLt
  unfold Config.without Config.words
  dsimp only
  word

omit [GooseSemantics] [GooseInterp] go_gctx in
theorem Config.without_nil (config : Config) : config.without [] = config := by
  have := config.MaxBody'.isLt
  unfold Config.without Config.words
  dsimp only [List.length_nil]
  rw [show W64 ((config.MaxBody'.toNat - 0 : Nat) : Int) = config.MaxBody' by word]

/-- The reader at `p` reads a body of `n` bytes in parts, and has returned `got`. -/
def inLength (config : Config) (p request : Loc) (bs : Bytes) (r : Wandler.Request) (got : Bytes) :
    IProp GF :=
  iprop(∃ (buf : Bytes) (n : Nat) (left : w64) (ended : Bool) (size : w64),
    rawReader config p request buf (W64 0) (W64 ((n - got.length : Nat) : Int)) false left ended size ∗
    ⌜got.length ≤ n ∧ n ≤ config.words.body ∧
      HeadRead config.words bs r (.length n) (got ++ buf)⌝)

/-- The reader at `p` reads a chunked body in parts, and has returned `got`. -/
def inChunkParts (config : Config) (p request : Loc) (bs : Bytes) (r : Wandler.Request)
    (got : Bytes) : IProp GF :=
  iprop(∃ (searched left size : Nat) (ended : Bool) (buf : Bytes),
    atChunks (config.without got) p request searched ⟨ended, size, left, []⟩ buf ∗
    ⌜got.length ≤ config.words.body ∧ PartsRead config.words bs r ⟨ended, size, left, got⟩ buf⌝)

/-- The reader at `p` has the bytes `bs`. It has read the head at their start, which is that of `r`,
and `part` has returned `got` of the body. -/
def inParts (config : Config) (p request : Loc) (bs : Bytes) (r : Wandler.Request) (got : Bytes) :
    IProp GF :=
  iprop(inLength config p request bs r got ∨ inChunkParts config p request bs r got)

/-- The reader at `p` has read a request to its end, and `rest` follows. -/
def atEnd (config : Config) (p : Loc) (rest : Bytes) : IProp GF :=
  iprop(∃ (got : Bytes) (length : w64) (chunked : Bool) (left : w64) (ended : Bool) (size : w64),
    rawReader (config.without got) p null rest (W64 0) length chunked left ended size)

omit package_sem in
/-- The fields of a reader of chunks. -/
theorem atChunks_raw (config : Config) (p request : Loc) (searched left size : Nat) (ended : Bool)
    (buf : Bytes) :
    atChunks config p request searched ⟨ended, size, left, []⟩ buf ⊣⊢
      (∃ length, rawReader config p request buf (W64 (searched : Int)) length true (W64 (left : Int))
        ended (W64 (size : Int)) ∗
      ⌜LineSearched buf searched ∧ (size ≠ 0 → ended = false ∧ searched = 0) ∧
        left ≤ config.words.overhead ∧ size ≤ config.words.body⌝ : IProp GF) := by
  unfold atChunks rawReader
  constructor
  · iintro ⟨%s, %body, %length, Hp, Hs, Hcap, Hbody, Hbcap, %facts⟩
    iexists length
    isplitl
    · iexists s, body
      iframe
    · ipureintro; simpa using facts
  · iintro ⟨%length, ⟨%s, %body, Hp, Hs, Hcap, Hbody, Hbcap⟩, %facts⟩
    iexists s, body, length
    iframe
    ipureintro; simpa using facts

omit package_sem in
/-- What is known of the request while its body is read. -/
theorem inParts_head (config : Config) (p request : Loc) (bs : Bytes) (r : Wandler.Request)
    (got : Bytes) :
    (inParts config p request bs r got : IProp GF) ⊢
      ⌜∃ kind rest, HeadRead config.words bs r kind rest⌝ := by
  unfold inParts inLength inChunkParts
  iintro (⟨%buf, %n, %left, %ended, %size, -, %facts⟩ |
    ⟨%searched, %left, %size, %ended, %buf, -, %facts⟩)
  · ipureintro; exact ⟨_, _, facts.2.2⟩
  · ipureintro; exact ⟨_, _, facts.2.2.choose_spec.1⟩

omit package_sem in
/-- A `uint64` can count the bytes that `part` has returned. -/
theorem inParts_length (config : Config) (p request : Loc) (bs : Bytes) (r : Wandler.Request)
    (got : Bytes) :
    (inParts config p request bs r got : IProp GF) ⊢ ⌜got.length < 2 ^ 64⌝ := by
  have max : config.words.body < 2 ^ 64 := config.MaxBody'.isLt
  unfold inParts inLength inChunkParts
  iintro (⟨%buf, %n, %left, %ended, %size, -, %facts⟩ |
    ⟨%searched, %left, %size, %ended, %buf, -, %facts⟩)
  · ipureintro; have := facts.1; have := facts.2.1; omega
  · ipureintro; have := facts.1; omega

omit package_sem in
/-- What `part` has returned is the beginning of what has arrived, as the history shows it. -/
theorem inParts_arriving (config : Config) (p request : Loc) (bs : Bytes) (r : Wandler.Request)
    (got : Bytes) (more : Wandler.parseRequest config.words bs = .more) :
    (inParts config p request bs r got : IProp GF) ⊢
      ⌜∃ now, arriving config.words bs = some now ∧ { r with body := got }.Begins now⌝ := by
  unfold inParts inLength inChunkParts
  iintro (⟨%buf, %n, %left, %ended, %size, -, %facts⟩ |
    ⟨%searched, %left, %size, %ended, %buf, -, %facts⟩)
  · ipureintro
    refine facts.2.2.arriving more ?_
    show got <+: (got ++ buf).take n
    rw [List.take_append, List.take_of_length_le facts.1]
    exact List.prefix_append _ _
  · ipureintro; exact facts.2.arriving more

/-! ## Moving bytes -/

/-- `cut` takes `before` out of the buffer. -/
theorem wp_requestReader_cut (config : Config) (p request : Loc) (before after : Bytes)
    (searched length left size n : w64) (chunked ended : Bool)
    (hn : uint.nat n = before.length) :
    {{ (rawReader config p request (before ++ after) searched length chunked left ended size :
        IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"cut")) (Val #n))
    {{ RET #(before : GoString);
        rawReader config p request after searched length chunked left ended size }} := by
  wp_start as Hp
  unfold rawReader
  icases Hp with ⟨%s, %body, Hp, Hs, Hcap, Hbody, Hbcap⟩
  icases ownSlice_len $$ Hs with %Hlen
  icases ownSliceCap_wf $$ Hcap with %Hwf
  rw [List.length_append] at Hlen
  wp_auto
  rw [ite_eq_left (by word)]
  wp_apply wp_string_before s before after n (by word) $$ [$Hs] as Hs
  rw [ite_eq_left (by word)]
  wp_auto
  icases ownSlice_after s before after n (by word) $$ [$Hs $Hcap] with ⟨Hs, Hcap⟩
  iapply HΦ
  iexists _, body
  iframe

/-- What arrives goes to the buffer. -/
theorem wp_requestReader_add_raw (config : Config) (p : Loc) (buf : Bytes) (data : GoString)
    (searched length left size : w64) (chunked ended : Bool) :
    {{ (rawReader config p null buf searched length chunked left ended size : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"add")) (Val #data))
    {{ RET #();
        rawReader config p null (buf ++ data) searched length chunked left ended size }} := by
  wp_start as Hp
  unfold rawReader
  icases Hp with ⟨%s, %body, Hp, Hs, Hcap, Hbody, Hbcap⟩
  wp_auto
  wp_apply wp_missing $$ Hp as %m ⟨Hp, %Hm⟩
  obtain rfl : m = W64 0 := Classical.byContradiction fun h => (Hm h).1 rfl
  rw [decide_true_of rfl]
  wp_auto
  wp_apply wp_string_to_bytes as %none ⟨Hnone, -⟩
  wp_apply wp_slice_append $$ [$Hs $Hcap $Hnone] as %s0 ⟨Hs, Hcap, -⟩
  rw [List.append_nil]
  wp_apply wp_string_to_bytes as %bytes ⟨Hbytes, -⟩
  wp_apply wp_slice_append $$ [$Hs $Hcap $Hbytes] as %s' ⟨Hs, Hcap, -⟩
  iapply HΦ
  iexists s', body
  iframe

theorem wp_requestReader_add_parts (config : Config) (p : Loc) (bs : Bytes) (r : Wandler.Request)
    (got : Bytes) (data : GoString) :
    {{ (inParts config p null bs r got : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"add")) (Val #data))
    {{ RET #(); inParts config p null (bs ++ data) r got }} := by
  iintro %Φ Hp HΦ
  unfold inParts
  icases Hp with (Hp | Hp)
  · unfold inLength
    icases Hp with ⟨%buf, %n, %left, %ended, %size, Hp, ⟨%Hgot, %Hn, %Hread⟩⟩
    wp_apply wp_requestReader_add_raw $$ Hp as Hp
    iapply HΦ
    ileft
    iexists buf ++ data, n, left, ended, size
    iframe Hp
    ipureintro; exact ⟨Hgot, Hn, by rw [← List.append_assoc]; exact Hread.append data⟩
  · unfold inChunkParts
    icases Hp with ⟨%searched, %left, %size, %ended, %buf, Hp, ⟨%Hgot, %Hread⟩⟩
    icases (atChunks_raw _ _ _ _ _ _ _ _).1 $$ Hp with ⟨%length, Hp, ⟨%Hsearched, %Hc⟩⟩
    wp_apply wp_requestReader_add_raw $$ Hp as Hp
    iapply HΦ
    iright
    iexists searched, left, size, ended, buf ++ data
    isplitl
    · iapply (atChunks_raw _ _ _ _ _ _ _ _).2
      iexists length
      iframe Hp
      ipureintro; exact ⟨Hsearched.append data, Hc⟩
    · ipureintro; exact ⟨Hgot, Hread.append data⟩

/-- `passes` says that `data` is the next part of the body, and the reader does not have to keep it. Otherwise
it changes nothing. -/
theorem wp_requestReader_passes (config : Config) (p : Loc) (bs : Bytes) (r : Wandler.Request)
    (got : Bytes) (data : GoString) :
    {{ (inParts config p null bs r got : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"passes")) (Val #data))
    {{ (passes : Bool), RET #passes;
        if passes then ⌜data ≠ []⌝ ∗ inParts config p null (bs ++ data) r (got ++ data)
          else inParts config p null bs r got }} := by
  wp_start as Hp
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hdata
  unfold inParts
  icases Hp with (Hp | Hp)
  · iunfold inLength at Hp
    icases Hp with ⟨%buf, %n, %left, %ended, %size, Hp, ⟨%Hgot, %Hn, %Hread⟩⟩
    iunfold rawReader at Hp
    icases Hp with ⟨%s, %body, Hp, Hs, Hcap, Hbody, Hbcap⟩
    icases ownSlice_len $$ Hs with %Hlen
    have Hn' : n < 2 ^ 64 := Nat.lt_of_le_of_lt Hn config.MaxBody'.isLt
    have keep : HeadRead config.words bs r (.length n) (got ++ buf) := Hread
    wp_auto
    by_cases Hnone : data = []
    · rw [decide_true_of (by subst Hnone; rfl)]
      wp_auto
      iapply HΦ $$ %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      ileft
      unfold inLength rawReader
      iexists buf, n, left, ended, size
      isplitl
      · iexists s, body; iframe
      · ipureintro; exact ⟨Hgot, Hn, keep⟩
    have some : data.length ≠ 0 := by simpa using Hnone
    rw [decide_false_of (by word)]
    wp_auto
    by_cases Hbuf : buf = []
    case neg =>
      have : buf.length ≠ 0 := by simpa using Hbuf
      rw [decide_false_of (by word)]
      wp_auto
      iapply HΦ $$ %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      ileft
      unfold inLength rawReader
      iexists buf, n, left, ended, size
      isplitl
      · iexists s, body; iframe
      · ipureintro; exact ⟨Hgot, Hn, keep⟩
    subst Hbuf
    rw [decide_true_of (by simp only [List.length_nil] at Hlen; word)]
    wp_auto
    by_cases Hlong : n - got.length < data.length
    · rw [decide_true_of (by word)]
      wp_auto
      iapply HΦ $$ %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      ileft
      unfold inLength rawReader
      iexists [], n, left, ended, size
      isplitl
      · iexists s, body; iframe
      · ipureintro; exact ⟨Hgot, Hn, keep⟩
    rw [decide_false_of (by word)]
    wp_auto
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    isplitr
    · ipureintro; exact Hnone
    ileft
    unfold inLength rawReader
    iexists [], n, left, ended, size
    isplitl
    · iexists s, body
      rw [show W64 ((n - got.length : Nat) : Int) - W64 (data.length : Int) =
        W64 ((n - (got ++ data).length : Nat) : Int) by rw [List.length_append]; word]
      iframe
    · ipureintro
      refine ⟨by rw [List.length_append]; omega, Hn, ?_⟩
      have := keep.append data
      rw [List.append_nil] at this ⊢
      exact this
  · iunfold inChunkParts at Hp
    icases Hp with ⟨%searched, %left, %size, %ended, %buf, Hp, %facts⟩
    icases (atChunks_raw _ _ _ _ _ _ _ _).1 $$ Hp with ⟨%length, Hp, %Hc⟩
    iunfold rawReader at Hp
    icases Hp with ⟨%s, %body, Hp, Hs, Hcap, Hbody, Hbcap⟩
    wp_auto
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iright
    unfold inChunkParts
    iexists searched, left, size, ended, buf
    isplitl
    · iapply (atChunks_raw _ _ _ _ _ _ _ _).2
      iexists length
      unfold rawReader
      isplitl
      · iexists s, body; iframe
      · ipureintro; exact Hc
    · ipureintro; exact facts

/-- `wp_requestReader_readHead`, with what it does not say: all that follows the head is in the
buffer. -/
theorem wp_requestReader_readHead_parts (config : Config) (p : Loc) (bs : Bytes) :
    {{ (beforeHead config p bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"readHead")) (Val #()))
    {{ (verdict : w64), RET #verdict;
        (⌜verdict = W64 0 ∧ Wandler.parseRequest config.words bs = .more⌝ ∗
          beforeHead config p bs) ∨
        (∃ why, ⌜verdict = refusedWith why ∧ Wandler.parseRequest config.words bs = .bad why⌝) ∨
        (∃ request r, ⌜verdict = W64 2⌝ ∗ ownRequest request r ∗ inParts config p request bs r []) }} := by
  wp_start as Hp
  iunfold beforeHead at Hp
  icases Hp with ⟨%s, %searched, %length, %chunked, %left, %ended, %size, Hp, Hs, Hcap, %Hsearched⟩
  icases ownSlice_len $$ Hs with %Hlen
  unfold malformed bodyTooLong headTooLong needMore complete
  wp_auto
  wp_apply wp_headEnd s bs searched Hsearched $$ [$Hs] as %i %found ⟨Hs, %Hfound⟩
  cases found with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at Hfound
    have Hparse := parseRequest_none (limits := config.words) Hfound
    wp_auto
    by_cases Hlong : config.words.head < bs.length
    · rw [ite_eq_left Hlong] at Hparse
      rw [decide_true_of (by unfold Config.words at Hlong; word)]
      wp_auto
      iapply HΦ
      iright; ileft
      iexists .headTooLong
      ipureintro; exact ⟨rfl, Hparse⟩
    rw [ite_eq_right Hlong] at Hparse
    rw [decide_false_of (by unfold Config.words at Hlong; word)]
    wp_auto
    by_cases Hshort : 3 < bs.length
    · rw [decide_true_of (by word)]
      wp_auto
      iapply HΦ
      ileft
      isplitr
      · ipureintro; exact ⟨rfl, Hparse⟩
      unfold beforeHead
      iexists s, bs.length - 3, length, chunked, left, ended, size
      rw [show s.len - W64 3 = W64 ((bs.length - 3 : Nat) : Int) by word]
      iframe
      ipureintro; exact searched_all Hfound
    · rw [decide_false_of (by word)]
      wp_auto
      iapply HΦ
      ileft
      isplitr
      · ipureintro; exact ⟨rfl, Hparse⟩
      unfold beforeHead
      iexists s, searched, length, chunked, left, ended, size
      iframe
      ipureintro; exact Hsearched
  | true =>
  simp only [↓reduceIte] at Hfound
  obtain ⟨head, rest, Hsplit, rfl, Hbs⟩ := Hfound
  have Hbslen := congrArg List.length Hbs
  simp only [List.length_append, show crlf2.length = 4 from rfl] at Hbslen
  icases ownSliceCap_wf $$ Hcap with %Hwf
  wp_auto
  by_cases Hlong : config.words.head < head.length + 4
  · rw [decide_true_of (by unfold Config.words at Hlong; word)]
    wp_auto
    iapply HΦ
    iright; ileft
    iexists .headTooLong
    ipureintro; exact ⟨rfl, parseRequest_headTooLong Hsplit Hlong⟩
  rw [decide_false_of (by unfold Config.words at Hlong; word)]
  wp_auto
  rw [ite_eq_left (by word), Hbs]
  wp_apply wp_string_before s head _ (W64 (head.length : Int)) (by word) $$ [$Hs] as Hs
  wp_apply wp_parseHead as %request %digits %chunked' %ok Hr
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hr with %Hread
    wp_auto
    iapply HΦ
    iright; ileft
    iexists .malformed
    ipureintro; exact ⟨rfl, Hbs ▸ parseRequest_badHead Hsplit Hlong Hread⟩
  | true =>
  simp only [↓reduceIte]
  icases Hr with ⟨%r, ⟨%Hdigits, %Hnone, %Hread⟩, Hr⟩
  wp_auto
  wp_apply wp_parseLength digits _ Hdigits as %n %ok %Hlength
  have Hhead : HeadRead config.words bs r
      (if chunked' = true then .chunked else .length (digitsFrom 0 digits)) rest :=
    ⟨head, Hsplit, by omega, Hread⟩
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at Hlength
    cases chunked' with
    | true => rw [Hnone rfl] at Hlength; exact absurd Hlength (Nat.not_lt_zero _)
    | false =>
    wp_auto
    iapply HΦ
    iright; ileft
    iexists .bodyTooLong
    ipureintro; exact ⟨rfl, Hbs ▸ Hhead.parse_tooLong Hlength⟩
  | true =>
  simp only [↓reduceIte] at Hlength
  obtain ⟨Hvalue, Hmax⟩ := Hlength
  obtain rfl : n = W64 ((digitsFrom 0 digits : Nat) : Int) := by rw [← Hvalue]; word
  rw [show bs = head ++ crlf2 ++ rest by rw [Hbs, List.append_assoc]] at Hhead
  wp_auto
  rw [ite_eq_left (by word)]
  wp_auto
  icases ownRequest_not_null $$ Hr with %Hnull
  rw [← List.append_assoc]
  icases ownSlice_after s (head ++ crlf2) rest (W64 (head.length : Int) + W64 4)
    (by simp only [List.length_append, show crlf2.length = 4 from rfl]; word) $$ [$Hs $Hcap]
    with ⟨Hs, Hcap⟩
  iapply HΦ
  iright; iright
  iexists request, r
  iframe Hr
  isplitr
  · ipureintro; rfl
  unfold inParts
  cases chunked' with
  | false =>
    ileft
    unfold inLength rawReader
    iexists rest, digitsFrom 0 digits, _, _, _
    isplitl
    · iexists _, slice.nil
      iframe
      isplitl []
      · iapply ownSlice_nil
      · iapply ownSliceCap_nil
    · ipureintro; exact ⟨Nat.zero_le _, Hmax, Hhead⟩
  | true =>
    iright
    unfold inChunkParts
    rw [config.without_nil]
    iexists 0, config.words.overhead, 0, false, rest
    isplitl
    · iapply (atChunks_raw _ _ _ _ _ _ _ _).2
      iexists _
      unfold rawReader
      isplitl
      · iexists _, slice.nil
        rw [show W64 ((config.words.overhead : Nat) : Int) = config.MaxOverhead' by
          unfold Config.words; dsimp only; word]
        iframe
        isplitl []
        · iapply ownSlice_nil
        · iapply ownSliceCap_nil
      · ipureintro
        exact ⟨lineSearched_zero _, fun h => absurd rfl h, Nat.le_refl _, Nat.zero_le _⟩
    · ipureintro; exact ⟨Nat.zero_le _, Hhead.partsRead⟩

/-- `head` reads the head of the next request, and hands the request out. -/
theorem wp_requestReader_head (config : Config) (p : Loc) (bs : Bytes) :
    {{ (beforeHead config p bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"head")) (Val #()))
    {{ (verdict : w64) (request : Loc), RET (PairV #verdict #request);
        (⌜verdict = W64 0 ∧ Wandler.parseRequest config.words bs = .more⌝ ∗
          beforeHead config p bs) ∨
        (∃ why, ⌜verdict = refusedWith why ∧ Wandler.parseRequest config.words bs = .bad why⌝) ∨
        (∃ r, ⌜verdict = W64 2⌝ ∗ ownRequest request r ∗ inParts config p null bs r []) }} := by
  wp_start as Hp
  wp_auto
  wp_apply wp_requestReader_readHead_parts $$ Hp as %verdict Hhead
  unfold complete
  icases Hhead with (⟨⟨%Hverdict, %Hparse⟩, Hp⟩ | ⟨%why, %Hverdict, %Hparse⟩ |
    ⟨%request, %r, %Hverdict, Hr, Hp⟩)
  · subst Hverdict
    wp_auto
    iapply HΦ
    ileft
    iframe Hp
    ipureintro; exact ⟨rfl, Hparse⟩
  · subst Hverdict
    rw [decide_false_of (refusedWith_ne_complete why)]
    wp_auto
    iapply HΦ
    iright; ileft
    iexists why
    ipureintro; exact ⟨rfl, Hparse⟩
  · subst Hverdict
    unfold inParts
    icases Hp with (Hp | Hp)
    · unfold inLength rawReader
      icases Hp with ⟨%buf, %n, %left, %ended, %size, ⟨%s, %body, Hp, Hrest⟩, %facts⟩
      wp_auto
      iapply HΦ
      iright; iright
      iexists r
      iframe Hr
      isplitr
      · ipureintro; rfl
      ileft
      iexists buf, n, left, ended, size
      isplitl
      · iexists s, body; iframe
      · ipureintro; exact facts
    · unfold inChunkParts
      icases Hp with ⟨%searched, %left, %size, %ended, %buf, Hp, %facts⟩
      icases (atChunks_raw _ _ _ _ _ _ _ _).1 $$ Hp with ⟨%length, Hp, %Hc⟩
      unfold rawReader
      icases Hp with ⟨%s, %body, Hp, Hrest⟩
      wp_auto
      iapply HΦ
      iright; iright
      iexists r
      iframe Hr
      isplitr
      · ipureintro; rfl
      iright
      iexists searched, left, size, ended, buf
      isplitl
      · iapply (atChunks_raw _ _ _ _ _ _ _ _).2
        iexists length
        unfold rawReader
        isplitl
        · iexists s, body; iframe
        · ipureintro; exact Hc
      · ipureintro; exact facts

/-! ## Chunks -/

/-- `wp_requestReader_readSize`, with what it does not say: what the line was. -/
theorem wp_requestReader_readSize_parts (config : Config) (p request : Loc) (searched left : Nat)
    (buf : Bytes) :
    {{ (atChunks config p request searched ⟨false, 0, left, []⟩ buf : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"readSize")) (Val #()))
    {{ (verdict : w64), RET #verdict;
        (⌜verdict = W64 0 ∧ Wandler.readLine left buf = .more⌝ ∗
          ∃ searched, atChunks config p request searched ⟨false, 0, left, []⟩ buf) ∨
        (∃ why, ⌜verdict = refusedWith why ∧ ∀ (maxBody : Nat) (data : Bytes),
          data.length ≤ maxBody → maxBody - data.length = config.words.body →
            Wandler.readChunks maxBody left data buf = .bad why⌝) ∨
        (∃ (line rest : Bytes) (size : Nat), ⌜verdict = W64 2 ∧
            Wandler.readLine left buf = .done line rest ∧ readChunkSize line = some size ∧
            size ≤ config.words.body⌝ ∗
          atChunks config p request 0
            ⟨decide (size = 0), size, left - (line.length + 2), []⟩ rest) }} := by
  wp_start as Hp
  unfold malformed bodyTooLong complete
  wp_auto
  wp_apply wp_requestReader_readLine _ _ _ _ _ _ rfl $$ Hp as %verdict %line Hline
  cases Hl : Wandler.readLine left buf with
  | more =>
    dsimp only
    icases Hline with ⟨%Hverdict, Hp⟩
    subst Hverdict
    wp_auto
    iapply HΦ
    ileft
    iframe Hp
    ipureintro; exact ⟨rfl, rfl⟩
  | bad why =>
    dsimp only
    icases Hline with %Hverdict
    subst Hverdict
    rw [decide_false_of (refusedWith_ne_complete why)]
    wp_auto
    iapply HΦ
    iright; ileft
    iexists why
    ipureintro; exact ⟨rfl, fun _ _ _ _ => by rw [readChunks_eq, Hl]⟩
  | done line' rest =>
  dsimp only
  icases Hline with ⟨⟨%Hverdict, %Hsame⟩, Hp⟩
  subst Hverdict Hsame
  wp_auto
  wp_apply wp_chunkSize as %digits %ok %Hsize
  cases ok with
  | false =>
    have Hsize : readChunkSize line = none := Hsize
    wp_auto
    iapply HΦ
    iright; ileft
    iexists .malformed
    ipureintro; exact ⟨rfl, fun _ _ _ _ => by rw [readChunks_eq, Hl]; simp only [Hsize]⟩
  | true =>
  obtain ⟨Hdigits, Hsize⟩ : digits.all Byte.isHex = true ∧
    readChunkSize line = some (hexadecimal digits) := Hsize
  dsimp only [ChunkState.afterLine]
  icases (atChunks_raw _ _ _ _ _ _ _ _).1 $$ Hp with ⟨%length, Hp, ⟨%Hsearched, %Hzero, %Hleft, -⟩⟩
  unfold rawReader
  icases Hp with ⟨%s, %body, Hp, Hs, Hcap, Hbody, Hbcap⟩
  icases ownSlice_len $$ Hbody with %Hblen
  wp_auto
  have Hbodylt := config.MaxBody'.isLt
  have Hroom : (config.MaxBody' - body.len).toNat = config.words.body := by
    unfold Config.words; dsimp only; simp only [List.length_nil] at Hblen; word
  wp_apply wp_parseSize digits _ Hdigits as %n %ok %Hn
  rw [Hroom] at Hn
  cases ok with
  | false =>
    have Hbig : config.words.body < hexadecimal digits := Hn
    wp_auto
    iapply HΦ
    iright; ileft
    iexists .bodyTooLong
    ipureintro
    refine ⟨rfl, fun maxBody data short room => ?_⟩
    rw [readChunks_eq, Hl]
    simp only [Hsize]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  | true =>
  obtain ⟨Hvalue, Hbound⟩ : n.toNat = hexadecimal digits ∧
    hexadecimal digits ≤ config.words.body := Hn
  generalize hexadecimal digits = size at *
  obtain rfl : n = W64 (size : Int) := by rw [← Hvalue]; word
  have Hbound' : size ≤ config.MaxBody'.toNat := Hbound
  wp_auto
  iapply HΦ
  iright; iright
  iexists line, rest, size
  isplitr
  · ipureintro; exact ⟨rfl, rfl, Hsize, Hbound⟩
  iapply (atChunks_raw _ _ _ _ _ _ _ _).2
  iexists length
  unfold rawReader
  isplitl
  · iexists s, body
    rw [show decide (W64 (size : Int) = W64 0) = decide (size = 0) from
      decide_eq_decide.2 (by constructor <;> intro h <;> word)]
    iframe
  · ipureintro; exact ⟨Hsearched, fun h => ⟨decide_false_of h, rfl⟩, Hleft, Hbound⟩

/-- `part` for the data of a chunk. The bodies that are still allowed get shorter by the length of
the part. -/
theorem wp_requestReader_dataPart (config : Config) (p : Loc) (bs : Bytes) (r : Wandler.Request)
    (got : Bytes) (searched left size : Nat) (buf : Bytes) (hsize : size ≠ 0)
    (hgot : got.length ≤ config.words.body)
    (hread : PartsRead config.words bs r ⟨false, size, left, got⟩ buf) :
    {{ (atChunks (config.without got) p null searched ⟨false, size, left, []⟩ buf : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"dataPart")) (Val #()))
    {{ (verdict : w64) (part : GoString), RET (PairV #verdict #part);
        (⌜verdict = W64 0 ∧ part ≠ []⌝ ∗ inChunkParts config p null bs r (got ++ part)) ∨
        (⌜verdict = W64 0 ∧ part = [] ∧ Wandler.parseRequest config.words bs = .more⌝ ∗
          inChunkParts config p null bs r got) ∨
        (∃ why, ⌜verdict = refusedWith why ∧ part = [] ∧
          Wandler.parseRequest config.words bs = .bad why⌝) }} := by
  wp_start as Hp
  have Hparse := hread.1.parse
  have Hread : ChunkState.read config.words.body ⟨false, size, left, got⟩ buf =
      readData config.words.body size left got buf := by
    simp only [ChunkState.read, Bool.false_eq_true, ↓reduceIte, hsize]
  rw [Hread] at Hparse
  clear Hread
  unfold readData at Hparse
  unfold malformed bodyTooLong needMore
  icases (atChunks_raw _ _ _ _ _ _ _ _).1 $$ Hp with ⟨%length, Hp, ⟨%Hsearched, %Hzero, %Hleft, %Hdata⟩⟩
  obtain rfl : searched = 0 := (Hzero hsize).2
  unfold rawReader
  icases Hp with ⟨%s, %body, Hp, Hs, Hcap, Hbody, Hbcap⟩
  icases ownSlice_len $$ Hs with %Hlen
  icases ownSliceCap_wf $$ Hcap with %Hwf
  have Hlimit := config.without_body got
  have Hsum : got.length + size ≤ config.words.body := by rw [Hlimit] at Hdata; omega
  have Hmax : config.words.body < 2 ^ 64 := config.MaxBody'.isLt
  have Hleft' : left < 2 ^ 64 := Nat.lt_of_le_of_lt Hleft config.MaxOverhead'.isLt
  have Hless (part : Bytes) (h : got.length + part.length ≤ config.words.body) :
      W64 ((config.words.body - got.length : Nat) : Int) - W64 (part.length : Int) =
        W64 ((config.words.body - (got ++ part).length : Nat) : Int) := by
    rw [List.length_append]; word
  unfold Config.without
  generalize W64 ((config.words.body - got.length : Nat) : Int) = limit at Hless ⊢
  wp_auto
  wp_join (v := #(decide (buf.length < size + 2))) at (if: _ then #true else _) with [n Hp «in»]
  · by_cases Hless : buf.length < size
    · rw [decide_true_of (by word)]
      wp_auto
      iframe; ipureintro; exact congrArg _ (decide_true_of (by omega)).symm
    · rw [decide_false_of (by word)]
      wp_auto
      iframe; ipureintro
      exact congrArg _ (decide_eq_decide.2 (by constructor <;> intro h <;> word))
  by_cases Hshort : buf.length < size + 2
  · -- the chunk is not complete
    rw [ite_eq_left Hshort] at Hparse
    rw [decide_true_of Hshort]
    wp_auto
    wp_join iprop("n" ∷ n_ptr ↦ W64 ((min buf.length (size - 1) : Nat) : Int) ∗
        "in" ∷ in_ptr ↦ p ∗
        "Hp" ∷ p ↦ readerWith { config with MaxBody' := limit } s [] (W64 0) null length true body
          (W64 (left : Int)) false (W64 (size : Int)))
      with [n «in» Hp] as ⟨n, «in», Hp⟩
    · rw [show W64 (size : Int) - W64 1 = W64 ((min buf.length (size - 1) : Nat) : Int) by word]
      iframe
    · rw [show s.len = W64 ((min buf.length (size - 1) : Nat) : Int) by word]
      iframe
    generalize Hk : min buf.length (size - 1) = k
    have Hkb : k ≤ buf.length := by omega
    have Hks : k < size := by omega
    have Hklen : (buf.take k).length = k := by rw [List.length_take]; omega
    generalize Hpart : buf.take k = part at Hklen
    generalize Hafter : buf.drop k = after
    obtain rfl : part ++ after = buf := by rw [← Hpart, ← Hafter, List.take_append_drop]
    clear Hpart Hafter
    subst Hklen
    rw [Hless part (by omega), show W64 (size : Int) - W64 (part.length : Int) =
      W64 ((size - part.length : Nat) : Int) by word]
    ihave Hp : (rawReader (config.without (got ++ part)) p null (part ++ after) (W64 0) length true
        (W64 (left : Int)) false (W64 ((size - part.length : Nat) : Int)) : IProp GF)
        $$ [Hp Hs Hcap Hbody Hbcap]
    · unfold rawReader
      iexists s, body
      iframe
    wp_apply wp_requestReader_cut _ _ _ _ _ _ _ _ _ _ _ _ (by word) $$ Hp as Hp
    iapply HΦ
    ihave Hp : iprop(inChunkParts config p null bs r (got ++ part)) $$ [Hp]
    · unfold inChunkParts
      iexists 0, left, size - part.length, false, after
      isplitl
      · iapply (atChunks_raw _ _ _ _ _ _ _ _).2
        iexists length
        iframe Hp
        ipureintro
        refine ⟨lineSearched_zero _, fun _ => ⟨rfl, rfl⟩, Hleft, ?_⟩
        rw [config.without_body, List.length_append]; omega
      · ipureintro
        exact ⟨by rw [List.length_append]; omega, hread.next (ChunkState.goes_part Hks)⟩
    by_cases Hnone : part = []
    · subst Hnone
      rw [List.append_nil]
      iright; ileft
      iframe Hp
      ipureintro; exact ⟨rfl, rfl, Hparse⟩
    · ileft
      iframe Hp
      ipureintro; exact ⟨rfl, Hnone⟩
  rw [ite_eq_right Hshort] at Hparse
  rw [decide_false_of Hshort]
  wp_auto
  obtain ⟨chunk, b, b', after, rfl, rfl⟩ := chunk_split (Nat.le_of_not_lt Hshort)
  simp only [List.length_append, List.length_cons] at Hlen
  rw [show ((chunk ++ b :: b' :: after).drop chunk.length).take 2 = [b, b'] by simp] at Hparse
  have Hat (k : Nat) :
      (chunk ++ b :: b' :: after)[chunk.length + k]? = (b :: b' :: after)[k]? := by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index s _ _ _ b (by word) $$ [$Hs] as Hs
  · ipureintro
    rw [show (sint.Z (W64 (chunk.length : Int))).toNat = chunk.length + 0 by word, Hat]; rfl
  by_cases Hb : b = W8 13
  case neg =>
    rw [decide_false_of Hb]
    wp_auto
    iapply HΦ
    iright; iright
    iexists .malformed
    ipureintro
    exact ⟨rfl, rfl, Hparse.trans (congrArg _ (ite_eq_right fun h => Hb (List.cons.inj h).1))⟩
  rw [decide_true_of Hb]
  wp_auto
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index s _ _ _ b' (by word) $$ [$Hs] as Hs
  · ipureintro
    rw [show (sint.Z (W64 (chunk.length : Int) + W64 1)).toNat = chunk.length + 1 by word, Hat]
    rfl
  by_cases Hb' : b' = W8 10
  case neg =>
    rw [decide_false_of Hb']
    wp_auto
    iapply HΦ
    iright; iright
    iexists .malformed
    ipureintro
    exact ⟨rfl, rfl, Hparse.trans
      (congrArg _ (ite_eq_right fun h => Hb' (List.cons.inj (List.cons.inj h).2).1))⟩
  rw [decide_true_of Hb']
  wp_auto
  subst Hb Hb'
  rw [ite_eq_left (show [W8 13, W8 10] = crlf from rfl)] at Hparse
  by_cases Hover : left < 2
  · rw [decide_true_of (by word)]
    wp_auto
    iapply HΦ
    iright; iright
    iexists .bodyTooLong
    ipureintro
    refine ⟨rfl, rfl, Hparse.trans ?_⟩
    rw [show left - 2 = 0 by omega, readChunks_eq, readLine_zero]
    rfl
  rw [decide_false_of (by word)]
  wp_auto
  rw [ite_eq_left (by word)]
  wp_apply wp_string_before s chunk _ (W64 (chunk.length : Int)) (by word) $$ [$Hs] as Hs
  rw [ite_eq_left (by word)]
  wp_auto
  rw [show chunk ++ W8 13 :: W8 10 :: after = (chunk ++ crlf) ++ after by
    rw [List.append_assoc]; rfl]
  icases ownSlice_after s (chunk ++ crlf) after (W64 (chunk.length : Int) + W64 2)
    (by rw [List.length_append, show crlf.length = 2 from rfl]; word) $$ [$Hs $Hcap]
    with ⟨Hs, Hcap⟩
  iapply HΦ
  ileft
  isplitr
  · ipureintro; exact ⟨rfl, fun h => hsize (by rw [h]; rfl)⟩
  unfold inChunkParts
  iexists 0, left - 2, 0, false, after
  isplitl
  · iapply (atChunks_raw _ _ _ _ _ _ _ _).2
    iexists length
    unfold rawReader
    isplitl
    · iexists _, body
      rw [Hless chunk (by omega),
        show W64 (left : Int) - W64 2 = W64 ((left - 2 : Nat) : Int) by word]
      unfold Config.without
      iframe
    · ipureintro
      exact ⟨lineSearched_zero _, fun h => absurd rfl h, Nat.le_trans (Nat.sub_le _ _) Hleft,
        Nat.zero_le _⟩
  · ipureintro
    exact ⟨by rw [List.length_append]; omega, hread.next (ChunkState.goes_data hsize)⟩

/-- `readTrailers` reads the lines after the last chunk. They are no data, so the verdict is the same for
any. -/
theorem wp_requestReader_readTrailers (config : Config) (p request : Loc) (searched left : Nat)
    (buf : Bytes) :
    {{ (atChunks config p request searched ⟨true, 0, left, []⟩ buf : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"readTrailers")) (Val #()))
    {{ (verdict : w64), RET #verdict;
        (∃ (searched left' : Nat) (buf' : Bytes), ⌜verdict = W64 0 ∧ ∀ data : Bytes,
            (∀ x : Bytes, Wandler.readTrailers left data (buf ++ x) =
              Wandler.readTrailers left' data (buf' ++ x)) ∧
            Wandler.readTrailers left data buf = .more⌝ ∗
          atChunks config p request searched ⟨true, 0, left', []⟩ buf') ∨
        (∃ why, ⌜verdict = refusedWith why ∧
          ∀ data : Bytes, Wandler.readTrailers left data buf = .bad why⌝) ∨
        (∃ (left' : Nat) (rest : Bytes), ⌜verdict = W64 2 ∧
            ∀ data : Bytes, Wandler.readTrailers left data buf = .done data rest⌝ ∗
          atChunks config p request 0 ⟨true, 0, left', []⟩ rest) }} := by
  wp_start as Hp
  unfold malformed complete
  wp_auto
  irename «in» => Hin
  ihave HI : (∃ (searched left' : Nat) (buf' : Bytes),
      "Hin" ∷ in_ptr ↦ p ∗
      "Hp" ∷ atChunks config p request searched ⟨true, 0, left', []⟩ buf' ∗
      "%Hsame" ∷ ⌜∀ data x : Bytes, Wandler.readTrailers left data (buf ++ x) =
        Wandler.readTrailers left' data (buf' ++ x)⌝ : IProp GF) $$ [Hin Hp]
  · iexists searched, left, buf
    iframe
    ipureintro; exact fun _ _ => rfl
  clear searched
  wp_for HI
  have Hnow (data : Bytes) : Wandler.readTrailers left data buf =
      Wandler.readTrailers left' data buf' := by simpa using Hsame data []
  wp_apply wp_requestReader_readLine _ _ _ _ _ _ rfl $$ Hp as %verdict %line Hline
  cases Hl : Wandler.readLine left' buf' with
  | more =>
    dsimp only
    icases Hline with ⟨%Hverdict, ⟨%searched', Hp⟩⟩
    subst Hverdict
    wp_auto
    wp_for_post
    iapply HΦ
    ileft
    iexists searched', left', buf'
    iframe Hp
    ipureintro
    exact ⟨rfl, fun data => ⟨Hsame data, by rw [Hnow, readTrailers_eq, Hl]⟩⟩
  | bad why =>
    dsimp only
    icases Hline with %Hverdict
    subst Hverdict
    rw [decide_false_of (refusedWith_ne_complete why)]
    wp_auto
    wp_for_post
    iapply HΦ
    iright; ileft
    iexists why
    ipureintro
    exact ⟨rfl, fun data => by rw [Hnow, readTrailers_eq, Hl]⟩
  | done line' rest =>
  dsimp only [ChunkState.afterLine]
  icases Hline with ⟨⟨%Hverdict, %Hline'⟩, Hp⟩
  subst Hverdict Hline'
  wp_auto
  by_cases Hempty : line = []
  · erw [decide_true_of Hempty]
    wp_auto
    wp_for_post
    iapply HΦ
    iright; iright
    iexists left' - (line.length + 2), rest
    iframe Hp
    ipureintro
    exact ⟨rfl, fun data => by rw [Hnow, readTrailers_eq, Hl]; exact ite_eq_left Hempty⟩
  erw [decide_false_of Hempty]
  wp_auto
  wp_apply wp_parseField as %field %ok %Hfield
  cases ok with
  | false =>
    have Hfield : readField line = none := Hfield
    wp_auto
    wp_for_post
    iapply HΦ
    iright; ileft
    iexists .malformed
    ipureintro
    exact ⟨rfl, fun data => by
      rw [Hnow, readTrailers_eq, Hl]; simp [Hempty, Hfield]⟩
  | true =>
    obtain ⟨field', Hfield, -⟩ : ∃ field', readField line = some field' ∧ _ := Hfield
    wp_auto
    wp_for_post
    iframe
    iexists 0, left' - (line.length + 2), rest
    iframe
    ipureintro
    intro data x
    rw [Hsame, readTrailers_eq, readLine_done x Hl]
    simp [Hempty, Hfield]

/-- What `part` gives: the next part of the body, or the verdict of `parseRequest` on all the bytes that
have arrived. -/
def partGiven (config : Config) (p : Loc) (bs : Bytes) (r : Wandler.Request) (got : Bytes)
    (verdict : w64) (part : GoString) : IProp GF :=
  iprop((⌜verdict = W64 0 ∧ part ≠ []⌝ ∗ inParts config p null bs r (got ++ part)) ∨
    (⌜verdict = W64 0 ∧ part = [] ∧ Wandler.parseRequest config.words bs = .more⌝ ∗
      inParts config p null bs r got) ∨
    (∃ why, ⌜verdict = refusedWith why ∧ part = [] ∧
      Wandler.parseRequest config.words bs = .bad why⌝) ∨
    (∃ rest, ⌜verdict = W64 2 ∧ part = [] ∧
      Wandler.parseRequest config.words bs = .done { r with body := got } rest⌝ ∗
      atEnd config p rest))

/-- `part` for a chunked body. -/
theorem wp_requestReader_chunkPart (config : Config) (p : Loc) (bs : Bytes) (r : Wandler.Request)
    (got : Bytes) :
    {{ (inChunkParts config p null bs r got : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"chunkPart")) (Val #()))
    {{ (verdict : w64) (part : GoString), RET (PairV #verdict #part);
        partGiven config p bs r got verdict part }} := by
  wp_start as Hp
  unfold complete partGiven inParts
  wp_auto
  irename «in» => Hin
  ihave HI : ("Hin" ∷ in_ptr ↦ p ∗ "Hp" ∷ inChunkParts config p null bs r got : IProp GF)
    $$ [Hin Hp]
  · iframe
  wp_for HI
  iunfold inChunkParts at Hp
  icases Hp with ⟨%searched, %left, %size, %ended, %buf, Hp, ⟨%Hgot, %Hread⟩⟩
  have Hparse := Hread.1.parse
  have Hlimit := config.without_body got
  have Hmax : config.words.body < 2 ^ 64 := config.MaxBody'.isLt
  icases (atChunks_raw _ _ _ _ _ _ _ _).1 $$ Hp with ⟨%length, Hp, %Hc⟩
  have Hsize : size < 2 ^ 64 := by have := Hc.2.2.2; omega
  ihave Hp : (∃ s body, p ↦ readerWith (config.without got) s [] (W64 (searched : Int)) null length true
      body (W64 (left : Int)) ended (W64 (size : Int)) ∗
      (p ↦ readerWith (config.without got) s [] (W64 (searched : Int)) null length true
        body (W64 (left : Int)) ended (W64 (size : Int)) -∗
        atChunks (config.without got) p null searched ⟨ended, size, left, []⟩ buf) : IProp GF)
      $$ [Hp]
  · unfold rawReader
    icases Hp with ⟨%s, %body, Hp, Hrest⟩
    iexists s, body
    iframe Hp
    iintro Hp
    iapply (atChunks_raw _ _ _ _ _ _ _ _).2
    iexists length
    unfold rawReader
    isplitl
    · iexists s, body; iframe
    · ipureintro; exact Hc
  icases Hp with ⟨%s, %body, Hp, Hback⟩
  cases ended with
  | true =>
    obtain rfl : size = 0 := Classical.byContradiction fun h => by cases (Hc.2.1 h).1
    wp_auto
    rw [loop_false]
    wp_auto
    ihave Hp := Hback $$ Hp
    wp_apply wp_requestReader_readTrailers $$ Hp as %verdict Htrailers
    rw [show ChunkState.read config.words.body ⟨true, 0, left, got⟩ buf =
      Wandler.readTrailers left got buf from rfl] at Hparse
    icases Htrailers with (⟨%searched', %left', %buf', ⟨%Hverdict, %Hsame⟩, Hp⟩ |
      ⟨%why, %Hverdict, %Hbad⟩ | ⟨%left', %rest, ⟨%Hverdict, %Hdone⟩, Hp⟩)
    · subst Hverdict
      iapply HΦ
      iright; ileft
      isplitr
      · ipureintro; exact ⟨rfl, rfl, by rw [Hparse, (Hsame got).2]; rfl⟩
      iright
      unfold inChunkParts
      iexists searched', left', 0, true, buf'
      iframe Hp
      ipureintro
      exact ⟨Hgot, Hread.next (ChunkState.goes_trailers (Hsame got).1)⟩
    · subst Hverdict
      iapply HΦ
      iright; iright; ileft
      iexists why
      ipureintro; exact ⟨rfl, rfl, by rw [Hparse, Hbad got]; rfl⟩
    · subst Hverdict
      iapply HΦ
      iright; iright; iright
      iexists rest
      isplitr
      · ipureintro; exact ⟨rfl, rfl, by rw [Hparse, Hdone got]; rfl⟩
      icases (atChunks_raw _ _ _ _ _ _ _ _).1 $$ Hp with ⟨%length', Hp, -⟩
      unfold atEnd
      iexists got, length', true, _, _, _
      iexact Hp
  | false =>
  wp_auto
  rw [loop_true]
  wp_auto
  by_cases Hzero : size = 0
  case neg =>
    rw [decide_false_of (by word)]
    wp_auto
    ihave Hp := Hback $$ Hp
    wp_apply wp_requestReader_dataPart config p bs r got searched left size buf Hzero Hgot Hread
      $$ Hp as %verdict %part Hpart
    wp_for_post
    iapply HΦ
    icases Hpart with (⟨%Hverdict, Hp⟩ | ⟨%Hverdict, Hp⟩ | %Hverdict)
    · ileft
      iframe Hp
      ipureintro; exact Hverdict
    · iright; ileft
      iframe Hp
      ipureintro; exact Hverdict
    · iright; iright; ileft
      ipureintro; exact Hverdict
  subst Hzero
  rw [decide_true_of (show W64 ((0 : Nat) : Int) = W64 0 from rfl)]
  wp_auto
  ihave Hp := Hback $$ Hp
  rw [show ChunkState.read config.words.body ⟨false, 0, left, got⟩ buf =
    Wandler.readChunks config.words.body left got buf from rfl] at Hparse
  wp_apply wp_requestReader_readSize_parts $$ Hp as %verdict Hline
  icases Hline with (⟨⟨%Hverdict, %Hmore⟩, ⟨%searched', Hp⟩⟩ | ⟨%why, %Hverdict, %Hbad⟩ |
    ⟨%line, %rest, %size, ⟨%Hverdict, %Hline, %Hsize', %Hfits⟩, Hp⟩)
  · subst Hverdict
    wp_auto
    wp_for_post
    iapply HΦ
    iright; ileft
    isplitr
    · ipureintro; exact ⟨rfl, rfl, by rw [Hparse, readChunks_eq, Hmore]; rfl⟩
    iright
    unfold inChunkParts
    iexists searched', left, 0, false, buf
    iframe Hp
    ipureintro; exact ⟨Hgot, Hread⟩
  · subst Hverdict
    rw [decide_false_of (refusedWith_ne_complete why)]
    wp_auto
    wp_for_post
    iapply HΦ
    iright; iright; ileft
    iexists why
    ipureintro; exact ⟨rfl, rfl, by rw [Hparse, Hbad _ got Hgot Hlimit.symm]; rfl⟩
  · subst Hverdict
    wp_auto
    wp_for_post
    iframe HΦ
    unfold inChunkParts named
    iframe
    ipureintro
    exact ⟨Hgot, Hread.next (ChunkState.goes_size Hline Hsize' (by
      have : size ≤ (config.without got).words.body := Hfits
      rw [Hlimit] at this; omega))⟩

/-- `part` returns the next part of the body that `parseRequest` reads. -/
theorem wp_requestReader_part (config : Config) (p : Loc) (bs : Bytes) (r : Wandler.Request)
    (got : Bytes) :
    {{ (inParts config p null bs r got : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"part")) (Val #()))
    {{ (verdict : w64) (part : GoString), RET (PairV #verdict #part);
        partGiven config p bs r got verdict part }} := by
  wp_start as Hp
  iunfold inParts at Hp
  icases Hp with (Hp | Hp)
  rotate_left
  · iunfold inChunkParts at Hp
    icases Hp with ⟨%searched, %left, %size, %ended, %buf, Hp, %facts⟩
    icases (atChunks_raw _ _ _ _ _ _ _ _).1 $$ Hp with ⟨%length, Hp, %Hc⟩
    iunfold rawReader at Hp
    icases Hp with ⟨%s, %body, Hp, Hrest⟩
    wp_auto
    ihave Hp : iprop(inChunkParts config p null bs r got) $$ [Hp Hrest]
    · unfold inChunkParts
      iexists searched, left, size, ended, buf
      isplitl
      · iapply (atChunks_raw _ _ _ _ _ _ _ _).2
        iexists length
        unfold rawReader
        isplitl
        · iexists s, body; iframe
        · ipureintro; exact Hc
      · ipureintro; exact facts
    wp_apply wp_requestReader_chunkPart $$ Hp as %verdict %part H
    iapply HΦ $$ H
  unfold complete needMore partGiven inParts
  iunfold inLength at Hp
  icases Hp with ⟨%buf, %n, %left, %ended, %size, Hp, ⟨%Hgot, %Hn, %Hread⟩⟩
  have Hn' : n < 2 ^ 64 := Nat.lt_of_le_of_lt Hn config.MaxBody'.isLt
  have Hparse := Hread.parse_length Hn
  iunfold rawReader at Hp
  icases Hp with ⟨%s, %body, Hp, Hs, Hcap, Hbody, Hbcap⟩
  icases ownSlice_len $$ Hs with %Hlen
  wp_auto
  by_cases Hwhole : got.length = n
  · rw [decide_true_of (by word)]
    wp_auto
    iapply HΦ
    iright; iright; iright
    iexists buf
    isplitr
    · ipureintro
      refine ⟨rfl, rfl, ?_⟩
      rw [Hparse, ite_eq_left (by rw [List.length_append]; omega), ← Hwhole, List.take_left,
        List.drop_left]
    unfold atEnd rawReader
    iexists [], _, _, _, _, _, s, body
    rw [config.without_nil]
    iframe
  rw [decide_false_of (by word)]
  wp_auto
  wp_join iprop("n" ∷ n_ptr ↦ W64 ((min buf.length (n - got.length) : Nat) : Int) ∗
      "in" ∷ in_ptr ↦ p ∗
      "Hp" ∷ p ↦ readerWith config s [] (W64 0) null (W64 ((n - got.length : Nat) : Int)) false body
        left ended size)
    with [n «in» Hp] as ⟨n, «in», Hp⟩
  · rw [show W64 ((n - got.length : Nat) : Int) =
      W64 ((min buf.length (n - got.length) : Nat) : Int) by word]
    iframe
  · rw [show s.len = W64 ((min buf.length (n - got.length) : Nat) : Int) by word]
    iframe
  have Hklen : (buf.take (min buf.length (n - got.length))).length =
    min buf.length (n - got.length) := by rw [List.length_take]; omega
  have Hnone : buf.take (min buf.length (n - got.length)) = [] → buf = [] := by
    intro h
    rw [h, List.length_nil] at Hklen
    exact List.length_eq_zero_iff.1 (by omega)
  have Hkn : min buf.length (n - got.length) ≤ n - got.length := by omega
  generalize min buf.length (n - got.length) = k at *
  generalize Hpart : buf.take k = part at *
  generalize Hafter : buf.drop k = after
  obtain rfl : part ++ after = buf := by rw [← Hpart, ← Hafter, List.take_append_drop]
  clear Hpart Hafter
  subst Hklen
  rw [show W64 ((n - got.length : Nat) : Int) - W64 (part.length : Int) =
    W64 ((n - (got ++ part).length : Nat) : Int) by rw [List.length_append]; word]
  ihave Hp : (rawReader config p null (part ++ after) (W64 0)
      (W64 ((n - (got ++ part).length : Nat) : Int)) false left ended size : IProp GF)
      $$ [Hp Hs Hcap Hbody Hbcap]
  · unfold rawReader
    iexists s, body
    iframe
  wp_apply wp_requestReader_cut _ _ _ _ _ _ _ _ _ _ _ _ (by word) $$ Hp as Hp
  iapply HΦ
  ihave Hp : iprop(inLength config p null bs r (got ++ part)) $$ [Hp]
  · unfold inLength
    iexists after, n, left, ended, size
    iframe Hp
    ipureintro
    exact ⟨by rw [List.length_append]; omega, Hn, by rw [List.append_assoc]; exact Hread⟩
  by_cases Hempty : part = []
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 (Hnone Hempty)
    rw [List.append_nil]
    iright; ileft
    isplitr
    · ipureintro
      refine ⟨rfl, rfl, ?_⟩
      rw [Hparse, ite_eq_right (by simp; omega)]
    ileft; iexact Hp
  · ileft
    isplitr
    · ipureintro; exact ⟨rfl, Hempty⟩
    ileft; iexact Hp

/-- `end` makes the reader ready for the next request. -/
theorem wp_requestReader_end (config : Config) (p : Loc) (rest : Bytes) :
    {{ (atEnd config p rest : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"end")) (Val #config.MaxBody'))
    {{ RET #(); beforeHead config p rest }} := by
  wp_start as Hp
  unfold atEnd rawReader
  icases Hp with ⟨%got, %length, %chunked, %left, %ended, %size, %s, %body, Hp, Hs, Hcap, -, -⟩
  icases ownSlice_len $$ Hs with %Hlen
  wp_auto
  unfold beforeHead
  by_cases Hempty : rest = []
  · subst Hempty
    rw [decide_true_of (by simp only [List.length_nil] at Hlen; word)]
    wp_auto
    iapply HΦ
    iexists slice.nil, 0, length, chunked, left, ended, size
    iframe
    isplitl []
    · iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    ipureintro; exact searched_zero _
  · have : rest.length ≠ 0 := by simpa using Hempty
    rw [decide_false_of (by word)]
    wp_auto
    iapply HΦ
    iexists s, 0, length, chunked, left, ended, size
    iframe
    ipureintro; exact searched_zero _

/-- `add`, when no head has been read. -/
theorem wp_requestReader_add_head (config : Config) (p : Loc) (bs : Bytes) (data : GoString) :
    {{ (beforeHead config p bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"add")) (Val #data))
    {{ RET #(); beforeHead config p (bs ++ data) }} := by
  wp_start as Hp
  unfold beforeHead
  icases Hp with ⟨%s, %searched, %length, %chunked, %left, %ended, %size, Hp, Hs, Hcap,
    %Hsearched⟩
  wp_auto
  wp_apply wp_missing $$ Hp as %m ⟨Hp, %Hm⟩
  obtain rfl : m = W64 0 := Classical.byContradiction fun h => (Hm h).1 rfl
  rw [decide_true_of rfl]
  wp_auto
  wp_apply wp_string_to_bytes as %none ⟨Hnone, -⟩
  wp_apply wp_slice_append $$ [$Hs $Hcap $Hnone] as %s0 ⟨Hs, Hcap, -⟩
  rw [List.append_nil]
  wp_apply wp_string_to_bytes as %bytes ⟨Hbytes, -⟩
  wp_apply wp_slice_append $$ [$Hs $Hcap $Hbytes] as %s' ⟨Hs, Hcap, -⟩
  iapply HΦ
  iexists s', searched, length, chunked, left, ended, size
  iframe
  ipureintro; exact Hsearched.append data

/-- `isEmpty`, when no head has been read. -/
theorem wp_requestReader_isEmpty_head (config : Config) (p : Loc) (bs : Bytes) :
    {{ (beforeHead config p bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"isEmpty")) (Val #()))
    {{ (empty : Bool), RET #empty; beforeHead config p bs }} := by
  wp_start as Hp
  unfold beforeHead
  icases Hp with ⟨%s, %searched, %length, %chunked, %left, %ended, %size, Hp, Hrest⟩
  wp_auto
  iapply HΦ
  iexists s, searched, length, chunked, left, ended, size
  iframe

theorem wp_newReader_head (config : Config) :
    {{ (True : IProp GF) }} (App (Val (@! newReader)) (Val #config))
    {{ (p : Loc), RET #p; beforeHead config p [] }} := by
  wp_start
  wp_auto
  iapply HΦ
  unfold beforeHead
  iexists slice.nil, 0, W64 0, false, W64 0, false, W64 0
  iframe
  isplitl []
  · iapply ownSlice_nil
  isplitl []
  · iapply ownSliceCap_nil
  ipureintro; exact searched_zero _

end github_com.iasakura.wandler

end proof

end Perennial
