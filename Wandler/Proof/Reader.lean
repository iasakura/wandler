/-
The methods of `requestReader` compute `parseRequest` of `Wandler/Http/Message.lean`, on the bytes
that have arrived after the last request that the reader returned.
-/
module

public import Wandler.Http.Incremental
public import Wandler.Proof.Config
public import Wandler.Proof.Parse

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

/-- The verdict that refuses what arrived, because of `why`. It is the status of the answer. -/
def refusedWith (why : Refusal) : w64 := W64 ((Response.refusal why).status : Int)

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
theorem refusedWith_ne_complete (why : Refusal) : refusedWith why ≠ W64 2 := by
  cases why <;> decide

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
theorem refusedWith_ne_needMore (why : Refusal) : refusedWith why ≠ W64 0 := by
  cases why <;> decide

/-- A reader with the limits of `config`. -/
abbrev readerWith (config : Config) :=
  requestReader.mk config.MaxHead' config.MaxBody' config.MaxOverhead'

/-- The reader at `p` has the bytes `bs`, which have arrived after the last request that it
returned, and it has not found the end of a head in them. -/
def beforeHead (config : Config) (p : Loc) (bs : Bytes) : IProp GF :=
  iprop(∃ (s : GoSlice) (searched : Nat) (length : w64) (chunked : Bool) (left : w64)
      (ended : Bool) (size : w64),
    p ↦ readerWith config s [] (W64 (searched : Int)) null length chunked slice.nil left ended size ∗
    s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) ∗ ⌜Searched bs searched⌝)

/-- The reader at `p` has the bytes `bs`. It has read the head at their start, which says that the
body has `n` bytes, and `buf ++ more` is what follows the head. `more` is in the field `rest`. It is
empty, or the body ends with it. -/
def afterHead (config : Config) (p : Loc) (bs : Bytes) : IProp GF :=
  iprop(∃ (s : GoSlice) (buf more : Bytes) (request : Loc) (r : Wandler.Request) (n : Nat)
      (left : w64) (ended : Bool) (size : w64),
    p ↦ readerWith config s more (W64 0) request (W64 (n : Int)) false slice.nil left ended size ∗
    s ↦* buf ∗ ownSliceCap w8 s (DFrac.own 1) ∗ ownRequest request r ∗
    ⌜request ≠ null ∧ n ≤ config.words.body ∧ HeadRead config.words bs r (.length n) (buf ++ more) ∧
      (more = [] ∨ (buf ++ more).length = n)⌝)

/-- The reader at `p` has read the chunked body of the request at `request` up to the state `c`.
`buf` is what follows. If a line is next, no line ends in the first `searched` bytes of `buf`. -/
def atChunks (config : Config) (p request : Loc) (searched : Nat) (c : ChunkState)
    (buf : Bytes) : IProp GF :=
  iprop(∃ (s body : GoSlice) (length : w64),
    p ↦ readerWith config s [] (W64 (searched : Int)) request length true body (W64 (c.left : Int))
      c.ended (W64 (c.size : Int)) ∗
    s ↦* buf ∗ ownSliceCap w8 s (DFrac.own 1) ∗
    body ↦* c.data ∗ ownSliceCap w8 body (DFrac.own 1) ∗
    ⌜LineSearched buf searched ∧ (c.size ≠ 0 → c.ended = false ∧ searched = 0) ∧
      c.left ≤ config.words.overhead ∧ c.data.length + c.size ≤ config.words.body⌝)

/-- The reader at `p` has the bytes `bs`. It has read the head at their start, which says that the
body is chunked, and a part of the body. -/
def inChunks (config : Config) (p : Loc) (bs : Bytes) : IProp GF :=
  iprop(∃ (request : Loc) (searched : Nat) (c : ChunkState) (buf : Bytes) (r : Wandler.Request),
    atChunks config p request searched c buf ∗ ownRequest request r ∗
    ⌜request ≠ null ∧ ChunksRead config.words bs r c buf⌝)

/-- The reader at `p` has the bytes `bs`, which have arrived after the last request that it
returned. -/
def ownReader (config : Config) (p : Loc) (bs : Bytes) : IProp GF :=
  iprop(beforeHead config p bs ∨ afterHead config p bs ∨ inChunks config p bs)

omit package_sem in
/-- The fields of a reader in a chunked body. -/
theorem atChunks_open (config : Config) (p request : Loc) (searched : Nat) (c : ChunkState)
    (buf : Bytes) :
    (atChunks config p request searched c buf : IProp GF) ⊢ ∃ s length body,
      p ↦ readerWith config s [] (W64 (searched : Int)) request length true body (W64 (c.left : Int))
        c.ended (W64 (c.size : Int)) ∗
      (p ↦ readerWith config s [] (W64 (searched : Int)) request length true body (W64 (c.left : Int))
        c.ended (W64 (c.size : Int)) -∗ atChunks config p request searched c buf) := by
  unfold atChunks
  iintro ⟨%s, %body, %length, Hp, Hrest⟩
  iexists s, length, body
  iframe Hp
  iintro Hp
  iexists s, body, length
  iframe

omit package_sem in
/-- The fields of a reader that has read a head. -/
theorem afterHead_open (config : Config) (p : Loc) (bs : Bytes) :
    (afterHead config p bs : IProp GF) ⊢ ∃ s more request length left ended size, ⌜request ≠ null⌝ ∗
      p ↦ readerWith config s more (W64 0) request length false slice.nil left ended size ∗
      (p ↦ readerWith config s more (W64 0) request length false slice.nil left ended size -∗
        afterHead config p bs) := by
  unfold afterHead
  iintro ⟨%s, %buf, %more, %request, %r, %n, %left, %ended, %size, Hp, Hs, Hcap, Hr,
    ⟨%Hnull, %Hn, %Hread, %Hmore⟩⟩
  iexists s, more, request, W64 (n : Int), left, ended, size
  iframe Hp
  isplitr
  · ipureintro; exact Hnull
  iintro Hp
  iexists s, buf, more, request, r, n, left, ended, size
  iframe
  ipureintro; exact ⟨Hnull, Hn, Hread, Hmore⟩

omit package_sem in
/-- The fields of a reader that has read a part of a chunked body. -/
theorem inChunks_open (config : Config) (p : Loc) (bs : Bytes) :
    (inChunks config p bs : IProp GF) ⊢ ∃ s searched request length body left ended size,
      ⌜request ≠ null⌝ ∗
      p ↦ readerWith config s [] searched request length true body left ended size ∗
      (p ↦ readerWith config s [] searched request length true body left ended size -∗
        inChunks config p bs) := by
  unfold inChunks
  iintro ⟨%request, %searched, %c, %buf, %r, Hp, Hr, ⟨%Hnull, %Hread⟩⟩
  icases atChunks_open $$ Hp with ⟨%s, %length, %body, Hp, Hback⟩
  iexists s, W64 (searched : Int), request, length, body, W64 (c.left : Int), c.ended,
    W64 (c.size : Int)
  iframe Hp
  isplitr
  · ipureintro; exact Hnull
  iintro Hp
  iexists request, searched, c, buf, r
  iframe Hr
  isplitl
  · iapply Hback $$ Hp
  · ipureintro; exact ⟨Hnull, Hread⟩

/-! Slices of a slice `s`, which holds `before ++ after`. -/

omit package_sem in
theorem slice_bounds (s : GoSlice) (before after : Bytes) (k : w64)
    (hk : sint.Z k = (before.length : Int)) :
    (s ↦* (before ++ after) : IProp GF) ⊢
      ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z s.cap⌝ := by
  iintro Hs
  icases ownSlice_len $$ Hs with %Hlen
  icases ownSlice_wf $$ Hs with %Hwf
  ipureintro
  rw [List.length_append] at Hlen
  word

omit package_sem in
/-- `string(s[:k])` -/
theorem wp_string_before (s : GoSlice) (before after : Bytes) (k : w64)
    (hk : sint.Z k = (before.length : Int)) :
    {{ (s ↦* (before ++ after) : IProp GF) }}
      (App (Val (GoInstruction (Convert (go.GoType.SliceType go.byte) go.string)))
        (Val #(slice.slice s w8 (W64 0) k)))
    {{ RET #before; s ↦* (before ++ after) }} := by
  iintro %Φ Hs HΦ
  icases slice_bounds s before after k hk $$ Hs with %Hk
  have hsplit := ownSlice_split_all (GF := GF) k s (DFrac.own 1) (before ++ after) ⟨Hk.1, Hk.2.1⟩
  rw [show sint.nat k = before.length by word, List.take_left, List.drop_left] at hsplit
  icases hsplit.1 $$ Hs with ⟨Hbefore, Hafter⟩
  wp_apply wp_bytes_to_string $$ Hbefore as Hbefore
  iapply HΦ
  iapply hsplit.2
  iframe

omit package_sem in
/-- `s[k:]` -/
theorem ownSlice_after (s : GoSlice) (before after : Bytes) (k : w64)
    (hk : sint.Z k = (before.length : Int)) :
    s ↦* (before ++ after) ∗ ownSliceCap w8 s (DFrac.own 1) ⊢
      (slice.slice s w8 k s.len ↦* after ∗
        ownSliceCap w8 (slice.slice s w8 k s.len) (DFrac.own 1) : IProp GF) := by
  iintro ⟨Hs, Hcap⟩
  icases slice_bounds s before after k hk $$ Hs with %Hk
  icases (ownSlice_split_all k s (DFrac.own 1) (before ++ after) ⟨Hk.1, Hk.2.1⟩).1 $$ Hs
    with ⟨-, Hafter⟩
  rw [show sint.nat k = before.length by word, List.drop_left]
  ihave Hcap := (ownSliceCap_slice s k (DFrac.own 1) Hk).1 $$ Hcap
  iframe

/-! ## The methods -/

omit package_sem in
theorem ownRequest_not_null (p : Loc) (r : Wandler.Request) :
    (ownRequest p r : IProp GF) ⊢ ⌜p ≠ null⌝ := by
  unfold ownRequest
  iintro ⟨%fields, %addr, Hp, -⟩
  iapply typedPointsto_not_null $$ Hp

theorem wp_headEnd (s : GoSlice) (buf : Bytes) (n : Nat) (h : Searched buf n) :
    {{ (s ↦* buf : IProp GF) }}
      (App (App (Val (@! headEnd)) (Val #s)) (Val #(W64 (n : Int))))
    {{ (i : Nat) (found : Bool), RET (PairV #(W64 (i : Int)) #found);
        s ↦* buf ∗ ⌜if found then
          ∃ head rest, splitHead buf = some (head, rest) ∧ i = head.length ∧
            buf = head ++ (crlf2 ++ rest)
          else splitHead buf = none⌝ }} := by
  wp_start as Hs
  icases ownSlice_len $$ Hs with %Hlen
  wp_auto
  ihave HI : (∃ i : Nat, "i" ∷ i_ptr ↦ W64 (i : Int) ∗ "Hs" ∷ s ↦* buf ∗
      "%Hi" ∷ ⌜i ≤ buf.length ∧ ∀ j < i, ¬ EmptyLineAt buf j⌝ : IProp GF) $$ [i Hs]
  · iexists n
    iframe
    ipureintro
    exact ⟨by have := h.1; omega, h.2⟩
  wp_for HI
  obtain ⟨Hi, Hbefore⟩ := Hi
  by_cases h4 : i + 4 ≤ buf.length
  · obtain ⟨b₀, b₁, b₂, b₃, post, Hpost⟩ :
        ∃ b₀ b₁ b₂ b₃ post, buf.drop i = b₀ :: b₁ :: b₂ :: b₃ :: post := by
      have : 4 ≤ (buf.drop i).length := by simp; omega
      match buf.drop i, this with
      | b₀ :: b₁ :: b₂ :: b₃ :: post, _ => exact ⟨b₀, b₁, b₂, b₃, post, rfl⟩
    have Hat (k : Nat) : buf[i + k]? = (b₀ :: b₁ :: b₂ :: b₃ :: post)[k]? := by
      rw [← Hpost, List.getElem?_drop]
    rw [loop_on (by word)]
    wp_auto
    wp_join (v := #(decide ([b₀, b₁, b₂, b₃] = crlf2))) at (if: _ then _ else #false) with [buf i Hs]
    · generalize Hv : decide ([b₀, b₁, b₂, b₃] = crlf2) = v
      simp only [crlf2, List.cons.injEq, and_true] at Hv
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index s _ buf _ b₀ (by word) $$ [$Hs] as Hs
      · ipureintro; rw [show (sint.Z (W64 (i : Int))).toNat = i + 0 by word, Hat]; rfl
      by_cases hb₀ : b₀ = W8 13
      case neg =>
        rw [decide_false_of hb₀]; wp_auto
        iframe; ipureintro; rw [← Hv]; exact congrArg _ (by simp_all)
      rw [decide_true_of hb₀]; wp_auto
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index s _ buf _ b₁ (by word) $$ [$Hs] as Hs
      · ipureintro
        rw [show (sint.Z (W64 (i : Int) + W64 1)).toNat = i + 1 by word, Hat]; rfl
      by_cases hb₁ : b₁ = W8 10
      case neg =>
        rw [decide_false_of hb₁]; wp_auto
        iframe; ipureintro; rw [← Hv]; exact congrArg _ (by simp_all)
      rw [decide_true_of hb₁]; wp_auto
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index s _ buf _ b₂ (by word) $$ [$Hs] as Hs
      · ipureintro
        rw [show (sint.Z (W64 (i : Int) + W64 2)).toNat = i + 2 by word, Hat]; rfl
      by_cases hb₂ : b₂ = W8 13
      case neg =>
        rw [decide_false_of hb₂]; wp_auto
        iframe; ipureintro; rw [← Hv]; exact congrArg _ (by simp_all)
      rw [decide_true_of hb₂]; wp_auto
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index s _ buf _ b₃ (by word) $$ [$Hs] as Hs
      · ipureintro
        rw [show (sint.Z (W64 (i : Int) + W64 3)).toNat = i + 3 by word, Hat]; rfl
      iframe; ipureintro; rw [← Hv]; exact congrArg _ (by simp_all)
    have Hline : EmptyLineAt buf i ↔ [b₀, b₁, b₂, b₃] = crlf2 := by
      unfold EmptyLineAt; rw [Hpost]; rfl
    by_cases hc : [b₀, b₁, b₂, b₃] = crlf2
    · rw [decide_true_of hc]
      wp_auto
      wp_for_post
      iapply HΦ
      iframe
      ipureintro
      have Hhead : (buf.take i).length = i := by simp; omega
      have Hbuf : buf = buf.take i ++ (crlf2 ++ post) := by
        rw [← hc, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
          List.nil_append, ← Hpost, List.take_append_drop]
      exact ⟨buf.take i, post, splitHead_iff.2 ⟨Hbuf, by rwa [Hhead]⟩, Hhead.symm, Hbuf⟩
    · rw [decide_false_of hc]
      wp_auto
      wp_for_post
      iframe
      iexists i + 1
      rw [show W64 (i : Int) + W64 1 = W64 ((i + 1 : Nat) : Int) by word]
      iframe
      ipureintro
      refine ⟨by omega, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact Hbefore j hj
      · rwa [Hline]
  · rw [loop_off (by word)]
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    refine splitHead_none.2 fun j hj => ?_
    have := hj.lt
    exact Hbefore j (by omega) hj

/-- `missing` in the fields of a reader. -/
theorem wp_missing (config : Config) (p request : Loc) (s body : GoSlice) (more : GoString)
    (searched length left size : w64) (chunked ended : Bool) :
    {{ (p ↦ readerWith config s more searched request length chunked body left ended size :
        IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"missing")) (Val #()))
    {{ (n : w64), RET #n;
        p ↦ readerWith config s more searched request length chunked body left ended size ∗
        ⌜n ≠ W64 0 → request ≠ null ∧ chunked = false ∧ more = [] ∧
          uint.nat s.len + uint.nat n = uint.nat length⌝ }} := by
  wp_start as Hp
  wp_auto
  by_cases Hnull : request = null
  · rw [decide_true_of Hnull]
    wp_auto
    iapply HΦ
    iframe Hp
    ipureintro; exact fun h => absurd rfl h
  rw [decide_false_of Hnull]
  cases chunked with
  | true =>
    wp_auto
    iapply HΦ
    iframe Hp
    ipureintro; exact fun h => absurd rfl h
  | false =>
    wp_auto
    by_cases Hmore : more = []
    · subst Hmore
      rw [decide_true_of (show ([] : GoString) = go!"" from rfl)]
      wp_auto
      by_cases Hlong : uint.nat length ≤ uint.nat s.len
      · rw [decide_true_of (by word)]
        wp_auto
        iapply HΦ
        iframe Hp
        ipureintro; exact fun h => absurd rfl h
      · rw [decide_false_of (by word)]
        wp_auto
        iapply HΦ
        iframe Hp
        ipureintro; exact fun _ => ⟨Hnull, rfl, rfl, by word⟩
    · rw [decide_false_of (show ¬ more = go!"" from Hmore)]
      wp_auto
      iapply HΦ
      iframe Hp
      ipureintro; exact fun h => absurd rfl h

/-- `missing` returns a number, and changes nothing. That it is the right one matters only for the
speed: `add` works for all data. -/
theorem wp_requestReader_missing (config : Config) (p : Loc) (bs : Bytes) :
    {{ (ownReader config p bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"missing")) (Val #()))
    {{ (n : w64), RET #n; ownReader config p bs }} := by
  iintro %Φ Hp HΦ
  iunfold ownReader at Hp
  icases Hp with (Hp | Hp | Hp)
  · iunfold beforeHead at Hp
    icases Hp with ⟨%s, %searched, %length, %chunked, %left, %ended, %size, Hp, Hs, Hcap,
      %Hsearched⟩
    wp_apply wp_missing $$ Hp as %n ⟨Hp, -⟩
    iapply HΦ
    unfold ownReader beforeHead
    ileft
    iexists s, searched, length, chunked, left, ended, size
    iframe
    ipureintro; exact Hsearched
  · icases afterHead_open $$ Hp with ⟨%s, %more, %request, %length, %left, %ended, %size, -, Hp,
      Hback⟩
    wp_apply wp_missing $$ Hp as %n ⟨Hp, -⟩
    iapply HΦ
    unfold ownReader
    iright; ileft
    iapply Hback $$ Hp
  · icases inChunks_open $$ Hp with ⟨%s, %searched, %request, %length, %body, %left, %ended,
      %size, -, Hp, Hback⟩
    wp_apply wp_missing $$ Hp as %n ⟨Hp, -⟩
    iapply HΦ
    unfold ownReader
    iright; iright
    iapply Hback $$ Hp

theorem wp_requestReader_add (config : Config) (p : Loc) (bs : Bytes) (data : GoString) :
    {{ (ownReader config p bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"add")) (Val #data))
    {{ RET #(); ownReader config p (bs ++ data) }} := by
  wp_start as Hp
  unfold ownReader
  wp_auto
  icases Hp with (Hp | Hp | Hp)
  · unfold beforeHead
    icases Hp with ⟨%s, %searched, %length, %chunked, %left, %ended, %size, Hp, Hs, Hcap,
      %Hsearched⟩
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
    ileft
    iexists s', searched, length, chunked, left, ended, size
    iframe
    ipureintro; exact Hsearched.append data
  · unfold afterHead
    icases Hp with ⟨%s, %buf, %more, %request, %r, %n, %left, %ended, %size, Hp, Hs, Hcap, Hr,
      ⟨%Hnull, %Hn, %Hread, %Hmore⟩⟩
    icases ownSlice_len $$ Hs with %Hlen
    have Hn' : n < 2 ^ 64 := Nat.lt_of_le_of_lt Hn config.MaxBody'.isLt
    wp_apply wp_missing $$ Hp as %m ⟨Hp, %Hm⟩
    by_cases Hzero : m = W64 0
    · rw [decide_true_of Hzero]
      wp_auto
      wp_apply wp_string_to_bytes as %bytes ⟨Hbytes, -⟩
      wp_apply wp_slice_append $$ [$Hs $Hcap $Hbytes] as %s0 ⟨Hs, Hcap, -⟩
      wp_apply wp_string_to_bytes as %bytes' ⟨Hbytes, -⟩
      wp_apply wp_slice_append $$ [$Hs $Hcap $Hbytes] as %s' ⟨Hs, Hcap, -⟩
      iapply HΦ
      iright; ileft
      iexists s', buf ++ more ++ data, [], request, r, n, left, ended, size
      iframe
      ipureintro; exact ⟨Hnull, Hn, by rw [List.append_nil]; exact Hread.append data, .inl rfl⟩
    obtain ⟨-, -, rfl, Hmissing⟩ := Hm Hzero
    rw [decide_false_of Hzero]
    wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hdata
    by_cases Hfits : data.length = uint.nat m
    · rw [decide_true_of (by word)]
      wp_auto
      iapply HΦ
      iright; ileft
      iexists s, buf, data, request, r, n, left, ended, size
      iframe
      ipureintro
      refine ⟨Hnull, Hn, ?_, .inr ?_⟩
      · rw [List.append_nil] at Hread
        exact Hread.append data
      · rw [List.length_append]
        have := Hlen.1
        word
    · rw [decide_false_of (by word)]
      wp_auto
      wp_apply wp_string_to_bytes as %bytes ⟨Hbytes, -⟩
      wp_apply wp_slice_append $$ [$Hs $Hcap $Hbytes] as %s0 ⟨Hs, Hcap, -⟩
      wp_apply wp_string_to_bytes as %bytes' ⟨Hbytes, -⟩
      wp_apply wp_slice_append $$ [$Hs $Hcap $Hbytes] as %s' ⟨Hs, Hcap, -⟩
      iapply HΦ
      iright; ileft
      iexists s', buf ++ [] ++ data, [], request, r, n, left, ended, size
      iframe
      ipureintro; exact ⟨Hnull, Hn, by rw [List.append_nil]; exact Hread.append data, .inl rfl⟩
  · unfold inChunks atChunks
    icases Hp with ⟨%request, %searched, %c, %buf, %r, ⟨%s, %body, %length, Hp, Hs, Hcap, Hbody,
      Hbcap, ⟨%Hsearched, %Hc⟩⟩, Hr, ⟨%Hnull, %Hread⟩⟩
    wp_apply wp_missing $$ Hp as %m ⟨Hp, %Hm⟩
    obtain rfl : m = W64 0 := Classical.byContradiction fun h => Bool.noConfusion (Hm h).2.1
    rw [decide_true_of rfl]
    wp_auto
    wp_apply wp_string_to_bytes as %none ⟨Hnone, -⟩
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hnone] as %s0 ⟨Hs, Hcap, -⟩
    rw [List.append_nil]
    wp_apply wp_string_to_bytes as %bytes ⟨Hbytes, -⟩
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hbytes] as %s' ⟨Hs, Hcap, -⟩
    iapply HΦ
    iright; iright
    iexists request, searched, c, buf ++ data, r
    iframe Hr
    isplitl
    · iexists s', body, length
      iframe
      ipureintro; exact ⟨Hsearched.append data, Hc⟩
    · ipureintro; exact ⟨Hnull, Hread.append data⟩

theorem wp_requestReader_isEmpty (config : Config) (p : Loc) (bs : Bytes) :
    {{ (ownReader config p bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"isEmpty")) (Val #()))
    {{ RET #(decide (bs = [])); ownReader config p bs }} := by
  wp_start as Hp
  unfold ownReader
  wp_auto
  icases Hp with (Hp | Hp | Hp)
  · iunfold beforeHead at Hp
    icases Hp with ⟨%s, %searched, %length, %chunked, %left, %ended, %size, Hp, Hs, Hcap,
      %Hsearched⟩
    icases ownSlice_len $$ Hs with %Hlen
    wp_auto
    rw [show decide (s.len = W64 0) = decide (bs = []) from decide_eq_decide.2 <| by
      rw [← List.length_eq_zero_iff]
      constructor <;> intro h <;> word]
    iapply HΦ
    ileft
    unfold beforeHead
    iexists s, searched, length, chunked, left, ended, size
    iframe
    ipureintro; exact Hsearched
  · iunfold afterHead at Hp
    icases Hp with ⟨%s, %buf, %more, %request, %r, %n, %left, %ended, %size, Hp, Hs, Hcap, Hr,
      ⟨%Hnull, %Hn, %Hread, %Hmore⟩⟩
    wp_auto
    rw [decide_false_of Hnull]
    wp_auto
    rw [decide_false_of Hread.ne_nil]
    iapply HΦ
    iright; ileft
    unfold afterHead
    iexists s, buf, more, request, r, n, left, ended, size
    iframe
    ipureintro; exact ⟨Hnull, Hn, Hread, Hmore⟩
  · iunfold inChunks at Hp
    icases Hp with ⟨%request, %searched, %c, %buf, %r, Hp, Hr, ⟨%Hnull, %Hread⟩⟩
    icases atChunks_open $$ Hp with ⟨%s, %length, %body, Hp, Hback⟩
    wp_auto
    rw [decide_false_of Hnull]
    wp_auto
    rw [decide_false_of Hread.1.choose_spec.ne_nil]
    iapply HΦ
    iright; iright
    unfold inChunks
    iexists request, searched, c, buf, r
    iframe Hr
    isplitl
    · iapply Hback $$ Hp
    · ipureintro; exact ⟨Hnull, Hread⟩

theorem wp_requestReader_readHead (config : Config) (p : Loc) (bs : Bytes) :
    {{ (beforeHead config p bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"readHead")) (Val #()))
    {{ (verdict : w64), RET #verdict;
        (⌜verdict = W64 0 ∧ Wandler.parseRequest config.words bs = .more⌝ ∗
          beforeHead config p bs) ∨
        (∃ why, ⌜verdict = refusedWith why ∧ Wandler.parseRequest config.words bs = .bad why⌝) ∨
        (⌜verdict = W64 2⌝ ∗ (afterHead config p bs ∨ inChunks config p bs)) }} := by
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
  isplitr
  · ipureintro; rfl
  cases chunked' with
  | false =>
    ileft
    unfold afterHead
    iexists _, rest, [], request, r, digitsFrom 0 digits, _, _, _
    iframe
    ipureintro; exact ⟨Hnull, Hmax, by rwa [List.append_nil], .inl rfl⟩
  | true =>
    iright
    unfold inChunks atChunks
    iexists request, 0, .start config.words, rest, r
    iframe Hr
    isplitl
    · iexists _, slice.nil, _
      rw [show W64 (((ChunkState.start config.words).left : Nat) : Int) = config.MaxOverhead' by
          unfold ChunkState.start Config.words; dsimp only; word,
        show W64 (((ChunkState.start config.words).size : Nat) : Int) = W64 0 from rfl,
        show (ChunkState.start config.words).ended = false from rfl,
        show (ChunkState.start config.words).data = [] from rfl]
      iframe
      isplitl []
      · iapply ownSlice_nil
      isplitl []
      · iapply ownSliceCap_nil
      ipureintro
      exact ⟨lineSearched_zero _, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, Nat.zero_le _⟩
    · ipureintro; exact ⟨Hnull, Hhead.chunksRead⟩

/-- `finish` gives the request its body. The reader goes on with what follows it. -/
theorem wp_requestReader_finish (config : Config) (p request : Loc) (s sbody srest : GoSlice)
    (length left size : w64)
    (chunked ended : Bool) (r : Wandler.Request) (body : GoString) (rest : Bytes) :
    {{ (p ↦ readerWith config s [] (W64 0) request length chunked sbody left ended size ∗
        ownRequest request r ∗ srest ↦* rest ∗ ownSliceCap w8 srest (DFrac.own 1) : IProp GF) }}
      (App (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"finish")) (Val #body))
        (Val #srest))
    {{ RET #request; ownRequest request { r with body } ∗ beforeHead config p rest }} := by
  wp_start as ⟨Hp, Hr, Hs, Hcap⟩
  icases ownSlice_len $$ Hs with %Hlen
  unfold ownRequest
  icases Hr with ⟨%fields, %addr, Hr, Hfields⟩
  wp_auto
  by_cases Hempty : rest = []
  · subst Hempty
    rw [decide_true_of (by simp only [List.length_nil] at Hlen; word)]
    wp_auto
    iapply HΦ
    isplitl [Hr Hfields]
    · iexists fields, addr; iframe
    unfold beforeHead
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
    isplitl [Hr Hfields]
    · iexists fields, addr; iframe
    unfold beforeHead
    iexists srest, 0, length, chunked, left, ended, size
    iframe
    ipureintro; exact searched_zero _

/-- `readBody` gives the verdict of `parseRequest`, because the head has been read. -/
theorem wp_requestReader_readBody (config : Config) (p : Loc) (bs : Bytes) :
    {{ (afterHead config p bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"readBody")) (Val #()))
    {{ (verdict : w64) (request : Loc), RET (PairV #verdict #request);
        match Wandler.parseRequest config.words bs with
        | .more => ⌜verdict = W64 0⌝ ∗ ownReader config p bs
        | .bad _ => False
        | .done r rest => ⌜verdict = W64 2⌝ ∗ ownRequest request r ∗
            ownReader config p rest }} := by
  wp_start as Hp
  iunfold afterHead at Hp
  icases Hp with ⟨%s, %buf, %more, %request, %r, %n, %left, %ended, %size, Hp, Hs, Hcap, Hr,
    ⟨%Hnull, %Hn, %Hread, %Hmore⟩⟩
  icases ownSlice_len $$ Hs with %Hlen
  icases ownSliceCap_wf $$ Hcap with %Hwf
  have Hn' : n < 2 ^ 64 := Nat.lt_of_le_of_lt Hn config.MaxBody'.isLt
  rw [Hread.parse_length Hn]
  unfold needMore complete ownReader
  wp_auto
  by_cases Hempty : more = []
  case neg =>
    have Hall : (buf ++ more).length = n := Hmore.resolve_left Hempty
    rw [decide_false_of (show ¬ more = go!"" from Hempty), ite_eq_left (Nat.le_of_eq Hall.symm),
      List.take_of_length_le (Nat.le_of_eq Hall), List.drop_eq_nil_of_le (Nat.le_of_eq Hall)]
    wp_auto
    wp_apply wp_bytes_to_string $$ Hs as -
    ihave Hnil := ownSlice_nil (GF := GF) (V := w8)
    ihave Hcapnil := ownSliceCap_nil (GF := GF) (V := w8)
    wp_apply wp_requestReader_finish $$ [$Hp $Hr $Hnil $Hcapnil] as ⟨Hr, Hp⟩
    iapply HΦ
    isplitr
    · ipureintro; rfl
    isplitl [Hr]
    · iexact Hr
    ileft; iexact Hp
  subst Hempty
  rw [List.append_nil] at Hread ⊢
  rw [decide_true_of (show ([] : GoString) = go!"" from rfl)]
  wp_auto
  by_cases Henough : n ≤ buf.length
  · rw [ite_eq_left Henough, decide_false_of (by word)]
    generalize Hbody : buf.take n = body
    generalize Hafter : buf.drop n = after
    obtain rfl : body ++ after = buf := by rw [← Hbody, ← Hafter, List.take_append_drop]
    have Hlength : sint.Z (W64 (n : Int)) = (body.length : Int) := by
      rw [← Hbody, List.length_take]; word
    wp_auto
    rw [ite_eq_left (by word)]
    wp_apply wp_string_before s body after _ Hlength $$ [$Hs] as Hs
    rw [ite_eq_left (by word)]
    wp_auto
    icases ownSlice_after s body after _ Hlength $$ [$Hs $Hcap] with ⟨Hs, Hcap⟩
    wp_apply wp_requestReader_finish $$ [$Hp $Hr $Hs $Hcap] as ⟨Hr, Hp⟩
    iapply HΦ
    isplitr
    · ipureintro; rfl
    isplitl [Hr]
    · iexact Hr
    ileft; iexact Hp
  · rw [ite_eq_right Henough, decide_true_of (by word)]
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; rfl
    iright; ileft
    unfold afterHead
    iexists s, buf, [], request, r, n, left, ended, size
    iframe
    ipureintro; exact ⟨Hnull, Hn, by rwa [List.append_nil], .inl rfl⟩

/-! ### A chunked body -/

theorem wp_lineEnd (s : GoSlice) (buf : Bytes) (n : Nat) (h : LineSearched buf n) :
    {{ (s ↦* buf : IProp GF) }}
      (App (App (Val (@! lineEnd)) (Val #s)) (Val #(W64 (n : Int))))
    {{ (i : Nat) (found : Bool), RET (PairV #(W64 (i : Int)) #found);
        s ↦* buf ∗ ⌜if found then
          ∃ line rest, cutCrlf buf = some (line, rest) ∧ i = line.length ∧
            buf = line ++ (crlf ++ rest)
          else cutCrlf buf = none⌝ }} := by
  wp_start as Hs
  icases ownSlice_len $$ Hs with %Hlen
  wp_auto
  ihave HI : (∃ i : Nat, "i" ∷ i_ptr ↦ W64 (i : Int) ∗ "Hs" ∷ s ↦* buf ∗
      "%Hi" ∷ ⌜LineSearched buf i⌝ : IProp GF) $$ [i Hs]
  · iexists n
    iframe
    ipureintro; exact h
  wp_for HI
  have Hle := Hi.le
  by_cases h2 : i + 2 ≤ buf.length
  · obtain ⟨before, b, c, after, rfl, rfl⟩ :
        ∃ before b c after, buf = before ++ b :: c :: after ∧ i = before.length := by
      have : 2 ≤ (buf.drop i).length := by simp; omega
      match hd : buf.drop i, this with
      | b :: c :: after, _ =>
        exact ⟨buf.take i, b, c, after, by rw [← hd, List.take_append_drop], by simp; omega⟩
    have Hat (k : Nat) :
        (before ++ b :: c :: after)[before.length + k]? = (b :: c :: after)[k]? := by
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [loop_on (by word)]
    wp_auto
    wp_join (v := #(decide ([b, c] = crlf))) at (if: _ then _ else #false) with [buf i Hs]
    · rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index s _ _ _ b (by word) $$ [$Hs] as Hs
      · ipureintro
        rw [show (sint.Z (W64 (before.length : Int))).toNat = before.length + 0 by word, Hat]; rfl
      by_cases hb : b = W8 13
      case neg =>
        rw [decide_false_of hb]; wp_auto
        iframe; ipureintro
        exact congrArg _ (decide_false_of fun h => hb (List.cons.inj h).1).symm
      rw [decide_true_of hb]; wp_auto
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index s _ _ _ c (by word) $$ [$Hs] as Hs
      · ipureintro
        rw [show (sint.Z (W64 (before.length : Int) + W64 1)).toNat = before.length + 1 by word,
          Hat]
        rfl
      iframe; ipureintro
      exact congrArg _ (decide_eq_decide.2 (by rw [hb]; simp [crlf]))
    by_cases hc : [b, c] = crlf
    · rw [decide_true_of hc]
      wp_auto
      wp_for_post
      iapply HΦ
      iframe
      ipureintro
      have Hbuf : before ++ b :: c :: after = before ++ (crlf ++ after) := by rw [← hc]; rfl
      rw [Hbuf] at Hi ⊢
      exact ⟨before, after, Hi.found, rfl, rfl⟩
    · rw [decide_false_of hc]
      wp_auto
      wp_for_post
      iframe
      iexists before.length + 1
      rw [show W64 (before.length : Int) + W64 1 = W64 ((before.length + 1 : Nat) : Int) by word]
      iframe
      ipureintro; exact Hi.step hc
  · rw [loop_off (by word)]
    wp_auto
    iapply HΦ
    iframe
    ipureintro; exact Hi.none (by omega)

/-- `readLine` gives the verdict of the Lean one on what follows the state `c`. It takes the line,
and counts it. -/
theorem wp_requestReader_readLine (config : Config) (p request : Loc) (searched : Nat)
    (c : ChunkState) (buf : Bytes)
    (hsize : c.size = 0) :
    {{ (atChunks config p request searched c buf : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"readLine")) (Val #()))
    {{ (verdict : w64) (line : GoString), RET (PairV #verdict #line);
        match Wandler.readLine c.left buf with
        | .more => ⌜verdict = W64 0⌝ ∗ ∃ searched, atChunks config p request searched c buf
        | .bad why => ⌜verdict = refusedWith why⌝
        | .done line' rest => ⌜verdict = W64 2 ∧ line = line'⌝ ∗
            atChunks config p request 0 (c.afterLine line.length) rest }} := by
  wp_start as Hp
  unfold atChunks
  icases Hp with ⟨%s, %body, %length, Hp, Hs, Hcap, Hbody, Hbcap,
    ⟨%Hsearched, %Hzero, %Hleft, %Hdata⟩⟩
  icases ownSlice_len $$ Hs with %Hlen
  icases ownSliceCap_wf $$ Hcap with %Hwf
  have Hleft' : c.left < 2 ^ 64 := Nat.lt_of_le_of_lt Hleft config.MaxOverhead'.isLt
  unfold bodyTooLong needMore complete Wandler.readLine
  wp_auto
  wp_apply wp_lineEnd s buf searched Hsearched $$ [$Hs] as %i %found ⟨Hs, %Hfound⟩
  cases found with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at Hfound
    rw [Hfound]
    wp_auto
    by_cases Hlong : c.left ≤ buf.length
    · rw [ite_eq_left Hlong, decide_true_of (by word)]
      wp_auto
      iapply HΦ
      ipureintro; rfl
    rw [ite_eq_right Hlong, decide_false_of (by word)]
    wp_auto
    by_cases Hshort : 1 < buf.length
    · rw [decide_true_of (by word)]
      wp_auto
      iapply HΦ
      isplitr
      · ipureintro; rfl
      iexists buf.length - 1, s, body, length
      rw [show s.len - W64 1 = W64 ((buf.length - 1 : Nat) : Int) by word]
      iframe
      ipureintro
      exact ⟨lineSearched_all Hfound, fun h => absurd hsize h, Hleft, Hdata⟩
    · rw [decide_false_of (by word)]
      wp_auto
      iapply HΦ
      isplitr
      · ipureintro; rfl
      iexists searched, s, body, length
      iframe
      ipureintro; exact ⟨Hsearched, Hzero, Hleft, Hdata⟩
  | true =>
  simp only [↓reduceIte] at Hfound
  obtain ⟨line, rest, Hcut, rfl, rfl⟩ := Hfound
  rw [Hcut]
  have Hlen' := Hlen
  simp only [List.length_append, show crlf.length = 2 from rfl] at Hlen'
  dsimp only
  wp_auto
  by_cases Hlong : c.left < line.length + 2
  · rw [ite_eq_right (by omega), decide_true_of (by word)]
    wp_auto
    iapply HΦ
    ipureintro; rfl
  rw [ite_eq_left (by omega), decide_false_of (by word)]
  wp_auto
  rw [ite_eq_left (by word)]
  wp_apply wp_string_before s line _ (W64 (line.length : Int)) (by word) $$ [$Hs] as Hs
  rw [ite_eq_left (by word)]
  wp_auto
  rw [← List.append_assoc]
  icases ownSlice_after s (line ++ crlf) rest (W64 (line.length : Int) + W64 2)
    (by simp only [List.length_append, show crlf.length = 2 from rfl]; word) $$ [$Hs $Hcap]
    with ⟨Hs, Hcap⟩
  iapply HΦ
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  iexists _, body, length
  rw [show W64 (c.left : Int) - (W64 (line.length : Int) + W64 2) =
    W64 ((c.left - (line.length + 2) : Nat) : Int) by word]
  dsimp only [ChunkState.afterLine]
  iframe
  ipureintro
  exact ⟨lineSearched_zero _, fun h => absurd hsize h, Nat.le_trans (Nat.sub_le _ _) Hleft, Hdata⟩

/-- What a method leaves that reads the next part of a chunked body, from the state `c` at `buf`,
and returns `verdict`. -/
def partRead (config : Config) (p request : Loc) (c : ChunkState) (buf : Bytes)
    (verdict : w64) : IProp GF :=
  iprop((⌜verdict = W64 0 ∧ c.read config.words.body buf = .more⌝ ∗
      ∃ searched, atChunks config p request searched c buf) ∨
    (∃ why, ⌜verdict = refusedWith why ∧ c.read config.words.body buf = .bad why⌝) ∨
    ∃ (next : ChunkState) (rest : Bytes), ⌜verdict = W64 2 ∧
      c.Step config.words.body buf next rest⌝ ∗
      atChunks config p request 0 next rest)

theorem wp_requestReader_readSize (config : Config) (p request : Loc) (searched left : Nat)
    (data buf : Bytes) :
    {{ (atChunks config p request searched ⟨false, 0, left, data⟩ buf : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"readSize")) (Val #()))
    {{ (verdict : w64), RET #verdict;
        partRead config p request ⟨false, 0, left, data⟩ buf verdict }} := by
  wp_start as Hp
  have Hread : ChunkState.read config.words.body ⟨false, 0, left, data⟩ buf =
      Wandler.readChunks config.words.body left data buf := rfl
  rw [readChunks_eq] at Hread
  unfold partRead malformed bodyTooLong complete
  wp_auto
  wp_apply wp_requestReader_readLine _ _ _ _ _ _ rfl $$ Hp as %verdict %line Hline
  cases Hl : Wandler.readLine left buf with
  | more =>
    rw [Hl] at Hread
    dsimp only
    icases Hline with ⟨%Hverdict, Hp⟩
    subst Hverdict
    wp_auto
    iapply HΦ
    ileft
    iframe Hp
    ipureintro; exact ⟨rfl, Hread⟩
  | bad why =>
    rw [Hl] at Hread
    dsimp only
    icases Hline with %Hverdict
    subst Hverdict
    rw [decide_false_of (refusedWith_ne_complete why)]
    wp_auto
    iapply HΦ
    iright; ileft
    iexists why
    ipureintro; exact ⟨rfl, Hread⟩
  | done line' rest =>
  rw [Hl] at Hread
  dsimp only at Hread ⊢
  icases Hline with ⟨⟨%Hverdict, %Hsame⟩, Hp⟩
  subst Hverdict Hsame
  wp_auto
  wp_apply wp_chunkSize as %digits %ok %Hsize
  cases ok with
  | false =>
    have Hsize : readChunkSize line = none := Hsize
    rw [Hsize] at Hread
    wp_auto
    iapply HΦ
    iright; ileft
    iexists _
    ipureintro; exact ⟨rfl, Hread⟩
  | true =>
  obtain ⟨Hdigits, Hsize⟩ : digits.all Byte.isHex = true ∧
    readChunkSize line = some (hexadecimal digits) := Hsize
  rw [Hsize] at Hread
  dsimp only at Hread
  unfold atChunks
  icases Hp with ⟨%s, %body, %length, Hp, Hs, Hcap, Hbody, Hbcap,
    ⟨%Hsearched, %Hzero, %Hleft, %Hdata⟩⟩
  icases ownSlice_len $$ Hbody with %Hblen
  dsimp only [ChunkState.afterLine] at Hdata Hleft Hblen ⊢
  wp_auto
  have Hbodylt := config.MaxBody'.isLt
  have Hroom : (config.MaxBody' - body.len).toNat =
      config.words.body - data.length := by
    unfold Config.words at Hdata ⊢; dsimp only at Hdata ⊢; word
  wp_apply wp_parseSize digits _ Hdigits as %n %ok %Hn
  rw [Hroom] at Hn
  cases ok with
  | false =>
    have Hbig : config.words.body - data.length < hexadecimal digits := Hn
    wp_auto
    iapply HΦ
    iright; ileft
    iexists _
    ipureintro
    exact ⟨rfl, Hread.trans (by rw [ite_eq_right (by omega), ite_eq_left (by omega)])⟩
  | true =>
  obtain ⟨Hvalue, Hbound⟩ : n.toNat = hexadecimal digits ∧
    hexadecimal digits ≤ config.words.body - data.length := Hn
  generalize hexadecimal digits = size at *
  obtain rfl : n = W64 (size : Int) := by rw [← Hvalue]; word
  wp_auto
  iapply HΦ
  iright; iright
  iexists ⟨decide (size = 0), size, left - (line.length + 2), data⟩, rest
  isplitr
  · ipureintro
    exact ⟨rfl, ChunkState.step_size Hl Hsize (by omega)⟩
  iexists s, body, length
  rw [show decide (W64 (size : Int) = W64 0) = decide (size = 0) from
    decide_eq_decide.2 (by constructor <;> intro h <;> word)]
  iframe Hp
  iframe
  ipureintro
  exact ⟨Hsearched, fun h => ⟨decide_false_of h, rfl⟩, Hleft, by dsimp only; omega⟩

theorem wp_requestReader_readData (config : Config) (p request : Loc) (searched size left : Nat)
    (data buf : Bytes)
    (hsize : size ≠ 0) :
    {{ (atChunks config p request searched ⟨false, size, left, data⟩ buf : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"readData")) (Val #()))
    {{ (verdict : w64), RET #verdict;
        partRead config p request ⟨false, size, left, data⟩ buf verdict }} := by
  wp_start as Hp
  have Hread : ChunkState.read config.words.body ⟨false, size, left, data⟩ buf =
      readData config.words.body size left data buf := by
    simp only [ChunkState.read, Bool.false_eq_true, ↓reduceIte, hsize]
  unfold readData at Hread
  unfold partRead malformed bodyTooLong needMore complete atChunks
  icases Hp with ⟨%s, %body, %length, Hp, Hs, Hcap, Hbody, Hbcap,
    ⟨%Hsearched, %Hzero, %Hleft, %Hdata⟩⟩
  obtain rfl : searched = 0 := (Hzero hsize).2
  icases ownSlice_len $$ Hs with %Hlen
  icases ownSliceCap_wf $$ Hcap with %Hwf
  dsimp only at Hdata Hleft ⊢
  have Hleft' : left < 2 ^ 64 := Nat.lt_of_le_of_lt Hleft config.MaxOverhead'.isLt
  have Hsize' : size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) Hdata) config.MaxBody'.isLt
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
  · rw [decide_true_of Hshort]
    wp_auto
    iapply HΦ
    ileft
    isplitr
    · ipureintro; exact ⟨rfl, Hread.trans (ite_eq_left Hshort)⟩
    iexists 0, s, body, length
    iframe
    ipureintro; exact ⟨Hsearched, Hzero, Hleft, Hdata⟩
  rw [ite_eq_right Hshort] at Hread
  rw [decide_false_of Hshort]
  wp_auto
  obtain ⟨chunk, b, b', after, rfl, rfl⟩ := chunk_split (Nat.le_of_not_lt Hshort)
  simp only [List.length_append, List.length_cons] at Hlen
  rw [show ((chunk ++ b :: b' :: after).drop chunk.length).take 2 = [b, b'] by simp] at Hread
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
    iright; ileft
    iexists _
    ipureintro; exact ⟨rfl, Hread.trans (ite_eq_right fun h => Hb (List.cons.inj h).1)⟩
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
    iright; ileft
    iexists _
    ipureintro
    exact ⟨rfl, Hread.trans (ite_eq_right fun h => Hb' (List.cons.inj (List.cons.inj h).2).1)⟩
  rw [decide_true_of Hb']
  wp_auto
  subst Hb Hb'
  rw [ite_eq_left (show [W8 13, W8 10] = crlf from rfl)] at Hread
  by_cases Hover : left < 2
  · rw [decide_true_of (by word)]
    wp_auto
    iapply HΦ
    iright; ileft
    iexists .bodyTooLong
    ipureintro
    refine ⟨rfl, Hread.trans ?_⟩
    rw [show left - 2 = 0 by omega, readChunks_eq, readLine_zero]
  rw [decide_false_of (by word)]
  wp_auto
  icases ownSlice_wf $$ Hs with %Hswf
  have hsplit := ownSlice_split_all (GF := GF) (W64 (chunk.length : Int)) s (DFrac.own 1)
    (chunk ++ (crlf ++ after)) (by word)
  rw [show sint.nat (W64 (chunk.length : Int)) = chunk.length by word, List.take_left,
    List.drop_left] at hsplit
  rw [ite_eq_left (by word),
    show chunk ++ W8 13 :: W8 10 :: after = chunk ++ (crlf ++ after) from rfl]
  icases hsplit.1 $$ Hs with ⟨Hchunk, Hrest⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hbody $Hbcap $Hchunk] as %body' ⟨Hbody, Hbcap, Hchunk⟩
  ihave Hs := hsplit.2 $$ [$Hchunk $Hrest]
  rw [ite_eq_left (by word)]
  wp_auto
  rw [← List.append_assoc]
  icases ownSlice_after s (chunk ++ crlf) after (W64 (chunk.length : Int) + W64 2)
    (by rw [List.length_append, show crlf.length = 2 from rfl]; word) $$ [$Hs $Hcap]
    with ⟨Hs, Hcap⟩
  iapply HΦ
  iright; iright
  iexists ⟨false, 0, left - 2, data ++ chunk⟩, after
  isplitr
  · ipureintro
    rw [List.append_assoc]
    exact ⟨rfl, ChunkState.step_data hsize⟩
  iexists _, body', length
  rw [show W64 (left : Int) - W64 2 = W64 ((left - 2 : Nat) : Int) by word]
  iframe Hp
  iframe
  ipureintro
  refine ⟨lineSearched_zero _, fun h => absurd rfl h, ?_, ?_⟩
  · dsimp only; omega
  · simp only [List.length_append]; omega

theorem wp_requestReader_readChunk (config : Config) (p request : Loc) (searched : Nat)
    (c : ChunkState)
    (buf : Bytes) (hended : c.ended = false) :
    {{ (atChunks config p request searched c buf : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"readChunk")) (Val #()))
    {{ (verdict : w64), RET #verdict; partRead config p request c buf verdict }} := by
  wp_start as Hp
  obtain ⟨ended, size, left, data⟩ := c
  obtain rfl : ended = false := hended
  ihave %Hsize : (⌜size < 2 ^ 64⌝ : IProp GF) $$ [Hp]
  · unfold atChunks
    icases Hp with ⟨%s, %body, %length, -, -, -, -, -, ⟨-, -, -, %Hdata⟩⟩
    ipureintro
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) Hdata) config.MaxBody'.isLt
  icases atChunks_open $$ Hp with ⟨%s, %length, %body, Hp, Hback⟩
  wp_auto
  ihave Hp := Hback $$ Hp
  by_cases Hzero : size = 0
  · subst Hzero
    rw [decide_true_of (show W64 ((0 : Nat) : Int) = W64 0 from rfl)]
    wp_auto
    wp_apply wp_requestReader_readSize $$ Hp as %verdict H
    iapply HΦ
    iexact H
  · rw [decide_false_of (by word)]
    wp_auto
    wp_apply wp_requestReader_readData _ _ _ _ _ _ _ _ Hzero $$ Hp as %verdict H
    iapply HΦ
    iexact H

/-- `readChunks` gives the verdict of `parseRequest`: the head and a part of the body have been
read, and it reads the other parts that have arrived. -/
theorem wp_requestReader_readChunks (config : Config) (p : Loc) (bs : Bytes) :
    {{ (inChunks config p bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"readChunks")) (Val #()))
    {{ (verdict : w64) (request : Loc), RET (PairV #verdict #request);
        match Wandler.parseRequest config.words bs with
        | .more => ⌜verdict = W64 0⌝ ∗ ownReader config p bs
        | .bad why => ⌜verdict = refusedWith why⌝
        | .done r rest => ⌜verdict = W64 2⌝ ∗ ownRequest request r ∗
            ownReader config p rest }} := by
  wp_start as Hp
  unfold malformed complete ownReader
  wp_auto
  irename «in» => Hin
  wp_for Hp
  icases Hp with ⟨Hp, Hr, ⟨%Hnull, %Hread⟩⟩
  icases atChunks_open $$ Hp with ⟨%s, %length, %body, Hp, Hback⟩
  cases Hended : c.ended with
  | false =>
    wp_auto
    rw [loop_true]
    wp_auto
    ihave Hp := Hback $$ Hp
    wp_apply wp_requestReader_readChunk _ _ _ _ _ _ Hended $$ Hp as %verdict Hpart
    unfold partRead
    icases Hpart with (⟨⟨%Hverdict, %Hmore⟩, ⟨%searched', Hp⟩⟩ | ⟨%why, %Hverdict, %Hbad⟩ |
      ⟨%next, %rest, ⟨%Hverdict, %Hstep⟩, Hp⟩)
    · subst Hverdict
      wp_auto
      wp_for_post
      iapply HΦ
      rw [Hread.parse, Hmore]
      dsimp only [Parse.asBodyOf]
      isplitr
      · ipureintro; rfl
      iright; iright
      unfold inChunks
      iexists request, searched', c, buf, r
      iframe
      ipureintro; exact ⟨Hnull, Hread⟩
    · subst Hverdict
      rw [decide_false_of (refusedWith_ne_complete why)]
      wp_auto
      wp_for_post
      iapply HΦ
      rw [Hread.parse, Hbad]
      dsimp only [Parse.asBodyOf]
      ipureintro; rfl
    · subst Hverdict
      wp_auto
      wp_for_post
      iframe
      unfold inChunks
      iexists request, 0, next, rest, r
      iframe
      ipureintro; exact ⟨Hnull, Hread.next Hstep⟩
  | true =>
  wp_auto
  rw [loop_false]
  wp_auto
  ihave Hp := Hback $$ Hp
  ihave %Hsize : (⌜c.size = 0⌝ : IProp GF) $$ [Hp]
  · unfold atChunks
    icases Hp with ⟨%s, %body, %length, -, -, -, -, -, ⟨-, %Hzero, -, -⟩⟩
    ipureintro
    refine Decidable.byContradiction fun h => ?_
    have := (Hzero h).1
    rw [Hended] at this; cases this
  ihave HI : (∃ (searched : Nat) (c : ChunkState) (buf : Bytes),
      "Hin" ∷ in_ptr ↦ p ∗ "Hp" ∷ atChunks config p request searched c buf ∗
      "%Hc" ∷ ⌜c.ended = true ∧ c.size = 0 ∧ ChunksRead config.words bs r c buf⌝
        : IProp GF) $$ [Hin Hp]
  · iexists searched, c, buf
    iframe
    ipureintro; exact ⟨Hended, Hsize, Hread⟩
  clear Hended Hsize Hread
  clear searched c buf
  wp_for HI
  obtain ⟨Hended, Hsize, Hread⟩ := Hc
  have Hparse := Hread.parse
  rw [show c.read config.words.body buf = Wandler.readTrailers c.left c.data buf by
    simp only [ChunkState.read, Hended, ↓reduceIte], readTrailers_eq] at Hparse
  wp_apply wp_requestReader_readLine _ _ _ _ _ _ Hsize $$ Hp as %verdict %line Hline
  cases Hl : Wandler.readLine c.left buf with
  | more =>
    rw [Hl] at Hparse
    dsimp only [Parse.asBodyOf] at Hparse ⊢
    icases Hline with ⟨%Hverdict, ⟨%searched', Hp⟩⟩
    subst Hverdict
    wp_auto
    wp_for_post
    iapply HΦ
    rw [Hparse]
    isplitr
    · ipureintro; rfl
    iright; iright
    unfold inChunks
    iexists request, searched', c, buf, r
    iframe
    ipureintro; exact ⟨Hnull, Hread⟩
  | bad why =>
    rw [Hl] at Hparse
    dsimp only [Parse.asBodyOf] at Hparse ⊢
    icases Hline with %Hverdict
    subst Hverdict
    rw [decide_false_of (refusedWith_ne_complete why)]
    wp_auto
    wp_for_post
    iapply HΦ
    rw [Hparse]
    ipureintro; rfl
  | done line' rest =>
  rw [Hl] at Hparse
  dsimp only at Hparse ⊢
  icases Hline with ⟨⟨%Hverdict, %Hsame⟩, Hp⟩
  subst Hverdict Hsame
  wp_auto
  by_cases Hempty : line = []
  · rw [ite_eq_left Hempty] at Hparse
    dsimp only [Parse.asBodyOf] at Hparse
    erw [decide_true_of Hempty]
    unfold atChunks
    dsimp only [ChunkState.afterLine]
    icases Hp with ⟨%s, %body, %length, Hp, Hs, Hcap, Hbody, Hbcap, -⟩
    wp_auto
    wp_apply wp_bytes_to_string body c.data _ $$ [$Hbody] as Hbody
    wp_apply wp_requestReader_finish $$ [$Hp $Hr $Hs $Hcap] as ⟨Hr, Hp⟩
    wp_for_post
    iapply HΦ
    rw [Hparse]
    isplitr
    · ipureintro; rfl
    isplitl [Hr]
    · iexact Hr
    ileft; iexact Hp
  rw [ite_eq_right Hempty] at Hparse
  erw [decide_false_of Hempty]
  wp_auto
  wp_apply wp_parseField as %field %ok %Hfield
  cases ok with
  | false =>
    have Hfield : readField line = none := Hfield
    rw [Hfield] at Hparse
    simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte, Parse.asBodyOf] at Hparse
    wp_auto
    wp_for_post
    iapply HΦ
    rw [Hparse]
    ipureintro; rfl
  | true =>
    obtain ⟨field', Hfield, -⟩ : ∃ field', readField line = some field' ∧ _ := Hfield
    wp_auto
    wp_for_post
    iframe
    iexists 0, c.afterLine line.length, rest
    iframe
    ipureintro
    exact ⟨Hended, Hsize,
      Hread.next (ChunkState.step_trailer Hended Hl Hempty (by rw [Hfield]; rfl))⟩

/-- `next` computes `parseRequest`. -/
theorem wp_requestReader_next (config : Config) (p : Loc) (bs : Bytes) :
    {{ (ownReader config p bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"next")) (Val #()))
    {{ (verdict : w64) (request : Loc), RET (PairV #verdict #request);
        match Wandler.parseRequest config.words bs with
        | .more => ⌜verdict = W64 0⌝ ∗ ownReader config p bs
        | .bad why => ⌜verdict = refusedWith why⌝
        | .done r rest => ⌜verdict = W64 2⌝ ∗ ownRequest request r ∗
            ownReader config p rest }} := by
  wp_start as Hp
  iunfold ownReader at Hp
  icases Hp with (Hp | Hp | Hp)
  · ihave Hp : (∃ s searched length chunked left ended size,
        p ↦ readerWith config s [] searched null length chunked slice.nil left ended size ∗
        (p ↦ readerWith config s [] searched null length chunked slice.nil left ended size -∗
          beforeHead config p bs) : IProp GF) $$ [Hp]
    · unfold beforeHead
      icases Hp with ⟨%s, %searched, %length, %chunked, %left, %ended, %size, Hp, Hrest⟩
      iexists s, W64 (searched : Int), length, chunked, left, ended, size
      iframe Hp
      iintro Hp
      iexists s, searched, length, chunked, left, ended, size
      iframe
    icases Hp with ⟨%s, %searched, %length, %chunked, %left, %ended, %size, Hp, Hback⟩
    wp_auto
    ihave Hp := Hback $$ Hp
    wp_apply wp_requestReader_readHead $$ Hp as %verdict Hhead
    icases Hhead with (⟨⟨%Hverdict, %Hparse⟩, Hp⟩ | ⟨%why, %Hverdict, %Hparse⟩ |
      ⟨%Hverdict, (Hp | Hp)⟩)
    · subst Hverdict
      rw [Hparse, decide_false_of (by decide)]
      wp_auto
      iapply HΦ
      isplitr
      · ipureintro; rfl
      unfold ownReader; ileft; iexact Hp
    · subst Hverdict
      rw [Hparse, decide_false_of (refusedWith_ne_complete why)]
      wp_auto
      iapply HΦ
      ipureintro; rfl
    · subst Hverdict
      icases afterHead_open $$ Hp with ⟨%s, %more, %request, %length, %left, %ended, %size, -, Hp,
        Hback⟩
      rw [decide_true_of rfl]
      wp_auto
      ihave Hp := Hback $$ Hp
      wp_apply wp_requestReader_readBody $$ Hp as %verdict %request H
      iapply HΦ
      cases Wandler.parseRequest config.words bs with
      | more => iexact H
      | bad _ => iexfalso; iexact H
      | done r rest => iexact H
    · subst Hverdict
      icases inChunks_open $$ Hp with ⟨%s, %searched, %request, %length, %body, %left, %ended,
        %size, -, Hp, Hback⟩
      rw [decide_true_of rfl]
      wp_auto
      ihave Hp := Hback $$ Hp
      wp_apply wp_requestReader_readChunks $$ Hp as %verdict %request H
      iapply HΦ
      iexact H
  · icases afterHead_open $$ Hp with ⟨%s, %more, %request, %length, %left, %ended, %size, %Hnull, Hp,
      Hback⟩
    wp_auto
    rw [decide_false_of Hnull]
    wp_auto
    ihave Hp := Hback $$ Hp
    wp_apply wp_requestReader_readBody $$ Hp as %verdict %request H
    iapply HΦ
    cases Wandler.parseRequest config.words bs with
    | more => iexact H
    | bad _ => iexfalso; iexact H
    | done r rest => iexact H
  · icases inChunks_open $$ Hp with ⟨%s, %searched, %request, %length, %body, %left, %ended, %size,
      %Hnull, Hp, Hback⟩
    wp_auto
    rw [decide_false_of Hnull]
    wp_auto
    ihave Hp := Hback $$ Hp
    wp_apply wp_requestReader_readChunks $$ Hp as %verdict %request H
    iapply HΦ
    iexact H

theorem wp_newReader (config : Config) :
    {{ (True : IProp GF) }} (App (Val (@! newReader)) (Val #config))
    {{ (p : Loc), RET #p; ownReader config p [] }} := by
  wp_start
  wp_auto
  iapply HΦ
  unfold ownReader beforeHead
  ileft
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
