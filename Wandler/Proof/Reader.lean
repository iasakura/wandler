/-
The methods of `requestReader` compute `parseRequest` of `Wandler/Http/Message.lean`, on the bytes
that have arrived after the last request that the reader returned.
-/
module

public import Wandler.Http.Incremental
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

/-- The reader at `p` has the bytes `bs`, which have arrived after the last request that it
returned, and it has not found the end of a head in them. -/
def beforeHead (p : Loc) (bs : Bytes) : IProp GF :=
  iprop(∃ (s : GoSlice) (searched : Nat) (length : w64) (chunked : Bool) (left : w64)
      (ended : Bool) (size : w64),
    p ↦ requestReader.mk s (W64 (searched : Int)) null length chunked slice.nil left ended size ∗
    s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) ∗ ⌜Searched bs searched⌝)

/-- The reader at `p` has the bytes `bs`. It has read the head at their start, which says that the
body has `n` bytes, and `buf` is what follows the head. -/
def afterHead (p : Loc) (bs : Bytes) : IProp GF :=
  iprop(∃ (s : GoSlice) (buf : Bytes) (request : Loc) (r : Wandler.Request) (n : Nat) (left : w64)
      (ended : Bool) (size : w64),
    p ↦ requestReader.mk s (W64 0) request (W64 (n : Int)) false slice.nil left ended size ∗
    s ↦* buf ∗ ownSliceCap w8 s (DFrac.own 1) ∗ ownRequest request r ∗
    ⌜request ≠ null ∧ n ≤ Wandler.maxBody ∧ HeadRead bs r (.length n) buf⌝)

/-- The reader at `p` has read the chunked body of the request at `request` up to the state `c`.
`buf` is what follows. If a line is next, no line ends in the first `searched` bytes of `buf`. -/
def atChunks (p request : Loc) (searched : Nat) (c : ChunkState) (buf : Bytes) : IProp GF :=
  iprop(∃ (s body : GoSlice) (length : w64),
    p ↦ requestReader.mk s (W64 (searched : Int)) request length true body (W64 (c.left : Int))
      c.ended (W64 (c.size : Int)) ∗
    s ↦* buf ∗ ownSliceCap w8 s (DFrac.own 1) ∗
    body ↦* c.data ∗ ownSliceCap w8 body (DFrac.own 1) ∗
    ⌜LineSearched buf searched ∧ (c.size ≠ 0 → c.ended = false ∧ searched = 0) ∧
      c.left ≤ Wandler.maxOverhead ∧ c.data.length + c.size ≤ Wandler.maxBody⌝)

/-- The reader at `p` has the bytes `bs`. It has read the head at their start, which says that the
body is chunked, and a part of the body. -/
def inChunks (p : Loc) (bs : Bytes) : IProp GF :=
  iprop(∃ (request : Loc) (searched : Nat) (c : ChunkState) (buf : Bytes) (r : Wandler.Request),
    atChunks p request searched c buf ∗ ownRequest request r ∗
    ⌜request ≠ null ∧ ChunksRead bs r c buf⌝)

/-- The reader at `p` has the bytes `bs`, which have arrived after the last request that it
returned. -/
def ownReader (p : Loc) (bs : Bytes) : IProp GF :=
  iprop(beforeHead p bs ∨ afterHead p bs ∨ inChunks p bs)

omit package_sem in
/-- The fields of a reader in a chunked body. -/
theorem atChunks_open (p request : Loc) (searched : Nat) (c : ChunkState) (buf : Bytes) :
    (atChunks p request searched c buf : IProp GF) ⊢ ∃ s length body,
      p ↦ requestReader.mk s (W64 (searched : Int)) request length true body (W64 (c.left : Int))
        c.ended (W64 (c.size : Int)) ∗
      (p ↦ requestReader.mk s (W64 (searched : Int)) request length true body (W64 (c.left : Int))
        c.ended (W64 (c.size : Int)) -∗ atChunks p request searched c buf) := by
  unfold atChunks
  iintro ⟨%s, %body, %length, Hp, Hrest⟩
  iexists s, length, body
  iframe Hp
  iintro Hp
  iexists s, body, length
  iframe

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

theorem wp_requestReader_add (p : Loc) (bs : Bytes) (data : GoString) :
    {{ (ownReader p bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"add")) (Val #data))
    {{ RET #(); ownReader p (bs ++ data) }} := by
  wp_start as Hp
  unfold ownReader
  wp_auto
  icases Hp with (Hp | Hp | Hp)
  · unfold beforeHead
    icases Hp with ⟨%s, %searched, %length, %chunked, %left, %ended, %size, Hp, Hs, Hcap,
      %Hsearched⟩
    wp_auto
    wp_apply wp_string_to_bytes as %bytes ⟨Hbytes, -⟩
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hbytes] as %s' ⟨Hs, Hcap, -⟩
    iapply HΦ
    ileft
    iexists s', searched, length, chunked, left, ended, size
    iframe
    ipureintro; exact Hsearched.append data
  · unfold afterHead
    icases Hp with ⟨%s, %buf, %request, %r, %n, %left, %ended, %size, Hp, Hs, Hcap, Hr,
      ⟨%Hnull, %Hn, %Hread⟩⟩
    wp_auto
    wp_apply wp_string_to_bytes as %bytes ⟨Hbytes, -⟩
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hbytes] as %s' ⟨Hs, Hcap, -⟩
    iapply HΦ
    iright; ileft
    iexists s', buf ++ data, request, r, n, left, ended, size
    iframe
    ipureintro; exact ⟨Hnull, Hn, Hread.append data⟩
  · unfold inChunks atChunks
    icases Hp with ⟨%request, %searched, %c, %buf, %r, ⟨%s, %body, %length, Hp, Hs, Hcap, Hbody,
      Hbcap, ⟨%Hsearched, %Hc⟩⟩, Hr, ⟨%Hnull, %Hread⟩⟩
    wp_auto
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

theorem wp_requestReader_isEmpty (p : Loc) (bs : Bytes) :
    {{ (ownReader p bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"isEmpty")) (Val #()))
    {{ RET #(decide (bs = [])); ownReader p bs }} := by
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
    icases Hp with ⟨%s, %buf, %request, %r, %n, %left, %ended, %size, Hp, Hs, Hcap, Hr,
      ⟨%Hnull, %Hn, %Hread⟩⟩
    wp_auto
    rw [decide_false_of Hnull]
    wp_auto
    rw [decide_false_of Hread.ne_nil]
    iapply HΦ
    iright; ileft
    unfold afterHead
    iexists s, buf, request, r, n, left, ended, size
    iframe
    ipureintro; exact ⟨Hnull, Hn, Hread⟩
  · iunfold inChunks at Hp
    icases Hp with ⟨%request, %searched, %c, %buf, %r, Hp, Hr, ⟨%Hnull, %Hread⟩⟩
    icases atChunks_open $$ Hp with ⟨%s, %length, %body, Hp, Hback⟩
    wp_auto
    rw [decide_false_of Hnull]
    wp_auto
    rw [decide_false_of Hread.1]
    iapply HΦ
    iright; iright
    unfold inChunks
    iexists request, searched, c, buf, r
    iframe Hr
    isplitl
    · iapply Hback $$ Hp
    · ipureintro; exact ⟨Hnull, Hread⟩

theorem wp_requestReader_readHead (p : Loc) (bs : Bytes) :
    {{ (beforeHead p bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"readHead")) (Val #()))
    {{ (verdict : w64), RET #verdict;
        (⌜verdict = W64 0 ∧ Wandler.parseRequest bs = .more⌝ ∗ beforeHead p bs) ∨
        ⌜verdict = W64 1 ∧ Wandler.parseRequest bs = .bad⌝ ∨
        (⌜verdict = W64 2⌝ ∗ (afterHead p bs ∨ inChunks p bs)) }} := by
  wp_start as Hp
  iunfold beforeHead at Hp
  icases Hp with ⟨%s, %searched, %length, %chunked, %left, %ended, %size, Hp, Hs, Hcap, %Hsearched⟩
  icases ownSlice_len $$ Hs with %Hlen
  unfold refused needMore complete github_com.iasakura.wandler.maxOverhead
  wp_auto
  wp_apply wp_headEnd s bs searched Hsearched $$ [$Hs] as %i %found ⟨Hs, %Hfound⟩
  cases found with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at Hfound
    have Hparse := parseRequest_none Hfound
    wp_auto
    by_cases Hlong : Wandler.maxHead ≤ bs.length
    · rw [ite_eq_left Hlong] at Hparse
      rw [decide_true_of (by unfold Wandler.maxHead at Hlong; word)]
      wp_auto
      iapply HΦ
      iright; ileft
      ipureintro; exact ⟨rfl, Hparse⟩
    rw [ite_eq_right Hlong] at Hparse
    rw [decide_false_of (by unfold Wandler.maxHead at Hlong; word)]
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
  by_cases Hlong : Wandler.maxHead < head.length + 4
  · rw [decide_true_of (by unfold Wandler.maxHead at Hlong; word)]
    wp_auto
    iapply HΦ
    iright; ileft
    ipureintro; exact ⟨rfl, parseRequest_badHead Hsplit (.inl Hlong)⟩
  rw [decide_false_of (by unfold Wandler.maxHead at Hlong; word)]
  wp_auto
  rw [ite_eq_left (by word), Hbs]
  wp_apply wp_string_before s head _ (W64 (head.length : Int)) (by word) $$ [$Hs] as Hs
  wp_apply wp_parseHead as %request %n %chunked' %ok Hr
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hr with %Hread
    wp_auto
    iapply HΦ
    iright; ileft
    ipureintro; exact ⟨rfl, Hbs ▸ parseRequest_badHead Hsplit (.inr Hread)⟩
  | true =>
  simp only [↓reduceIte]
  icases Hr with ⟨%r, ⟨%Hread, %Hn⟩, Hr⟩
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
    iexists _, rest, request, r, n, _, _, _
    iframe
    ipureintro
    refine ⟨Hnull, Hn rfl, head, ?_, by omega, Hread⟩
    rw [List.append_assoc, ← Hbs]; exact Hsplit
  | true =>
    have Hhead : HeadRead (head ++ crlf2 ++ rest) r .chunked rest :=
      ⟨head, by rw [List.append_assoc, ← Hbs]; exact Hsplit, by omega, Hread⟩
    iright
    unfold inChunks atChunks
    iexists request, 0, .start, rest, r
    iframe Hr
    isplitl
    · iexists _, slice.nil, W64 (n : Int)
      rw [show W64 ((ChunkState.start.left : Nat) : Int) = W64 1048576 from rfl,
        show W64 ((ChunkState.start.size : Nat) : Int) = W64 0 from rfl,
        show ChunkState.start.ended = false from rfl, show ChunkState.start.data = [] from rfl]
      iframe
      isplitl []
      · iapply ownSlice_nil
      isplitl []
      · iapply ownSliceCap_nil
      ipureintro
      exact ⟨lineSearched_zero _, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, Nat.zero_le _⟩
    · ipureintro; exact ⟨Hnull, Hhead.chunksRead⟩

/-- `finish` gives the request its body. The reader goes on with what follows it. -/
theorem wp_requestReader_finish (p request : Loc) (s sbody srest : GoSlice) (length left size : w64)
    (chunked ended : Bool) (r : Wandler.Request) (body : GoString) (rest : Bytes) :
    {{ (p ↦ requestReader.mk s (W64 0) request length chunked sbody left ended size ∗
        ownRequest request r ∗ srest ↦* rest ∗ ownSliceCap w8 srest (DFrac.own 1) : IProp GF) }}
      (App (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"finish")) (Val #body))
        (Val #srest))
    {{ RET #request; ownRequest request { r with body } ∗ beforeHead p rest }} := by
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
theorem wp_requestReader_readBody (p : Loc) (bs : Bytes) :
    {{ (afterHead p bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"readBody")) (Val #()))
    {{ (verdict : w64) (request : Loc), RET (PairV #verdict #request);
        match Wandler.parseRequest bs with
        | .more => ⌜verdict = W64 0⌝ ∗ ownReader p bs
        | .bad => False
        | .done r rest => ⌜verdict = W64 2⌝ ∗ ownRequest request r ∗ ownReader p rest }} := by
  wp_start as Hp
  iunfold afterHead at Hp
  icases Hp with ⟨%s, %buf, %request, %r, %n, %left, %ended, %size, Hp, Hs, Hcap, Hr,
    ⟨%Hnull, %Hn, %Hread⟩⟩
  icases ownSlice_len $$ Hs with %Hlen
  icases ownSliceCap_wf $$ Hcap with %Hwf
  have Hn' := Hn
  unfold Wandler.maxBody at Hn'
  rw [Hread.parse_length]
  unfold needMore complete ownReader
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
    iexists s, buf, request, r, n, left, ended, size
    iframe
    ipureintro; exact ⟨Hnull, Hn, Hread⟩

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
theorem wp_requestReader_readLine (p request : Loc) (searched : Nat) (c : ChunkState) (buf : Bytes)
    (hsize : c.size = 0) :
    {{ (atChunks p request searched c buf : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"readLine")) (Val #()))
    {{ (verdict : w64) (line : GoString), RET (PairV #verdict #line);
        match Wandler.readLine c.left buf with
        | .more => ⌜verdict = W64 0⌝ ∗ ∃ searched, atChunks p request searched c buf
        | .bad => ⌜verdict = W64 1⌝
        | .done line' rest => ⌜verdict = W64 2 ∧ line = line'⌝ ∗
            atChunks p request 0 (c.afterLine line.length) rest }} := by
  wp_start as Hp
  unfold atChunks
  icases Hp with ⟨%s, %body, %length, Hp, Hs, Hcap, Hbody, Hbcap,
    ⟨%Hsearched, %Hzero, %Hleft, %Hdata⟩⟩
  icases ownSlice_len $$ Hs with %Hlen
  icases ownSliceCap_wf $$ Hcap with %Hwf
  have Hleft' := Hleft
  unfold Wandler.maxOverhead at Hleft'
  unfold refused needMore complete Wandler.readLine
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
def partRead (p request : Loc) (c : ChunkState) (buf : Bytes) (verdict : w64) : IProp GF :=
  iprop((⌜verdict = W64 0 ∧ c.read buf = .more⌝ ∗ ∃ searched, atChunks p request searched c buf) ∨
    ⌜verdict = W64 1 ∧ c.read buf = .bad⌝ ∨
    ∃ (next : ChunkState) (rest : Bytes), ⌜verdict = W64 2 ∧ c.Step buf next rest⌝ ∗
      atChunks p request 0 next rest)

theorem wp_requestReader_readSize (p request : Loc) (searched left : Nat) (data buf : Bytes) :
    {{ (atChunks p request searched ⟨false, 0, left, data⟩ buf : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"readSize")) (Val #()))
    {{ (verdict : w64), RET #verdict;
        partRead p request ⟨false, 0, left, data⟩ buf verdict }} := by
  wp_start as Hp
  have Hread : ChunkState.read ⟨false, 0, left, data⟩ buf = Wandler.readChunks left data buf := rfl
  rw [readChunks_eq] at Hread
  unfold partRead refused complete github_com.iasakura.wandler.maxBody
  wp_auto
  wp_apply wp_requestReader_readLine _ _ _ _ _ rfl $$ Hp as %verdict %line Hline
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
  | bad =>
    rw [Hl] at Hread
    dsimp only
    icases Hline with %Hverdict
    subst Hverdict
    wp_auto
    iapply HΦ
    iright; ileft
    ipureintro; exact ⟨rfl, Hread⟩
  | done line' rest =>
  rw [Hl] at Hread
  dsimp only at Hread ⊢
  icases Hline with ⟨⟨%Hverdict, %Hsame⟩, Hp⟩
  subst Hverdict Hsame
  wp_auto
  wp_apply wp_chunkSize as %n %ok %Hsize
  unfold atChunks
  icases Hp with ⟨%s, %body, %length, Hp, Hs, Hcap, Hbody, Hbcap,
    ⟨%Hsearched, %Hzero, %Hleft, %Hdata⟩⟩
  icases ownSlice_len $$ Hbody with %Hblen
  unfold Wandler.maxBody at Hsize Hread Hdata
  dsimp only [ChunkState.afterLine] at Hdata Hleft Hblen ⊢
  cases ok with
  | false =>
    wp_auto
    iapply HΦ
    iright; ileft
    ipureintro
    refine ⟨rfl, Hread.trans ?_⟩
    cases Hs : readChunkSize line with
    | none => rfl
    | some size =>
      have Hbig : 1048576 < size := Hsize size Hs
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  | true =>
  obtain ⟨size, Hsize, rfl, Hbound⟩ : ∃ size, readChunkSize line = some size ∧
    n = W64 (size : Int) ∧ size ≤ 1048576 := Hsize
  rw [Hsize] at Hread
  dsimp only at Hread
  wp_auto
  by_cases Hmax : 1048576 < data.length + size
  · rw [decide_true_of (by word)]
    wp_auto
    iapply HΦ
    iright; ileft
    ipureintro
    exact ⟨rfl, Hread.trans (by rw [ite_eq_right (by omega), ite_eq_left Hmax])⟩
  rw [decide_false_of (by word)]
  wp_auto
  iapply HΦ
  iright; iright
  iexists ⟨decide (size = 0), size, left - (line.length + 2), data⟩, rest
  isplitr
  · ipureintro
    exact ⟨rfl, ChunkState.step_size Hl Hsize (by unfold Wandler.maxBody; omega)⟩
  iexists s, body, length
  rw [show decide (W64 (size : Int) = W64 0) = decide (size = 0) from
    decide_eq_decide.2 (by constructor <;> intro h <;> word)]
  iframe Hp
  iframe
  ipureintro
  exact ⟨Hsearched, fun h => ⟨decide_false_of h, rfl⟩, Hleft,
    by unfold Wandler.maxBody; dsimp only; omega⟩

theorem wp_requestReader_readData (p request : Loc) (searched size left : Nat) (data buf : Bytes)
    (hsize : size ≠ 0) :
    {{ (atChunks p request searched ⟨false, size, left, data⟩ buf : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"readData")) (Val #()))
    {{ (verdict : w64), RET #verdict;
        partRead p request ⟨false, size, left, data⟩ buf verdict }} := by
  wp_start as Hp
  have Hread : ChunkState.read ⟨false, size, left, data⟩ buf = readData size left data buf := by
    simp only [ChunkState.read, Bool.false_eq_true, ↓reduceIte, hsize]
  unfold readData at Hread
  unfold partRead refused needMore complete atChunks
  icases Hp with ⟨%s, %body, %length, Hp, Hs, Hcap, Hbody, Hbcap,
    ⟨%Hsearched, %Hzero, %Hleft, %Hdata⟩⟩
  obtain rfl : searched = 0 := (Hzero hsize).2
  icases ownSlice_len $$ Hs with %Hlen
  icases ownSliceCap_wf $$ Hcap with %Hwf
  have Hdata' := Hdata
  have Hleft' := Hleft
  unfold Wandler.maxBody at Hdata'
  unfold Wandler.maxOverhead at Hleft'
  dsimp only at Hdata Hdata' Hleft Hleft' ⊢
  wp_auto
  by_cases Hshort : buf.length < size + 2
  · rw [decide_true_of (by word)]
    wp_auto
    iapply HΦ
    ileft
    isplitr
    · ipureintro; exact ⟨rfl, Hread.trans (ite_eq_left Hshort)⟩
    iexists 0, s, body, length
    iframe
    ipureintro; exact ⟨Hsearched, Hzero, Hleft, Hdata⟩
  rw [ite_eq_right Hshort] at Hread
  rw [decide_false_of (by word)]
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

theorem wp_requestReader_readChunk (p request : Loc) (searched : Nat) (c : ChunkState)
    (buf : Bytes) (hended : c.ended = false) :
    {{ (atChunks p request searched c buf : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"readChunk")) (Val #()))
    {{ (verdict : w64), RET #verdict; partRead p request c buf verdict }} := by
  wp_start as Hp
  obtain ⟨ended, size, left, data⟩ := c
  obtain rfl : ended = false := hended
  ihave %Hsize : (⌜size < 2 ^ 32⌝ : IProp GF) $$ [Hp]
  · unfold atChunks
    icases Hp with ⟨%s, %body, %length, -, -, -, -, -, ⟨-, -, -, %Hdata⟩⟩
    ipureintro
    unfold Wandler.maxBody at Hdata
    dsimp only at Hdata
    omega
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
    wp_apply wp_requestReader_readData _ _ _ _ _ _ _ Hzero $$ Hp as %verdict H
    iapply HΦ
    iexact H

/-- `readChunks` gives the verdict of `parseRequest`: the head and a part of the body have been
read, and it reads the other parts that have arrived. -/
theorem wp_requestReader_readChunks (p : Loc) (bs : Bytes) :
    {{ (inChunks p bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"readChunks")) (Val #()))
    {{ (verdict : w64) (request : Loc), RET (PairV #verdict #request);
        match Wandler.parseRequest bs with
        | .more => ⌜verdict = W64 0⌝ ∗ ownReader p bs
        | .bad => ⌜verdict = W64 1⌝
        | .done r rest => ⌜verdict = W64 2⌝ ∗ ownRequest request r ∗ ownReader p rest }} := by
  wp_start as Hp
  unfold refused complete ownReader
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
    wp_apply wp_requestReader_readChunk _ _ _ _ _ Hended $$ Hp as %verdict Hpart
    unfold partRead
    icases Hpart with (⟨⟨%Hverdict, %Hmore⟩, ⟨%searched', Hp⟩⟩ | ⟨%Hverdict, %Hbad⟩ |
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
      "Hin" ∷ in_ptr ↦ p ∗ "Hp" ∷ atChunks p request searched c buf ∗
      "%Hc" ∷ ⌜c.ended = true ∧ c.size = 0 ∧ ChunksRead bs r c buf⌝ : IProp GF) $$ [Hin Hp]
  · iexists searched, c, buf
    iframe
    ipureintro; exact ⟨Hended, Hsize, Hread⟩
  clear Hended Hsize Hread
  clear searched c buf
  wp_for HI
  obtain ⟨Hended, Hsize, Hread⟩ := Hc
  have Hparse := Hread.parse
  rw [show c.read buf = Wandler.readTrailers c.left c.data buf by
    simp only [ChunkState.read, Hended, ↓reduceIte], readTrailers_eq] at Hparse
  wp_apply wp_requestReader_readLine _ _ _ _ _ Hsize $$ Hp as %verdict %line Hline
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
  | bad =>
    rw [Hl] at Hparse
    dsimp only [Parse.asBodyOf] at Hparse ⊢
    icases Hline with %Hverdict
    subst Hverdict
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

omit package_sem in
/-- The fields of a reader that has read a head. -/
theorem afterHead_open (p : Loc) (bs : Bytes) :
    (afterHead p bs : IProp GF) ⊢ ∃ s request length left ended size, ⌜request ≠ null⌝ ∗
      p ↦ requestReader.mk s (W64 0) request length false slice.nil left ended size ∗
      (p ↦ requestReader.mk s (W64 0) request length false slice.nil left ended size -∗
        afterHead p bs) := by
  unfold afterHead
  iintro ⟨%s, %buf, %request, %r, %n, %left, %ended, %size, Hp, Hs, Hcap, Hr,
    ⟨%Hnull, %Hn, %Hread⟩⟩
  iexists s, request, W64 (n : Int), left, ended, size
  iframe Hp
  isplitr
  · ipureintro; exact Hnull
  iintro Hp
  iexists s, buf, request, r, n, left, ended, size
  iframe
  ipureintro; exact ⟨Hnull, Hn, Hread⟩

omit package_sem in
/-- The fields of a reader that has read a part of a chunked body. -/
theorem inChunks_open (p : Loc) (bs : Bytes) :
    (inChunks p bs : IProp GF) ⊢ ∃ s searched request length body left ended size,
      ⌜request ≠ null⌝ ∗
      p ↦ requestReader.mk s searched request length true body left ended size ∗
      (p ↦ requestReader.mk s searched request length true body left ended size -∗
        inChunks p bs) := by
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

/-- `next` computes `parseRequest`. -/
theorem wp_requestReader_next (p : Loc) (bs : Bytes) :
    {{ (ownReader p bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"next")) (Val #()))
    {{ (verdict : w64) (request : Loc), RET (PairV #verdict #request);
        match Wandler.parseRequest bs with
        | .more => ⌜verdict = W64 0⌝ ∗ ownReader p bs
        | .bad => ⌜verdict = W64 1⌝
        | .done r rest => ⌜verdict = W64 2⌝ ∗ ownRequest request r ∗ ownReader p rest }} := by
  wp_start as Hp
  iunfold ownReader at Hp
  icases Hp with (Hp | Hp | Hp)
  · ihave Hp : (∃ s searched length chunked left ended size,
        p ↦ requestReader.mk s searched null length chunked slice.nil left ended size ∗
        (p ↦ requestReader.mk s searched null length chunked slice.nil left ended size -∗
          beforeHead p bs) : IProp GF) $$ [Hp]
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
    icases Hhead with (⟨⟨%Hverdict, %Hparse⟩, Hp⟩ | ⟨%Hverdict, %Hparse⟩ | ⟨%Hverdict, (Hp | Hp)⟩)
    · subst Hverdict
      rw [Hparse, decide_false_of (by decide)]
      wp_auto
      iapply HΦ
      isplitr
      · ipureintro; rfl
      unfold ownReader; ileft; iexact Hp
    · subst Hverdict
      rw [Hparse, decide_false_of (by decide)]
      wp_auto
      iapply HΦ
      ipureintro; rfl
    · subst Hverdict
      icases afterHead_open $$ Hp with ⟨%s, %request, %length, %left, %ended, %size, -, Hp, Hback⟩
      rw [decide_true_of rfl]
      wp_auto
      ihave Hp := Hback $$ Hp
      wp_apply wp_requestReader_readBody $$ Hp as %verdict %request H
      iapply HΦ
      cases Wandler.parseRequest bs with
      | more => iexact H
      | bad => iexfalso; iexact H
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
  · icases afterHead_open $$ Hp with ⟨%s, %request, %length, %left, %ended, %size, %Hnull, Hp,
      Hback⟩
    wp_auto
    rw [decide_false_of Hnull]
    wp_auto
    ihave Hp := Hback $$ Hp
    wp_apply wp_requestReader_readBody $$ Hp as %verdict %request H
    iapply HΦ
    cases Wandler.parseRequest bs with
    | more => iexact H
    | bad => iexfalso; iexact H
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

omit package_sem in
/-- `&requestReader{}` -/
theorem ownReader_new (p : Loc) :
    (p ↦ (zero_val requestReader) : IProp GF) ⊢ ownReader p [] := by
  rw [show (zero_val requestReader) =
    requestReader.mk slice.nil (W64 0) null (W64 0) false slice.nil (W64 0) false (W64 0) from rfl]
  unfold ownReader beforeHead
  iintro Hp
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
