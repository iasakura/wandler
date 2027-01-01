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
  iprop(∃ (s : GoSlice) (searched : Nat) (length : w64) (chunked : Bool),
    p ↦ requestReader.mk s (W64 (searched : Int)) null length chunked slice.nil ∗
    s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) ∗ ⌜Searched bs searched⌝)

/-- The reader at `p` has the bytes `bs`. It has read the head at their start, which says that the
body has `n` bytes, and `buf` is what follows the head. -/
def afterHead (p : Loc) (bs : Bytes) : IProp GF :=
  iprop(∃ (s : GoSlice) (buf : Bytes) (request : Loc) (r : Wandler.Request) (n : Nat),
    p ↦ requestReader.mk s (W64 0) request (W64 (n : Int)) false slice.nil ∗
    s ↦* buf ∗ ownSliceCap w8 s (DFrac.own 1) ∗ ownRequest request r ∗
    ⌜request ≠ null ∧ n ≤ Wandler.maxBody ∧ HeadRead bs r (.length n) buf⌝)

/-- The reader at `p` has the bytes `bs`. It has read the head at their start, which says that the
body is chunked, and chunks with the data `data`. `buf` is what follows them. -/
def inChunks (p : Loc) (bs : Bytes) : IProp GF :=
  iprop(∃ (s body : GoSlice) (buf data : Bytes) (request : Loc) (r : Wandler.Request)
      (length : w64),
    p ↦ requestReader.mk s (W64 0) request length true body ∗
    s ↦* buf ∗ ownSliceCap w8 s (DFrac.own 1) ∗
    body ↦* data ∗ ownSliceCap w8 body (DFrac.own 1) ∗ ownRequest request r ∗
    ⌜request ≠ null ∧ ChunksRead bs r data buf⌝)

/-- The reader at `p` has the bytes `bs`, which have arrived after the last request that it
returned. -/
def ownReader (p : Loc) (bs : Bytes) : IProp GF :=
  iprop(beforeHead p bs ∨ afterHead p bs ∨ inChunks p bs)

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
    icases Hp with ⟨%s, %searched, %length, %chunked, Hp, Hs, Hcap, %Hsearched⟩
    wp_auto
    wp_apply wp_string_to_bytes as %bytes ⟨Hbytes, -⟩
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hbytes] as %s' ⟨Hs, Hcap, -⟩
    iapply HΦ
    ileft
    iexists s', searched, length, chunked
    iframe
    ipureintro; exact Hsearched.append data
  · unfold afterHead
    icases Hp with ⟨%s, %buf, %request, %r, %n, Hp, Hs, Hcap, Hr, ⟨%Hnull, %Hn, %Hread⟩⟩
    wp_auto
    wp_apply wp_string_to_bytes as %bytes ⟨Hbytes, -⟩
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hbytes] as %s' ⟨Hs, Hcap, -⟩
    iapply HΦ
    iright; ileft
    iexists s', buf ++ data, request, r, n
    iframe
    ipureintro; exact ⟨Hnull, Hn, Hread.append data⟩
  · unfold inChunks
    icases Hp with ⟨%s, %body, %buf, %data', %request, %r, %length, Hp, Hs, Hcap, Hbody, Hbcap, Hr,
      ⟨%Hnull, %Hread⟩⟩
    wp_auto
    wp_apply wp_string_to_bytes as %bytes ⟨Hbytes, -⟩
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hbytes] as %s' ⟨Hs, Hcap, -⟩
    iapply HΦ
    iright; iright
    iexists s', body, buf ++ data, data', request, r, length
    iframe
    ipureintro; exact ⟨Hnull, Hread.append data⟩

theorem wp_requestReader_isEmpty (p : Loc) (bs : Bytes) :
    {{ (ownReader p bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"isEmpty")) (Val #()))
    {{ RET #(decide (bs = [])); ownReader p bs }} := by
  wp_start as Hp
  unfold ownReader
  wp_auto
  icases Hp with (Hp | Hp | Hp)
  · iunfold beforeHead at Hp
    icases Hp with ⟨%s, %searched, %length, %chunked, Hp, Hs, Hcap, %Hsearched⟩
    icases ownSlice_len $$ Hs with %Hlen
    wp_auto
    rw [show decide (s.len = W64 0) = decide (bs = []) from decide_eq_decide.2 <| by
      rw [← List.length_eq_zero_iff]
      constructor <;> intro h <;> word]
    iapply HΦ
    ileft
    unfold beforeHead
    iexists s, searched, length, chunked
    iframe
    ipureintro; exact Hsearched
  · iunfold afterHead at Hp
    icases Hp with ⟨%s, %buf, %request, %r, %n, Hp, Hs, Hcap, Hr, ⟨%Hnull, %Hn, %Hread⟩⟩
    wp_auto
    rw [decide_false_of Hnull]
    wp_auto
    rw [decide_false_of Hread.ne_nil]
    iapply HΦ
    iright; ileft
    unfold afterHead
    iexists s, buf, request, r, n
    iframe
    ipureintro; exact ⟨Hnull, Hn, Hread⟩
  · iunfold inChunks at Hp
    icases Hp with ⟨%s, %body, %buf, %data, %request, %r, %length, Hp, Hs, Hcap, Hbody, Hbcap, Hr,
      ⟨%Hnull, %Hread⟩⟩
    wp_auto
    rw [decide_false_of Hnull]
    wp_auto
    rw [decide_false_of Hread.1]
    iapply HΦ
    iright; iright
    unfold inChunks
    iexists s, body, buf, data, request, r, length
    iframe
    ipureintro; exact ⟨Hnull, Hread⟩

theorem wp_requestReader_readHead (p : Loc) (bs : Bytes) :
    {{ (beforeHead p bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"readHead")) (Val #()))
    {{ (verdict : w64), RET #verdict;
        (⌜verdict = W64 0 ∧ Wandler.parseRequest bs = .more⌝ ∗ beforeHead p bs) ∨
        ⌜verdict = W64 1 ∧ Wandler.parseRequest bs = .bad⌝ ∨
        (⌜verdict = W64 2⌝ ∗ (afterHead p bs ∨ inChunks p bs)) }} := by
  wp_start as Hp
  iunfold beforeHead at Hp
  icases Hp with ⟨%s, %searched, %length, %chunked, Hp, Hs, Hcap, %Hsearched⟩
  icases ownSlice_len $$ Hs with %Hlen
  unfold refused needMore complete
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
      iexists s, bs.length - 3, length, chunked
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
      iexists s, searched, length, chunked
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
    iexists _, rest, request, r, n
    iframe
    ipureintro
    refine ⟨Hnull, Hn rfl, head, ?_, by omega, Hread⟩
    rw [List.append_assoc, ← Hbs]; exact Hsplit
  | true =>
    have Hhead : HeadRead (head ++ crlf2 ++ rest) r .chunked rest :=
      ⟨head, by rw [List.append_assoc, ← Hbs]; exact Hsplit, by omega, Hread⟩
    iright
    unfold inChunks
    iexists _, slice.nil, rest, [], request, r, W64 (n : Int)
    iframe
    isplitl []
    · iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    ipureintro; exact ⟨Hnull, Hhead.chunksRead⟩

/-- `finish` gives the request its body. The reader goes on with what follows it. -/
theorem wp_requestReader_finish (p request : Loc) (s sbody srest : GoSlice) (length : w64)
    (chunked : Bool) (r : Wandler.Request) (body : GoString) (rest : Bytes) :
    {{ (p ↦ requestReader.mk s (W64 0) request length chunked sbody ∗ ownRequest request r ∗
        srest ↦* rest ∗ ownSliceCap w8 srest (DFrac.own 1) : IProp GF) }}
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
    iexists slice.nil, 0, length, chunked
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
    iexists srest, 0, length, chunked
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
  icases Hp with ⟨%s, %buf, %request, %r, %n, Hp, Hs, Hcap, Hr, ⟨%Hnull, %Hn, %Hread⟩⟩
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
    iexists s, buf, request, r, n
    iframe
    ipureintro; exact ⟨Hnull, Hn, Hread⟩

/-- `readChunks` gives the verdict of `parseRequest`: the head and some chunks have been read, and
it reads the others that have arrived. -/
theorem wp_requestReader_readChunks (p : Loc) (bs : Bytes) :
    {{ (inChunks p bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"readChunks")) (Val #()))
    {{ (verdict : w64) (request : Loc), RET (PairV #verdict #request);
        match Wandler.parseRequest bs with
        | .more => ⌜verdict = W64 0⌝ ∗ ownReader p bs
        | .bad => ⌜verdict = W64 1⌝
        | .done r rest => ⌜verdict = W64 2⌝ ∗ ownRequest request r ∗ ownReader p rest }} := by
  wp_start as Hp
  unfold needMore refused complete ownReader
  wp_auto
  irename «in» => Hin
  wp_for Hp
  icases Hp with ⟨Hp, Hs, Hcap, Hbody, Hbcap, Hr, ⟨%Hnull, %Hread⟩⟩
  icases ownSlice_len $$ Hs with %Hlen
  icases ownSliceCap_wf $$ Hcap with %Hwf
  icases ownSlice_len $$ Hbody with %Hblen
  have Hparse := Hread.parse
  rw [readChunks_eq] at Hparse
  wp_auto
  wp_apply wp_chunkSize $$ [$Hs] as %verdict %n %start ⟨Hs, %Hsize⟩
  cases Hline : Wandler.readChunkSize buf with
  | more =>
    rw [Hline] at Hsize Hparse
    dsimp only [Parse.asBodyOf] at Hparse
    obtain rfl : verdict = W64 0 := Hsize
    wp_auto
    wp_for_post
    iapply HΦ
    rw [Hparse]
    isplitr
    · ipureintro; rfl
    iright; iright
    unfold inChunks
    iexists s, body, buf, data, request, r, length
    iframe
    ipureintro; exact ⟨Hnull, Hread⟩
  | bad =>
    rw [Hline] at Hsize Hparse
    dsimp only [Parse.asBodyOf] at Hparse
    obtain rfl : verdict = W64 1 := Hsize
    wp_auto
    wp_for_post
    iapply HΦ
    rw [Hparse]
    ipureintro; rfl
  | done size rest =>
    rw [Hline] at Hsize Hparse
    obtain ⟨rfl, rfl, Hlt, line, rfl, rfl⟩ := Hsize
    dsimp only at Hparse
    rw [List.length_append] at Hlen
    have Hstart : sint.Z (W64 (line.length : Int)) = (line.length : Int) := by word
    wp_auto
    rw [ite_eq_left (by word)]
    wp_auto
    by_cases Hzero : size = 0
    · -- the last chunk
      subst Hzero
      rw [ite_eq_left rfl] at Hparse
      rw [decide_true_of (show W64 ((0 : Nat) : Int) = W64 0 from rfl)]
      have hsplit := ownSlice_split_all (GF := GF) (W64 (line.length : Int)) s (DFrac.own 1)
        (line ++ rest) (by word)
      rw [show sint.nat (W64 (line.length : Int)) = line.length by word, List.take_left,
        List.drop_left] at hsplit
      icases hsplit.1 $$ Hs with ⟨Hfirst, Hrest⟩
      wp_auto
      wp_apply wp_chunkedEnd _ data rest $$ [$Hrest] as %verdict ⟨Hrest, %Hend⟩
      ihave Hs := hsplit.2 $$ [$Hfirst $Hrest]
      cases Hlast : Wandler.readEnd data rest with
      | more =>
        rw [Hlast] at Hend Hparse
        dsimp only [Parse.asBodyOf] at Hparse
        obtain rfl : verdict = W64 0 := Hend
        wp_auto
        wp_for_post
        iapply HΦ
        rw [Hparse]
        isplitr
        · ipureintro; rfl
        iright; iright
        unfold inChunks
        iexists s, body, line ++ rest, data, request, r, length
        iframe
        ipureintro; exact ⟨Hnull, Hread⟩
      | bad =>
        rw [Hlast] at Hend Hparse
        dsimp only [Parse.asBodyOf] at Hparse
        obtain rfl : verdict = W64 1 := Hend
        wp_auto
        wp_for_post
        iapply HΦ
        rw [Hparse]
        ipureintro; rfl
      | done data' after =>
        rw [Hlast] at Hend Hparse
        dsimp only [Parse.asBodyOf] at Hparse
        obtain ⟨rfl, rfl, rfl⟩ := Hend
        rw [List.length_append, show crlf.length = 2 from rfl] at Hlen
        wp_auto
        wp_apply wp_bytes_to_string body data' _ $$ [$Hbody] as Hbody
        icases ownSlice_after s line (crlf ++ after) _ Hstart $$ [$Hs $Hcap] with ⟨Hs, Hcap⟩
        rw [ite_eq_left (by word)]
        wp_auto
        icases ownSlice_after _ crlf after (W64 2) rfl $$ [$Hs $Hcap] with ⟨Hs, Hcap⟩
        rw [show (slice.slice s w8 (W64 (line.length : Int)) s.len).len =
          s.len - W64 (line.length : Int) from rfl]
        wp_apply wp_requestReader_finish $$ [$Hp $Hr $Hs $Hcap] as ⟨Hr, Hp⟩
        wp_for_post
        iapply HΦ
        rw [Hparse]
        isplitr
        · ipureintro; rfl
        isplitl [Hr]
        · iexact Hr
        ileft; iexact Hp
    · have Hdata := Hread.2.1
      unfold Wandler.maxBody at Hdata Hparse
      rw [ite_eq_right Hzero] at Hparse
      rw [decide_false_of (by word)]
      wp_auto
      by_cases Hmax : 1048576 < data.length + size
      · rw [ite_eq_left Hmax] at Hparse
        dsimp only [Parse.asBodyOf] at Hparse
        rw [decide_true_of (by word)]
        wp_auto
        wp_for_post
        iapply HΦ
        rw [Hparse]
        ipureintro; rfl
      rw [ite_eq_right Hmax] at Hparse
      rw [decide_false_of (by word)]
      wp_auto
      by_cases Hshort : rest.length < size + 2
      · rw [ite_eq_left Hshort] at Hparse
        dsimp only [Parse.asBodyOf] at Hparse
        rw [decide_true_of (by word)]
        wp_auto
        wp_for_post
        iapply HΦ
        rw [Hparse]
        isplitr
        · ipureintro; rfl
        iright; iright
        unfold inChunks
        iexists s, body, line ++ rest, data, request, r, length
        iframe
        ipureintro; exact ⟨Hnull, Hread⟩
      rw [ite_eq_right Hshort] at Hparse
      rw [decide_false_of (by word)]
      wp_auto
      obtain ⟨chunk, c, c', after, rfl, rfl⟩ := chunk_split (Nat.le_of_not_lt Hshort)
      simp only [List.length_append, List.length_cons] at Hlen
      rw [show ((chunk ++ c :: c' :: after).drop chunk.length).take 2 = [c, c'] by simp] at Hparse
      icases ownSlice_after s line (chunk ++ c :: c' :: after) _ Hstart $$ [$Hs $Hcap]
        with ⟨Hs, Hcap⟩
      generalize Hrs : slice.slice s w8 (W64 (line.length : Int)) s.len = rs
      have Hrlen : sint.Z rs.len = (chunk.length + (after.length + 1 + 1) : Nat) := by
        rw [← Hrs]; simp only [slice.slice]; word
      have Hat (k : Nat) :
          (chunk ++ c :: c' :: after)[chunk.length + k]? = (c :: c' :: after)[k]? := by
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      have Hrefused : ¬ [c, c'] = crlf → Wandler.parseRequest bs = .bad := by
        intro h; rw [Hparse, ite_eq_right h]; rfl
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index rs _ _ _ c (by word) $$ [$Hs] as Hs
      · ipureintro
        rw [show (sint.Z (W64 (chunk.length : Int))).toNat = chunk.length + 0 by word, Hat]; rfl
      by_cases Hc : c = W8 13
      case neg =>
        rw [decide_false_of Hc]
        wp_auto
        wp_for_post
        iapply HΦ
        rw [Hrefused fun h => Hc (List.cons.inj h).1]
        ipureintro; rfl
      rw [decide_true_of Hc]
      wp_auto
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index rs _ _ _ c' (by word) $$ [$Hs] as Hs
      · ipureintro
        rw [show (sint.Z (W64 (chunk.length : Int) + W64 1)).toNat = chunk.length + 1 by word, Hat]
        rfl
      by_cases Hc' : c' = W8 10
      case neg =>
        rw [decide_false_of Hc']
        wp_auto
        wp_for_post
        iapply HΦ
        rw [Hrefused fun h => Hc' (List.cons.inj (List.cons.inj h).2).1]
        ipureintro; rfl
      rw [decide_true_of Hc']
      wp_auto
      subst Hc Hc'
      change readChunkSize _ = .done chunk.length (chunk ++ (crlf ++ after)) at Hline
      icases ownSlice_wf $$ Hs with %Hrwf
      have Hchunk : sint.Z (W64 (chunk.length : Int)) = (chunk.length : Int) := by word
      have hsplit := ownSlice_split_all (GF := GF) (W64 (chunk.length : Int)) rs (DFrac.own 1)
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
      icases ownSlice_after rs (chunk ++ crlf) after (W64 (chunk.length : Int) + W64 2)
        (by rw [List.length_append, show crlf.length = 2 from rfl]; word) $$ [$Hs $Hcap]
        with ⟨Hs, Hcap⟩
      wp_for_post
      iframe
      unfold inChunks
      iexists _, body', after, data ++ chunk, request, r, length
      iframe
      ipureintro
      exact ⟨Hnull, Hread.next Hline Hzero (by unfold Wandler.maxBody; omega)⟩

omit package_sem in
/-- The fields of a reader that has read a head. -/
theorem afterHead_open (p : Loc) (bs : Bytes) :
    (afterHead p bs : IProp GF) ⊢ ∃ s request length, ⌜request ≠ null⌝ ∗
      p ↦ requestReader.mk s (W64 0) request length false slice.nil ∗
      (p ↦ requestReader.mk s (W64 0) request length false slice.nil -∗ afterHead p bs) := by
  unfold afterHead
  iintro ⟨%s, %buf, %request, %r, %n, Hp, Hs, Hcap, Hr, ⟨%Hnull, %Hn, %Hread⟩⟩
  iexists s, request, W64 (n : Int)
  iframe Hp
  isplitr
  · ipureintro; exact Hnull
  iintro Hp
  iexists s, buf, request, r, n
  iframe
  ipureintro; exact ⟨Hnull, Hn, Hread⟩

omit package_sem in
/-- The fields of a reader that has read some chunks. -/
theorem inChunks_open (p : Loc) (bs : Bytes) :
    (inChunks p bs : IProp GF) ⊢ ∃ s request length body, ⌜request ≠ null⌝ ∗
      p ↦ requestReader.mk s (W64 0) request length true body ∗
      (p ↦ requestReader.mk s (W64 0) request length true body -∗ inChunks p bs) := by
  unfold inChunks
  iintro ⟨%s, %body, %buf, %data, %request, %r, %length, Hp, Hs, Hcap, Hbody, Hbcap, Hr,
    ⟨%Hnull, %Hread⟩⟩
  iexists s, request, length, body
  iframe Hp
  isplitr
  · ipureintro; exact Hnull
  iintro Hp
  iexists s, body, buf, data, request, r, length
  iframe
  ipureintro; exact ⟨Hnull, Hread⟩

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
  · ihave Hp : (∃ s searched length chunked,
        p ↦ requestReader.mk s searched null length chunked slice.nil ∗
        (p ↦ requestReader.mk s searched null length chunked slice.nil -∗ beforeHead p bs) :
        IProp GF) $$ [Hp]
    · unfold beforeHead
      icases Hp with ⟨%s, %searched, %length, %chunked, Hp, Hrest⟩
      iexists s, W64 (searched : Int), length, chunked
      iframe Hp
      iintro Hp
      iexists s, searched, length, chunked
      iframe
    icases Hp with ⟨%s, %searched, %length, %chunked, Hp, Hback⟩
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
      icases afterHead_open $$ Hp with ⟨%s, %request, %length, -, Hp, Hback⟩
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
      icases inChunks_open $$ Hp with ⟨%s, %request, %length, %body, -, Hp, Hback⟩
      rw [decide_true_of rfl]
      wp_auto
      ihave Hp := Hback $$ Hp
      wp_apply wp_requestReader_readChunks $$ Hp as %verdict %request H
      iapply HΦ
      iexact H
  · icases afterHead_open $$ Hp with ⟨%s, %request, %length, %Hnull, Hp, Hback⟩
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
  · icases inChunks_open $$ Hp with ⟨%s, %request, %length, %body, %Hnull, Hp, Hback⟩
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
    requestReader.mk slice.nil (W64 0) null (W64 0) false slice.nil from rfl]
  unfold ownReader beforeHead
  iintro Hp
  ileft
  iexists slice.nil, 0, W64 0, false
  iframe
  isplitl []
  · iapply ownSlice_nil
  isplitl []
  · iapply ownSliceCap_nil
  ipureintro; exact searched_zero _

end github_com.iasakura.wandler

end proof

end Perennial
