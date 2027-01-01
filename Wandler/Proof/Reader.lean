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
  iprop(∃ (s : GoSlice) (searched : Nat) (length : w64),
    p ↦ requestReader.mk s (W64 (searched : Int)) null length ∗
    s ↦* bs ∗ ownSliceCap w8 s (DFrac.own 1) ∗ ⌜Searched bs searched⌝)

/-- The reader at `p` has the bytes `bs`. It has read the head at their start, and `buf` is what
follows the head. -/
def afterHead (p : Loc) (bs : Bytes) : IProp GF :=
  iprop(∃ (s : GoSlice) (buf : Bytes) (request : Loc) (r : Wandler.Request) (n : Nat),
    p ↦ requestReader.mk s (W64 0) request (W64 (n : Int)) ∗
    s ↦* buf ∗ ownSliceCap w8 s (DFrac.own 1) ∗ ownRequest request r ∗
    ⌜request ≠ null ∧ n ≤ Wandler.maxBody ∧ HeadRead bs r n buf⌝)

/-- The reader at `p` has the bytes `bs`, which have arrived after the last request that it
returned. -/
def ownReader (p : Loc) (bs : Bytes) : IProp GF := iprop(beforeHead p bs ∨ afterHead p bs)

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
  icases Hp with (Hp | Hp)
  · unfold beforeHead
    icases Hp with ⟨%s, %searched, %length, Hp, Hs, Hcap, %Hsearched⟩
    wp_auto
    wp_apply wp_string_to_bytes as %bytes ⟨Hbytes, -⟩
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hbytes] as %s' ⟨Hs, Hcap, -⟩
    iapply HΦ
    ileft
    iexists s', searched, length
    iframe
    ipureintro; exact Hsearched.append data
  · unfold afterHead
    icases Hp with ⟨%s, %buf, %request, %r, %n, Hp, Hs, Hcap, Hr, ⟨%Hnull, %Hn, %Hread⟩⟩
    wp_auto
    wp_apply wp_string_to_bytes as %bytes ⟨Hbytes, -⟩
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hbytes] as %s' ⟨Hs, Hcap, -⟩
    iapply HΦ
    iright
    iexists s', buf ++ data, request, r, n
    iframe
    ipureintro; exact ⟨Hnull, Hn, Hread.append data⟩

theorem wp_requestReader_isEmpty (p : Loc) (bs : Bytes) :
    {{ (ownReader p bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"isEmpty")) (Val #()))
    {{ RET #(decide (bs = [])); ownReader p bs }} := by
  wp_start as Hp
  unfold ownReader
  wp_auto
  icases Hp with (Hp | Hp)
  · iunfold beforeHead at Hp
    icases Hp with ⟨%s, %searched, %length, Hp, Hs, Hcap, %Hsearched⟩
    icases ownSlice_len $$ Hs with %Hlen
    wp_auto
    rw [show decide (s.len = W64 0) = decide (bs = []) from decide_eq_decide.2 <| by
      rw [← List.length_eq_zero_iff]
      constructor <;> intro h <;> word]
    iapply HΦ
    ileft
    unfold beforeHead
    iexists s, searched, length
    iframe
    ipureintro; exact Hsearched
  · iunfold afterHead at Hp
    icases Hp with ⟨%s, %buf, %request, %r, %n, Hp, Hs, Hcap, Hr, ⟨%Hnull, %Hn, %Hread⟩⟩
    wp_auto
    rw [decide_false_of Hnull]
    wp_auto
    rw [← decide_false_of Hread.ne_nil]
    iapply HΦ
    iright
    unfold afterHead
    iexists s, buf, request, r, n
    iframe
    ipureintro; exact ⟨Hnull, Hn, Hread⟩

theorem wp_requestReader_readHead (p : Loc) (bs : Bytes) :
    {{ (beforeHead p bs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType requestReader.ty @!! go!"readHead")) (Val #()))
    {{ (verdict : w64), RET #verdict;
        (⌜verdict = W64 0 ∧ Wandler.parseRequest bs = .more⌝ ∗ beforeHead p bs) ∨
        ⌜verdict = W64 1 ∧ Wandler.parseRequest bs = .bad⌝ ∨
        (⌜verdict = W64 2⌝ ∗ afterHead p bs) }} := by
  wp_start as Hp
  iunfold beforeHead at Hp
  icases Hp with ⟨%s, %searched, %length, Hp, Hs, Hcap, %Hsearched⟩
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
      iexists s, bs.length - 3, length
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
      iexists s, searched, length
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
  wp_apply wp_parseHead as %request %n %ok Hr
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
  unfold afterHead
  iexists _, rest, request, r, n
  iframe
  ipureintro
  refine ⟨Hnull, Hn, head, ?_, by omega, Hread⟩
  rw [List.append_assoc, ← Hbs]; exact Hsplit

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
  rw [Hread.parse]
  unfold needMore complete ownReader
  wp_auto
  by_cases Henough : n ≤ buf.length
  · rw [ite_eq_left Henough, decide_false_of (by word)]
    generalize Hbody : buf.take n = body
    generalize Hafter : buf.drop n = after
    obtain rfl : body ++ after = buf := by rw [← Hbody, ← Hafter, List.take_append_drop]
    have Hlength : sint.Z (W64 (n : Int)) = (body.length : Int) := by
      rw [← Hbody, List.length_take]; word
    unfold ownRequest
    icases Hr with ⟨%fields, %addr, Hr, Hfields⟩
    wp_auto
    rw [ite_eq_left (by word)]
    wp_apply wp_string_before s body after _ Hlength $$ [$Hs] as Hs
    rw [ite_eq_left (by word)]
    wp_auto
    icases ownSlice_after s body after _ Hlength $$ [$Hs $Hcap] with ⟨Hs, Hcap⟩
    rw [List.length_append] at Hlen
    by_cases Hempty : after = []
    · subst Hempty
      rw [decide_true_of (by simp only [List.length_nil] at Hlen; word)]
      wp_auto
      iapply HΦ
      isplitr
      · ipureintro; rfl
      isplitl [Hr Hfields]
      · iexists fields, addr; iframe
      ileft
      unfold beforeHead
      iexists slice.nil, 0, W64 (n : Int)
      iframe
      isplitl []
      · iapply ownSlice_nil
      isplitl []
      · iapply ownSliceCap_nil
      ipureintro; exact searched_zero _
    · have : after.length ≠ 0 := by simpa using Hempty
      rw [decide_false_of (by word)]
      wp_auto
      iapply HΦ
      isplitr
      · ipureintro; rfl
      isplitl [Hr Hfields]
      · iexists fields, addr; iframe
      ileft
      unfold beforeHead
      iexists slice.slice s w8 (W64 (n : Int)) s.len, 0, W64 (n : Int)
      iframe
      ipureintro; exact searched_zero _
  · rw [ite_eq_right Henough, decide_true_of (by word)]
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; rfl
    iright
    unfold afterHead
    iexists s, buf, request, r, n
    iframe
    ipureintro; exact ⟨Hnull, Hn, Hread⟩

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
  icases Hp with (Hp | Hp)
  · ihave Hp : (∃ s searched length, p ↦ requestReader.mk s searched null length ∗
        (p ↦ requestReader.mk s searched null length -∗ beforeHead p bs) : IProp GF) $$ [Hp]
    · unfold beforeHead
      icases Hp with ⟨%s, %searched, %length, Hp, Hrest⟩
      iexists s, W64 (searched : Int), length
      iframe Hp
      iintro Hp
      iexists s, searched, length
      iframe
    icases Hp with ⟨%s, %searched, %length, Hp, Hback⟩
    wp_auto
    ihave Hp := Hback $$ Hp
    wp_apply wp_requestReader_readHead $$ Hp as %verdict Hhead
    icases Hhead with (⟨⟨%Hverdict, %Hparse⟩, Hp⟩ | ⟨%Hverdict, %Hparse⟩ | ⟨%Hverdict, Hp⟩)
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
      rw [decide_true_of rfl]
      wp_auto
      wp_apply wp_requestReader_readBody $$ Hp as %verdict %request H
      iapply HΦ
      cases Wandler.parseRequest bs with
      | more => iexact H
      | bad => iexfalso; iexact H
      | done r rest => iexact H
  · ihave Hp : (∃ s request length, ⌜request ≠ null⌝ ∗
        p ↦ requestReader.mk s (W64 0) request length ∗
        (p ↦ requestReader.mk s (W64 0) request length -∗ afterHead p bs) : IProp GF) $$ [Hp]
    · unfold afterHead
      icases Hp with ⟨%s, %buf, %request, %r, %n, Hp, Hs, Hcap, Hr, ⟨%Hnull, %Hn, %Hread⟩⟩
      iexists s, request, W64 (n : Int)
      iframe Hp
      isplitr
      · ipureintro; exact Hnull
      iintro Hp
      iexists s, buf, request, r, n
      iframe
      ipureintro; exact ⟨Hnull, Hn, Hread⟩
    icases Hp with ⟨%s, %request, %length, %Hnull, Hp, Hback⟩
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

omit package_sem in
/-- `&requestReader{}` -/
theorem ownReader_new (p : Loc) :
    (p ↦ (zero_val requestReader) : IProp GF) ⊢ ownReader p [] := by
  rw [show (zero_val requestReader) = requestReader.mk slice.nil (W64 0) null (W64 0) from rfl]
  unfold ownReader beforeHead
  iintro Hp
  ileft
  iexists slice.nil, 0, W64 0
  iframe
  isplitl []
  · iapply ownSlice_nil
  isplitl []
  · iapply ownSliceCap_nil
  ipureintro; exact searched_zero _

end github_com.iasakura.wandler

end proof

end Perennial
