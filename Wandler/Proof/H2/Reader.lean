/-
What the methods of the Go reader of frames compute, in terms of one step of the specification
(`H2.nextStep` in `Wandler/Http/H2/Step.lean`).
-/
module

public import Wandler.Proof.H2.Parse

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.h2.Assumptions]

namespace github_com.iasakura.wandler.h2

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

/-! ## Parts of a slice of octets -/

omit package_sem in
/-- `string(s[i:j])`, where `s` holds `before ++ part ++ after`, and `part` is from `i` to `j`. -/
theorem wp_string_part (s : GoSlice) (before part after : Bytes) (i j : w64)
    (hi : sint.Z i = (before.length : Int)) (hj : sint.Z j = (before.length + part.length : Int)) :
    {{ (s ↦* (before ++ (part ++ after)) : IProp GF) }}
      (App (Val (GoInstruction (Convert (go.GoType.SliceType go.byte) go.string)))
        (Val #(slice.slice s w8 i j)))
    {{ RET #part; s ↦* (before ++ (part ++ after)) }} := by
  iintro %Φ Hs HΦ
  icases ownSlice_len $$ Hs with %Hlen
  icases ownSlice_wf $$ Hs with %Hwf
  simp only [List.length_append] at Hlen
  have parts := ownSlice_slice (GF := GF) i j s (DFrac.own 1) (before ++ (part ++ after))
    (by word)
  rw [show sint.nat i = before.length by word, show sint.nat j = before.length + part.length by word,
    show subslice before.length (before.length + part.length) (before ++ (part ++ after)) = part by
      simp [subslice, List.take_append, List.take_of_length_le]] at parts
  icases parts.1 $$ Hs with ⟨Hbefore, Hpart, Hafter⟩
  wp_apply wp_bytes_to_string $$ Hpart as Hpart
  iapply HΦ
  iapply parts.2
  iframe

omit package_sem in
/-- `s[k:]` -/
theorem ownSlice_after (s : GoSlice) (before after : Bytes) (k : w64)
    (hk : sint.Z k = (before.length : Int)) :
    s ↦* (before ++ after) ∗ ownSliceCap w8 s (DFrac.own 1) ⊢
      (slice.slice s w8 k s.len ↦* after ∗
        ownSliceCap w8 (slice.slice s w8 k s.len) (DFrac.own 1) : IProp GF) := by
  iintro ⟨Hs, Hcap⟩
  icases ownSlice_len $$ Hs with %Hlen
  icases ownSlice_wf $$ Hs with %Hwf
  rw [List.length_append] at Hlen
  icases (ownSlice_split_all k s (DFrac.own 1) (before ++ after) (by word)).1 $$ Hs
    with ⟨-, Hafter⟩
  rw [show sint.nat k = before.length by word, List.drop_left]
  ihave Hcap := (ownSliceCap_slice s k (DFrac.own 1) (by word)).1 $$ Hcap
  iframe

/-! ## The state of the reader -/

/-- The fields `v` of the reader at `r`, whose buffer holds `octets`. -/
def ownBuffer (r : Loc) (v : Reader) (octets : Bytes) : IProp GF :=
  iprop("Hr" ∷ r ↦ v ∗ "Hbuf" ∷ v.buf' ↦* octets ∗
    "Hcap" ∷ ownSliceCap w8 v.buf' (DFrac.own 1))

/-- What `cut` does, in terms of `H2.readRaw`. -/
theorem wp_Reader_cut (r : Loc) (v : Reader) (octets : Bytes) :
    {{ (ownBuffer r v octets : IProp GF) }}
      (App (Val (r @!! go.GoType.PointerType Reader.ty @!! go!"cut")) (Val #()))
    {{ (verdict : w64) (raw : rawFrame), RET (PairV #verdict #raw);
        match H2.announced octets with
        | none => iprop(⌜verdict = W64 0⌝ ∗ ownBuffer r v octets)
        | some length =>
          if 16384 < length then iprop(⌜verdict = W64 3⌝)
          else
            match H2.readRaw octets with
            | none => iprop(⌜verdict = W64 0⌝ ∗ ownBuffer r v octets)
            | some (read, rest) => iprop(⌜verdict = W64 2 ∧ raw = read.toGo ∧ Fits read⌝ ∗
                ∃ buf : GoSlice, ownBuffer r { v with buf' := buf } rest) }} := by
  wp_start as Hbuffer
  unfold ownBuffer
  icases Hbuffer with ⟨Hr, Hbuf, Hcap⟩
  unfold NeedMore Failed Complete MaxFrame
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hbuf
  ihave %Hwf := ownSlice_wf $$ Hbuf
  rcases H2.readRaw_cases octets with ⟨short, -⟩ | ⟨header, rest, size, rfl, read⟩
  · rw [decide_true_of (by word), show H2.announced octets = none from ite_eq_left short]
    wp_auto
    iapply HΦ
    dsimp only
    iframe
    ipureintro; rfl
  rw [show H2.announced (header ++ rest) = some (H2.uint (header.take 3)) by
    unfold H2.announced
    rw [ite_eq_right (by simp; omega), List.take_append_of_le_length (by omega)]]
  have whole : (header ++ rest).length = 9 + rest.length := by simp [size]
  rw [whole] at Hlen
  rw [decide_false_of (by word)]
  wp_auto
  rw [ite_eq_left (by word)]
  wp_apply wp_string_part v.buf' [] header rest (W64 0) (W64 9) rfl (by rw [size]; rfl) $$ [Hbuf]
    as Hbuf
  · rw [List.nil_append]; iexact Hbuf
  rw [List.nil_append]
  obtain ⟨l0, l1, l2, type, flags, i0, i1, i2, i3, rfl⟩ : ∃ l0 l1 l2 type flags i0 i1 i2 i3,
      header = [l0, l1, l2, type, flags, i0, i1, i2, i3] := by
    match header, size with
    | [l0, l1, l2, type, flags, i0, i1, i2, i3], _ => exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  clear size
  simp only [List.getD_cons_zero, List.getD_cons_succ,
    show List.drop 5 [l0, l1, l2, type, flags, i0, i1, i2, i3] = [i0, i1, i2, i3] from rfl] at read
  rw [slice_const (by decide) (by decide) (by decide) (by simp)]
  wp_auto
  wp_apply wp_number _ (by simp)
  simp only [Nat.sub_zero, List.drop_zero]
  generalize hfirst : List.take 3 [l0, l1, l2, type, flags, i0, i1, i2, i3] = first at read ⊢
  have small : H2.uint first < 2 ^ 24 := by
    have := H2.uint_lt first
    rw [show first.length = 3 by rw [← hfirst]; rfl] at this
    omega
  generalize H2.uint first = length at read small ⊢
  clear hfirst
  by_cases long : 16384 < length
  · rw [decide_true_of (by word)]
    wp_auto
    iapply HΦ
    rw [ite_eq_left long]
    ipureintro; rfl
  rw [decide_false_of (by word)]
  wp_auto
  by_cases missing : rest.length < length
  · rw [decide_true_of (by word)]
    wp_auto
    iapply HΦ
    rw [ite_eq_right long, read, ite_eq_left missing]
    dsimp only
    iframe
    ipureintro; rfl
  rw [decide_false_of (by word), read, ite_eq_right missing]
  wp_auto
  wp_apply wp_string_len as -
  rw [show List.take (sint.nat (W64 ([l0, l1, l2, type, flags, i0, i1, i2, i3].length : Int)) - 5)
    (List.drop 5 [l0, l1, l2, type, flags, i0, i1, i2, i3]) = [i0, i1, i2, i3] from rfl]
  wp_apply wp_number31 _ (by simp) as %stream %hstream
  rw [ite_eq_left (by word)]
  have payload : (rest.take length).length = length := by simp; omega
  have last : sint.Z (W64 9 + W64 (length : Int)) = 9 + length := by word
  have isLast : sint.Z (W64 9 + W64 (length : Int)) =
      (([l0, l1, l2, type, flags, i0, i1, i2, i3].length : Int) + (rest.take length).length) := by
    rw [payload, last]; rfl
  wp_apply wp_string_part v.buf' [l0, l1, l2, type, flags, i0, i1, i2, i3] (rest.take length)
    (rest.drop length) (W64 9) (W64 9 + W64 (length : Int)) rfl isLast $$ [Hbuf] as Hbuf
  · rw [List.take_append_drop]; iexact Hbuf
  rw [ite_eq_left (by word)]
  wp_auto
  ihave Hafter := ownSlice_after v.buf'
    ([l0, l1, l2, type, flags, i0, i1, i2, i3] ++ rest.take length) (rest.drop length)
    (W64 9 + W64 (length : Int)) (by rw [List.length_append, Int.natCast_add]; exact isLast)
    $$ [Hbuf Hcap]
  · rw [List.append_assoc]; iframe
  icases Hafter with ⟨Hbuf, Hcap⟩
  generalize hrest : rest.drop length = after
  generalize hbuf : slice.slice v.buf' w8 (W64 9 + W64 (length : Int)) v.buf'.len = buf
  ihave %Hafter := ownSlice_len $$ Hbuf
  have hlen : v.buf'.len - (W64 9 + W64 (length : Int)) = buf.len := by rw [← hbuf]; rfl
  rw [hlen]
  wp_join iprop(∃ buf : GoSlice, ownBuffer r { v with buf' := buf } after)
    with [Hr Hbuf Hcap r] as ⟨%buf, Hbuffer⟩
  · have none : after = [] := List.length_eq_zero_iff.1 (by word)
    subst none
    iexists slice.nil
    unfold ownBuffer
    iframe
    isplitl
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  · iexists buf
    unfold ownBuffer
    iframe
  have isOctet := type.isLt
  iapply HΦ
  rw [ite_eq_right long]
  dsimp only
  isplitr
  · ipureintro
    refine ⟨rfl, ?_, isOctet, Nat.mod_lt _ (by decide)⟩
    unfold H2.RawFrame.toGo
    dsimp only
    rw [hstream]
  · iexists buf
    unfold ownBuffer
    iframe

/-- The part `receiving` of a field block that has not ended, in the fields `v` of a reader with the
limit `maxBlock`. -/
def ownBlock (maxBlock : Nat) (v : Reader) : Option H2.Unfinished → IProp GF
  | none => iprop(⌜v.inBlock' = false⌝)
  | some block => iprop(v.block' ↦* block.fragments ∗ ownSliceCap w8 v.block' (DFrac.own 1) ∗
      ⌜v.inBlock' = true ∧ v.stream' = W64 (block.stream : Int) ∧
        v.endStream' = block.endStream ∧ block.Fits maxBlock⌝)

/-- The frame that stands for a piece: a field block is a HEADERS frame with the whole block. -/
def pieceFrame : H2.Piece → H2.Frame
  | .block stream endStream block => .headers stream endStream true none block none
  | .frame frame => frame

omit [GooseSemantics] [GooseInterp] go_gctx in
/-- The frames that are no part of a field block. -/
theorem assemble_other (settings : GoSlice) {frame : H2.Frame} {longest : Nat}
    (fits : frame.Fits longest)
    (noContinuation : ∀ id endHeaders fragment, frame ≠ .continuation id endHeaders fragment)
    (noHeaders : ∀ id endStream endHeaders prio fragment padding,
      frame ≠ .headers id endStream endHeaders prio fragment padding) :
    (frame.toGo settings).Type' ≠ W64 9 ∧ (frame.toGo settings).Type' ≠ W64 1 ∧
      H2.assemble none frame = .ok (none, some (.frame frame)) ∧
      ∀ block, H2.assemble (some block) frame = .error .protocolError := by
  cases frame with
  | continuation => exact absurd rfl (noContinuation _ _ _)
  | headers => exact absurd rfl (noHeaders _ _ _ _ _ _)
  | unknown type id payload =>
    obtain ⟨large, small, -⟩ := fits
    dsimp only [H2.Frame.toGo]
    exact ⟨by word, by word, rfl, fun _ => rfl⟩
  | _ =>
    dsimp only [H2.Frame.toGo]
    exact ⟨by decide, by decide, rfl, fun _ => rfl⟩

/-- The reader at `r` as `assemble` leaves it: with the part `receiving` of a field block, and with
the buffer that it had. -/
def assembledReader (r : Loc) (v : Reader) (maxBlock : Nat) (receiving : Option H2.Unfinished) :
    IProp GF :=
  iprop(∃ v' : Reader, ⌜v'.maxBlock' = v.maxBlock' ∧ v'.buf' = v.buf'⌝ ∗ r ↦ v' ∗
    ownBlock maxBlock v' receiving)

/-- What `assemble` returns, where `H2.assemble` says `result`. The verdict is that of
`H2.frameStep`. -/
def assembled (r : Loc) (v : Reader) (maxBlock : Nat) (verdict : w64) (f : Frame) (error : Error) :
    Except H2.ErrorCode (Option H2.Unfinished × Option H2.Piece) → IProp GF
  | .error code => iprop(⌜verdict = W64 3 ∧ error = (H2.Error.connection code).toGo⌝)
  | .ok (receiving, piece) =>
    if maxBlock < H2.blockLength receiving piece then
      iprop(⌜verdict = W64 3 ∧ error = (H2.Error.connection .enhanceYourCalm).toGo⌝)
    else
      match piece with
      | some piece => iprop(⌜verdict = W64 2⌝ ∗ ownFrame (DFrac.own 1) f (pieceFrame piece) ∗
          assembledReader r v maxBlock none)
      | none => iprop(⌜verdict = W64 1⌝ ∗ assembledReader r v maxBlock receiving)

/-- Proves `assembled` of an error, when the values are known. -/
macro "assembled_error" : tactic =>
  `(tactic| (unfold assembled; dsimp only; ipureintro; exact ⟨rfl, rfl⟩))

/-- Proves `assembled` of a field block that is too long, when the values are known. -/
macro "assembled_long" long:ident : tactic =>
  `(tactic| (
    unfold assembled
    dsimp only
    rw [ite_eq_left]
    · ipureintro; exact ⟨rfl, rfl⟩
    · exact $long))

/-- What `assemble` does, in terms of `H2.assemble`. -/
theorem wp_Reader_assemble (r : Loc) (v : Reader) (maxBlock : Nat)
    (receiving : Option H2.Unfinished) (f : Frame) (frame : H2.Frame)
    (limit : v.maxBlock' = W64 (maxBlock : Int) ∧ maxBlock < 2 ^ 64)
    (fits : frame.Fits H2.serverSettings.maxFrameSize) :
    {{ (r ↦ v ∗ ownBlock maxBlock v receiving ∗ ownFrame (DFrac.own 1) f frame : IProp GF) }}
      (App (Val (r @!! go.GoType.PointerType Reader.ty @!! go!"assemble")) (Val #f))
    {{ (verdict : w64) (result : Frame) (error : Error),
        RET (PairV (PairV #verdict #result) #error);
        assembled r v maxBlock verdict result error (H2.assemble receiving frame) }} := by
  wp_start as ⟨Hr, Hblock, Hframe⟩
  unfold Failed Complete Part ProtocolError EnhanceYourCalm ContinuationFrame HeadersFrame
  wp_auto
  obtain ⟨isLimit, limitSmall⟩ := limit
  rw [ownFrame]
  icases Hframe with ⟨%settings, %hf, Hsettings⟩
  cases receiving with
  | none =>
    rw [ownBlock]
    icases Hblock with %notIn
    rw [notIn]
    wp_auto
    by_cases isContinuation : ∃ id endHeaders fragment, frame = .continuation id endHeaders fragment
    · obtain ⟨id, endHeaders, fragment, rfl⟩ := isContinuation
      rw [show f.Type' = W64 9 by rw [hf]; rfl, decide_true_of rfl]
      wp_auto
      iapply HΦ
      rw [show H2.assemble none (.continuation id endHeaders fragment) = .error .protocolError from rfl]
      assembled_error
    by_cases isHeaders : ∃ id endStream endHeaders prio fragment padding,
        frame = .headers id endStream endHeaders prio fragment padding
    · obtain ⟨id, endStream, endHeaders, prio, fragment, padding, rfl⟩ := isHeaders
      rw [show f.Type' = W64 1 by rw [hf]; rfl, decide_false_of (by decide)]
      wp_auto
      rw [show f.Type' = W64 1 by rw [hf]; rfl, decide_true_of rfl]
      wp_auto
      wp_apply wp_string_len as %Hl
      have data : f.Data' = fragment := by rw [hf]; rfl
      rw [data] at Hl ⊢
      rw [isLimit]
      by_cases long : maxBlock < fragment.length
      · rw [decide_true_of (by word)]
        wp_auto
        iapply HΦ
        cases endHeaders with
        | true =>
          rw [show H2.assemble none (.headers id endStream true prio fragment padding) =
            .ok (none, some (.block id endStream fragment)) from rfl]
          assembled_long long
        | false =>
          rw [show H2.assemble none (.headers id endStream false prio fragment padding) =
            .ok (some ⟨id, endStream, fragment⟩, none) from rfl]
          assembled_long long
      rw [decide_false_of (by word)]
      wp_auto
      rw [show f.EndHeaders' = endHeaders by rw [hf]; rfl]
      cases endHeaders with
      | true =>
        wp_auto
        iapply HΦ
        rw [show H2.assemble none (.headers id endStream true prio fragment padding) =
          .ok (none, some (.block id endStream fragment)) from rfl]
        unfold assembled ownFrame assembledReader ownBlock
        dsimp only
        rw [ite_eq_right (show ¬ maxBlock < H2.blockLength none (some (.block id endStream fragment))
          from long)]
        isplitr
        · ipureintro; rfl
        isplitl [Hsettings]
        · iexists settings
          iframe
          ipureintro
          rw [hf]; rfl
        iexists v
        iframe
        ipureintro
        exact ⟨⟨rfl, rfl⟩, notIn⟩
      | false =>
        wp_auto
        wp_apply wp_string_to_bytes as %sl ⟨Hs, Hcap⟩
        iapply HΦ
        rw [show H2.assemble none (.headers id endStream false prio fragment padding) =
          .ok (some ⟨id, endStream, fragment⟩, none) from rfl]
        unfold assembled assembledReader ownBlock
        dsimp only
        rw [ite_eq_right (show ¬ maxBlock < H2.blockLength (some ⟨id, endStream, fragment⟩) none
          from long)]
        isplitr
        · ipureintro; rfl
        iexists _
        iframe Hr
        dsimp only
        rw [data]
        iframe
        ipureintro
        refine ⟨⟨rfl, rfl⟩, rfl, by rw [hf]; rfl, by rw [hf]; rfl, fits.1, fits.2.1, Nat.not_lt.1 long⟩
    have isOther := assemble_other settings fits
      (fun _ _ _ same => isContinuation ⟨_, _, _, same⟩)
      (fun _ _ _ _ _ _ same => isHeaders ⟨_, _, _, _, _, _, same⟩)
    rw [← hf] at isOther
    obtain ⟨not9, not1, alone, -⟩ := isOther
    rw [decide_false_of not9]
    wp_auto
    rw [decide_false_of not1]
    wp_auto
    iapply HΦ
    rw [alone]
    unfold assembled ownFrame assembledReader ownBlock
    dsimp only
    have short : H2.blockLength none (some (.frame frame)) = 0 := rfl
    rw [ite_eq_right (by omega)]
    isplitr
    · ipureintro; rfl
    isplitl [Hsettings]
    · iexists settings
      iframe
      ipureintro
      exact hf
    iexists v
    iframe
    ipureintro
    exact ⟨⟨rfl, rfl⟩, notIn⟩
  | some block =>
    rw [ownBlock]
    icases Hblock with ⟨Hblock, Hcap, %isIn⟩
    obtain ⟨isIn, sameStream, sameEnd, blockFits⟩ := isIn
    rw [isIn]
    wp_auto
    by_cases isContinuation : ∃ id endHeaders fragment, frame = .continuation id endHeaders fragment
    case neg =>
      have isOther : f.Type' ≠ W64 9 ∧ H2.assemble (some block) frame = .error .protocolError := by
        by_cases isHeaders : ∃ id endStream endHeaders prio fragment padding,
            frame = .headers id endStream endHeaders prio fragment padding
        · obtain ⟨id, endStream, endHeaders, prio, fragment, padding, rfl⟩ := isHeaders
          exact ⟨by rw [hf]; exact (by decide : W64 1 ≠ W64 9), rfl⟩
        · have isOther := assemble_other settings fits
            (fun _ _ _ same => isContinuation ⟨_, _, _, same⟩)
            (fun _ _ _ _ _ _ same => isHeaders ⟨_, _, _, _, _, _, same⟩)
          rw [← hf] at isOther
          exact ⟨isOther.1, isOther.2.2.2 block⟩
      rw [decide_false_of isOther.1, isOther.2]
      wp_auto
      iapply HΦ
      assembled_error
    obtain ⟨id, endHeaders, fragment, rfl⟩ := isContinuation
    rw [show f.Type' = W64 9 by rw [hf]; rfl, decide_true_of rfl]
    wp_auto
    rw [show f.Stream' = W64 (id : Int) by rw [hf]; rfl, sameStream]
    have small := blockFits.2.1
    have idSmall := fits.2.1
    by_cases same : id = block.stream
    case neg =>
      rw [decide_false_of (by word),
        show H2.assemble (some block) (.continuation id endHeaders fragment) = .error .protocolError
          from ite_eq_right same]
      wp_auto
      iapply HΦ
      assembled_error
    rw [decide_true_of (by rw [same])]
    subst same
    wp_auto
    wp_apply wp_string_len as %Hl
    ihave %Hblen := ownSlice_len $$ Hblock
    have fitsBlock := blockFits.2.2
    have data : f.Data' = fragment := by rw [hf]; rfl
    rw [data] at Hl ⊢
    rw [isLimit]
    have sum : (block.fragments ++ fragment).length = block.fragments.length + fragment.length :=
      List.length_append
    by_cases long : maxBlock < (block.fragments ++ fragment).length
    · rw [decide_true_of (by word)]
      wp_auto
      iapply HΦ
      cases endHeaders with
      | true =>
        rw [show H2.assemble (some block) (.continuation block.stream true fragment) =
          .ok (none, some (.block block.stream block.endStream (block.fragments ++ fragment))) from
            ite_eq_left rfl]
        assembled_long long
      | false =>
        rw [show H2.assemble (some block) (.continuation block.stream false fragment) =
          .ok (some { block with fragments := block.fragments ++ fragment }, none) from
            ite_eq_left rfl]
        assembled_long long
    rw [decide_false_of (by word)]
    wp_auto
    wp_apply wp_string_to_bytes as %sl₁ ⟨Hs₁, -⟩
    wp_apply wp_slice_append $$ [$Hblock $Hcap $Hs₁] as %sl₂ ⟨Hblock, Hcap, -⟩
    rw [show f.EndHeaders' = endHeaders by rw [hf]; rfl]
    cases endHeaders with
    | true =>
      wp_auto
      wp_apply wp_bytes_to_string $$ Hblock as Hblock
      iapply HΦ
      rw [show H2.assemble (some block) (.continuation block.stream true fragment) =
        .ok (none, some (.block block.stream block.endStream (block.fragments ++ fragment))) from
          ite_eq_left rfl]
      unfold assembled ownFrame assembledReader ownBlock
      dsimp only
      rw [ite_eq_right (show ¬ maxBlock < H2.blockLength none
        (some (.block block.stream block.endStream (block.fragments ++ fragment))) from long)]
      rw [data]
      isplitr
      · ipureintro; rfl
      isplitl [Hsettings]
      · iexists settings
        iframe
        ipureintro
        rw [sameStream, sameEnd]; rfl
      iexists _
      iframe Hr
      ipureintro
      exact ⟨⟨rfl, rfl⟩, rfl⟩
    | false =>
      wp_auto
      iapply HΦ
      rw [show H2.assemble (some block) (.continuation block.stream false fragment) =
        .ok (some { block with fragments := block.fragments ++ fragment }, none) from
          ite_eq_left rfl]
      unfold assembled assembledReader ownBlock
      dsimp only
      rw [ite_eq_right (show ¬ maxBlock < H2.blockLength
        (some { block with fragments := block.fragments ++ fragment }) none from long)]
      rw [data]
      isplitr
      · ipureintro; rfl
      iexists _
      iframe Hr
      dsimp only
      iframe
      ipureintro
      exact ⟨⟨rfl, rfl⟩, isIn, sameStream, sameEnd, blockFits.1, small, Nat.not_lt.1 long⟩

end github_com.iasakura.wandler.h2

end proof

end Perennial
