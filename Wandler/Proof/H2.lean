/-
The Go package `h2` reads and writes the frames of HTTP/2 as the specification says
(`Wandler/Http/H2/Frame.lean`).

To review it, read `ownReader`, `stepped`, and the statements of `wp_NewReader`, `wp_Reader_Add` and
`wp_Reader_Next` here, and those of `wp_Encode` and `wp_EncodeBlock` in
`Wandler/Proof/H2/Encode.lean`. `H2.nextStep` and what it means for a whole connection
(`Reading.readAll_step`) are in `Wandler/Http/H2/Step.lean`, and `H2.encodeBlock` and
`Reading.send_block` are in `Wandler/Http/H2/Block.lean`.
-/
module

public import Wandler.Proof.H2.Encode
public import Wandler.Proof.H2.Reader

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

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.h2 :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.h2 :=
  build_get_is_pkg_init_wf

omit package_sem in
theorem wp_initialize' (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.h2 get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.h2 }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  iframe Hown
  is_pkg_init_finish

/-- `r` is the reader of a connection, with the limit `maxBlock` on a field block. Of what it has
received, `octets` are not read, and before them it has read the part `receiving` of a field block. -/
def ownReader (r : Loc) (maxBlock : Nat) (receiving : Option H2.Unfinished) (octets : Bytes) :
    IProp GF :=
  iprop(∃ v : Reader, ⌜v.maxBlock' = W64 (maxBlock : Int) ∧ maxBlock < 2 ^ 64⌝ ∗
    ownBuffer r v octets ∗ ownBlock maxBlock v receiving)

/-- What `Next` returns, where the specification makes the step `step`. -/
def stepped (r : Loc) (maxBlock : Nat) (verdict : w64) (f : Frame) (error : Error)
    (receiving : Option H2.Unfinished) (octets : Bytes) : H2.Step → IProp GF
  | .more => iprop(⌜verdict = W64 0⌝ ∗ ownReader r maxBlock receiving octets)
  | .part receiving rest => iprop(⌜verdict = W64 1⌝ ∗ ownReader r maxBlock receiving rest)
  | .piece piece rest => iprop(⌜verdict = W64 2 ∧ piece.Fits maxBlock⌝ ∗
      ownFrame (DFrac.own 1) f (pieceFrame piece) ∗ ownReader r maxBlock none rest)
  | .streamError stream code rest =>
    iprop(⌜verdict = W64 3 ∧ error = (H2.Error.stream stream code).toGo ∧ stream ≠ 0 ∧
      stream < 2 ^ 31⌝ ∗ ownReader r maxBlock none rest)
  | .connectionError code => iprop(⌜verdict = W64 3 ∧ error = (H2.Error.connection code).toGo⌝)

/-- A new reader has received nothing. -/
theorem wp_NewReader (maxBlock : Nat) (small : maxBlock < 2 ^ 64) :
    {{ (True : IProp GF) }} (App (Val (@! NewReader)) (Val #(W64 (maxBlock : Int))))
    {{ (r : Loc), RET #r; ownReader r maxBlock none [] }} := by
  wp_start
  wp_auto
  iapply HΦ
  unfold ownReader ownBuffer ownBlock
  iexists _
  iframe
  dsimp only
  isplitr
  · ipureintro; exact ⟨rfl, small⟩
  isplitl
  · isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_empty _ rfl (by decide)
  · ipureintro; rfl

/-- `Add` adds octets to those that are not read. -/
theorem wp_Reader_Add (r : Loc) (maxBlock : Nat) (receiving : Option H2.Unfinished)
    (octets : Bytes) (more : GoString) :
    {{ (ownReader r maxBlock receiving octets : IProp GF) }}
      (App (Val (r @!! go.GoType.PointerType Reader.ty @!! go!"Add")) (Val #more))
    {{ RET #(); ownReader r maxBlock receiving (octets ++ more) }} := by
  wp_start as Hreader
  unfold ownReader ownBuffer
  icases Hreader with ⟨%v, %limit, ⟨Hr, Hbuf, Hcap⟩, Hblock⟩
  wp_auto
  wp_apply wp_string_to_bytes as %sl₁ ⟨Hs₁, -⟩
  wp_apply wp_slice_append $$ [$Hbuf $Hcap $Hs₁] as %sl₂ ⟨Hbuf, Hcap, -⟩
  iapply HΦ
  iexists _
  iframe Hr
  dsimp only
  iframe Hbuf Hcap
  isplitr
  · ipureintro; exact limit
  cases receiving <;> (unfold ownBlock; iframe)

omit package_sem in
theorem ownBlock_fits (maxBlock : Nat) (v : Reader) (receiving : Option H2.Unfinished) :
    (ownBlock maxBlock v receiving : IProp GF) ⊢ ⌜∀ block ∈ receiving, block.Fits maxBlock⌝ := by
  cases receiving with
  | none => exact BI.pure_intro (by simp)
  | some block =>
    unfold ownBlock
    iintro ⟨-, -, %isIn⟩
    ipureintro
    intro _ mem
    cases mem
    exact isIn.2.2.2

/-- `Next` is `H2.nextStep`. -/
theorem wp_Reader_Next (r : Loc) (maxBlock : Nat) (receiving : Option H2.Unfinished)
    (octets : Bytes) :
    {{ (ownReader r maxBlock receiving octets : IProp GF) }}
      (App (Val (r @!! go.GoType.PointerType Reader.ty @!! go!"Next")) (Val #()))
    {{ (verdict : w64) (f : Frame) (error : Error), RET (PairV (PairV #verdict #f) #error);
        stepped r maxBlock verdict f error receiving octets
          (H2.nextStep maxBlock receiving octets) }} := by
  wp_start as Hreader
  unfold ownReader
  icases Hreader with ⟨%v, %limit, Hbuffer, Hblock⟩
  unfold NeedMore Failed ProtocolError FrameSizeError
  wp_auto
  wp_apply wp_Reader_cut $$ Hbuffer as %verdict %raw Hcut
  unfold H2.nextStep
  cases says : H2.announced octets with
  | none =>
    dsimp only
    icases Hcut with ⟨%isMore, Hbuffer⟩
    rw [isMore, decide_true_of rfl]
    wp_auto
    iapply HΦ
    unfold stepped ownReader
    dsimp only
    isplitr
    · ipureintro; rfl
    iexists v
    iframe
    ipureintro; exact limit
  | some length =>
  dsimp only
  by_cases long : 16384 < length
  · rw [ite_eq_left long]
    icases Hcut with %isLong
    rw [isLong, decide_false_of (by decide)]
    wp_auto
    iapply HΦ
    rw [ite_eq_left (show H2.serverSettings.maxFrameSize < length from long)]
    unfold stepped
    dsimp only
    ipureintro
    exact ⟨rfl, rfl⟩
  rw [ite_eq_right long, ite_eq_right (show ¬ H2.serverSettings.maxFrameSize < length from long)]
  cases cutOff : H2.readRaw octets with
  | none =>
    dsimp only
    icases Hcut with ⟨%isMore, Hbuffer⟩
    rw [isMore, decide_true_of rfl]
    wp_auto
    iapply HΦ
    unfold stepped ownReader
    dsimp only
    isplitr
    · ipureintro; rfl
    iexists v
    iframe
    ipureintro; exact limit
  | some found =>
  obtain ⟨read, rest⟩ := found
  dsimp only
  icases Hcut with ⟨%isRaw, %buf, Hbuffer⟩
  obtain ⟨isVerdict, isRaw, rawFits⟩ := isRaw
  rw [isVerdict, decide_false_of (by decide)]
  wp_auto
  rw [isRaw]
  wp_apply wp_parse read rawFits as %f %error %ok Hparsed
  unfold ownBuffer
  icases Hbuffer with ⟨Hr, Hbuf, Hcap⟩
  cases parsing : H2.readFrame read with
  | error why =>
    unfold parsed
    dsimp only
    icases Hparsed with %isParsed
    obtain ⟨-, isError, notOk⟩ := isParsed
    rw [notOk]
    unfold H2.frameStep
    rw [parsing]
    cases receiving with
    | none =>
      rw [ownBlock]
      icases Hblock with %notIn
      rw [notIn]
      wp_auto
      iapply HΦ
      rw [isError]
      cases why with
      | connection code =>
        unfold stepped
        ipureintro
        exact ⟨rfl, rfl⟩
      | stream id code =>
        have isStream := H2.readFrame_streamError parsing
        have small : id < 2 ^ 31 := by rw [isStream.1]; exact rawFits.2
        have positive : id ≠ 0 := by rw [isStream.1]; exact isStream.2
        dsimp only
        rw [ite_eq_right (by decide)]
        unfold stepped ownReader ownBuffer ownBlock
        dsimp only
        isplitr
        · ipureintro; exact ⟨rfl, rfl, positive, small⟩
        iexists _
        iframe Hr
        dsimp only
        iframe
        ipureintro
        exact ⟨limit, rfl⟩
    | some block =>
      rw [ownBlock]
      icases Hblock with ⟨Hblock, Hblockcap, %isIn⟩
      have isIn := isIn.1
      rw [isIn, isError]
      wp_auto
      cases why with
      | connection code =>
        rw [show (H2.Error.connection code).toGo.Stream' = W64 0 from rfl, decide_true_of rfl]
        wp_auto
        iapply HΦ
        unfold stepped
        ipureintro
        exact ⟨rfl, rfl⟩
      | stream id code =>
        have isStream := H2.readFrame_streamError parsing
        have small : id < 2 ^ 31 := by rw [isStream.1]; exact rawFits.2
        have positive : id ≠ 0 := by rw [isStream.1]; exact isStream.2
        rw [show (H2.Error.stream id code).toGo.Stream' = W64 (id : Int) from rfl,
          decide_false_of (by word)]
        wp_auto
        iapply HΦ
        dsimp only
        rw [ite_eq_left (by rfl)]
        unfold stepped
        ipureintro
        exact ⟨rfl, rfl⟩
  | ok frame =>
    unfold parsed
    dsimp only
    icases Hparsed with ⟨Hframe, %isParsed⟩
    have fits : frame.Fits H2.serverSettings.maxFrameSize := H2.readFrame_fits rawFits.1 rawFits.2
      (by
        have := H2.announced_of_readRaw cutOff
        rw [says] at this
        cases this
        exact Nat.not_lt.1 long) parsing
    rw [isParsed.2]
    wp_auto
    ihave %isPart := ownBlock_fits maxBlock v receiving $$ Hblock
    wp_apply wp_Reader_assemble r { v with buf' := buf } maxBlock receiving f frame limit fits
      $$ [Hr Hblock Hframe] as %verdict₂ %result %error₂ Hassembled
    · iframe Hr Hframe
      cases receiving <;> (unfold ownBlock; iframe)
    iapply HΦ
    unfold H2.frameStep
    rw [parsing]
    dsimp only
    cases putTogether : H2.assemble receiving frame with
    | error code =>
      unfold assembled stepped
      iexact Hassembled
    | ok result₂ =>
    obtain ⟨after, piece⟩ := result₂
    dsimp only
    unfold assembled
    dsimp only
    by_cases long : maxBlock < H2.blockLength after piece
    · rw [ite_eq_left long, ite_eq_left long]
      unfold stepped
      iexact Hassembled
    rw [ite_eq_right long, ite_eq_right long]
    have found := H2.assemble_fits fits isPart putTogether long
    cases piece with
    | some piece =>
      dsimp only
      unfold stepped ownReader ownBuffer assembledReader
      dsimp only
      icases Hassembled with ⟨%isPiece, Hresult, %v', %same, Hr, Hblock⟩
      isplitr
      · ipureintro; exact ⟨isPiece, found.2 piece rfl⟩
      iframe Hresult
      iexists v'
      rw [same.2]
      iframe
      ipureintro
      exact ⟨same.1.trans limit.1, limit.2⟩
    | none =>
      dsimp only
      unfold stepped ownReader ownBuffer assembledReader
      dsimp only
      icases Hassembled with ⟨%isPart, %v', %same, Hr, Hblock⟩
      isplitr
      · ipureintro; exact isPart
      iexists v'
      rw [same.2]
      iframe
      ipureintro
      exact ⟨same.1.trans limit.1, limit.2⟩

end github_com.iasakura.wandler.h2

end proof

end Perennial
