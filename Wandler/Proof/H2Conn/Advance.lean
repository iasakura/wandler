/-
What the server does between two frames of a connection of HTTP/2 (`advance` in `h2conn.go`): it lets
the client send more of the oldest request that is arriving. What the program keeps stays right
(`ownServed`).
-/
module

public import Wandler.Proof.H2Conn.Message

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]
variable [names : LinkNames]
variable (config : Config) (C : PartsContract GF) (γ : GName) (c : w64)

namespace github_com.iasakura.wandler

theorem ownProgress_receiving (heard : List (Nat × Except Refusal Wandler.Request)) (v : h2Stream)
    (kept : H2.Kept) (isReceiving : v.progress' = W64 0) :
    ownProgress config C c heard v kept kept.progress ⊢
      ⌜∃ fields content, kept.progress = .receiving fields content⌝ := by
  rcases progress_cases kept.progress with ⟨fields, content, is⟩ | ⟨request, is⟩ | past
  · exact BI.pure_intro ⟨fields, content, is⟩
  · rw [is]
    unfold ownProgress
    iintro H
    iexfalso
    iexact H
  · iintro H
    ihave %not := ownProgress_past config C c heard v kept kept.progress past $$ H
    exact absurd isReceiving not

/-- A handler has the request of a stream whose progress is `handling`. It has given a part of the
response, or none. -/
theorem ownProgress_handling (heard : List (Nat × Except Refusal Wandler.Request)) (v : h2Stream)
    (kept : H2.Kept) (isHandling : v.progress' = W64 4) :
    ownProgress config C c heard v kept kept.progress ⊢
      ⌜(∃ request, kept.progress = .handling request) ∨
        ∃ request soFar rest, kept.progress = .streaming request soFar rest⌝ := by
  generalize kept.progress = progress
  unfold ownProgress
  cases progress with
  | receiving fields content =>
    iintro ⟨%right, -⟩
    rw [isHandling] at right
    exact absurd right.1 (by decide)
  | arrived request => iintro H; iexfalso; iexact H
  | answered => iintro H; iexfalso; iexact H
  | handling request => exact BI.pure_intro (.inl ⟨request, rfl⟩)
  | streaming request soFar rest => exact BI.pure_intro (.inr ⟨request, soFar, rest, rfl⟩)
  | sending request response rest =>
    iintro ⟨%right, -⟩
    rw [isHandling] at right
    exact absurd right.1 (by decide)
  | discarding =>
    iintro %right
    rw [isHandling] at right
    exact absurd right (by cases v.ended' <;> decide)

omit names in
/-- `limit` changes nothing that the proofs speak of. -/
theorem wp_h2Conn_limit (p : Loc) (v : h2Conn) (seconds : w64) :
    {{ (p ↦ v : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"limit")) (Val #seconds))
    {{ RET #(); p ↦ v }} := by
  wp_start as Hp
  wp_auto
  cases v.stopping' with
  | true =>
    wp_auto
    iapply HΦ $$ Hp
  | false =>
    wp_auto
    wp_apply wp_SetReadDeadline
    iapply HΦ $$ Hp

omit names in
/-- `allowSilence` changes nothing that the proofs speak of. -/
theorem wp_h2Conn_allowSilence (p : Loc) (v : h2Conn) (long : Bool) :
    {{ (p ↦ v : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"allowSilence")) (Val #long))
    {{ (patient : Bool), RET #(); p ↦ { v with patient' := patient } }} := by
  wp_start as Hp
  unfold noDeadline idleSeconds
  wp_auto
  by_cases same : long = v.patient'
  · rw [decide_true_of same]
    wp_auto
    iapply HΦ $$ %v.patient' Hp
  · rw [decide_false_of same]
    wp_auto
    cases long with
    | true =>
      wp_auto
      wp_apply wp_SetIdleTimeout
      iapply HΦ $$ %true Hp
    | false =>
      wp_auto
      wp_apply wp_SetIdleTimeout
      iapply HΦ $$ %false Hp

/-- What the progress of a stream in the program says of the stream. -/
theorem ownProgress_which (heard : List (Nat × Except Refusal Wandler.Request)) (v : h2Stream)
    (kept : H2.Kept) :
    ownProgress config C c heard v kept kept.progress ⊢
      ⌜(v.progress' = W64 0 → ∃ fields content, kept.progress = .receiving fields content) ∧
        (v.progress' = W64 4 → kept.progress.Past)⌝ := by
  by_cases arriving : v.progress' = W64 0
  · iintro H
    ihave %is := ownProgress_receiving config C c heard v kept arriving $$ H
    ipureintro
    exact ⟨fun _ => is, fun handled => absurd (arriving.symm.trans handled) (by decide)⟩
  by_cases handled : v.progress' = W64 4
  · iintro H
    ihave %is := ownProgress_handling config C c heard v kept handled $$ H
    ipureintro
    refine ⟨fun no => absurd no arriving, fun _ => ?_⟩
    rcases is with ⟨request, is⟩ | ⟨request, soFar, rest, is⟩ <;> rw [is] <;> trivial
  · exact BI.pure_intro ⟨fun no => absurd no arriving, fun no => absurd no handled⟩

/-- `oldestOf` returns a stream with the progress that it was asked for, if it returns one. Which of
them, the proofs do not need. -/
theorem wp_h2Conn_oldestOf (p : Loc) (v : h2Conn) (progress : w64) (large : Bool)
    (all : List H2.Kept) (heard : List (Nat × Except Refusal Wandler.Request)) :
    {{ p ↦ v ∗ ownStreams config C c heard v.streams' all }}
      (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"oldestOf")) (Val #progress))
        (Val #large))
    {{ (st : Loc), RET #st; p ↦ v ∗
        ((⌜st = null⌝ ∗ ownStreams config C c heard v.streams' all) ∨
          ∃ front kept back,
            ⌜st ≠ null ∧ all = front ++ kept :: back ∧
              (progress = W64 0 → ∃ fields content, kept.progress = .receiving fields content) ∧
              (progress = W64 4 → kept.progress.Past)⌝ ∗
            ownKept config C c heard st kept ∗
            ownOthers config C c heard v.streams' st front back) }} := by
  wp_start as ⟨Hp, Hstreams⟩
  unfold ownStreams
  icases Hstreams with ⟨%pointers, Hs, Hcap, Hall⟩
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  ihave %Hsame := BigSepL2.bigSepL2_length $$ Hall
  ihave HI : (∃ (before after : List Loc) (front back : List H2.Kept) (st : Loc),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "st" ∷ st_ptr ↦ st ∗
      "%Hsplit" ∷ ⌜pointers = before ++ after ∧ all = front ++ back ∧
        before.length = front.length⌝ : IProp GF)
    $$ [i st]
  · iexists [], pointers, [], all, _
    iframe
    ipureintro; exact ⟨rfl, rfl, rfl⟩
  wp_for HI
  obtain ⟨rfl, rfl, same⟩ := Hsplit
  cases after with
  | nil =>
    obtain rfl : back = [] := List.eq_nil_of_length_eq_zero (by
      simp only [List.length_append, List.length_nil] at Hsame; omega)
    simp only [List.append_nil] at Hlen Hsame ⊢
    rw [loop_off (by word)]
    wp_auto
    iapply HΦ
    iframe Hp
    ileft
    isplitr
    · ipureintro; rfl
    iexists before
    iframe
  | cons l after =>
    cases back with
    | nil => simp only [List.length_append, List.length_nil, List.length_cons] at Hsame; omega
    | cons kept back =>
    simp only [List.length_append, List.length_cons] at Hlen Hsame
    rw [loop_on (by word)]
    wp_auto
    have Hi : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by word
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index v.streams' _ _ _ l (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hi]; simp
    icases (BigSepL2.bigSepL2_append (.inl same)).1 $$ Hall with ⟨Hfront, Hrest⟩
    icases BigSepL2.bigSepL2_cons.1 $$ Hrest with ⟨Hst, Hback⟩
    iunfold ownKept at Hst
    icases Hst with ⟨%sv, Hst, %keeps, Hmessage⟩
    ihave %which := ownProgress_which config C c heard sv kept $$ Hmessage
    wp_auto
    wp_bind (If _ _ (Val #false))
    iapply wp_wand (Φ := fun answer => iprop(∃ found : Bool,
      ⌜answer = #found ∧ (found = true → sv.progress' = progress)⌝ ∗
      st_ptr ↦ l ∗ l ↦ sv ∗ large_ptr ↦ large ∗ progress_ptr ↦ progress))
      $$ [st Hst large progress]
    · by_cases here : sv.progress' = progress
      · rw [decide_true_of here]
        wp_auto
        cases isLarge : sv.large' with
        | true =>
          wp_auto
          iexists true
          iframe
          ipureintro; exact ⟨rfl, fun _ => here⟩
        | false =>
          wp_auto
          iexists !large
          iframe
          ipureintro; exact ⟨rfl, fun _ => here⟩
      · rw [decide_false_of here]
        wp_auto
        iexists false
        iframe
        ipureintro; exact ⟨rfl, fun no => by cases no⟩
    iintro %answer ⟨%found, %isFound, st, Hst, large, progress⟩
    obtain ⟨rfl, isHere⟩ := isFound
    cases found with
    | true =>
      have here := isHere rfl
      wp_auto
      wp_for_post
      icases typedPointsto_not_null_dup _ _ _ $$ Hst with ⟨Hst, %Hnull⟩
      iapply HΦ
      iframe Hp
      iright
      iexists front, kept, back
      isplitr
      · ipureintro
        exact ⟨Hnull, rfl, fun zero => which.1 (here.trans zero), fun four => which.2 (here.trans four)⟩
      isplitl [Hst Hmessage]
      · unfold ownKept
        iexists sv
        iframe Hst Hmessage
        ipureintro; exact keeps
      · unfold ownOthers
        iexists before, after
        iframe
    | false =>
      wp_auto
      wp_for_post
      iframe Hp Hcap Hs HΦ
      isplitl [Hfront Hback Hst Hmessage]
      · iapply BigSepL2.bigSepL2_app_wand $$ Hfront
        iapply BigSepL2.bigSepL2_cons.2
        iframe Hback
        unfold ownKept
        iexists sv
        iframe Hst Hmessage
        ipureintro; exact keeps
      iframe
      iexists before ++ [l], after, front ++ [kept], back, l
      rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [l]).length : Int) by
        simp only [List.length_append, List.length_singleton]; word]
      iframe
      ipureintro
      exact ⟨by simp, by simp, by simp [same]⟩

omit names in
/-- `rest` changes nothing that the proofs speak of. -/
theorem wp_h2Conn_rest (p : Loc) (v : h2Conn) (patient : Bool) :
    {{ (p ↦ v : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"rest")) (Val #patient))
    {{ (oldest : w64) (silent : Bool), RET #true;
        p ↦ { v with oldest' := oldest, patient' := silent } }} := by
  wp_start as Hp
  unfold noDeadline
  wp_auto
  by_cases none : v.oldest' = W64 0
  · rw [decide_true_of none]
    wp_auto
    wp_apply wp_h2Conn_allowSilence p v _ $$ Hp as %silent Hp
    iapply HΦ $$ %v.oldest' %silent Hp
  · rw [decide_false_of none]
    wp_auto
    wp_apply wp_h2Conn_limit $$ Hp as Hp
    wp_apply wp_h2Conn_allowSilence p _ _ $$ Hp as %silent Hp
    iapply HΦ $$ %(W64 0) %silent Hp

/-! ## Between two frames, or in a field block -/

/-- `ownServed`, also for a program that has read a part `receiving` of a field block. The goroutine
of a handler sends its response whatever the goroutine that reads has read last. -/
def ownKeeping (receiving : Option H2.Unfinished) (p : Loc) (octets : Bytes) : IProp GF :=
  iprop(∃ (streams : GoSlice) (heard : List (Nat × Except Refusal Wandler.Request))
      (all : List H2.Kept),
    ownSerial config C γ c p streams receiving octets heard all ∗
    ownStreams config C c heard streams all)

theorem ownKeeping_put (receiving : Option H2.Unfinished) (p st : Loc) (octets : Bytes)
    (streams : GoSlice) (heard : List (Nat × Except Refusal Wandler.Request))
    (front back : List H2.Kept) (kept : H2.Kept) :
    ownSerial config C γ c p streams receiving octets heard (front ++ kept :: back) ∗
        ownKept config C c heard st kept ∗ ownOthers config C c heard streams st front back ⊢
      ownKeeping config C γ c receiving p octets := by
  iintro ⟨Hserial, Hst, Hothers⟩
  unfold ownKeeping
  iexists streams, heard, front ++ kept :: back
  iframe Hserial
  iapply ownOthers_put config C c heard streams st front back kept
  iframe

/-- Between two frames, what the program keeps is `ownServed`. -/
theorem ownServed_keeping (p : Loc) (octets : Bytes) :
    ownServed config C γ c p octets ⊣⊢ ownKeeping config C γ c none p octets := .rfl

/-- `goOn` lets the client send more of a request that is arriving, if the server has read enough of
it. What the program has of the connection stays right. -/
theorem wp_h2Conn_goOn (p st : Loc) (receiving : Option H2.Unfinished) (octets : Bytes)
    (streams : GoSlice) (heard : List (Nat × Except Refusal Wandler.Request))
    (front back : List H2.Kept) (kept : H2.Kept) (fields : List Wandler.Field) (content : Bytes)
    (isArriving : kept.progress = .receiving fields content) :
    {{ httpInvAllAt config.words H2.hpack γ C ∗
        ownSerial config C γ c p streams receiving octets heard (front ++ kept :: back) ∗
        ownKept config C c heard st kept ∗ ownOthers config C c heard streams st front back }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"goOn")) (Val #st))
    {{ (ok : Bool), RET #ok;
        if ok then ownKeeping config C γ c receiving p octets else True }} := by
  wp_start as ⟨#Hinv, Hserial, Hst, Hothers⟩
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  obtain rfl := same.streams
  have number := same.number
  have bounds := agrees.bounds
  unfold grantAfter
  iunfold ownKept at Hst
  icases Hst with ⟨%v, Hst, %keeps, Hmessage⟩
  rw [isArriving]
  iunfold ownProgress at Hmessage
  icases Hmessage with ⟨%right, Hmessage⟩
  wp_auto
  wp_apply wp_h2Conn_allowSilence p pv false $$ Hp as %patient Hp
  wp_bind (If _ _ _)
  iapply wp_wand (Φ := fun answer => iprop(∃ oldest : w64, ⌜answer = executeVal⌝ ∗ p_ptr ↦ p ∗
    st_ptr ↦ st ∗ st ↦ v ∗ p ↦ { pv with oldest' := oldest, patient' := patient }))
    $$ [p st Hst Hp]
  · by_cases already : v.id' = pv.oldest'
    · rw [decide_true_of already]
      wp_auto
      iexists pv.oldest'
      iframe
      itrivial
    · rw [decide_false_of already]
      wp_auto
      wp_apply wp_h2Conn_limit $$ Hp as Hp
      iexists v.id'
      iframe
      itrivial
  iintro %answer ⟨%oldest, %isAnswer, p, st, Hst, Hp⟩
  subst isAnswer
  wp_auto
  have same' : Keeps config c { pv with oldest' := oldest, patient' := patient } pv.streams' serial :=
    { same with }
  ihave Hafter : (∀ (server : H2.ServerSide H2.hpack.Table) (read : Nat) (consumed : w64)
        (large : Bool),
      ⌜uint.nat consumed ≤ 65535 ∧ uint.nat consumed ≤ read ∧
        (serial.keep (front ++ { kept with consumed := read } :: back)).Agrees
          { seen.state with server }⌝ -∗
      ownHttp2 config.words H2.hpack C γ (tcpConn GF c) (seen.withServer server) octets heard -∗
      p ↦ { pv with oldest' := oldest, patient' := patient } -∗
      st ↦ { v with consumed' := consumed, large' := large } -∗
      ownKeeping config C γ c receiving p octets : IProp GF) $$ [Hdecoder Hdates Hothers Hmessage]
  · iintro %server %read %consumed %large %few Hc Hp Hst
    iapply ownKeeping_put config C γ c receiving p st octets pv.streams' heard front back
      { kept with consumed := read }
    iframe Hothers
    isplitl [Hc Hp Hdecoder Hdates]
    · iapply ownSerial_intro config C γ c (seen := seen.withServer server)
        (same'.keep config c _) few.2.2 isReceiving rfl
      iframe
    iapply ownKept_intro config C c (v := { v with consumed' := consumed, large' := large })
      (kept := { kept with consumed := read }) { keeps with consumed := few.2.1 }
    dsimp only
    rw [isArriving]
    unfold ownProgress
    dsimp only
    iframe
    ipureintro
    exact ⟨right.1, right.2.1, few.1, right.2.2.2⟩
  by_cases few : uint.nat v.consumed' < 32768
  · rw [decide_true_of (by word)]
    wp_auto
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    have unchanged : (serial.keep (front ++ kept :: back)).Agrees seen.state := by
      rw [← isAll]; exact agrees
    ispecialize Hafter $$ %seen.state.server %kept.consumed %v.consumed' %v.large'
      %(And.intro right.2.2.1 (And.intro keeps.consumed unchanged))
    rw [show seen.withServer seen.state.server = seen from rfl]
    iapply Hafter $$ Hc Hp Hst
  rw [decide_false_of (by word)]
  wp_auto
  have small := keeps.stream
  have isId : uint.nat v.id' = kept.stream := by rw [keeps.id]; word
  have isConsumed := right.2.2.1
  have isStream := agrees.isStream (kept := kept) (by rw [isAll]; simp)
  obtain ⟨server, maySend, granted⟩ := agrees.sendStreamWindow isAll
    (increment := uint.nat v.consumed') ⟨by omega, by omega⟩ keeps.consumed
  wp_apply wp_h2Conn_grant config C γ c p _ _ (by rw [isId]; exact isStream.2)
    ⟨by omega, by omega⟩ _ (by exact same.number) seen octets heard server
    (by rw [isId]; exact maySend) $$ [$Hinv $Hc $Hp] as %ok ⟨Hp, Hc⟩
  iapply HΦ
  cases ok with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  | true =>
    simp only [↓reduceIte]
    iapply Hafter $$ %server %0 %(W64 0) %true
      %(And.intro (by decide) (And.intro (by decide) granted)) Hc Hp Hst

/-- `advance` keeps what the program has of the connection right. It is called between two frames of
the client, and after a response, which may be in the middle of a field block of the client. -/
theorem wp_h2Conn_advance (p : Loc) (receiving : Option H2.Unfinished) (octets : Bytes) :
    {{ httpInvAllAt config.words H2.hpack γ C ∗ ownKeeping config C γ c receiving p octets }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"advance")) (Val #()))
    {{ (ok : Bool), RET #ok;
        if ok then ownKeeping config C γ c receiving p octets else True }} := by
  wp_start as ⟨#Hinv, Hserved⟩
  iunfold ownKeeping at Hserved
  icases Hserved with ⟨%streams, %heard, %all, Hserial, Hstreams⟩
  wp_auto
  wp_apply wp_h2Conn_forget config C γ c p streams receiving octets heard all
    $$ [$Hserial $Hstreams] as %streams %all ⟨Hserial, Hstreams⟩
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  obtain rfl := same.streams
  unfold _root_.Perennial.github_com.iasakura.wandler.receiving handling
  -- What the program has when `rest` has returned.
  have idle : ∀ (oldest : w64) (patient : Bool),
      ownHttp2 config.words H2.hpack C γ (tcpConn GF c) seen octets heard ∗
        hpack.ownDecoder pv.decoder' serial.decoder ∗ ownNotes pv.dates' pv.log' pv.moved' ∗
        ownStreams config C c heard pv.streams' all ∗
        p ↦ { pv with oldest' := oldest, patient' := patient } ⊢
      ownKeeping config C γ c receiving p octets := fun oldest patient => by
    iintro ⟨Hc, Hdecoder, Hdates, Hstreams, Hp⟩
    unfold ownKeeping
    iexists pv.streams', heard, all
    iframe Hstreams
    iapply ownSerial_intro config C γ c (v := { pv with oldest' := oldest, patient' := patient })
      { same with } agrees isReceiving isAll
    iframe
  wp_apply wp_h2Conn_oldestOf config C c p pv (W64 0) true all heard $$ [$Hp $Hstreams]
    as %st ⟨Hp, Hfound⟩
  icases Hfound with (⟨%isNull, Hstreams⟩ | ⟨%front, %kept, %back, %found, Hst, Hothers⟩)
  rotate_left
  · rw [decide_false_of found.1]
    obtain ⟨-, rfl, arriving, -⟩ := found
    obtain ⟨fields, content, isArriving⟩ := arriving trivial
    wp_auto
    wp_apply wp_h2Conn_goOn config C γ c p st receiving octets pv.streams' heard front back kept
      fields content isArriving $$ [$Hinv Hc Hp Hdecoder Hdates $Hst $Hothers] as %ok Hafter
    · iapply ownSerial_intro config C γ c same agrees isReceiving isAll
      iframe
    iapply HΦ $$ Hafter
  subst isNull
  wp_auto
  wp_apply wp_h2Conn_oldestOf config C c p pv (W64 4) true all heard $$ [$Hp $Hstreams]
    as %holder ⟨Hp, Hfound⟩
  icases Hfound with (⟨%isNull, Hstreams⟩ | ⟨%front, %kept, %back, %found, Hst, Hothers⟩)
  rotate_left
  · -- A handler has the large request.
    rw [decide_false_of found.1]
    obtain ⟨-, rfl, -⟩ := found
    wp_auto
    wp_apply wp_h2Conn_rest p pv true $$ Hp as %oldest %silent Hp
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iapply idle oldest silent
    iframe Hc Hdecoder Hdates Hp
    iapply ownOthers_put config C c heard pv.streams' holder front back kept
    iframe
  subst isNull
  wp_auto
  wp_apply wp_h2Conn_oldestOf config C c p pv (W64 0) false all heard $$ [$Hp $Hstreams]
    as %st ⟨Hp, Hfound⟩
  icases Hfound with (⟨%isNull, Hstreams⟩ | ⟨%front, %kept, %back, %found, Hst, Hothers⟩)
  rotate_left
  · rw [decide_false_of found.1]
    obtain ⟨-, rfl, arriving, -⟩ := found
    obtain ⟨fields, content, isArriving⟩ := arriving trivial
    wp_auto
    wp_apply wp_h2Conn_goOn config C γ c p st receiving octets pv.streams' heard front back kept
      fields content isArriving $$ [$Hinv Hc Hp Hdecoder Hdates $Hst $Hothers] as %ok Hafter
    · iapply ownSerial_intro config C γ c same agrees isReceiving isAll
      iframe
    iapply HΦ $$ Hafter
  subst isNull
  wp_auto
  wp_apply wp_h2Conn_oldestOf config C c p pv (W64 4) false all heard $$ [$Hp $Hstreams]
    as %handled ⟨Hp, Hfound⟩
  ihave Hstreams : (ownStreams config C c heard pv.streams' all : IProp GF) $$ [Hfound]
  · icases Hfound with (⟨-, Hstreams⟩ | ⟨%front, %kept, %back, %found, Hst, Hothers⟩)
    · iexact Hstreams
    · obtain ⟨-, rfl, -⟩ := found
      iapply ownOthers_put config C c heard pv.streams' handled front back kept
      iframe
  wp_apply wp_h2Conn_rest p pv _ $$ Hp as %oldest %silent Hp
  iapply HΦ $$ %true
  simp only [↓reduceIte]
  iapply idle oldest silent
  iframe

end github_com.iasakura.wandler

end proof

end Perennial
