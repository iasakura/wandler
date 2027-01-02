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
variable (config : Config) (C : PartsContract GF)

namespace github_com.iasakura.wandler

variable (W : Http2Conn config.words H2.hpack C) (c : w64)

theorem ownProgress_receiving (heard : List (Nat × Except Refusal Wandler.Request)) (v : h2Stream)
    (kept : H2.Kept) (isReceiving : v.progress' = W64 0) :
    ownProgress config C W c heard v kept kept.progress ⊢
      ⌜∃ fields content, kept.progress = .receiving fields content⌝ := by
  rcases progress_cases kept.progress with ⟨fields, content, is⟩ | ⟨request, is⟩ | past
  · exact BI.pure_intro ⟨fields, content, is⟩
  · rw [is]
    unfold ownProgress
    iintro H
    iexfalso
    iexact H
  · iintro H
    ihave %not := ownProgress_past config C W c heard v kept kept.progress past $$ H
    exact absurd isReceiving not

/-- A handler has the request of a stream whose progress is `handling`. It has given a part of the
response, or none. -/
theorem ownProgress_handling (heard : List (Nat × Except Refusal Wandler.Request)) (v : h2Stream)
    (kept : H2.Kept) (isHandling : v.progress' = W64 4) :
    ownProgress config C W c heard v kept kept.progress ⊢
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
    ownProgress config C W c heard v kept kept.progress ⊢
      ⌜(v.progress' = W64 0 → ∃ fields content, kept.progress = .receiving fields content) ∧
        (v.progress' = W64 4 → kept.progress.Past)⌝ := by
  by_cases arriving : v.progress' = W64 0
  · iintro H
    ihave %is := ownProgress_receiving config C W c heard v kept arriving $$ H
    ipureintro
    exact ⟨fun _ => is, fun handled => absurd (arriving.symm.trans handled) (by decide)⟩
  by_cases handled : v.progress' = W64 4
  · iintro H
    ihave %is := ownProgress_handling config C W c heard v kept handled $$ H
    ipureintro
    refine ⟨fun no => absurd no arriving, fun _ => ?_⟩
    rcases is with ⟨request, is⟩ | ⟨request, soFar, rest, is⟩ <;> rw [is] <;> trivial
  · exact BI.pure_intro ⟨fun no => absurd no arriving, fun no => absurd no handled⟩

/-- `oldestOf` returns a stream with the progress that it was asked for, if it returns one. Which of
them, the proofs do not need. -/
theorem wp_h2Conn_oldestOf (p : Loc) (v : h2Conn) (progress : w64) (large : Bool)
    (all : List H2.Kept) (heard : List (Nat × Except Refusal Wandler.Request)) :
    {{ p ↦ v ∗ ownStreams config C W c heard v.streams' all }}
      (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"oldestOf")) (Val #progress))
        (Val #large))
    {{ (st : Loc), RET #st; p ↦ v ∗
        ((⌜st = null⌝ ∗ ownStreams config C W c heard v.streams' all) ∨
          ∃ front kept back,
            ⌜st ≠ null ∧ all = front ++ kept :: back ∧
              (progress = W64 0 → ∃ fields content, kept.progress = .receiving fields content) ∧
              (progress = W64 4 → kept.progress.Past)⌝ ∗
            ownKept config C W c heard st kept ∗
            ownOthers config C W c heard v.streams' st front back) }} := by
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
    ihave %which := ownProgress_which config C W c heard sv kept $$ Hmessage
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
    ownSerial config C W c p streams receiving octets heard all ∗
    ownStreams config C W c heard streams all)

theorem ownKeeping_put (receiving : Option H2.Unfinished) (p st : Loc) (octets : Bytes)
    (streams : GoSlice) (heard : List (Nat × Except Refusal Wandler.Request))
    (front back : List H2.Kept) (kept : H2.Kept) :
    ownSerial config C W c p streams receiving octets heard (front ++ kept :: back) ∗
        ownKept config C W c heard st kept ∗ ownOthers config C W c heard streams st front back ⊢
      ownKeeping config C W c receiving p octets := by
  iintro ⟨Hserial, Hst, Hothers⟩
  unfold ownKeeping
  iexists streams, heard, front ++ kept :: back
  iframe Hserial
  iapply ownOthers_put config C W c heard streams st front back kept
  iframe

/-- Between two frames, what the program keeps is `ownServed`. -/
theorem ownServed_keeping (p : Loc) (octets : Bytes) :
    ownServed config C W c p octets ⊣⊢ ownKeeping config C W c none p octets := .rfl

omit names in
/-- `goOn` changes nothing that the proofs speak of. -/
theorem wp_h2Conn_goOn (p st : Loc) (pv : h2Conn) (v : h2Stream) :
    {{ (p ↦ pv ∗ st ↦ v : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"goOn")) (Val #st))
    {{ (oldest : w64) (patient : Bool), RET #();
        p ↦ { pv with oldest' := oldest, patient' := patient } ∗ st ↦ v }} := by
  wp_start as ⟨Hp, Hst⟩
  wp_auto
  wp_apply wp_h2Conn_allowSilence p pv false $$ Hp as %patient Hp
  by_cases already : v.id' = pv.oldest'
  · rw [decide_true_of already]
    wp_auto
    iapply HΦ $$ %pv.oldest' %patient
    iframe
  · rw [decide_false_of already]
    wp_auto
    wp_apply wp_h2Conn_limit $$ Hp as Hp
    iapply HΦ $$ %v.id' %patient
    iframe

/-- `larges` changes nothing. Which number it returns, the proofs do not need: it decides which
requests the client may send more of, and the server may let the client send more of any. -/
theorem wp_h2Conn_larges_at (p : Loc) (v : h2Conn) (pointers : List Loc) (all : List H2.Kept)
    (heard : List (Nat × Except Refusal Wandler.Request)) :
    {{ p ↦ v ∗ v.streams' ↦* pointers ∗
        [∗list] st;kept ∈ pointers;all, ownKept config C W c heard st kept }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"larges")) (Val #()))
    {{ (n : w64), RET #n; p ↦ v ∗ v.streams' ↦* pointers ∗
        [∗list] st;kept ∈ pointers;all, ownKept config C W c heard st kept }} := by
  wp_start as ⟨Hp, Hs, Hall⟩
  unfold receiving handling
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  ihave %Hsame := BigSepL2.bigSepL2_length $$ Hall
  ihave HI : (∃ (i : Nat) (st : Loc) (n : w64),
      "i" ∷ i_ptr ↦ W64 (i : Int) ∗ "st" ∷ st_ptr ↦ st ∗ "n" ∷ n_ptr ↦ n ∗
      "%Hi" ∷ ⌜i ≤ pointers.length⌝ : IProp GF) $$ [i st n]
  · iexists 0, _, _
    iframe
    ipureintro; exact Nat.zero_le _
  wp_for HI
  by_cases last : i = pointers.length
  · rw [loop_off (by word)]
    wp_auto
    iapply HΦ
    iframe
  have below : i < pointers.length := by omega
  rw [loop_on (by word)]
  wp_auto
  have isI : sint.Z (W64 (i : Int)) = (i : Int) := by word
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index v.streams' _ _ _ pointers[i] (by omega) $$ [Hs] as Hs
  · iframe Hs
    ipureintro
    rw [isI]; simp
  icases BigSepL2.bigSepL2_lookup_acc (i := i) (List.getElem?_eq_getElem below)
    (List.getElem?_eq_getElem (Hsame ▸ below)) $$ Hall with ⟨Hst, Hall⟩
  iunfold ownKept at Hst
  icases Hst with ⟨%sv, Hst, %keeps, Hmessage⟩
  wp_auto
  wp_bind (If _ _ _)
  iapply wp_wand (Φ := fun answer => iprop(⌜answer = executeVal⌝ ∗ ∃ n : w64,
    st_ptr ↦ pointers[i] ∗ n_ptr ↦ n ∗ pointers[i] ↦ sv)) $$ [st n Hst]
  · cases isLarge : sv.large' with
    | false =>
      wp_auto
      iframe
      itrivial
    | true =>
      wp_auto
      by_cases first : sv.progress' = W64 0
      · rw [decide_true_of first]
        wp_auto
        iframe
        itrivial
      rw [decide_false_of first]
      wp_auto
      by_cases second : sv.progress' = W64 4
      · rw [decide_true_of second]
        wp_auto
        iframe
        itrivial
      · rw [decide_false_of second]
        wp_auto
        iframe
        itrivial
  iintro %answer ⟨%isAnswer, %next, st, n, Hst⟩
  subst isAnswer
  wp_for_post
  iframe Hp Hs HΦ
  isplitl [Hall Hst Hmessage]
  · iapply Hall
    unfold ownKept
    iexists sv
    iframe Hst Hmessage
    ipureintro; exact keeps
  iframe
  iexists i + 1, _, next
  rw [show W64 (i : Int) + W64 1 = W64 ((i + 1 : Nat) : Int) by word]
  iframe
  ipureintro; omega

theorem wp_h2Conn_larges (p : Loc) (v : h2Conn) (all : List H2.Kept)
    (heard : List (Nat × Except Refusal Wandler.Request)) :
    {{ p ↦ v ∗ ownStreams config C W c heard v.streams' all }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"larges")) (Val #()))
    {{ (n : w64), RET #n; p ↦ v ∗ ownStreams config C W c heard v.streams' all }} := by
  iintro %Φ ⟨Hp, Hstreams⟩ HΦ
  iunfold ownStreams at Hstreams
  icases Hstreams with ⟨%pointers, Hs, Hcap, Hall⟩
  wp_apply wp_h2Conn_larges_at config C W c p v pointers all heard $$ [$Hp $Hs $Hall] as %n ⟨Hp, Hs, Hall⟩
  iapply HΦ
  iframe Hp
  unfold ownStreams
  iexists pointers
  iframe

/-- `larges`, when the program is at the stream at `st`. -/
theorem wp_h2Conn_larges_others (p st : Loc) (v : h2Conn) (front back : List H2.Kept) (kept : H2.Kept)
    (heard : List (Nat × Except Refusal Wandler.Request)) :
    {{ p ↦ v ∗ ownOthers config C W c heard v.streams' st front back ∗ ownKept config C W c heard st kept }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"larges")) (Val #()))
    {{ (n : w64), RET #n; p ↦ v ∗ ownOthers config C W c heard v.streams' st front back ∗
        ownKept config C W c heard st kept }} := by
  iintro %Φ ⟨Hp, Hothers, Hst⟩ HΦ
  iunfold ownOthers at Hothers
  icases Hothers with ⟨%before, %after, Hs, Hcap, Hfront, Hback⟩
  ihave %sameFront := BigSepL2.bigSepL2_length $$ Hfront
  wp_apply wp_h2Conn_larges_at config C W c p v (before ++ st :: after) (front ++ kept :: back) heard
    $$ [$Hp $Hs Hfront Hst Hback] as %n ⟨Hp, Hs, Hall⟩
  · iapply (BigSepL2.bigSepL2_append (.inl sameFront)).2
    iframe Hfront
    iapply BigSepL2.bigSepL2_cons.2
    iframe
  icases (BigSepL2.bigSepL2_append (.inl sameFront)).1 $$ Hall with ⟨Hfront, Hall⟩
  icases BigSepL2.bigSepL2_cons.1 $$ Hall with ⟨Hst, Hback⟩
  iapply HΦ
  iframe Hp Hst
  unfold ownOthers
  iexists before, after
  iframe

/-- `due` returns a stream whose request is arriving and of which the server has read at least
`grantAfter` octets since it last let the client send more, if it returns one. Which of them, the
proofs do not need. -/
theorem wp_h2Conn_due (p : Loc) (v : h2Conn) (all : List H2.Kept)
    (heard : List (Nat × Except Refusal Wandler.Request)) :
    {{ p ↦ v ∗ ownStreams config C W c heard v.streams' all }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"due")) (Val #()))
    {{ (st : Loc), RET #st; p ↦ v ∗
        ((⌜st = null⌝ ∗ ownStreams config C W c heard v.streams' all) ∨
          ∃ (front : List H2.Kept) (kept : H2.Kept) (back : List H2.Kept) (sv : h2Stream),
            ⌜st ≠ null ∧ all = front ++ kept :: back ∧ KeepsStream sv kept ∧
              sv.progress' = W64 0 ∧ 32768 ≤ uint.nat sv.consumed'⌝ ∗
            st ↦ sv ∗ ownProgress config C W c heard sv kept kept.progress ∗
            ownOthers config C W c heard v.streams' st front back) }} := by
  wp_start as ⟨Hp, Hstreams⟩
  unfold receiving grantAfter
  wp_auto
  wp_apply wp_h2Conn_larges config C W c p v all heard $$ [$Hp $Hstreams] as %n ⟨Hp, Hstreams⟩
  unfold ownStreams
  icases Hstreams with ⟨%pointers, Hs, Hcap, Hall⟩
  generalize decide (uint.Z n < uint.Z v.maxLarge') = room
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
    wp_auto
    wp_bind (If _ _ (Val #false))
    iapply wp_wand (Φ := fun answer => iprop(∃ found : Bool,
      ⌜answer = #found ∧
        (found = true → sv.progress' = W64 0 ∧ 32768 ≤ uint.nat sv.consumed')⌝ ∗
      st_ptr ↦ l ∗ l ↦ sv ∗ room_ptr ↦ room))
      $$ [st Hst room]
    · by_cases here : sv.progress' = W64 0
      · rw [decide_true_of here]
        wp_auto
        by_cases enough : 32768 ≤ uint.nat sv.consumed'
        · rw [decide_true_of (by word)]
          wp_auto
          cases isLarge : sv.large' with
          | true =>
            wp_auto
            iexists true
            iframe
            ipureintro; exact ⟨rfl, fun _ => ⟨here, enough⟩⟩
          | false =>
            wp_auto
            iexists room
            iframe
            ipureintro; exact ⟨rfl, fun _ => ⟨here, enough⟩⟩
        · rw [decide_false_of (by word)]
          wp_auto
          iexists false
          iframe
          ipureintro; exact ⟨rfl, nofun⟩
      · rw [decide_false_of here]
        wp_auto
        iexists false
        iframe
        ipureintro; exact ⟨rfl, nofun⟩
    iintro %answer ⟨%found, %isFound, st, Hst, room⟩
    obtain ⟨rfl, isHere⟩ := isFound
    cases found with
    | true =>
      obtain ⟨here, enough⟩ := isHere rfl
      wp_auto
      wp_for_post
      icases typedPointsto_not_null_dup _ _ _ $$ Hst with ⟨Hst, %Hnull⟩
      iapply HΦ
      iframe Hp
      iright
      iexists front, kept, back, sv
      isplitr
      · ipureintro
        exact ⟨Hnull, rfl, keeps, here, enough⟩
      iframe Hst Hmessage
      unfold ownOthers
      iexists before, after
      iframe
    | false =>
      wp_auto
      wp_for_post
      iframe Hp Hcap Hs HΦ «$res0» room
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

/-- `more` lets the client send more of a request that is arriving, of which the server has read
enough. What the program has of the connection stays right. -/
theorem wp_h2Conn_more (p st : Loc) (receiving : Option H2.Unfinished) (octets : Bytes)
    (streams : GoSlice) (heard : List (Nat × Except Refusal Wandler.Request))
    (front back : List H2.Kept) (kept : H2.Kept) (v : h2Stream) (keeps : KeepsStream v kept)
    (fields : List Wandler.Field) (content : Bytes)
    (isArriving : kept.progress = .receiving fields content)
    (isDue : 32768 ≤ uint.nat v.consumed') :
    {{ W.inv ∗
        ownSerial config C W c p streams receiving octets heard (front ++ kept :: back) ∗
        st ↦ v ∗ ownProgress config C W c heard v kept kept.progress ∗
        ownOthers config C W c heard streams st front back }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"more")) (Val #st))
    {{ (ok : Bool), RET #ok;
        if ok then ownKeeping config C W c receiving p octets else True }} := by
  wp_start as ⟨#Hinv, Hserial, Hst, Hmessage, Hothers⟩
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  obtain rfl := same.streams
  have number := same.number
  have bounds := agrees.bounds
  rw [isArriving]
  iunfold ownProgress at Hmessage
  icases Hmessage with ⟨%right, Hmessage⟩
  wp_auto
  have small := keeps.stream
  have isId : uint.nat v.id' = kept.stream := by rw [keeps.id]; word
  have isConsumed := right.2.2.1
  have isStream := agrees.isStream (kept := kept) (by rw [isAll]; simp)
  wp_apply wp_h2Conn_enlarge $$ [$Hp $Hst] as %more ⟨%isMore, Hp, Hst⟩
  replace isMore := isMore same.largeWindow
  have read := keeps.consumed
  have isSum : uint.nat (v.consumed' + more) = uint.nat v.consumed' + uint.nat more := by word
  obtain ⟨server, maySend, granted⟩ := agrees.sendStreamWindow isAll
    (increment := uint.nat (v.consumed' + more)) ⟨by omega, by omega⟩ (by omega)
  wp_apply wp_h2Conn_grant config C W c p _ _ (by rw [isId]; exact isStream.2)
    ⟨by omega, by omega⟩ _ (by exact same.number) seen octets heard server
    (by rw [isId]; exact maySend) $$ [$Hinv $Hc $Hp] as %ok ⟨Hp, Hc⟩
  iapply HΦ
  cases ok with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  | true =>
    simp only [↓reduceIte]
    iapply ownKeeping_put config C W c receiving p st octets pv.streams' heard front back
      { kept with consumed := kept.consumed - uint.nat (v.consumed' + more) }
    iframe Hothers
    isplitl [Hc Hp Hdecoder Hdates]
    · iapply ownSerial_intro config C W c (seen := seen.withServer server)
        (same.keep config c _) granted isReceiving rfl
      iframe
    iapply ownKept_intro config C W c (v := { v with consumed' := W64 0, large' := true })
      (kept := { kept with consumed := kept.consumed - uint.nat (v.consumed' + more) })
      { keeps with
        consumed := by
          dsimp only
          rw [widened_true, show uint.nat (W64 0) = 0 by decide]
          omega
        consumedSmall := fun _ => by
          dsimp only
          rw [show uint.nat (W64 0) = 0 by decide]
          omega }
    dsimp only
    rw [isArriving]
    unfold ownProgress
    dsimp only
    iframe
    ipureintro
    exact ⟨right.1, right.2.1, by rw [show uint.nat (W64 0) = 0 by decide]; omega, right.2.2.2⟩

/-- `advance` keeps what the program has of the connection right. It is called between two frames of
the client, and after a response, which may be in the middle of a field block of the client. -/
theorem wp_h2Conn_advance (p : Loc) (receiving : Option H2.Unfinished) (octets : Bytes) :
    {{ W.inv ∗ ownKeeping config C W c receiving p octets }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"advance")) (Val #()))
    {{ (ok : Bool), RET #ok;
        if ok then ownKeeping config C W c receiving p octets else True }} := by
  wp_start as ⟨#Hinv, Hserved⟩
  iunfold ownKeeping at Hserved
  icases Hserved with ⟨%streams, %heard, %all, Hserial, Hstreams⟩
  wp_auto
  wp_apply wp_h2Conn_forget config C W c p streams receiving octets heard all
    $$ [$Hserial $Hstreams] as %streams %all ⟨Hserial, Hstreams⟩
  -- The loop: the server lets the client send more of each request that is due.
  ihave HI : ("Hkeeping" ∷ ownKeeping config C W c receiving p octets : IProp GF)
    $$ [Hserial Hstreams]
  · unfold ownKeeping
    iexists streams, heard, all
    iframe
  clear streams heard all
  wp_for HI
  iunfold ownKeeping at Hkeeping
  icases Hkeeping with ⟨%streams, %heard, %all, Hserial, Hstreams⟩
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  obtain rfl := same.streams
  wp_apply wp_h2Conn_due config C W c p pv all heard $$ [$Hp $Hstreams] as %st ⟨Hp, Hfound⟩
  icases Hfound with
    (⟨%isNull, Hstreams⟩ | ⟨%front, %kept, %back, %sv, %found, Hst, Hmessage, Hothers⟩)
  rotate_left
  · rw [decide_false_of found.1]
    obtain ⟨-, rfl, keeps, arriving, isDue⟩ := found
    ihave %is := ownProgress_receiving config C W c heard sv kept arriving $$ Hmessage
    obtain ⟨fields, content, isArriving⟩ := is
    wp_auto
    wp_apply wp_h2Conn_more config C W c p st receiving octets pv.streams' heard front back kept sv
      keeps fields content isArriving isDue
      $$ [$Hinv Hc Hp Hdecoder Hdates $Hst $Hmessage $Hothers] as %ok Hafter
    · iapply ownSerial_intro config C W c same agrees isReceiving isAll
      iframe
    cases ok with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ $$ %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    | true =>
      simp only [↓reduceIte]
      wp_auto
      wp_for_post
      iframe
  subst isNull
  wp_auto
  wp_for_post
  unfold _root_.Perennial.github_com.iasakura.wandler.receiving handling
  -- What the program has when `goOn` or `rest` has returned.
  have idle : ∀ (oldest : w64) (patient : Bool),
      W.own (tcpConn GF c) seen octets heard ∗
        hpack.ownDecoder pv.decoder' serial.decoder ∗ ownNotes pv.dates' pv.log' pv.moved' ∗
        ownStreams config C W c heard pv.streams' all ∗
        p ↦ { pv with oldest' := oldest, patient' := patient } ⊢
      ownKeeping config C W c receiving p octets := fun oldest patient => by
    iintro ⟨Hc, Hdecoder, Hdates, Hstreams, Hp⟩
    unfold ownKeeping
    iexists pv.streams', heard, all
    iframe Hstreams
    iapply ownSerial_intro config C W c (v := { pv with oldest' := oldest, patient' := patient })
      { same with } agrees isReceiving isAll
    iframe
  wp_apply wp_h2Conn_larges config C W c p pv all heard $$ [$Hp $Hstreams] as %n ⟨Hp, Hstreams⟩
  wp_apply wp_h2Conn_oldestOf config C W c p pv (W64 0) _ all heard $$ [$Hp $Hstreams]
    as %st ⟨Hp, Hfound⟩
  icases Hfound with (⟨%isNull, Hstreams⟩ | ⟨%front, %kept, %back, %found, Hst, Hothers⟩)
  rotate_left
  · rw [decide_false_of found.1]
    obtain ⟨-, rfl, -⟩ := found
    iunfold ownKept at Hst
    icases Hst with ⟨%v, Hst, %keeps, Hmessage⟩
    wp_auto
    wp_apply wp_h2Conn_goOn p st pv v $$ [$Hp $Hst] as %oldest %patient ⟨Hp, Hst⟩
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iapply idle oldest patient
    iframe Hc Hdecoder Hdates Hp
    iapply ownOthers_put config C W c heard pv.streams' st front back kept
    iframe Hothers
    iapply ownKept_intro config C W c keeps
    iframe
  subst isNull
  wp_auto
  wp_apply wp_h2Conn_oldestOf config C W c p pv (W64 4) false all heard $$ [$Hp $Hstreams]
    as %handled ⟨Hp, Hfound⟩
  ihave Hstreams : (ownStreams config C W c heard pv.streams' all : IProp GF) $$ [Hfound]
  · icases Hfound with (⟨-, Hstreams⟩ | ⟨%front, %kept, %back, %found, Hst, Hothers⟩)
    · iexact Hstreams
    · obtain ⟨-, rfl, -⟩ := found
      iapply ownOthers_put config C W c heard pv.streams' handled front back kept
      iframe
  wp_apply wp_h2Conn_rest p pv _ $$ Hp as %oldest %silent Hp
  iapply HΦ $$ %true
  simp only [↓reduceIte]
  iapply idle oldest silent
  iframe

end github_com.iasakura.wandler

end proof

end Perennial
