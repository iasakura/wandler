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
variable (config : Config) (C : Contract GF) (γ : GName) (c : w64)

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

/-- `first` returns a stream whose request is arriving, if there is one. -/
theorem wp_h2Conn_first (p : Loc) (v : h2Conn) (all : List H2.Kept)
    (heard : List (Nat × Except Refusal Wandler.Request)) :
    {{ p ↦ v ∗ ownStreams config C c heard v.streams' all }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"first")) (Val #()))
    {{ (st : Loc), RET #st; p ↦ v ∗
        ((⌜st = null⌝ ∗ ownStreams config C c heard v.streams' all) ∨
          ∃ front kept back,
            ⌜st ≠ null ∧ all = front ++ kept :: back ∧
              ∃ fields content, kept.progress = .receiving fields content⌝ ∗
            ownKept config C c heard st kept ∗
            ownOthers config C c heard v.streams' st front back) }} := by
  wp_start as ⟨Hp, Hstreams⟩
  unfold ownStreams
  icases Hstreams with ⟨%pointers, Hs, Hcap, Hall⟩
  unfold receiving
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
    wp_auto
    by_cases here : sv.progress' = W64 0
    · rw [decide_true_of here]
      ihave %isReceiving := ownProgress_receiving config C c heard sv kept here $$ Hmessage
      wp_auto
      wp_for_post
      icases typedPointsto_not_null_dup _ _ _ $$ Hst with ⟨Hst, %Hnull⟩
      iapply HΦ
      iframe Hp
      iright
      iexists front, kept, back
      isplitr
      · ipureintro; exact ⟨Hnull, rfl, isReceiving⟩
      isplitl [Hst Hmessage]
      · unfold ownKept
        iexists sv
        iframe Hst Hmessage
        ipureintro; exact keeps
      · unfold ownOthers
        iexists before, after
        iframe
    · rw [decide_false_of here]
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

/-- `advance` keeps what the program has of the connection right. -/
theorem wp_h2Conn_advance (p : Loc) (octets : Bytes) :
    {{ httpInvAllAt config.words H2.hpack γ C ∗ ownServed config C γ c p octets }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"advance")) (Val #()))
    {{ (ok : Bool), RET #ok; if ok then ownServed config C γ c p octets else True }} := by
  wp_start as ⟨#Hinv, Hserved⟩
  iunfold ownServed at Hserved
  icases Hserved with ⟨%streams, %heard, %all, Hserial, Hstreams⟩
  wp_auto
  wp_apply wp_h2Conn_forget config C γ c p streams none octets heard all
    $$ [$Hserial $Hstreams] as %streams %all ⟨Hserial, Hstreams⟩
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  obtain rfl := same.streams
  have number := same.number
  have bounds := agrees.bounds
  unfold noDeadline grantAfter
  wp_apply wp_h2Conn_first config C c p pv all heard $$ [$Hp $Hstreams] as %st ⟨Hp, Hfound⟩
  icases Hfound with (⟨%isNull, Hstreams⟩ | ⟨%front, %kept, %back, %found, Hst, Hothers⟩)
  · subst isNull
    ihave Hafter : (∀ oldest : w64, p ↦ { pv with oldest' := oldest } -∗
        ownServed config C γ c p octets : IProp GF) $$ [Hc Hdecoder Hdates Hstreams]
    · iintro %oldest Hp
      unfold ownServed
      iexists pv.streams', heard, all
      iframe Hstreams
      iapply ownSerial_intro config C γ c (v := { pv with oldest' := oldest }) { same with } agrees
        isReceiving isAll
      iframe
    wp_auto
    by_cases none : pv.oldest' = W64 0
    · rw [decide_true_of none]
      wp_auto
      iapply HΦ $$ %true
      simp only [↓reduceIte]
      iapply Hafter $$ %pv.oldest' Hp
    · rw [decide_false_of none]
      wp_auto
      wp_apply wp_h2Conn_limit $$ Hp as Hp
      iapply HΦ $$ %true
      simp only [↓reduceIte]
      iapply Hafter $$ %(W64 0) Hp
  obtain ⟨notNull, rfl, fields, content, isArriving⟩ := found
  iunfold ownKept at Hst
  icases Hst with ⟨%v, Hst, %keeps, Hmessage⟩
  rw [isArriving]
  iunfold ownProgress at Hmessage
  icases Hmessage with ⟨%right, Hmessage⟩
  rw [decide_false_of notNull]
  wp_auto
  wp_bind (If _ _ _)
  iapply wp_wand (Φ := fun answer => iprop(∃ oldest : w64, ⌜answer = executeVal⌝ ∗ p_ptr ↦ p ∗
    st_ptr ↦ st ∗ st ↦ v ∗ p ↦ { pv with oldest' := oldest })) $$ [p st Hst Hp]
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
  have same' : Keeps config c { pv with oldest' := oldest } pv.streams' serial := { same with }
  ihave Hafter : (∀ (server : H2.ServerSide H2.hpack.Table) (read : Nat) (consumed : w64),
      ⌜uint.nat consumed ≤ 65535 ∧ uint.nat consumed ≤ read ∧
        (serial.keep (front ++ { kept with consumed := read } :: back)).Agrees
          { seen.state with server }⌝ -∗
      ownHttp2 config.words H2.hpack C γ (tcpConn GF c) (seen.withServer server) octets heard -∗
      p ↦ { pv with oldest' := oldest } -∗ st ↦ { v with consumed' := consumed } -∗
      ownServed config C γ c p octets : IProp GF) $$ [Hdecoder Hdates Hothers Hmessage]
  · iintro %server %read %consumed %few Hc Hp Hst
    iapply ownServed_put config C γ c p st octets pv.streams' heard front back
      { kept with consumed := read }
    iframe Hothers
    isplitl [Hc Hp Hdecoder Hdates]
    · iapply ownSerial_intro config C γ c (seen := seen.withServer server)
        (same'.keep config c _) few.2.2 isReceiving rfl
      iframe
    iapply ownKept_intro config C c (v := { v with consumed' := consumed })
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
    ispecialize Hafter $$ %seen.state.server %kept.consumed %v.consumed'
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
    iapply Hafter $$ %server %0 %(W64 0) %(And.intro (by decide) (And.intro (by decide) granted)) Hc Hp Hst

end github_com.iasakura.wandler

end proof

end Perennial
