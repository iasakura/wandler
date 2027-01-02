/-
The small functions of `h2upload.go`: what the server does with an `h2Body`, and with the stream whose
handler reads it.

* `wp_h2Body_verdict`, `wp_trailersVerdict`: whether what has arrived may be the whole content.
* `wp_h2Link_takeBack`: the server takes a request back from its handler.
* `wp_h2Link_endBody_complete`, `wp_h2Link_endBody_refuse`: the end of a body.
* `wp_h2Link_giveBack`: the client may send as much again as the handler has taken.
-/
module

public import Wandler.Proof.H2Upload.Conn
public import Wandler.Proof.H2Conn.Link
public import Wandler.Http.H2.UploadsSerial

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

/-! ## What has arrived -/

/-- The status that ends a body of which `total` octets have arrived. -/
def verdictOf (v : h2Body) : w64 := if v.sized' = true ∧ v.total' ≠ v.length' then W64 400 else W64 2

omit [HasExt tcpExt] package_sem names in
theorem verdictOf_less {v : h2Body} (isLess : v.sized' = true ∧ v.total' ≠ v.length') :
    verdictOf v = W64 400 := ite_eq_left isLess

omit [HasExt tcpExt] package_sem names in
theorem verdictOf_whole {v : h2Body} (isWhole : ¬ (v.sized' = true ∧ v.total' ≠ v.length')) :
    verdictOf v = W64 2 := ite_eq_right isWhole

omit [HasExt tcpExt] names in
theorem wp_h2Body_verdict (at' : Loc) (v : h2Body) :
    {{ (at' ↦ v : IProp GF) }}
      (App (Val (at' @!! go.GoType.PointerType h2Body.ty @!! go!"verdict")) (Val #()))
    {{ RET #(verdictOf v); at' ↦ v }} := by
  wp_start as Hv
  unfold verdictOf malformed complete
  wp_auto
  cases isSized : v.sized' with
  | false =>
    wp_auto
    rw [ite_eq_right (by simp)]
    iapply HΦ $$ Hv
  | true =>
    wp_auto
    by_cases same : v.total' = v.length'
    · rw [decide_true_of same, ite_eq_right (by simp [same])]
      wp_auto
      iapply HΦ $$ Hv
    · rw [decide_false_of same, ite_eq_left ⟨rfl, same⟩]
      wp_auto
      iapply HΦ $$ Hv

omit [HasExt tcpExt] names in
/-- The trailers `fields` end a body. -/
theorem wp_trailersVerdict (endStream long : Bool) (s : GoSlice) (fields : List Wandler.Field)
    (at' : Loc) (v : h2Body) :
    {{ s ↦* (if long then [] else fields).map Wandler.Field.toHpack ∗ (at' ↦ v : IProp GF) }}
      (App (App (App (App (Val (@! trailersVerdict)) (Val #endStream)) (Val #s)) (Val #long))
        (Val #at'))
    {{ RET #(if endStream = false then W64 400 else if long then W64 431 else
          if H2.IsTrailerSection fields then verdictOf v else W64 400); at' ↦ v }} := by
  wp_start as ⟨Hs, Hv⟩
  unfold malformed headTooLong
  wp_auto
  cases endStream with
  | false => wp_auto; simp only [↓reduceIte]; iapply HΦ $$ Hv
  | true =>
    wp_auto
    cases long with
    | true => wp_auto; simp only [Bool.true_eq_false, ↓reduceIte]; iapply HΦ $$ Hv
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      wp_apply wp_isH2Trailer $$ Hs as -
      by_cases isTrailer : H2.IsTrailerSection fields
      · rw [decide_true_of isTrailer]
        wp_auto
        wp_apply wp_h2Body_verdict $$ Hv as Hv
        simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, isTrailer]
        iapply HΦ $$ Hv
      · rw [decide_false_of isTrailer]
        wp_auto
        simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, isTrailer]
        iapply HΦ $$ Hv

variable (R : Qp → IProp GF) (total : Qp)

/-! ## The stream -/

/-- `takeBack` takes the request on a stream back from its handler. -/
theorem wp_h2Link_takeBack (mu : internal.sync.LockNames) (l s conn p reader jobs ended st at' : Loc)
    (maxBlock : Nat) (v : h2Stream) (b : h2Body) :
    {{ isLink config C W c R total mu l s conn p reader jobs ended maxBlock ∗ st ↦ v ∗ at' ↦ b }}
      (App (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"takeBack")) (Val #st)) (Val #at'))
    {{ RET #(); st ↦ { v with progress' := W64 0, job' := null } ∗
        at' ↦ { b with state' := W64 1, parts' := slice.nil, held' := W64 0 } }} := by
  wp_start as ⟨#Hlink, Hst, Hbody⟩
  iunfold isLink at Hlink
  iNamed Hlink
  icases HisMoved with ⟨%moved, #moved, #HisMoved⟩
  unfold cutOff receiving
  wp_auto
  wp_apply sync.Cond.wp_Broadcast $$ HisMoved
  iapply HΦ
  iframe

/-- The whole content has arrived. -/
theorem wp_h2Link_endBody_complete (mu : internal.sync.LockNames)
    (l s conn p reader jobs ended st at' : Loc) (maxBlock : Nat) (b : h2Body) :
    {{ isLink config C W c R total mu l s conn p reader jobs ended maxBlock ∗ at' ↦ b }}
      (App (App (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"endBody")) (Val #st))
        (Val #at')) (Val #(W64 2)))
    {{ RET #true; at' ↦ { b with state' := W64 2 } }} := by
  wp_start as ⟨#Hlink, Hbody⟩
  iunfold isLink at Hlink
  iNamed Hlink
  icases HisMoved with ⟨%moved, #moved, #HisMoved⟩
  unfold complete
  wp_auto
  wp_apply sync.Cond.wp_Broadcast $$ HisMoved
  iapply HΦ $$ Hbody

omit [HasExt tcpExt] package_sem go_gctx names in
/-- The stream as `takeBack` leaves it. -/
theorem KeepsStream.takenBack {v : h2Stream} {kept : H2.Kept} (keeps : KeepsStream v kept) :
    KeepsStream { v with progress' := W64 0, job' := null } kept :=
  { keeps with consumedSmall := fun is => absurd (show W64 0 = W64 4 from is) (by decide) }

/-- The content ends a request that the server refuses. The handler gets no more of it. -/
theorem wp_h2Link_endBody_refuse (mu : internal.sync.LockNames)
    (l s conn p reader jobs ended st at' : Loc) (maxBlock : Nat) (b : h2Body) (v : h2Stream)
    (kept : H2.Kept) (keeps : KeepsStream { v with progress' := W64 0, job' := null } kept)
    (streams : GoSlice) (octets : Bytes) (heard : List (Nat × Except Refusal Wandler.Request))
    (front back : List H2.Kept) (why : Refusal) (isArrived : kept.progress = .arrived (.error why))
    (unsent : kept.sent = 0) (flags : v.ended' = false → why ≠ .malformed → kept.early = true) :
    {{ W.inv ∗ isLink config C W c R total mu l s conn p reader jobs ended maxBlock ∗
        ownSerial config C W c p streams none octets ((kept.stream, .error why) :: heard)
          (front ++ kept :: back) ∗
        st ↦ v ∗ ownOthers config C W c heard streams st front back ∗ at' ↦ b }}
      (App (App (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"endBody")) (Val #st))
        (Val #at')) (Val #(refusedWith why)))
    {{ (ok : Bool), RET #ok; at' ↦ { b with state' := W64 1, parts' := slice.nil, held' := W64 0 } ∗
        if ok then ownServed config C W c p octets else True }} := by
  wp_start as ⟨#Hinv, #Hlink, Hserial, Hst, Hothers, Hbody⟩
  ihave #Hfields : (isLink config C W c R total mu l s conn p reader jobs ended maxBlock :
      IProp GF) $$ []
  · iexact Hlink
  iunfold isLink at Hfields
  iNamed Hfields
  have notComplete : refusedWith why ≠ W64 2 := by cases why <;> decide
  unfold complete
  wp_auto
  rw [decide_false_of notComplete]
  wp_auto
  wp_apply wp_h2Link_takeBack config C W c R total mu l s conn p reader jobs ended st at' maxBlock v b
    $$ [$Hlink $Hst $Hbody] as ⟨Hst, Hbody⟩
  wp_apply wp_h2Conn_refuse_arrived config C W c p st _ kept keeps streams octets heard front back why
    isArrived unsent flags $$ [$Hinv $Hserial $Hst $Hothers] as %ok Hafter
  iapply HΦ
  iframe

/-- A handler has the request, and has not returned. -/
def HasHandler : H2.Progress → Prop
  | .handling _ | .streaming .. => True
  | .receiving .. | .arrived _ | .sending .. | .answered _ | .discarding => False

theorem ownProgress_hasHandler (heard : List (Nat × Except Refusal Wandler.Request)) (v : h2Stream)
    (kept : H2.Kept) (progress : H2.Progress) :
    ownProgress config C W c heard v kept progress ⊢ ⌜v.progress' = W64 4 ↔ HasHandler progress⌝ := by
  cases progress with
  | receiving =>
    unfold ownProgress
    iintro ⟨%right, -⟩
    ipureintro
    exact ⟨fun is => absurd (right.1.symm.trans is) (by decide), False.elim⟩
  | arrived | answered =>
    unfold ownProgress
    exact BI.false_elim
  | handling | streaming =>
    unfold ownProgress
    iintro ⟨%right, -⟩
    ipureintro
    exact ⟨fun _ => trivial, fun _ => right.1⟩
  | sending =>
    unfold ownProgress
    iintro ⟨%right, -⟩
    ipureintro
    exact ⟨fun is => absurd (right.1.symm.trans is) (by decide), False.elim⟩
  | discarding =>
    unfold ownProgress
    iintro %right
    ipureintro
    refine ⟨fun is => absurd (right.symm.trans is) ?_, False.elim⟩
    cases v.ended' <;> decide

/-- What the program has of a stream whose handler has not returned does not depend on the octets
that the client may not send again yet. -/
theorem ownProgress_consumed (heard : List (Nat × Except Refusal Wandler.Request)) (v : h2Stream)
    (kept : H2.Kept) (consumed' : w64) (large' : Bool) (consumed : Int) (isActive : v.progress' = W64 4) :
    ownProgress config C W c heard v kept kept.progress ⊢
      ownProgress config C W c heard { v with consumed', large' } { kept with consumed }
        kept.progress := by
  generalize kept.progress = progress
  cases progress with
  | receiving =>
    unfold ownProgress
    iintro ⟨%right, -⟩
    exact absurd (isActive.symm.trans right.1) (by decide)
  | arrived | handling | streaming | sending | answered | discarding => exact BIBase.Entails.rfl

/-- `giveBack` lets the client send as much again as the handler has taken out of the body, if that is
enough for a frame. -/
theorem wp_h2Link_giveBack (mu : internal.sync.LockNames) (l s conn p reader jobs ended st at' : Loc)
    (maxBlock : Nat) (b : h2Body) (content : Bytes) (kept : H2.Kept)
    (hasHandler : HasHandler kept.progress) (streams : GoSlice)
    (receiving : Option H2.Unfinished) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (front back : List H2.Kept) :
    {{ W.inv ∗ isLink config C W c R total mu l s conn p reader jobs ended maxBlock ∗
        ownSerial config C W c p streams receiving octets heard (front ++ kept :: back) ∗
        ownKept config C W c heard st kept ∗ ownOthers config C W c heard streams st front back ∗
        at' ↦ b ∗ ownContent b.parts' b.held' content }}
      (App (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"giveBack")) (Val #st)) (Val #at'))
    {{ (ok : Bool), RET #ok; at' ↦ b ∗ ownContent b.parts' b.held' content ∗
        if ok then ∃ kept,
          ownSerial config C W c p streams receiving octets heard (front ++ kept :: back) ∗
          ownKept config C W c heard st kept ∗ ownOthers config C W c heard streams st front back
        else True }} := by
  wp_start as ⟨#Hinv, #Hlink, Hserial, Hst, Hothers, Hbody, Hcontent⟩
  iunfold isLink at Hlink
  iNamed Hlink
  unfold grantAfter
  ihave %isLen := ownContent_held $$ Hcontent
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  obtain rfl := same.streams
  wp_auto
  wp_apply wp_h2Conn_larges_others config C W c p st pv front back kept heard $$ [$Hp $Hothers $Hst]
    as %large ⟨Hp, Hothers, Hst⟩
  iunfold ownKept at Hst
  icases Hst with ⟨%v, Hst, %keeps, Hmessage⟩
  ihave %isHandling := ownProgress_hasHandler config C W c heard v kept kept.progress $$ Hmessage
  have isActive := isHandling.2 hasHandler
  have few := keeps.consumedSmall isActive
  have atMost := widened_le v.large'
  wp_auto
  generalize decide (uint.Z large < uint.Z pv.maxLarge') = room
  by_cases less : uint.nat v.consumed' < content.length + 32768
  · by_cases below : uint.nat v.consumed' < content.length
    · rw [decide_true_of (by word)]
      wp_auto
      iapply HΦ $$ %true
      simp only [↓reduceIte]
      iframe Hbody Hcontent
      iexists kept
      iframe Hothers
      isplitl [Hc Hp Hdecoder Hdates]
      · iapply ownSerial_intro config C W c same agrees isReceiving isAll
        iframe
      iapply ownKept_intro config C W c keeps
      iframe
    · rw [decide_false_of (by word)]
      wp_auto
      rw [decide_true_of (by word)]
      wp_auto
      iapply HΦ $$ %true
      simp only [↓reduceIte]
      iframe Hbody Hcontent
      iexists kept
      iframe Hothers
      isplitl [Hc Hp Hdecoder Hdates]
      · iapply ownSerial_intro config C W c same agrees isReceiving isAll
        iframe
      iapply ownKept_intro config C W c keeps
      iframe
  rw [decide_false_of (by word)]
  wp_auto
  rw [decide_false_of (by word)]
  wp_auto
  have read := keeps.consumed
  have small := keeps.stream
  have isOctets : uint.nat (v.consumed' - b.held') = uint.nat v.consumed' - content.length := by
    word
  have isId : uint.nat v.id' = kept.stream := by rw [keeps.id]; word
  have isStream := agrees.isStream (kept := kept) (by rw [isAll]; simp)
  -- The request may become large here.
  wp_bind (If _ _ _)
  iapply wp_wand (Φ := fun answer => iprop(⌜answer = executeVal⌝ ∗ ∃ (octets : w64) (large' : Bool),
    ⌜uint.nat octets ≠ 0 ∧ uint.nat octets < 2 ^ 31 ∧
      (uint.nat octets : Int) + content.length ≤ kept.consumed + widened large' ∧
      widened v.large' ≤ widened large'⌝ ∗
    octets_ptr ↦ octets ∗ p_ptr ↦ p ∗ st_ptr ↦ st ∗ p ↦ pv ∗ st ↦ { v with large' }))
    $$ [octets p st Hp Hst]
  · cases room with
    | false =>
      wp_auto
      isplitr
      · itrivial
      iexists _, v.large'
      iframe
      ipureintro
      exact ⟨by omega, by omega, by omega, Nat.le_refl _⟩
    | true =>
      wp_auto
      wp_apply wp_h2Conn_enlarge $$ [$Hp $Hst] as %more ⟨%isMore, Hp, Hst⟩
      replace isMore := isMore same.largeWindow
      have isSum : uint.nat (v.consumed' - b.held' + more) =
        uint.nat (v.consumed' - b.held') + uint.nat more := by word
      isplitr
      · itrivial
      iexists _, true
      iframe
      ipureintro
      rw [widened_true]
      exact ⟨by omega, by omega, by omega, atMost⟩
  iintro %answer ⟨%isAnswer, %increment, %large', %right, octets, p, st, Hp, Hst⟩
  subst isAnswer
  obtain ⟨notZero, isSmall, isRead, wider⟩ := right
  have atMost' := widened_le large'
  wp_auto
  obtain ⟨server, maySend, granted⟩ := agrees.sendStreamWindow isAll
    (increment := uint.nat increment) ⟨notZero, isSmall⟩ (by omega)
  wp_apply wp_h2Conn_grant config C W c p _ _ (by rw [isId]; exact isStream.2)
    ⟨notZero, isSmall⟩ _ (by exact same.number) seen octets heard server
    (by rw [isId]; exact maySend) $$ [$Hinv $Hc $Hp] as %ok ⟨Hp, Hc⟩
  iapply HΦ $$ %ok
  iframe Hbody Hcontent
  cases ok with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  | true =>
    simp only [↓reduceIte]
    iexists { kept with consumed := kept.consumed - uint.nat increment }
    iframe Hothers
    isplitl [Hc Hp Hdecoder Hdates]
    · iapply ownSerial_intro config C W c (seen := seen.withServer server) (same.keep config c _)
        granted isReceiving rfl
      iframe
    · iapply ownKept_intro config C W c (v := { v with consumed' := b.held', large' })
        (kept := { kept with consumed := kept.consumed - uint.nat increment })
        { keeps with
          consumed := by dsimp only; omega
          consumedSmall := fun _ => by dsimp only; omega }
      iframe Hst
      iapply ownProgress_consumed config C W c heard v kept _ _ _ isActive $$ Hmessage

end github_com.iasakura.wandler

end proof

end Perennial
