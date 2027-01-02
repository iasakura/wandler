/-
The ghost steps of a connection of HTTP/2 whose handlers read bodies while they arrive
(`ownUploadConn` of `Wandler/Framework/UploadsH2.lean`).

* `wp_uploadConnRead`, `wp_uploadConnWrite`, `uploadConn_step`, `uploadConn_forget`: what every server of
  HTTP/2 does (`Http2Conn` in `Wandler/Proof/TcpH2.lean`).
-/
module

public import Wandler.Framework.UploadsH2
public import Wandler.Framework.StepsH2

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section steps
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable (limits : Limits) (hpack : H2.Compression) (C : UploadAllContract GF) (γ : UploadNames)
variable (bodies : GName)

/-- A request that is complete is in the history of its connection. -/
theorem ownUploads2_complete (unique : hpack.Unique) (c : Conn)
    (uploading : H2.Uploading hpack.Table) (uploads : List UploadEvent) (stream : Nat) (r : Request) :
    ⊢ uploadInvAllAt limits hpack γ C -∗ ownUploads2 limits hpack γ c uploading uploads -∗
      isComplete γ ⟨c, stream⟩ r ={⊤}=∗
      ownUploads2 limits hpack γ c uploading uploads ∗
        ⌜.req ⟨c, stream⟩ r ∈ wholeOf (streamIn uploads)⌝ := by
  unfold uploadInvAllAt uploadStateAll isComplete ownUploads2 ownOctets
  iintro #Hinv ⟨%own, Hc, %known⟩ #Hi
  obtain ⟨is, isRun⟩ := known
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >Hcomplete, >%Hwf, HC⟩, Hclose⟩
  iunfold ownComplete at Hcomplete
  icases Hcomplete with ⟨%complete, Hauth, %known⟩
  icases Perennial.ghost_map_lookup $$ Hauth Hi with %found
  icases Perennial.ghost_map_lookup $$ HM Hc with %HM
  have mem : .req ⟨c, stream⟩ r ∈ wholeOf (streamIn uploads) := by
    have same := is.filter unique (Ht.owned HM) Hwf
    rw [isRun] at same
    dsimp only at same
    rw [← same]
    exact (mem_wholeOf_filter (c := c) rfl).2 (known _ r found)
  imod Hclose $$ [Hh HM Hauth HC] with -
  · inext
    iexists h, M
    iframe Hh HM HC
    unfold ownComplete
    isplitr
    · ipureintro; exact Ht
    isplitl
    · iexists complete
      iframe Hauth
      ipureintro; exact known
    · ipureintro; exact Hwf
  imodintro
  isplitl
  · iexists own
    iframe Hc
    ipureintro; exact ⟨is, isRun⟩
  · ipureintro; exact mem

omit [HasExt tcpExt] in
/-- What the events `uploads` bring is for the events of complete requests. -/
theorem brings_streamIn (uploads : List UploadEvent) :
    ([∗list] _k ↦ e ∈ uploads, C.brings γ e) ⊢
      [∗list] _k ↦ e ∈ streamIn uploads, C.brings γ (.stream e) := by
  induction uploads with
  | nil => exact .rfl
  | cons e uploads ih =>
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨He, H⟩
    ihave H := ih $$ H
    cases e with
    | stream e =>
      rw [show streamIn (.stream e :: uploads) = e :: streamIn uploads from rfl]
      iapply BigSepL.bigSepL_cons.2
      iframe He H
    | arriving i r =>
      rw [show streamIn (.arriving i r :: uploads) = streamIn uploads from rfl]
      iexact H
    | early i left =>
      rw [show streamIn (.early i left :: uploads) = streamIn uploads from rfl]
      iexact H

omit [HasExt tcpExt] in
/-- The server forgets messages that it has heard of, and will not answer. -/
theorem uploadConn_forget (c : Conn) (seen : H2.Reading hpack.Table) (octets : Bytes)
    (heard less : List (Nat × Except Refusal Request)) (sub : ∀ message ∈ less, message ∈ heard) :
    ownUploadConn limits hpack C γ bodies c seen octets heard ⊢
      ownUploadConn limits hpack C γ bodies c seen octets less := by
  unfold ownUploadConn
  iintro ⟨%uploading, %uploads, %before, %handed, %kept, Hc, %known, Hgiven, Hkept⟩
  iexists uploading, uploads, before, handed, kept
  iframe Hc Hgiven Hkept
  ipureintro
  exact ⟨known.1, known.2.forget sub⟩

omit [HasExt tcpExt] in
/-- What the owner of the connection is given for a message that arrives. -/
theorem uploadParts_arrival (c : Conn) (message : Nat × Except Refusal Request)
    (isReal : ∀ request, message.2 = .ok request → ¬ request.IsStandIn) :
    C.brings γ (.stream (.whole (H2.arrivedEvent c message))) ⊢
      (uploadParts C γ bodies).arrival (H2.arrivedEvent c message) := by
  obtain ⟨stream, message⟩ := message
  cases message with
  | ok request =>
    show iprop(C.queued ⟨c, stream⟩ request ∗ isComplete γ ⟨c, stream⟩ request) ⊢
      iprop(⌜¬ request.IsStandIn⌝ ∗ C.queued ⟨c, stream⟩ request ∗ isComplete γ ⟨c, stream⟩ request)
    iintro ⟨Hq, Hi⟩
    iframe Hq Hi
    ipureintro; exact isReal request rfl
  | error why =>
    show _ ⊢ iprop(True)
    iintro -
    itrivial

omit [HasExt tcpExt] in
/-- The server reads a frame that is not about a body that a handler reads. -/
theorem uploadConn_step (c : Conn) (seen next : H2.Reading hpack.Table) (octets rest : Bytes)
    (heard : List (Nat × Except Refusal Request))
    (arrived : Option (Nat × Except Refusal Request)) (maxBlock : Nat)
    (step : seen.afterStep limits hpack octets (H2.nextStep maxBlock seen.receiving octets) =
      some (next, rest, arrived))
    (clear : ∀ stream, (H2.nextStep maxBlock seen.receiving octets).fills = some stream →
      H2.Clear seen heard stream) :
    ownUploadConn limits hpack C γ bodies c seen octets heard ⊢
      ownUploadConn limits hpack C γ bodies c next rest
          (arrived.toList ++ (H2.nextStep maxBlock seen.receiving octets).still heard) ∗
        [∗list] _k ↦ request ∈ arrived.toList,
          (uploadParts C γ bodies).arrival (H2.arrivedEvent c request) := by
  unfold ownUploadConn
  iintro ⟨%uploading, %uploads, %before, %handed, %kept, Hc, %known, Hgiven, Hkept⟩
  obtain ⟨behind, hears⟩ := known
  obtain ⟨after, message, isStep, isArrived, behind', waiting, hears'⟩ :=
    hears.step behind maxBlock step
      (heard' := arrived.toList ++ (H2.nextStep maxBlock seen.receiving octets).still heard)
      fun one mem => (List.mem_append.1 mem).imp id fun old => ⟨old, fun fills => clear _ fills⟩
  have real : ∀ one ∈ arrived.toList, ∀ request, one.2 = .ok request → ¬ request.IsStandIn := by
    intro one mem request isOk
    rw [isArrived, Option.mem_toList] at mem
    obtain ⟨isMessage, -⟩ := Option.filter_eq_some_iff.1 mem
    exact (((H2.Reading.afterStep_elsewhere maxBlock isStep).2 one.1 one.2 isMessage).2.1 request
      isOk).1
  rw [waiting]
  icases BigSepL.bigSepL_append.1 $$ Hgiven with ⟨Hnow, Hgiven⟩
  isplitr [Hnow]
  · iexists uploading, uploads, after, handed, kept
    iframe Hc Hgiven Hkept
    ipureintro
    exact ⟨behind', hears'⟩
  · cases arrived with
    | none => rw [Option.toList_none]; iapply BigSepL.bigSepL_nil.2; itrivial
    | some one =>
      obtain ⟨isMessage, -⟩ := Option.filter_eq_some_iff.1 isArrived.symm
      rw [isMessage, Option.toList_some]
      icases BigSepL.bigSepL_singleton.1 $$ Hnow with Hnow
      iapply BigSepL.bigSepL_singleton.2
      iapply uploadParts_arrival C γ bodies c one (real one (by simp)) $$ Hnow

end steps

/-! ## At the operations of the network -/

section ops
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext] [go.IntoValInj GoString] [go.IntoValInj w64]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable (limits : Limits) (hpack : H2.Compression) (C : UploadAllContract GF) (γ : UploadNames)
variable (bodies : GName) (unique : hpack.Unique)
include unique

theorem wp_uploadConnRead (c max : w64) (seen : H2.Reading hpack.Table) (octets : Bytes)
    (heard : List (Nat × Except Refusal Request)) (Φ : val → IProp GF) :
    ⊢ uploadInvAllAt limits hpack γ C -∗
      ownUploadConn limits hpack C γ bodies (tcpConn GF c) seen octets heard -∗
      ((ownUploadConn limits hpack C γ bodies (tcpConn GF c) seen octets heard -∗
          Φ (PairV #(go!"") #false)) ∧
       (∀ d : GoString, ownUploadConn limits hpack C γ bodies (tcpConn GF c) seen (octets ++ d) heard -∗
         Φ (PairV #d #true))) -∗
      WP (ExternalOp tcpExt.name "Read" (Val (PairV #c #max))) {{ Φ }} := by
  unfold ownUploadConn
  iintro #Hinv ⟨%uploading, %uploads, %before, %handed, %kept, Hc, %known, Hgiven, Hkept⟩ HΦ
  obtain ⟨behind, hears⟩ := known
  iapply wp_uploads2Read limits hpack C γ unique c max uploading uploads Φ $$ Hinv Hc
  isplit
  · iintro Hc
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ
    iexists uploading, uploads, before, handed, kept
    iframe Hc Hgiven Hkept
    ipureintro; exact ⟨behind, hears⟩
  · iintro %d %knows Hc Hnew
    icases HΦ with ⟨-, HΦ⟩
    iapply HΦ
    obtain ⟨hears', new, waiting, events⟩ :=
      hears.receive behind (tcpConn GF c) d (knows.receive (tcpConn GF c) d).2
    iexists _, _, before, handed, kept
    iframe Hc Hkept
    rw [waiting]
    isplitr
    · ipureintro
      exact ⟨behind.receive (tcpConn GF c) (tcpConn GF c) d, hears'⟩
    · iapply BigSepL.bigSepL_append.2
      iframe Hgiven
      ihave Hnew := brings_streamIn C γ _ $$ Hnew
      rw [events, BigSepL.bigSepL_map, BigSepL.bigSepL_map]
      iexact Hnew

/-- What the answer of a write is part of, and how its events may leave. -/
theorem uploadConn_leaves (c : Conn) (uploading : H2.Uploading hpack.Table)
    (uploads : List UploadEvent) (before seen : H2.Reading hpack.Table) (handed : Nat → Option Bytes)
    (kept : GMap Nat H2.UploadBody) (octets : Bytes) (heard : List (Nat × Except Refusal Request))
    (knows : uploading.Knows limits c uploads)
    (behind : uploading.Behind limits hpack handed before seen octets)
    (hears : uploading.Hears limits hpack c handed uploads before octets (fun s => kept.lookup s) heard)
    (parts : List (Nat × H2.Part)) (answer : Option H2.Answer)
    (answers : H2.Answers c heard seen.state.server.responses parts answer)
    (late : H2.Late octets heard seen.state.server.responses answer) :
    ⊢ uploadInvAllAt limits hpack γ C -∗ ownUploads2 limits hpack γ c uploading uploads -∗
      ([∗map] stream ↦ body ∈ kept, ownUploadBody C γ bodies c stream body) -∗
      (uploadParts C γ bodies).owes c answer -∗ £ 2 ={⊤}=∗
      ownUploads2 limits hpack γ c uploading uploads ∗
      ([∗map] stream ↦ body ∈ kept, ownUploadBody C γ bodies c stream body) ∗
      leavesUploads C c parts answer ((uploadParts C γ bodies).owes c answer) uploads
        (H2.partEvents c uploading.reading.state.client uploading.early parts).2 := by
  have sameServer : seen.state.server = before.state.server := by rw [behind.isHanded.same]
  have nowServer : uploading.reading.state.server = seen.state.server :=
    behind.behind.server.trans sameServer.symm
  iintro #Hinv Hc Hkept Howed Hlc
  cases answer with
  | none =>
    rw [show parts = [] from answers]
    imodintro
    iframe Hc Hkept
    unfold leavesUploads
    ileft; ipureintro; exact ⟨rfl, nofun⟩
  | some one =>
    obtain ⟨isHeard, notEnded, leave, last⟩ := answers
    rw [← nowServer] at notEnded leave
    have all := knows.parts_of leave
    unfold PartsContract.owes
    dsimp only
    obtain ⟨stream, message, response, ended⟩ := one
    dsimp only at isHeard notEnded leave last all
    cases message with
    | error why =>
      have arrived := (hears.refused stream why isHeard).2
      have whole := knows.leavesWhole (one := ⟨stream, .error why, response, ended⟩)
        (message := .error why) arrived all notEnded leave last
      imodintro
      iframe Hc Hkept
      unfold leavesUploads
      iright; ileft
      iexists _, .error why
      isplitr
      · ipureintro; exact ⟨rfl, whole⟩
      have same : (uploadParts C γ bodies).toStream.owed ⟨c, stream⟩ response ended (.error why) =
        C.toUpload.toStream.owed ⟨c, stream⟩ response ended (.error why) := rfl
      rw [same]
      iframe Howed
      iintro H; iexact H
    | ok request =>
      have isOwed : (uploadParts C γ bodies).toStream.owed ⟨c, stream⟩ response ended (.ok request) =
        iprop((⌜¬ request.IsStandIn⌝ ∗ C.progress ⟨c, stream⟩ request response ended) ∨
          answersUpload C γ bodies ⟨c, stream⟩ request response ended) := rfl
      rw [isOwed]
      icases Howed with (⟨%isReal, Howed⟩ | Howed)
      · have arrived := (hears.complete stream request isHeard isReal).1
        have whole := knows.leavesWhole (one := ⟨stream, .ok request, response, ended⟩)
          (message := .ok request) arrived all notEnded leave last
        imodintro
        iframe Hc Hkept
        unfold leavesUploads
        iright; ileft
        iexists _, .ok request
        isplitr
        · ipureintro; exact ⟨rfl, whole⟩
        have same : C.toUpload.toStream.owed ⟨c, stream⟩ response ended (.ok request) =
          C.progress ⟨c, stream⟩ request response ended := rfl
        rw [same]
        iframe Howed
        iintro H; ileft; iframe H; ipureintro; exact isReal
      · unfold answersUpload
        icases Howed with ⟨%at', %e, %got, %isEntry, #Hentry, Howed⟩
        obtain ⟨rfl, isStream⟩ := isEntry
        have isStream : stream = e.stream := isStream
        subst isStream
        -- The handler has read the whole body, or the answer is the response to a complete request.
        have ofWhole : ∀ far : Bytes, .req ⟨c, e.stream⟩ (e.far far) ∈ wholeOf (streamIn uploads) →
            H2.LeavesWhole c ⟨e.stream, .ok (e.standIn at'), response, ended⟩ (.ok (e.far far)) parts
              uploads (H2.partEvents c uploading.reading.state.client uploading.early parts).2 :=
          fun far arrived => knows.leavesWhole (one := ⟨e.stream, .ok (e.standIn at'), response, ended⟩)
            (message := .ok (e.far far)) arrived all notEnded leave last
        icases Howed with (⟨#Hi, #Hended, Howed⟩ | ⟨%isEnd, Hright, #Hgot, Howed⟩)
        · imod ownUploads2_complete limits hpack C γ unique c uploading uploads e.stream (e.far got)
            $$ Hinv Hc Hi with ⟨Hc, %arrived⟩
          imodintro
          iframe Hc Hkept
          unfold leavesUploads
          iright; ileft
          iexists _, .ok (e.far got)
          isplitr
          · ipureintro; exact ⟨rfl, ofWhole got arrived⟩
          have same : C.toUpload.toStream.owed ⟨c, e.stream⟩ response ended (.ok (e.far got)) =
            C.progress ⟨c, e.stream⟩ (e.far got) response ended := rfl
          rw [same]
          iframe Howed
          iintro H
          iright
          iexists at', e, got
          iframe Hentry
          isplitr
          · ipureintro; exact ⟨rfl, rfl⟩
          ileft
          iframe Hi Hended H
        · obtain ⟨body, isBody, isRequest, holds⟩ :=
            hears.holds e.stream _ isHeard (H2.standIn_isStandIn _ _ _)
          icases BigSepM.bigSepM_lookup_acc isBody $$ Hkept with ⟨Hbody, Hkept⟩
          iunfold ownUploadBody at Hbody
          iunfold uploadHalf at Hbody
          icases Hbody with ⟨%loc, %e', %isTag, #Hentry', ⟨Hwhole, Harrived⟩, Hstate⟩
          obtain ⟨isTag, sameStream, sameRequest, sameFields⟩ := isTag
          obtain ⟨-, -, tag⟩ := H2.standIn_inj isRequest
          have isLoc : at' = loc := locTag_inj (tag.trans isTag)
          subst isLoc
          icases isUploadBody_agree bodies at' e e' $$ Hentry Hentry' with %same
          subst same
          icases mono_list_auth_lb_valid $$ Harrived Hgot with %isPrefix
          have begins : (e.far got).Begins (e.far body.arrived) := ⟨rfl, isPrefix.2⟩
          have isFar : body.far = e.far body.arrived := by
            unfold H2.UploadBody.far UploadEntry.far; rw [sameRequest]
          cases isWholeBody : body.whole with
          | true =>
            icases Hstate with (%notWhole | #Hstate)
            · cases notWhole
            have arrived := (holds.whole isWholeBody).2
            rw [isFar] at arrived
            icases lc_succ.1 $$ Hlc with ⟨Hlc1, Hlc2⟩
            imod isWhole_take C γ c e body.arrived $$ Hstate Hright Hlc1 with ⟨Hq, -⟩
            iunfold isWhole at Hstate
            icases Hstate with ⟨#Hi, #Hended, #Hinv'⟩
            imod uploadAll_decided limits hpack C γ ⟨c, e.stream⟩ (e.far body.arrived) (e.far got)
              response begins $$ Hinv Hi Hq Howed Hlc2 with Howed
            imodintro
            iframe Hc
            isplitl [Hkept Hwhole Harrived]
            · iapply Hkept
              unfold ownUploadBody uploadHalf
              iexists at', e
              iframe Hentry Harrived
              rw [isWholeBody]
              iframe Hwhole
              isplitr
              · ipureintro; exact ⟨isTag, sameStream, sameRequest, sameFields⟩
              iright
              unfold isWhole
              iframe Hi Hended Hinv'
            unfold leavesUploads
            iright; ileft
            iexists _, .ok (e.far body.arrived)
            isplitr
            · ipureintro; exact ⟨rfl, ofWhole body.arrived arrived⟩
            have same : C.toUpload.toStream.owed ⟨c, e.stream⟩ response ended
                (.ok (e.far body.arrived)) =
              C.progress ⟨c, e.stream⟩ (e.far body.arrived) response ended := rfl
            rw [same, isEnd]
            iframe Howed
            iintro H
            iright
            iexists at', e, body.arrived
            iframe Hentry
            isplitr
            · ipureintro; exact ⟨rfl, rfl⟩
            ileft
            iframe Hi Hended H
          | false =>
            have isEarly : uploading.AnswersEarly e.stream ∧
                ∃ r, arrivedIn uploads ⟨c, e.stream⟩ = some r ∧ (e.far got).Begins r := by
              by_cases isNone : before.state.server.responses e.stream = .none
              · obtain ⟨isStarted, goesOn⟩ := holds.arriving isWholeBody isNone
                have isHanded := holds.isHanded isWholeBody
                have nil : (H2.rawFrames octets).1 = [] := by
                  rcases late _ rfl (by rw [sameServer]; exact isNone) with nil | ⟨why, mem⟩
                  · exact nil
                  · rw [(hears.refused _ why mem).1] at isHanded; cases isHanded
                have now : uploading.reading.state.client.requests e.stream =
                    some (.started body.fields body.arrived) := by
                  obtain ⟨received, isNow, -⟩ := behind.behind.reads
                  rw [isNow, H2.Reading.readAll_of_none _ nil]
                  exact isStarted
                refine ⟨.inl ?_, body.far, ?_, ?_⟩
                · unfold H2.ClientSide.isArriving; rw [now]
                · rw [knows.arriving e.stream body.fields _ now]; exact H2.beginning_iff.2 goesOn
                · rw [isFar]; exact begins
              · obtain ⟨isEarly, r, isArrived, more⟩ := holds.answered isWholeBody isNone
                rw [isFar] at more
                exact ⟨.inr isEarly, r, isArrived, begins.trans more⟩
            obtain ⟨isEarly, r, isArrived, more⟩ := isEarly
            have early := knows.leavesEarly (one := ⟨e.stream, .ok (e.standIn at'), response, ended⟩)
              isEarly isArrived more all notEnded leave
            imodintro
            iframe Hc
            isplitl [Hkept Hwhole Harrived Hstate]
            · iapply Hkept
              unfold ownUploadBody uploadHalf
              iexists at', e
              rw [isWholeBody]
              iframe Hentry Harrived Hwhole Hstate
              ipureintro; exact ⟨isTag, sameStream, sameRequest, sameFields⟩
            unfold leavesUploads
            iright; iright
            iexists _, e.far got
            isplitr
            · ipureintro; exact ⟨rfl, early⟩
            iframe Howed
            iintro H
            iright
            iexists at', e, got
            iframe Hentry
            isplitr
            · ipureintro; exact ⟨rfl, rfl⟩
            iright
            iframe Hright Hgot H
            ipureintro; exact isEnd

theorem wp_uploadConnWrite (c : w64) (seen : H2.Reading hpack.Table) (octets : Bytes)
    (heard : List (Nat × Except Refusal Request)) (out : Bytes)
    (server : H2.ServerSide hpack.Table) (parts : List (Nat × H2.Part))
    (maySend : H2.MaySendAll hpack seen.state out server parts) (answer : Option H2.Answer)
    (answers : H2.Answers (tcpConn GF c) heard seen.state.server.responses parts answer)
    (late : H2.Late octets heard seen.state.server.responses answer) (Φ : val → IProp GF) :
    ⊢ uploadInvAllAt limits hpack γ C -∗
      ownUploadConn limits hpack C γ bodies (tcpConn GF c) seen octets heard -∗
      (uploadParts C γ bodies).owes (tcpConn GF c) answer -∗ £ 2 -∗
      ((ownUploadConn limits hpack C γ bodies (tcpConn GF c) (seen.withServer server) octets heard -∗
          (uploadParts C γ bodies).owesAfter (tcpConn GF c) parts answer -∗ Φ #true) ∧ Φ #false) -∗
      WP (ExternalOp tcpExt.name "Write" (Val (PairV #c #(out : GoString)))) {{ Φ }} := by
  unfold ownUploadConn
  iintro #Hinv ⟨%uploading, %uploads, %before, %handed, %kept, Hc, %known, Hgiven, Hkept⟩ Howed Hlc HΦ
  obtain ⟨behind, hears⟩ := known
  ihave %isKnown : ⌜uploading.Knows limits (tcpConn GF c) uploads⌝ $$ [Hc]
  · unfold ownUploads2
    icases Hc with ⟨%own, -, %known⟩
    obtain ⟨is, isRun⟩ := known
    ipureintro
    have knows := is.knows
    rw [isRun] at knows; exact knows
  have sameServer : seen.state.server = before.state.server := by rw [behind.isHanded.same]
  have nowServer : uploading.reading.state.server = seen.state.server :=
    behind.behind.server.trans sameServer.symm
  have all : ∀ one, answer = some one → ∀ part ∈ parts, part.1 = one.stream := by
    intro one isOne
    subst isOne
    exact isKnown.parts_of (by rw [nowServer]; exact answers.2.2.1)
  have able := hears.able sameServer answers all late
  obtain ⟨sent, behind', less⟩ := behind.send unique maySend able (tcpConn GF c) (tcpConn GF c)
  have hears' := hears.send behind isKnown maySend able less
  imod uploadConn_leaves limits hpack C γ bodies unique (tcpConn GF c) uploading uploads before seen
    handed kept octets heard isKnown behind hears parts answer answers late
    $$ Hinv Hc Hkept Howed Hlc with ⟨Hc, Hkept, Hleaves⟩
  iapply wp_uploads2Write limits hpack C γ unique c uploading uploads behind.behind.now_whole out
    (by rw [sent]; exact behind'.behind.now_clean) parts answer
    ((uploadParts C γ bodies).owes (tcpConn GF c) answer) Φ $$ Hinv Hc [Hleaves]
  · rw [sent, show (uploading.shown limits (tcpConn GF c) (uploading.reading.withServer server)
      parts).2 = (H2.partEvents (tcpConn GF c) uploading.reading.state.client uploading.early
        parts).2 from rfl]
    iexact Hleaves
  isplit
  · iintro Hc Howed
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ [Hc Hgiven Hkept]
    · rw [sent]
      iexists _, _, _, handed, kept
      iframe Hc Hkept
      isplitr
      · ipureintro; exact ⟨behind', hears'⟩
      obtain ⟨others, perm⟩ := less.exists_perm_append
      iapply BigSepL.bigSepL_submseteq perm.symm $$ Hgiven
    unfold PartsContract.owesAfter
    cases answer with
    | none => itrivial
    | some one =>
      icases Howed with (%isEnd | Howed)
      · ileft; ipureintro; exact isEnd one rfl
      · iright; iexact Howed
  · icases HΦ with ⟨-, HΦ⟩
    iexact HΦ

end ops

end Wandler
