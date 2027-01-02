/-
The ghost steps of a body that arrives at a handler, on a connection of HTTP/2.

When a frame goes on with a body, the owner of the connection takes the request back from the handler
(`uploadConn_takeBack`). Then the frame does what it does in every server of HTTP/2 (`uploadConn_step`).
If more of the body has come, and not all, the handler gets the request again (`uploadConn_hand`). If all
of it has, the server answers the request as it is (`uploadConn_end`). Otherwise the server refuses it.

* `uploadBody_alloc`: an entry for a new body.
* `uploadHalf_more`: more of a body arrives.
* `uploadConn_hand`, `uploadConn_takeBack`, `uploadConn_end`, `uploadConn_hearWhole`, `uploadConn_taken`.
-/
module

public import Wandler.Framework.StepsUploadsConn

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

/-! ## The ghost state of one body -/

omit [HasExt tcpExt] in
theorem monoListAuthOwn_halves (name : GName) (l : Bytes) :
    monoListAuthOwn (GF := GF) name 1 l ⊣⊢
      monoListAuthOwn name (1 : Qp).half l ∗ monoListAuthOwn name (1 : Qp).half l := by
  conv => lhs; rw [← Qp.half_add_half 1]
  exact (monoListAuthOwn_fractional name l).fractional _ _

omit [HasExt tcpExt] in
/-- A handler gets a request, of whose body `arrived` has arrived. The server will keep the body at `at'`. -/
theorem uploadBody_alloc (kept : GMap Loc UploadEntry) (at' : Loc) (new : kept !! at' = none)
    (stream : Nat) (request : Request) (fields : List Field) (arrived : Bytes) :
    ⊢ ghostMapAuth (GF := GF) bodies 1 kept ==∗ ∃ e : UploadEntry,
      ⌜e.stream = stream ∧ e.request = request ∧ e.fields = fields⌝ ∗
      ghostMapAuth bodies 1 (<[at' := e]> kept) ∗ isUploadBody bodies at' e ∗
      uploadHalf e false arrived ∗ uploadHalf e false arrived ∗
      ghostVar e.got 1 ([] : Bytes) ∗ ghostVar e.right 1 () := by
  iintro Hauth
  imod ghostVar_alloc (GF := GF) false with ⟨%whole, Hwhole⟩
  imod mono_list_own_alloc (GF := GF) arrived with ⟨%grown, Harrived, -⟩
  imod ghostVar_alloc (GF := GF) ([] : Bytes) with ⟨%got, Hgot⟩
  imod ghostVar_alloc (GF := GF) () with ⟨%right, Hright⟩
  imod ghost_map_insert_persist at' (⟨stream, request, fields, whole, grown, got, right⟩ : UploadEntry)
    new $$ Hauth with ⟨Hauth, #Hentry⟩
  icases (ghostVar_split_half whole 1 false).1 $$ Hwhole with ⟨Hwhole, Hwhole'⟩
  icases (monoListAuthOwn_halves grown arrived).1 $$ Harrived with ⟨Harrived, Harrived'⟩
  imodintro
  iexists ⟨stream, request, fields, whole, grown, got, right⟩
  unfold uploadHalf isUploadBody
  iframe Hauth Hentry Hwhole Hwhole' Harrived Harrived' Hgot Hright
  ipureintro; exact ⟨rfl, rfl, rfl⟩

omit [HasExt tcpExt] in
theorem uploadHalf_agree (e : UploadEntry) (whole whole' : Bool) (arrived arrived' : Bytes) :
    ⊢ uploadHalf (GF := GF) e whole arrived -∗ uploadHalf e whole' arrived' -∗
      ⌜whole = whole' ∧ arrived = arrived'⌝ := by
  unfold uploadHalf
  iintro ⟨Hwhole, Harrived⟩ ⟨Hwhole', Harrived'⟩
  icases ghostVar_agree $$ Hwhole Hwhole' with %same
  icases monoListAuthOwn_agree $$ Harrived Harrived' with %same'
  ipureintro; exact ⟨same, same'.2⟩

omit [HasExt tcpExt] in
/-- More of a body arrives, or its end. -/
theorem uploadHalf_more (e : UploadEntry) (whole after : Bool) (arrived more : Bytes) :
    ⊢ uploadHalf (GF := GF) e whole arrived -∗ uploadHalf e whole arrived ==∗
      uploadHalf e after (arrived ++ more) ∗ uploadHalf e after (arrived ++ more) := by
  unfold uploadHalf
  iintro ⟨Hwhole, Harrived⟩ ⟨Hwhole', Harrived'⟩
  imod ghostVar_update_halves after $$ Hwhole Hwhole' with ⟨Hwhole, Hwhole'⟩
  ihave Hall := (monoListAuthOwn_halves e.arrived arrived).2 $$ [$Harrived $Harrived']
  imod monoListAuthOwn_update_app more $$ Hall with ⟨Hall, -⟩
  icases (monoListAuthOwn_halves e.arrived (arrived ++ more)).1 $$ Hall with ⟨Harrived, Harrived'⟩
  imodintro
  iframe

/-- All of a body has arrived. What the application has queued for the request waits for its handler. -/
theorem isWhole_alloc (c : Conn) (e : UploadEntry) (body : Bytes) :
    ⊢ isComplete γ ⟨c, e.stream⟩ (e.far body) -∗ C.queued ⟨c, e.stream⟩ (e.far body) ={⊤}=∗
      isWhole C γ c e body := by
  iintro #Hi Hq
  unfold isWhole
  iframe Hi
  iapply inv_alloc
  inext
  ileft
  iexact Hq

/-! ## The requests of a connection -/

omit [HasExt tcpExt] in
/-- The requests of other streams keep the ghost state of their bodies. -/
theorem uploadBodies_forget (c : Conn) (kept : GMap Nat H2.UploadBody) (stream : Nat) :
    ([∗map] stream ↦ body ∈ kept, ownUploadBody C γ bodies c stream body) ⊢
      [∗map] stream ↦ body ∈ GMap.delete stream kept, ownUploadBody C γ bodies c stream body := by
  cases found : kept !! stream with
  | none =>
    rw [GMap.delete_notin kept stream found]
  | some body =>
    iintro H
    icases (BigSepM.bigSepM_delete found).1 $$ H with ⟨-, H⟩
    iexact H

omit [HasExt tcpExt] in
/-- The handler of the entry `e` has the request on `stream`, and the rest of the body has not arrived. From
now on the request counts as complete for the connection. -/
theorem uploadConn_hand (c : Conn) (seen : H2.Reading hpack.Table) (octets : Bytes)
    (heard : List (Nat × Except Refusal Request)) (at' : Loc) (e : UploadEntry) (arrived : Bytes)
    (opened : ¬ seen.state.client.Idle e.stream)
    (isStarted : seen.state.client.requests e.stream = some (.started e.fields arrived))
    (begins : H2.Begins limits e.fields arrived (e.far arrived)) :
    ownUploadConn limits hpack C γ bodies c seen octets heard ∗ isUploadBody bodies at' e ∗
      uploadHalf e false arrived ⊢
    ownUploadConn limits hpack C γ bodies c
      { seen with state := { seen.state with
        client := seen.state.client.setRequest e.stream (.ended e.request.method) } } octets
      ((e.stream, .ok (e.standIn at')) :: H2.without heard e.stream) := by
  unfold ownUploadConn
  iintro ⟨⟨%uploading, %uploads, %before, %handed, %kept, Hc, %known, Hgiven, Hkept⟩, #Hentry, Hhalf⟩
  obtain ⟨behind, hears⟩ := known
  obtain ⟨behind', hears'⟩ := hears.hand (stream := e.stream)
    (body := ⟨e.request, e.fields, locTag at', arrived, false⟩) behind opened isStarted begins rfl
  iexists uploading, uploads, before, _, <[e.stream := ⟨e.request, e.fields, locTag at', arrived, false⟩]>
    (GMap.delete e.stream kept)
  iframe Hc Hgiven
  isplitr
  · ipureintro
    refine ⟨behind', ?_⟩
    have same : (fun stream => GMap.lookup
        (<[e.stream := (⟨e.request, e.fields, locTag at', arrived, false⟩ : H2.UploadBody)]>
          (GMap.delete e.stream kept)) stream) = fun other => if other = e.stream then
            some ⟨e.request, e.fields, locTag at', arrived, false⟩ else kept.lookup other := by
      funext other
      have inserted := GMap.lookup_insert_eq_iff (GMap.delete e.stream kept) e.stream other
        (⟨e.request, e.fields, locTag at', arrived, false⟩ : H2.UploadBody)
      refine inserted.trans ?_
      by_cases is : e.stream = other
      · rw [ite_eq_left is, ite_eq_left is.symm]
      · rw [ite_eq_right is, ite_eq_right (Ne.symm is)]
        exact GMap.lookup_delete_ne kept is
    rw [same]
    exact hears'
  ihave Hkept := uploadBodies_forget C γ bodies c kept e.stream $$ Hkept
  iapply (BigSepM.bigSepM_insert (GMap.lookup_delete kept e.stream)).2
  iframe Hkept
  unfold ownUploadBody
  iexists at', e
  iframe Hentry Hhalf
  isplitr
  · ipureintro
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    obtain ⟨whole, arrives, same⟩ := begins
    have real := arrives.not_standIn
    have isProto : (e.far arrived).proto = whole.proto := by rw [same]
    intro isStandIn
    exact real (isProto.symm.trans isStandIn)
  · ileft; ipureintro; rfl

omit [HasExt tcpExt] in
/-- The server takes a request back from its handler. Then it knows of the request what the client has
sent. -/
theorem uploadConn_takeBack (c : Conn) (seen : H2.Reading hpack.Table) (octets : Bytes)
    (heard : List (Nat × Except Refusal Request)) (at' : Loc) (e : UploadEntry) (arrived : Bytes)
    (isHeard : (e.stream, .ok (e.standIn at')) ∈ heard)
    (notBegun : seen.state.server.responses e.stream = .none) :
    ownUploadConn limits hpack C γ bodies c seen octets heard ∗ isUploadBody bodies at' e ∗
      uploadHalf e false arrived ⊢
    ownUploadConn limits hpack C γ bodies c
      { seen with state := { seen.state with
        client := seen.state.client.setRequest e.stream (.started e.fields arrived) } } octets
      (H2.without heard e.stream) ∗
    uploadHalf e false arrived ∗ uploadHalf e false arrived ∗
    ⌜H2.Begins limits e.fields arrived (e.far arrived) ∧ ¬ seen.state.client.Idle e.stream⌝ := by
  unfold ownUploadConn
  iintro ⟨⟨%uploading, %uploads, %before, %handed, %kept, Hc, %known, Hgiven, Hkept⟩, #Hentry, Hhalf⟩
  obtain ⟨behind, hears⟩ := known
  obtain ⟨body, isBody, isRequest, more⟩ :=
    hears.takeBack behind isHeard (H2.standIn_isStandIn _ _ _) notBegun
  icases (BigSepM.bigSepM_delete isBody).1 $$ Hkept with ⟨Hbody, Hkept⟩
  iunfold ownUploadBody at Hbody
  icases Hbody with ⟨%loc, %e', %isTag, #Hentry', Hhalf', -⟩
  obtain ⟨isTag, sameStream, sameRequest, sameFields, -⟩ := isTag
  obtain ⟨-, -, tag⟩ := H2.standIn_inj isRequest
  have isLoc : at' = loc := locTag_inj (tag.trans isTag)
  subst isLoc
  icases isUploadBody_agree bodies at' e e' $$ Hentry Hentry' with %same
  subst same
  icases uploadHalf_agree $$ Hhalf Hhalf' with %same
  obtain ⟨notWhole, isArrived⟩ := same
  obtain ⟨begins, opened, behind', hears'⟩ := more notWhole.symm
  rw [← notWhole, ← isArrived]
  rw [← sameFields, ← isArrived] at begins behind'
  iframe Hhalf Hhalf'
  isplitl
  · iexists uploading, uploads, before, _, GMap.delete e.stream kept
    iframe Hc Hgiven Hkept
    ipureintro
    refine ⟨behind', ?_⟩
    have same : (fun stream => GMap.lookup (GMap.delete e.stream kept) stream) =
        fun other => if other = e.stream then none else kept.lookup other := by
      funext other
      refine (GMap.lookup_delete_iff kept e.stream other).trans ?_
      by_cases is : e.stream = other
      · rw [ite_eq_left is, ite_eq_left is.symm]
      · rw [ite_eq_right is, ite_eq_right (Ne.symm is)]
    rw [same]
    exact hears'
  · ipureintro
    refine ⟨?_, opened⟩
    have isFar : body.far = e.far arrived := by
      unfold H2.UploadBody.far UploadEntry.far; rw [sameRequest, isArrived]
    rw [← isFar]; exact begins

omit [HasExt tcpExt] in
/-- All of the body has arrived: the server has heard of the whole request. The handler of the entry `e` still
answers it as the stand-in. -/
theorem uploadConn_end (c : Conn) (seen : H2.Reading hpack.Table) (octets : Bytes)
    (heard : List (Nat × Except Refusal Request)) (at' : Loc) (e : UploadEntry) (arrived : Bytes)
    (isHeard : (e.stream, .ok (e.far arrived)) ∈ heard)
    (absent : ∀ request, (e.stream, .ok request) ∈ heard → ¬ request.IsStandIn) :
    ownUploadConn limits hpack C γ bodies c seen octets heard ∗ isUploadBody bodies at' e ∗
      uploadHalf e true arrived ∗ isWhole C γ c e arrived ⊢
    ownUploadConn limits hpack C γ bodies c seen octets ((e.stream, .ok (e.standIn at')) :: heard) := by
  unfold ownUploadConn
  iintro ⟨⟨%uploading, %uploads, %before, %handed, %kept, Hc, %known, Hgiven, Hkept⟩, #Hentry, Hhalf,
    #Hwhole⟩
  obtain ⟨behind, hears⟩ := known
  have hears' := hears.end (stream := e.stream)
    (body := ⟨e.request, e.fields, locTag at', arrived, true⟩) absent isHeard rfl
  iexists uploading, uploads, before, handed,
    <[e.stream := ⟨e.request, e.fields, locTag at', arrived, true⟩]> (GMap.delete e.stream kept)
  iframe Hc Hgiven
  isplitr
  · ipureintro
    refine ⟨behind, ?_⟩
    have same : (fun stream => GMap.lookup
        (<[e.stream := (⟨e.request, e.fields, locTag at', arrived, true⟩ : H2.UploadBody)]>
          (GMap.delete e.stream kept)) stream) = fun other => if other = e.stream then
            some ⟨e.request, e.fields, locTag at', arrived, true⟩ else kept.lookup other := by
      funext other
      have inserted := GMap.lookup_insert_eq_iff (GMap.delete e.stream kept) e.stream other
        (⟨e.request, e.fields, locTag at', arrived, true⟩ : H2.UploadBody)
      refine inserted.trans ?_
      by_cases is : e.stream = other
      · rw [ite_eq_left is, ite_eq_left is.symm]
      · rw [ite_eq_right is, ite_eq_right (Ne.symm is)]
        exact GMap.lookup_delete_ne kept is
    rw [same]
    exact hears'
  ihave Hkept := uploadBodies_forget C γ bodies c kept e.stream $$ Hkept
  iapply (BigSepM.bigSepM_insert (GMap.lookup_delete kept e.stream)).2
  iframe Hkept
  unfold ownUploadBody
  iexists at', e
  iframe Hentry Hhalf Hwhole
  ipureintro
  exact ⟨rfl, rfl, rfl, rfl, fun h => absent _ isHeard h⟩

omit [HasExt tcpExt] in
/-- When all of a body has arrived, the server has heard of the whole request. -/
theorem uploadConn_hearWhole (c : Conn) (seen : H2.Reading hpack.Table) (octets : Bytes)
    (heard : List (Nat × Except Refusal Request)) (at' : Loc) (e : UploadEntry) (arrived : Bytes)
    (isHeard : (e.stream, .ok (e.standIn at')) ∈ heard) :
    ownUploadConn limits hpack C γ bodies c seen octets heard ∗ isUploadBody bodies at' e ∗
      uploadHalf e true arrived ⊢
    ownUploadConn limits hpack C γ bodies c seen octets ((e.stream, .ok (e.far arrived)) :: heard) ∗
      uploadHalf e true arrived ∗ ⌜¬ (e.far arrived).IsStandIn⌝ := by
  unfold ownUploadConn
  iintro ⟨⟨%uploading, %uploads, %before, %handed, %kept, Hc, %known, Hgiven, Hkept⟩, #Hentry, Hhalf⟩
  obtain ⟨behind, hears⟩ := known
  obtain ⟨body, isBody, isRequest, more⟩ := hears.hearWhole isHeard (H2.standIn_isStandIn _ _ _)
  icases BigSepM.bigSepM_lookup_acc isBody $$ Hkept with ⟨Hbody, Hkept⟩
  iunfold ownUploadBody at Hbody
  icases Hbody with ⟨%loc, %e', %isTag, #Hentry', Hhalf', Hstate⟩
  obtain ⟨isTag, sameStream, sameRequest, sameFields, isReal⟩ := isTag
  obtain ⟨-, -, tag⟩ := H2.standIn_inj isRequest
  have isLoc : at' = loc := locTag_inj (tag.trans isTag)
  subst isLoc
  icases isUploadBody_agree bodies at' e e' $$ Hentry Hentry' with %same
  subst same
  icases uploadHalf_agree $$ Hhalf Hhalf' with %same
  obtain ⟨isWhole, isArrived⟩ := same
  have isFar : body.far = e.far arrived := by
    unfold H2.UploadBody.far UploadEntry.far; rw [sameRequest, isArrived]
  have isRealFar : ¬ (e.far arrived).IsStandIn := fun h => isReal (by
    have isProto : (e.far arrived).proto = body.request.proto := by rw [← isFar]; rfl
    exact isProto.symm.trans h)
  have hears' := more isWhole.symm (by rw [isFar]; exact isRealFar)
  rw [isFar] at hears'
  iframe Hhalf
  isplitl
  · iexists uploading, uploads, before, handed, kept
    iframe Hc Hgiven
    isplitr
    · ipureintro; exact ⟨behind, hears'⟩
    iapply Hkept
    unfold ownUploadBody
    iexists at', e
    iframe Hentry' Hhalf' Hstate
    ipureintro; exact ⟨isTag, sameStream, sameRequest, sameFields, isReal⟩
  · ipureintro; exact isRealFar

omit [HasExt tcpExt] in
/-- After the server has taken a request back, and has both halves of its ghost state, it does not answer it as
a stand-in. -/
theorem uploadConn_taken (c : Conn) (seen : H2.Reading hpack.Table) (octets : Bytes)
    (heard : List (Nat × Except Refusal Request)) (at' : Loc) (e : UploadEntry) (whole : Bool)
    (isHeard : (e.stream, .ok (e.standIn at')) ∈ heard) :
    ownUploadConn limits hpack C γ bodies c seen octets heard ∗ isUploadBody bodies at' e ∗
      ghostVar e.whole 1 whole ⊢ False := by
  unfold ownUploadConn
  iintro ⟨⟨%uploading, %uploads, %before, %handed, %kept, Hc, %known, Hgiven, Hkept⟩, #Hentry, Hall⟩
  obtain ⟨body, isBody, isRequest, -⟩ := known.2.holds _ _ isHeard (H2.standIn_isStandIn _ _ _)
  icases BigSepM.bigSepM_lookup_acc isBody $$ Hkept with ⟨Hbody, -⟩
  iunfold ownUploadBody at Hbody
  iunfold uploadHalf at Hbody
  icases Hbody with ⟨%loc, %e', %isTag, #Hentry', ⟨Hhalf, -⟩, -⟩
  obtain ⟨-, -, tag⟩ := H2.standIn_inj isRequest
  have isLoc : at' = loc := locTag_inj (tag.trans isTag.1)
  subst isLoc
  icases isUploadBody_agree bodies at' e e' $$ Hentry Hentry' with %same
  subst same
  icases ghostVar_valid_2 $$ Hall Hhalf with %H
  have : (1 + (1 : Qp).half.val : Rat) ≤ 1 := H.1
  have := (1 : Qp).half.property
  grind

end steps

end Wandler
