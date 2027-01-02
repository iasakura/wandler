/-
The framework's ghost steps for a server of HTTP/1.1 and HTTP/2 whose handlers read the body of a
request while it arrives: what `uploadInvAll` gives and takes at each operation of the network.

The steps of `Wandler/Framework/StepsAll.lean` have the same form, for `httpInvAll`. Here the history
also has the requests that are arriving, and the early answers to them.

* `uploads_arrive`: the events that a client adds go into the application's invariant.
* `uploads_leave`, `uploads_leaveEarly`: the parts of a response to a complete request, and of an
  early answer.
* `uploadAll_accept`, `uploadAll_recv`, `uploadAll_send`, `uploadAll_close`, `uploadAll_look`: what the
  owner of a connection of any version does.
-/
module

public import Wandler.Framework.UploadsAll
public import Wandler.Framework.StepsAll
public import Wandler.Http.H2.UploadsLeave

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section steps
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]

/-! ## Events in the application's invariant -/

/-- What the owner of a connection gets for an event that its client adds: for a request that is
complete, `queued`. -/
def UploadAllContract.arrival (C : UploadAllContract GF) : UploadEvent → IProp GF
  | .stream (.whole (.req i r)) => C.queued i r
  | _ => iprop(True)

omit [HasExt tcpExt] in
/-- The events that a client adds go into the application's invariant one by one. -/
theorem uploads_arrive (C : UploadAllContract GF) (new : List UploadEvent) :
    ∀ uploads : List UploadEvent, Wf (wholeOf (streamIn uploads)) → MayArriveAll uploads new →
      Wf (wholeOf (streamIn (uploads ++ new))) ∧
        (⊢ C.inv uploads ={⊤ ∖ ↑httpN}=∗
          C.inv (uploads ++ new) ∗ [∗list] _k ↦ e ∈ new, C.arrival e) := by
  induction new with
  | nil =>
    intro uploads wf _
    rw [List.append_nil]
    refine ⟨wf, ?_⟩
    iintro HC
    imodintro
    iframe HC
    iapply BigSepL.bigSepL_nil.2
    itrivial
  | cons e new ih =>
    intro uploads wf arrive
    obtain ⟨first, rest⟩ := arrive
    have one : Wf (wholeOf (streamIn (uploads ++ [e]))) ∧
        (⊢ C.inv uploads ={⊤ ∖ ↑httpN}=∗ C.inv (uploads ++ [e]) ∗ C.arrival e) := by
      unfold MayArrive at first
      split at first
      · next i r =>
        have wf' : Wf (wholeOf (streamIn uploads) ++ [.req i r]) := (wf_snoc _ _).2 ⟨wf, first.1⟩
        refine ⟨by rw [streamIn_append, wholeOf_append]; exact wf', C.on_req uploads i r wf'⟩
      · next i r =>
        refine ⟨by rw [streamIn_append, wholeOf_append]; simpa [streamIn, wholeOf] using wf, ?_⟩
        iintro HC
        imod C.on_arriving uploads i r first.1 first.2 $$ HC with HC
        imodintro
        iframe HC
        unfold UploadAllContract.arrival; itrivial
      · next i why =>
        have wf' : Wf (wholeOf (streamIn uploads) ++ [.bad i why]) := (wf_snoc _ _).2 ⟨wf, first⟩
        refine ⟨by rw [streamIn_append, wholeOf_append]; exact wf', ?_⟩
        iintro HC
        imod C.on_bad uploads i why wf' $$ HC with HC
        imodintro
        iframe HC
        unfold UploadAllContract.arrival; itrivial
      · exact first.elim
    obtain ⟨wf', now⟩ := one
    obtain ⟨all, later⟩ := ih (uploads ++ [e]) wf' rest
    rw [List.append_cons]
    refine ⟨all, ?_⟩
    iintro HC
    imod now $$ HC with ⟨HC, He⟩
    imod later $$ HC with ⟨HC, Hnew⟩
    imodintro
    iframe HC
    iapply BigSepL.bigSepL_cons.2
    iframe He Hnew

/-- What `C` says of complete requests, when the history is `uploads`, as in `UploadContract.after`. Its invariant is that of `C`
after more events that are not about arriving requests. -/
def UploadAllContract.after (C : UploadAllContract GF) (uploads : List UploadEvent) :
    PartsContract GF where
  inv stream := iprop(∃ new, ⌜stream = streamIn uploads ++ new⌝ ∗
    C.inv (uploads ++ new.map .stream))
  pre := C.pre
  progress := C.progress
  on_req stream i r wf := by
    iintro ⟨%new, %same, HC⟩
    subst same
    rw [← streamIn_more] at wf
    imod C.on_req _ i r wf $$ HC with ⟨HC, Hq⟩
    have arrived : .req i r ∈ wholeOf (streamIn (uploads ++ new.map .stream ++
        [.stream (.whole (.req i r))])) := by
      rw [streamIn_append, wholeOf_append]; exact List.mem_append_right _ (by simp [streamIn, wholeOf])
    rw [show wholeOf (streamIn (uploads ++ new.map .stream)) ++ [.req i r] =
      wholeOf (streamIn (uploads ++ new.map .stream ++ [.stream (.whole (.req i r))])) by
        rw [streamIn_append, wholeOf_append]; simp [streamIn, wholeOf]] at wf
    imod C.on_turn _ i r wf arrived $$ HC Hq with ⟨HC, Hpre⟩
    imodintro
    iframe Hpre
    iexists new ++ [.whole (.req i r)]
    rw [stream_next]
    iframe HC
    ipureintro; rw [List.append_assoc]
  on_part stream i r response ended part wf arrived next := by
    iintro ⟨%new, %same, HC⟩ HP
    subst same
    rw [← streamIn_more] at wf arrived next
    imod C.on_part _ i r response ended part wf arrived next $$ HC HP with ⟨HC, HP⟩
    imodintro
    iframe HP
    iexists new ++ [part]
    rw [stream_next]
    iframe HC
    ipureintro; rw [List.append_assoc]
  on_resp stream i r response wf arrived left := by
    iintro ⟨%new, %same, HC⟩ HP
    subst same
    rw [← streamIn_more] at wf arrived left
    imod C.on_resp _ i r response wf arrived left $$ HC HP with HC
    imodintro
    iexists new ++ [.whole (.resp i response)]
    rw [stream_next]
    iframe HC
    ipureintro; rw [List.append_assoc]
  on_bad stream i why wf := by
    iintro ⟨%new, %same, HC⟩
    subst same
    rw [← streamIn_more] at wf
    imod C.on_bad _ i why wf $$ HC with HC
    imodintro
    iexists new ++ [.whole (.bad i why)]
    rw [stream_next]
    iframe HC
    ipureintro; rw [List.append_assoc]
  on_refuse_part stream i why part wf arrived next := by
    iintro ⟨%new, %same, HC⟩
    subst same
    rw [← streamIn_more] at wf arrived next
    imod C.on_refuse_part _ i why part wf arrived next $$ HC with HC
    imodintro
    iexists new ++ [part]
    rw [stream_next]
    iframe HC
    ipureintro; rw [List.append_assoc]
  on_refuse stream i why wf arrived left := by
    iintro ⟨%new, %same, HC⟩
    subst same
    rw [← streamIn_more] at wf arrived left
    imod C.on_refuse _ i why wf arrived left $$ HC with HC
    imodintro
    iexists new ++ [.whole (.resp i (.refusal why))]
    rw [stream_next]
    iframe HC
    ipureintro; rw [List.append_assoc]

omit [HasExt tcpExt] in
theorem UploadAllContract.after_start (C : UploadAllContract GF) (uploads : List UploadEvent) :
    C.inv uploads ⊢ (C.after uploads).inv (streamIn uploads) := by
  show C.inv uploads ⊢ iprop(∃ new, ⌜streamIn uploads = streamIn uploads ++ new⌝ ∗
    C.inv (uploads ++ new.map .stream))
  iintro HC
  iexists []
  rw [List.map_nil, List.append_nil, List.append_nil]
  iframe HC
  ipureintro; rfl

omit [HasExt tcpExt] in
theorem UploadAllContract.after_end (C : UploadAllContract GF) (uploads : List UploadEvent)
    (new : List StreamEvent) :
    (C.after uploads).inv (streamIn uploads ++ new) ⊢ C.inv (uploads ++ new.map .stream) := by
  show iprop(∃ new', ⌜streamIn uploads ++ new = streamIn uploads ++ new'⌝ ∗
    C.inv (uploads ++ new'.map .stream)) ⊢ _
  iintro ⟨%new', %same, HC⟩
  cases List.append_cancel_left same
  iexact HC

/-- The event is that a request is complete, and its owner knows it from now on. -/
def completes (γ : UploadNames) : UploadEvent → IProp GF
  | .stream (.whole (.req i r)) => isComplete γ i r
  | _ => iprop(True)

/-- What the owner of a connection gets for an event that its client adds: for a request that is
complete, `queued`, and that it is complete. -/
def UploadAllContract.brings (C : UploadAllContract GF) (γ : UploadNames) (e : UploadEvent) :
    IProp GF :=
  iprop(C.arrival e ∗ completes γ e)

omit [HasExt tcpExt] in
theorem ownComplete_more (γ : UploadNames) (uploads more : List UploadEvent) :
    ownComplete (GF := GF) γ uploads ⊢ ownComplete γ (uploads ++ more) := by
  unfold ownComplete
  iintro ⟨%complete, Hauth, %known⟩
  iexists complete
  iframe Hauth
  ipureintro
  intro i r found
  rw [streamIn_append, wholeOf_append]
  exact List.mem_append_left _ (known i r found)

omit [HasExt tcpExt] in
/-- New complete requests get into the table. -/
theorem complete_arrive (γ : UploadNames) (new : List UploadEvent) :
    ∀ uploads : List UploadEvent, Wf (wholeOf (streamIn uploads)) → MayArriveAll uploads new →
      (⊢ ownComplete (GF := GF) γ uploads ={⊤ ∖ ↑httpN}=∗
        ownComplete γ (uploads ++ new) ∗ [∗list] _k ↦ e ∈ new, completes γ e) := by
  induction new with
  | nil =>
    intro uploads _ _
    rw [List.append_nil]
    iintro H
    imodintro
    iframe H
    iapply BigSepL.bigSepL_nil.2
    itrivial
  | cons e new ih =>
    intro uploads wf arrive
    obtain ⟨first, rest⟩ := arrive
    have quiet : completes (GF := GF) γ e = iprop(True) →
        (⊢ ownComplete (GF := GF) γ uploads ={⊤ ∖ ↑httpN}=∗
          ownComplete γ (uploads ++ [e]) ∗ completes γ e) := by
      intro nothing
      rw [nothing]
      iintro H
      imodintro
      isplitl
      · iapply ownComplete_more γ uploads [e] $$ H
      · itrivial
    have one : Wf (wholeOf (streamIn (uploads ++ [e]))) ∧
        (⊢ ownComplete (GF := GF) γ uploads ={⊤ ∖ ↑httpN}=∗
          ownComplete γ (uploads ++ [e]) ∗ completes γ e) := by
      unfold MayArrive at first
      split at first
      · next i r =>
        refine ⟨by
          rw [streamIn_append, wholeOf_append]
          exact (wf_snoc _ _).2 ⟨wf, first.1⟩, ?_⟩
        unfold ownComplete
        iintro ⟨%complete, Hauth, %known⟩
        have new : complete.lookup i = none := by
          cases found : complete.lookup i with
          | none => rfl
          | some r' => exact absurd (.inl ⟨r', known i r' found⟩) first.1
        imod Perennial.ghost_map_insert_persist i r new $$ Hauth with ⟨Hauth, Hi⟩
        imodintro
        isplitl [Hauth]
        · iexists complete.insert i r
          iframe Hauth
          ipureintro
          intro j r' found
          rw [streamIn_append, wholeOf_append]
          rw [GMap.lookup_insert_eq_iff] at found
          split at found
          · next same =>
            cases same; cases found
            exact List.mem_append_right _ (by simp [streamIn, wholeOf])
          · exact List.mem_append_left _ (known j r' found)
        · unfold completes isComplete
          iexact Hi
      · refine ⟨by rw [streamIn_append, wholeOf_append]; simpa [streamIn, wholeOf] using wf,
          quiet rfl⟩
      · refine ⟨by
          rw [streamIn_append, wholeOf_append]
          exact (wf_snoc _ _).2 ⟨wf, first⟩, quiet rfl⟩
      · exact first.elim
    obtain ⟨wf', now⟩ := one
    have later := ih (uploads ++ [e]) wf' rest
    rw [List.append_cons]
    iintro H
    imod now $$ H with ⟨H, He⟩
    imod later $$ H with ⟨H, Hnew⟩
    imodintro
    iframe H
    iapply BigSepL.bigSepL_cons.2
    iframe He Hnew

omit [HasExt tcpExt] in
/-- `inv_leave` for this contract: the next parts of the response to a complete message leave. -/
theorem uploads_leave (C : UploadAllContract GF) {uploads : List UploadEvent}
    {new : List StreamEvent} {i : ReqId} {response : Response} {ended : Bool}
    (m : Except Refusal Request)
    (wf : Wf (wholeOf (streamIn uploads) ++ [.resp i response]))
    (arrived : inEvent i.conn i.seq m ∈ wholeOf (streamIn uploads))
    (leave : MayLeave (streamIn uploads) i response new)
    (last : .whole (.resp i response) ∈ new → ended = true) :
    ⊢ C.inv uploads -∗ C.toUpload.toStream.owed i response ended m ={⊤ ∖ ↑httpN}=∗
      C.inv (uploads ++ new.map .stream) ∗
        (⌜.whole (.resp i response) ∈ new⌝ ∨ C.toUpload.toStream.owed i response ended m) := by
  have step := inv_leave (C.after uploads) m wf arrived leave last
  have same : (C.after uploads).toStream.owed = C.toUpload.toStream.owed := rfl
  rw [same] at step
  iintro HC Howed
  ihave HC := C.after_start uploads $$ HC
  imod step $$ HC Howed with ⟨HC, Howed⟩
  imodintro
  iframe Howed
  iapply C.after_end uploads new
  iexact HC

omit [HasExt tcpExt] in
/-- The next parts of an early answer leave. `r` is what has arrived of the request, and the handler has
read `seen` of it. What is owed is taken when the answer is complete. -/
theorem uploads_leaveEarly (C : UploadAllContract GF) {i : ReqId} {seen r : Request}
    {response : Response} (begins : seen.Begins r) (lefts : List Seen) :
    ∀ uploads : List UploadEvent, ¬ Arrived (wholeOf (streamIn uploads)) i →
      arrivedIn uploads i = some r → H2.MayLeaveEarly response lefts →
      ⊢ C.inv uploads -∗ C.early i seen response ={⊤ ∖ ↑httpN}=∗
        C.inv (uploads ++ lefts.map (.early i)) ∗
          (⌜∃ left ∈ lefts, left.ended = true⌝ ∨ C.early i seen response) := by
  induction lefts with
  | nil =>
    intro uploads _ _ _
    rw [List.map_nil, List.append_nil]
    iintro HC Howed
    imodintro
    iframe HC
    iright; iexact Howed
  | cons left lefts ih =>
    intro uploads notArrived arrived leave
    obtain ⟨isLeft, last, rest⟩ := leave
    have same : streamIn (uploads ++ [.early i left]) = streamIn uploads := by
      rw [streamIn_append]; simp [streamIn]
    have same' : arrivedIn (uploads ++ [.early i left]) i = arrivedIn uploads i := by
      rw [arrivedIn_append]; simp [arrivedIn]
    have later := ih (uploads ++ [.early i left]) (by rw [same]; exact notArrived)
      (by rw [same']; exact arrived) rest
    rw [List.map_cons, List.append_cons]
    iintro HC Howed
    imod C.on_early uploads i seen r response left notArrived arrived begins isLeft $$ HC Howed
      with ⟨HC, (%isEnd | Howed)⟩
    · imodintro
      rw [last isEnd, List.map_nil, List.append_nil]
      iframe HC
      ileft; ipureintro; exact ⟨left, List.mem_cons_self .., isEnd⟩
    · imod later $$ HC Howed with ⟨HC, (%isEnd | Howed)⟩
      · imodintro
        iframe HC
        ileft; ipureintro
        obtain ⟨one, mem, isEnd⟩ := isEnd
        exact ⟨one, List.mem_cons_of_mem _ mem, isEnd⟩
      · imodintro
        iframe HC
        iright; iexact Howed

/-! ## A connection of any version -/

variable (limits : Limits) (hpack : H2.Compression) (C : UploadAllContract GF) (γ : UploadNames)

/-- Accepting a connection: whoever accepts it owns it. If it fails, nothing happens. -/
theorem uploadAll_accept :
    ⊢ uploadInvAllAt limits hpack γ C ={⊤,∅}=∗ ∃ h, tcpHist h ∗
      ((tcpHist h ={∅,⊤}=∗ True) ∧
       (∀ c, ⌜Fresh h c⌝ -∗ tcpHist (h ++ [.accept c]) ={∅,⊤}=∗
         ownOctets (GF := GF) γ.conns c [])) := by
  unfold uploadInvAllAt uploadStateAll
  iintro #Hinv
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >Hcomplete, >%Hwf, HC⟩, Hclose⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists h
  iframe Hh
  isplit
  · iintro Hh
    imod Hmask
    imod Hclose $$ [Hh HM Hcomplete HC] with -
    · inext
      iexists h, M
      iframe Hh HM Hcomplete HC
      ipureintro; exact ⟨Ht, Hwf⟩
    imodintro
    itrivial
  iintro %c %Hc Hh
  have hM : M.lookup c = none := by
    rcases Ht c with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd Hc h1
  imod Hmask
  imod Perennial.ghost_map_insert c ([] : List NetEvent) hM $$ HM with ⟨HM, Hc⟩
  imod Hclose $$ [Hh HM Hcomplete HC] with -
  · inext
    iexists h ++ [.accept c], M.insert c []
    iframe Hh HM
    rw [uploadsAllOf_accept]
    iframe Hcomplete HC
    ipureintro
    refine ⟨fun c' => ?_, Hwf⟩
    have inserted : (M.insert c ([] : List NetEvent)).lookup c' =
        if c = c' then some [] else M.lookup c' := GMap.lookup_insert_eq_iff M c c' _
    rw [inserted, fresh_snoc, octetsOn_snoc_other h (by rfl)]
    by_cases here : c = c'
    · subst here
      exact .inr ⟨fun fresh => fresh.2 rfl, by rw [ite_eq_left rfl, octetsOn_of_fresh Hc]⟩
    · rw [ite_eq_right here]
      simpa [NetEvent.conn, here] using Ht c'
  imodintro
  unfold ownOctets
  iexact Hc

/-- Receiving: the octets `d` bring what they add to the history, and the owner gets what is queued of it.
`arrive` says that the events may arrive, by what the owner knows of the connection. -/
theorem uploadAll_recv (c : Conn) (own : List NetEvent)
    (arrive : ∀ (h : List NetEvent) (d : Bytes), octetsOn c h = own →
      Wf (wholeOf (streamIn (uploadsAllOf limits hpack h))) →
      MayArriveAll (uploadsAllOf limits hpack h) (versionUploadsAt limits hpack own (.recv c d))) :
    ⊢ uploadInvAllAt limits hpack γ C -∗ ownOctets γ.conns c own ={⊤,∅}=∗ ∃ h, tcpHist h ∗
      ((tcpHist h ={∅,⊤}=∗ ownOctets γ.conns c own) ∧
       (∀ d, £ 1 -∗ tcpHist (h ++ [.recv c d]) ={∅,⊤}=∗ ownOctets γ.conns c (own ++ [.recv c d]) ∗
         [∗list] _k ↦ e ∈ versionUploadsAt limits hpack own (.recv c d), C.brings γ e)) := by
  unfold uploadInvAllAt uploadStateAll ownOctets
  iintro #Hinv Hc
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >Hcomplete, >%Hwf, HC⟩, Hclose⟩
  icases Perennial.ghost_map_lookup $$ HM Hc with %HM
  have hown := Ht.owned HM
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists h
  iframe Hh
  isplit
  · iintro Hh
    imod Hmask
    imod Hclose $$ [Hh HM Hcomplete HC] with -
    · inext
      iexists h, M
      iframe Hh HM Hcomplete HC
      ipureintro; exact ⟨Ht, Hwf⟩
    imodintro
    iexact Hc
  · iintro %d Hlc Hh
    imod Hmask
    imod lc_fupd_elim_later $$ Hlc HC with HC
    have added : uploadsAllOf limits hpack (h ++ [.recv c d]) =
        uploadsAllOf limits hpack h ++ versionUploadsAt limits hpack own (.recv c d) := by
      rw [uploadsAllOf_snoc, show (NetEvent.recv c d).conn = c from rfl, hown]
    obtain ⟨Hwf', step⟩ := uploads_arrive C _ _ Hwf (arrive h d hown Hwf)
    imod step $$ HC with ⟨HC, Hgiven⟩
    imod complete_arrive γ _ _ Hwf (arrive h d hown Hwf) $$ Hcomplete with ⟨Hcomplete, Hnew⟩
    imod Perennial.ghost_map_update (own ++ [.recv c d] : List NetEvent) $$ HM Hc with ⟨HM, Hc⟩
    imod Hclose $$ [Hh HM Hcomplete HC] with -
    · inext
      iexists h ++ [.recv c d], M.insert c (own ++ [.recv c d])
      iframe Hh HM
      rw [added]
      iframe Hcomplete HC
      ipureintro
      refine ⟨?_, Hwf'⟩
      have tracks := Ht.octets (e := .recv c d) (by simp [NetEvent.carries, NetEvent.conn])
      rwa [show (NetEvent.recv c d).conn = c from rfl, hown] at tracks
    imodintro
    iframe Hc
    unfold UploadAllContract.brings
    iapply BigSepL.bigSepL_sep_eqv.2
    iframe Hgiven Hnew

/-- An update of the application's invariant that is not a step of the network, by the owner of `c`. The
later credit comes from any step of the code. -/
theorem uploadAll_look (c : Conn) (own : List NetEvent) (P Q : IProp GF)
    (look : ∀ h : List NetEvent, octetsOn c h = own →
      Wf (wholeOf (streamIn (uploadsAllOf limits hpack h))) →
      ⊢ C.inv (uploadsAllOf limits hpack h) -∗ P ={⊤ ∖ ↑httpN}=∗
        C.inv (uploadsAllOf limits hpack h) ∗ Q) :
    ⊢ uploadInvAllAt limits hpack γ C -∗ ownOctets γ.conns c own -∗ P -∗ £ 1 ={⊤}=∗
      ownOctets γ.conns c own ∗ Q := by
  unfold uploadInvAllAt uploadStateAll ownOctets
  iintro #Hinv Hc HP Hlc
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >Hcomplete, >%Hwf, HC⟩, Hclose⟩
  icases Perennial.ghost_map_lookup $$ HM Hc with %HM
  have hown := Ht.owned HM
  imod lc_fupd_elim_later $$ Hlc HC with HC
  imod look h hown Hwf $$ HC HP with ⟨HC, HQ⟩
  imod Hclose $$ [Hh HM Hcomplete HC] with -
  · inext
    iexists h, M
    iframe Hh HM Hcomplete HC
    ipureintro; exact ⟨Ht, Hwf⟩
  imodintro
  iframe Hc HQ

/-- An update of the application's invariant about a request that is complete. The connection is not
needed, so its handler can do this. -/
theorem uploadAll_complete (i : ReqId) (r : Request) (P Q : IProp GF)
    (look : ∀ uploads : List UploadEvent, Wf (wholeOf (streamIn uploads)) →
      .req i r ∈ wholeOf (streamIn uploads) →
      ⊢ C.inv uploads -∗ P ={⊤ ∖ ↑httpN}=∗ C.inv uploads ∗ Q) :
    ⊢ uploadInvAllAt limits hpack γ C -∗ isComplete γ i r -∗ P -∗ £ 1 ={⊤}=∗ Q := by
  unfold uploadInvAllAt uploadStateAll isComplete
  iintro #Hinv #Hi HP Hlc
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >Hcomplete, >%Hwf, HC⟩, Hclose⟩
  iunfold ownComplete at Hcomplete
  icases Hcomplete with ⟨%complete, Hauth, %known⟩
  icases Perennial.ghost_map_lookup $$ Hauth Hi with %found
  imod lc_fupd_elim_later $$ Hlc HC with HC
  imod look _ Hwf (known i r found) $$ HC HP with ⟨HC, HQ⟩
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
  iexact HQ

/-- The handler has read the whole body of `i`. -/
theorem uploadAll_turn (i : ReqId) (r : Request) :
    ⊢ uploadInvAllAt limits hpack γ C -∗ isComplete γ i r -∗ C.queued i r -∗ £ 1 ={⊤}=∗
      C.pre i r :=
  uploadAll_complete limits hpack C γ i r (C.queued i r) (C.pre i r)
    fun uploads wf mem => C.on_turn uploads i r wf mem

/-- The handler has answered `i` when it had read `seen` of it, and it is complete. -/
theorem uploadAll_decided (i : ReqId) (r seen : Request) (response : Response)
    (begins : seen.Begins r) :
    ⊢ uploadInvAllAt limits hpack γ C -∗ isComplete γ i r -∗ C.queued i r -∗
      C.early i seen response -∗ £ 1 ={⊤}=∗ C.progress i r response true := by
  iintro #Hinv #Hi Hq He Hlc
  iapply uploadAll_complete limits hpack C γ i r iprop(C.queued i r ∗ C.early i seen response)
    (C.progress i r response true) (fun uploads wf mem => by
      iintro HC ⟨Hq, He⟩
      iapply C.on_decided uploads i seen r response wf mem begins $$ HC Hq He)
    $$ Hinv Hi [Hq He] Hlc
  iframe Hq He

/-- Closing a connection changes nothing that the framework tracks. Its owner is not needed. -/
theorem uploadAll_close (c : Conn) :
    ⊢ uploadInvAllAt limits hpack γ C ={⊤,∅}=∗ ∃ h, tcpHist (GF := GF) h ∗
      (tcpHist (if IsOpen h c then h ++ [.close c] else h) ={∅,⊤}=∗ True) := by
  unfold uploadInvAllAt uploadStateAll
  iintro #Hinv
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >Hcomplete, >%Hwf, HC⟩, Hclose⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists h
  iframe Hh
  iintro Hh
  imod Hmask
  by_cases ho : IsOpen h c
  · rw [ite_eq_left ho]
    have Ht' : TracksAll M (h ++ [.close c]) :=
      Ht.noOctets (e := .close c) (fun fresh => fresh _ ho.1 rfl) (fun _ => rfl)
    imod Hclose $$ [Hh HM Hcomplete HC] with -
    · inext
      iexists h ++ [.close c], M
      iframe Hh HM
      rw [uploadsAllOf_close]
      iframe Hcomplete HC
      ipureintro; exact ⟨Ht', Hwf⟩
    imodintro
    itrivial
  · rw [ite_eq_right ho]
    imod Hclose $$ [Hh HM Hcomplete HC] with -
    · inext
      iexists h, M
      iframe Hh HM Hcomplete HC
      ipureintro; exact ⟨Ht, Hwf⟩
    imodintro
    itrivial

/-- Sending the octets `d`. The step `step` is that of the application: it may take `P`, and give
`Q`. -/
theorem uploadAll_send (c : Conn) (own : List NetEvent) (d : Bytes) (P Q : IProp GF)
    (step : ∀ h : List NetEvent, octetsOn c h = own → Wf (wholeOf (streamIn (uploadsAllOf limits hpack h))) →
      Wf (wholeOf (streamIn (uploadsAllOf limits hpack (h ++ [.send c d])))) ∧
        (⊢ C.inv (uploadsAllOf limits hpack h) -∗ P ={⊤ ∖ ↑httpN}=∗
          C.inv (uploadsAllOf limits hpack (h ++ [.send c d])) ∗ Q)) :
    ⊢ uploadInvAllAt limits hpack γ C -∗ ownOctets γ.conns c own -∗ P -∗ £ 1 ={⊤,∅}=∗
      ∃ h, tcpHist h ∗ (tcpHist (h ++ [.send c d]) ={∅,⊤}=∗
        ownOctets γ.conns c (own ++ [.send c d]) ∗ Q) := by
  unfold uploadInvAllAt uploadStateAll ownOctets
  iintro #Hinv Hc HP Hlc
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >Hcomplete, >%Hwf, HC⟩, Hclose⟩
  icases Perennial.ghost_map_lookup $$ HM Hc with %HM
  have hown : octetsOn c h = own := Ht.owned HM
  have Ht' : TracksAll (M.insert c (own ++ [.send c d])) (h ++ [.send c d]) := by
    have tracks := Ht.octets (e := .send c d) (by simp [NetEvent.carries, NetEvent.conn])
    rwa [show (NetEvent.send c d).conn = c from rfl, hown] at tracks
  obtain ⟨Hwf', step⟩ := step h hown Hwf
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists h
  iframe Hh
  iintro Hh
  imod Hmask
  imod Perennial.ghost_map_update (own ++ [.send c d] : List NetEvent) $$ HM Hc with ⟨HM, Hc⟩
  imod lc_fupd_elim_later $$ Hlc HC with HC
  imod step $$ HC HP with ⟨HC, HQ⟩
  ihave Hcomplete := ownComplete_more γ _
    (versionUploadsAt limits hpack (octetsOn (NetEvent.send c d).conn h) (.send c d)) $$ Hcomplete
  rw [← uploadsAllOf_snoc]
  imod Hclose $$ [Hh HM Hcomplete HC] with -
  · inext
    iexists h ++ [.send c d], M.insert c (own ++ [.send c d])
    iframe Hh HM Hcomplete HC
    ipureintro; exact ⟨Ht', Hwf'⟩
  imodintro
  iframe Hc HQ

end steps

end Wandler
