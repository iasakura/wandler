/-
Facts about `uploadsOf` (`Wandler/Http/Uploads.lean`).

* If the server never answers a request early, `uploadsOf` without its `arriving` events is
  `streamOf` (`streamIn_uploadsOf`).
* `arrivedIn` of the history is what has arrived of the request (`arrivedIn_uploadsOf`).
* The first section is about reading a request that is arriving. What has arrived stays as it is when
  more arrives (`arriving_append`, `arriving_done`).
-/
module

public import Wandler.Http.Incremental
public import Wandler.Http.Loop
public import Wandler.Http.Parts
public import Wandler.Http.Uploads

@[expose] public section

namespace Wandler

variable {limits : Limits}

/-! ## Reading a request that is arriving -/

theorem arrivedChunksFuel_before (fuel : Nat) (before bs : Bytes) :
    before <+: arrivedChunksFuel fuel before bs := by
  induction fuel generalizing before bs with
  | zero => exact List.prefix_refl _
  | succ fuel ih =>
    rw [arrivedChunksFuel]
    split
    · exact List.prefix_refl _
    · split
      · exact List.prefix_refl _
      · split
        · exact List.prefix_append _ _
        · exact (List.prefix_append _ _).trans (ih _ _)

/-- With more bytes, and more fuel, no less is read. -/
theorem arrivedChunksFuel_append {fuel fuel' : Nat} (before bs more : Bytes) (le : fuel ≤ fuel') :
    arrivedChunksFuel fuel before bs <+: arrivedChunksFuel fuel' before (bs ++ more) := by
  induction fuel generalizing fuel' before bs with
  | zero => exact arrivedChunksFuel_before _ _ _
  | succ fuel ih =>
    obtain ⟨fuel', rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    rw [arrivedChunksFuel]
    split
    · exact arrivedChunksFuel_before _ _ _
    · next line rest hcut =>
      rw [arrivedChunksFuel, cutCrlf_append more hcut]
      dsimp only
      split
      · exact List.prefix_refl _
      · next size _ =>
        have begins : before ++ rest.take size <+: before ++ (rest ++ more).take size := by
          refine (List.prefix_append_right_inj before).2 ?_
          rw [List.take_append]; exact List.prefix_append _ _
        by_cases stop : size = 0 ∨ rest.length < size + 2
        · rw [ite_eq_left stop]
          split
          · exact begins
          · exact begins.trans (arrivedChunksFuel_before _ _ _)
        · have enough : size + 2 ≤ rest.length := by omega
          rw [ite_eq_right stop, ite_eq_right (by rw [List.length_append]; omega),
            List.take_append_of_le_length (by omega), List.drop_append_of_le_length enough]
          exact ih _ _ (by omega)

theorem arrivedContent_append (kind : BodyKind) (bs more : Bytes) :
    arrivedContent kind bs <+: arrivedContent kind (bs ++ more) := by
  cases kind with
  | length n =>
    simp only [arrivedContent]
    rw [List.take_append]; exact List.prefix_append _ _
  | chunked => exact arrivedChunksFuel_append _ _ _ (by rw [List.length_append]; omega)

/-- Trailer fields are no data. -/
theorem readTrailersFuel_data {fuel left : Nat} {body bs data rest : Bytes}
    (h : readTrailersFuel fuel left body bs = .done data rest) : data = body := by
  induction fuel generalizing left bs with
  | zero => cases h
  | succ fuel ih =>
    rw [readTrailersFuel] at h
    split at h
    · cases h
    · cases h
    · split at h
      · cases h; rfl
      · split at h
        · exact ih h
        · cases h

/-- The data of a complete chunked body is the data that has arrived of it. -/
theorem arrivedChunksFuel_done {maxBody : Nat} {fuel left : Nat} {before bs body rest : Bytes}
    (h : readChunksFuel maxBody fuel left before bs = .done body rest) :
    arrivedChunksFuel fuel before bs = body := by
  induction fuel generalizing left before bs with
  | zero => cases h
  | succ fuel ih =>
    rw [readChunksFuel] at h
    cases hl : readLine left bs with
    | more => rw [hl] at h; cases h
    | bad _ => rw [hl] at h; cases h
    | done line after =>
      rw [hl] at h
      have hcut : cutCrlf bs = some (line, after) := by
        unfold readLine at hl
        split at hl
        · split at hl
          · cases hl; assumption
          · cases hl
        · split at hl <;> cases hl
      rw [arrivedChunksFuel, hcut]
      dsimp only at h ⊢
      cases hs : readChunkSize line with
      | none => rw [hs] at h; cases h
      | some size =>
        rw [hs] at h
        dsimp only at h ⊢
        by_cases last : size = 0
        · rw [ite_eq_left last] at h
          rw [ite_eq_left (.inl last), last, List.take_zero, List.append_nil]
          exact (readTrailersFuel_data h).symm
        · rw [ite_eq_right last] at h
          split at h
          · cases h
          split at h
          · cases h
          next enough =>
          split at h
          · rw [ite_eq_right (by omega)]; exact ih h
          · cases h

/-- What has arrived is the beginning of the body, when the body is complete. -/
theorem arrivedContent_done {kind : BodyKind} {bs more body rest : Bytes}
    (h : readBody limits kind (bs ++ more) = .done body rest) :
    arrivedContent kind bs <+: body := by
  have whole : arrivedContent kind (bs ++ more) = body := by
    cases kind with
    | length n =>
      simp only [readBody] at h
      split at h
      · cases h
      · unfold readLength at h
        split at h <;> cases h
        rfl
    | chunked => exact arrivedChunksFuel_done h
  exact whole ▸ arrivedContent_append kind bs more

/-- What has arrived of a request, when its head was read. -/
theorem arriving_eq {bs rest : Bytes} {r : Request} {kind : BodyKind}
    (head : HeadRead limits bs r kind rest) (more : parseRequest limits bs = .more) :
    arriving limits bs = some { r with body := arrivedContent kind rest } := by
  obtain ⟨headBytes, split, -, read⟩ := head
  unfold arriving
  rw [more, split]
  simp only [read, Option.map_some]

/-- The head of a request that is arriving was read, and the request is not complete. -/
theorem arriving_some {bs : Bytes} {r : Request} (h : arriving limits bs = some r) :
    parseRequest limits bs = .more ∧ ∃ head kind rest, HeadRead limits bs head kind rest ∧
      r = { head with body := arrivedContent kind rest } := by
  unfold arriving at h
  cases more : parseRequest limits bs with
  | bad _ => rw [more] at h; cases h
  | done _ _ => rw [more] at h; cases h
  | more =>
    cases hsplit : splitHead bs with
    | none => rw [more, hsplit] at h; cases h
    | some found =>
      obtain ⟨headBytes, rest⟩ := found
      rw [more, hsplit] at h
      obtain ⟨⟨head, kind⟩, read, rfl⟩ := Option.map_eq_some_iff.1 h
      refine ⟨rfl, head, kind, rest, ⟨headBytes, hsplit, ?_, read⟩, rfl⟩
      refine Classical.byContradiction fun long => ?_
      rw [parseRequest_headTooLong hsplit (by omega)] at more
      cases more

theorem arriving_none {bs : Bytes} (h : parseRequest limits bs ≠ .more) :
    arriving limits bs = none := by
  cases found : arriving limits bs with
  | none => rfl
  | some r => exact absurd (arriving_some found).1 h

/-- `first` has arrived of a request of which `second` is there later: they have the same head, and
the body of `first` is the beginning of that of `second`. -/
def Request.Begins (first second : Request) : Prop :=
  { first with body := second.body } = second ∧ first.body <+: second.body

/-- When more has arrived, and the request is not complete, this is what had arrived, and more. -/
theorem arriving_append {bs : Bytes} {r : Request} (h : arriving limits bs = some r) (more : Bytes)
    (still : parseRequest limits (bs ++ more) = .more) :
    ∃ r', arriving limits (bs ++ more) = some r' ∧ r.Begins r' := by
  obtain ⟨-, head, kind, rest, read, rfl⟩ := arriving_some h
  exact ⟨_, arriving_eq (read.append more) still, rfl, arrivedContent_append _ _ _⟩

/-- When the request is complete, this is what had arrived, and more. -/
theorem arriving_done {bs more rest : Bytes} {r r' : Request} (h : arriving limits bs = some r)
    (done : parseRequest limits (bs ++ more) = .done r' rest) : r.Begins r' := by
  obtain ⟨-, head, kind, after, read, rfl⟩ := arriving_some h
  rw [(read.append more).parse] at done
  cases body : readBody limits kind (after ++ more) with
  | more => rw [body] at done; cases done
  | bad _ => rw [body] at done; cases done
  | done content rest' =>
    rw [body] at done
    cases done
    exact ⟨rfl, arrivedContent_done body⟩

theorem Request.Begins.question {first second : Request} (h : first.Begins second) :
    questionOf (.ok first) = questionOf (.ok second) := by
  rw [← h.1]; rfl

/-- A client that waits for `continueResponse` has sent a head. -/
theorem arriving_of_expects {bs : Bytes} (expects : expectsContinue limits bs = true)
    (more : parseRequest limits bs = .more) : ∃ r, arriving limits bs = some r := by
  unfold expectsContinue at expects
  unfold arriving
  rw [more]
  cases hsplit : splitHead bs with
  | none => rw [hsplit] at expects; cases expects
  | some found =>
    obtain ⟨head, rest⟩ := found
    rw [hsplit] at expects
    dsimp only at expects ⊢
    cases read : readRequestHead head with
    | none => rw [read] at expects; simp at expects
    | some found => exact ⟨_, rfl⟩

/-! ## After the complete messages -/

theorem afterMessages_more {bs : Bytes} (h : parseRequest limits bs = .more) :
    afterMessages limits bs = bs := by
  rw [afterMessages]; split <;> simp_all

theorem afterMessages_bad {bs : Bytes} {why : Refusal} (h : parseRequest limits bs = .bad why) :
    afterMessages limits bs = bs := by
  rw [afterMessages]; split <;> simp_all

theorem afterMessages_done {bs rest : Bytes} {r : Request}
    (h : parseRequest limits bs = .done r rest) :
    afterMessages limits bs = afterMessages limits rest := by
  rw [afterMessages]; split <;> simp_all

theorem afterMessages_not_done (bs : Bytes) (r : Request) (rest : Bytes) :
    parseRequest limits (afterMessages limits bs) ≠ .done r rest := by
  generalize hn : bs.length = n
  induction n using Nat.strongRecOn generalizing bs with
  | _ n ih =>
    cases hp : parseRequest limits bs with
    | more => rw [afterMessages_more hp, hp]; simp
    | bad why => rw [afterMessages_bad hp, hp]; simp
    | done r' rest' =>
      rw [afterMessages_done hp]
      exact ih _ (hn ▸ parseRequest_stable.lt hp) _ rfl

/-- If no message is completed by the bytes `d`, they come after the messages that were complete. -/
theorem afterMessages_append (bs d : Bytes)
    (same : (requests limits (bs ++ d)).length = (requests limits bs).length) :
    afterMessages limits (bs ++ d) = afterMessages limits bs ++ d := by
  generalize hn : bs.length = n
  induction n using Nat.strongRecOn generalizing bs with
  | _ n ih =>
    cases hp : parseRequest limits bs with
    | more =>
      rw [afterMessages_more hp]
      rw [requests, requests, messages_more parseRequest_stable hp] at same
      cases hp' : parseRequest limits (bs ++ d) with
      | more => rw [afterMessages_more hp']
      | bad why => rw [afterMessages_bad hp']
      | done r rest => rw [messages_done parseRequest_stable hp'] at same; cases same
    | bad why => rw [afterMessages_bad hp, afterMessages_bad (parseRequest_stable.bad d hp)]
    | done r rest =>
      have hp' := parseRequest_stable.done d hp
      rw [afterMessages_done hp, afterMessages_done hp']
      refine ih _ (hn ▸ parseRequest_stable.lt hp) _ ?_ rfl
      rw [requests, requests, messages_done parseRequest_stable hp,
        messages_done parseRequest_stable hp'] at same
      simpa using same

/-- When bytes that arrive later are refused, there is one more message. -/
theorem afterMessages_bad_count (bs d : Bytes) {why : Refusal}
    (more : parseRequest limits (afterMessages limits bs) = .more)
    (bad : parseRequest limits (afterMessages limits bs ++ d) = .bad why) :
    (requests limits (bs ++ d)).length = (requests limits bs).length + 1 := by
  generalize hn : bs.length = n
  induction n using Nat.strongRecOn generalizing bs with
  | _ n ih =>
    cases hp : parseRequest limits bs with
    | more =>
      rw [afterMessages_more hp] at bad
      rw [requests, requests, messages_more parseRequest_stable hp,
        messages_bad parseRequest_stable bad]
      rfl
    | bad why => rw [afterMessages_bad hp, hp] at more; cases more
    | done r rest =>
      rw [afterMessages_done hp] at more bad
      have := ih _ (hn ▸ parseRequest_stable.lt hp) rest more bad rfl
      rw [requests, requests, messages_done parseRequest_stable hp,
        messages_done parseRequest_stable (parseRequest_stable.done d hp)]
      simpa using this

/-! ## Turns -/

theorem earlyTurns_more {bs : Bytes} (h : parseRequest limits bs = .more) :
    earlyTurns limits bs = match arriving limits bs with
      | some r => [.answer (questionOf (.ok r)) (expectsContinue limits bs)]
      | none => [] := by
  rw [earlyTurns]
  split
  · rfl
  · simp_all
  · simp_all

theorem earlyTurns_bad {bs : Bytes} {why : Refusal} (h : parseRequest limits bs = .bad why) :
    earlyTurns limits bs = [.answer (questionOf (.error why)) (expectsContinue limits bs)] := by
  rw [earlyTurns]; split <;> simp_all

theorem earlyTurns_done {bs rest : Bytes} {r : Request} (h : parseRequest limits bs = .done r rest) :
    earlyTurns limits bs =
      .answer (questionOf (.ok r)) (expectsContinue limits bs) :: earlyTurns limits rest := by
  rw [earlyTurns]; split <;> simp_all

/-- Nothing is read of `continueResponse`, or the start of it, to a client that waits for it. -/
theorem seenOf_wait {question : Question} {bytes : Bytes} (h : bytes <+: continueResponse) :
    seenOf question (afterContinue true bytes) = none := by
  by_cases whole : bytes = continueResponse
  · rw [whole, afterContinue, ite_eq_left ⟨rfl, List.prefix_refl _⟩, List.drop_length]; rfl
  · rw [afterContinue, ite_eq_right fun h' => whole (h.eq_of_length_le h'.2.length_le), seenOf,
      splitHead_partContinue h whole]

/-- A server that has answered only complete requests is read as in `responses` and `seenAll`. -/
theorem early_eq {rs ss : Bytes} (all : none ∉ responses (turns limits rs) ss) :
    responses (earlyTurns limits rs) ss = responses (turns limits rs) ss ∧
      seenAll (earlyTurns limits rs) ss = seenAll (turns limits rs) ss := by
  generalize hn : rs.length = n
  induction n using Nat.strongRecOn generalizing rs ss with
  | _ n ih =>
    cases hp : parseRequest limits rs with
    | bad why => rw [turns_bad hp, earlyTurns_bad hp]; exact ⟨rfl, rfl⟩
    | more =>
      rw [turns_more hp] at all ⊢
      rw [earlyTurns_more hp]
      cases he : expectsContinue limits rs with
      | false =>
        simp only [he, Bool.false_eq_true, ↓reduceIte, responses] at all ⊢
        have hss : ss = [] := Classical.byContradiction fun hss => all (by simp [hss])
        rw [hss, responses_nil, seenAll_nil, seenAll_nil]
        exact ⟨rfl, rfl⟩
      | true =>
        simp only [he, ↓reduceIte, responses] at all ⊢
        have hss : ss <+: continueResponse :=
          Classical.byContradiction fun hss => all (by simp [hss])
        rw [ite_eq_left hss]
        obtain ⟨r, found⟩ := arriving_of_expects he hp
        simp [found, responses, seenAll, parseAnswer_wait _ hss, seenOf_wait hss]
    | done r rest =>
      rw [turns_done hp] at all ⊢
      rw [earlyTurns_done hp]
      simp only [responses, seenAll] at all ⊢
      cases ha : parseAnswer (questionOf (.ok r)) (expectsContinue limits rs) ss with
      | more => exact ⟨rfl, rfl⟩
      | bad _ => exact ⟨rfl, rfl⟩
      | done v ss' =>
        rw [ha] at all
        simp only [List.mem_cons, reduceCtorEq, false_or] at all ⊢
        obtain ⟨h1, h2⟩ := ih _ (hn ▸ parseRequest_stable.lt hp) all rfl
        rw [h1, h2]
        exact ⟨rfl, rfl⟩

/-- Of the responses to complete requests, no more are read than there are such requests. -/
theorem seenAll_length_le (rs ss : Bytes) :
    (seenAll (turns limits rs) ss).length ≤ (requests limits rs).length := by
  generalize hn : rs.length = n
  induction n using Nat.strongRecOn generalizing rs ss with
  | _ n ih =>
    cases hp : parseRequest limits rs with
    | more => rw [turns_more hp]; split <;> simp [seenAll]
    | bad why =>
      rw [turns_bad hp, requests, messages_bad parseRequest_stable hp, seenAll]
      split
      · simp [seenAll]
      · simp
      · simp only [List.length_singleton]
        cases seenOf _ _ <;> simp
    | done r rest =>
      rw [turns_done hp, requests, messages_done parseRequest_stable hp, seenAll]
      split
      · simpa using ih _ (hn ▸ parseRequest_stable.lt hp) _ _ rfl
      · simp
      · simp only [List.length_cons]
        cases seenOf _ _ <;> simp

/-- No more responses are read than there are complete requests, if all the bytes sent are
responses. -/
theorem responses_length_le {rs ss : Bytes} (all : none ∉ responses (turns limits rs) ss) :
    (responses (turns limits rs) ss).length ≤ (requests limits rs).length := by
  generalize hn : rs.length = n
  induction n using Nat.strongRecOn generalizing rs ss with
  | _ n ih =>
    cases hp : parseRequest limits rs with
    | more =>
      rw [turns_more hp] at all ⊢
      cases he : expectsContinue limits rs <;>
        simp only [he, Bool.false_eq_true, ↓reduceIte, responses] at all ⊢ <;> split <;> simp_all
    | bad why =>
      rw [turns_bad hp] at all ⊢
      rw [requests, messages_bad parseRequest_stable hp]
      simp only [responses] at all ⊢
      split <;> simp_all
    | done r rest =>
      rw [turns_done hp] at all ⊢
      rw [requests, messages_done parseRequest_stable hp]
      simp only [responses] at all ⊢
      split
      · simp
      · simp
      · next v ss' ha =>
        rw [ha] at all
        simp only [List.mem_cons, reduceCtorEq, false_or] at all
        simpa using ih _ (hn ▸ parseRequest_stable.lt hp) all rfl

/-! ## The history, one network event at a time -/

theorem uploadsFrom_append (past h more : List NetEvent) :
    uploadsFrom limits past (h ++ more) =
      uploadsFrom limits past h ++ uploadsFrom limits (past ++ h) more := by
  induction h generalizing past with
  | nil => simp [uploadsFrom]
  | cons e h ih => simp [uploadsFrom, ih, List.append_assoc]

theorem uploadsOf_snoc (h : List NetEvent) (e : NetEvent) :
    uploadsOf limits (h ++ [e]) = uploadsOf limits h ++ uploadsAt limits h e := by
  simp [uploadsOf, uploadsFrom_append, uploadsFrom]

theorem streamIn_append (uploads more : List UploadEvent) :
    streamIn (uploads ++ more) = streamIn uploads ++ streamIn more := List.filterMap_append

theorem streamIn_stream (events : List StreamEvent) : streamIn (events.map .stream) = events := by
  induction events with
  | nil => rfl
  | cons event events ih => simpa [streamIn] using ih

theorem arrivedIn_append (uploads more : List UploadEvent) (i : ReqId) :
    arrivedIn (uploads ++ more) i = (arrivedIn more i).or (arrivedIn uploads i) := by
  simp [arrivedIn, List.findSome?_append]

theorem arrivedIn_stream (events : List StreamEvent) (i : ReqId) :
    arrivedIn (events.map .stream) i = none := by
  simp [arrivedIn, List.findSome?_eq_none_iff]

theorem requestsOn_send (c c' : Conn) (h : List NetEvent) (d : Bytes) :
    requestsOn limits c (h ++ [.send c' d]) = requestsOn limits c h := by
  simp [requestsOn, received_append, received]

/-- While the server has answered only complete requests, its responses are read as in `httpOf` and
`streamOf`. -/
theorem answersOn_eq {c : Conn} {h : List NetEvent} (all : none ∉ responsesOn limits c h) :
    answersOn limits c h = responsesOn limits c h ∧ seenAnswersOn limits c h = seenOn limits c h :=
  early_eq all

theorem sentWrong_snoc (c : Conn) (h : List NetEvent) (e : NetEvent) :
    SentWrong limits c (h ++ [e]) ↔
      SentWrong limits c h ∨ none ∈ answersOn limits c (h ++ [e]) := by
  constructor
  · rintro ⟨n, hn, hm⟩
    by_cases hle : n ≤ h.length
    · exact .inl ⟨n, hle, by rwa [List.take_append_of_le_length hle] at hm⟩
    · exact .inr (by rwa [List.take_of_length_le (by simp; omega)] at hm)
  · rintro (⟨n, hn, hm⟩ | hm)
    · exact ⟨n, by simp; omega, by rwa [List.take_append_of_le_length hn]⟩
    · exact ⟨(h ++ [e]).length, Nat.le_refl _, by rwa [List.take_length]⟩

theorem not_sentWrong {c : Conn} {h : List NetEvent} (right : ¬ SentJunk limits c h) :
    ¬ SentWrong limits c h := by
  rintro ⟨n, le, wrong⟩
  have all : none ∉ responsesOn limits c (h.take n) := fun junk => right ⟨n, le, junk⟩
  rw [(answersOn_eq all).1] at wrong
  exact all wrong

/-- What is received has the events of `streamOf`, and the request that is arriving. -/
theorem uploadsAt_recv (h : List NetEvent) (c : Conn) (d : Bytes) :
    uploadsAt limits h (.recv c d) = (streamAt limits h (.recv c d)).map .stream ++
      (arrivingOn limits c (h ++ [.recv c d])).toList.map fun (i, r) => .arriving i r := by
  simp [uploadsAt, streamAt, eventsAt]

/-- What is sent has the events of `streamOf`, if the server has answered only complete requests. -/
theorem uploadsAt_send {h : List NetEvent} {c : Conn} {d : Bytes}
    (right : ¬ SentJunk limits c (h ++ [.send c d])) :
    uploadsAt limits h (.send c d) = (streamAt limits h (.send c d)).map .stream := by
  have before : ¬ SentJunk limits c h := fun junk => right ((sentJunk_snoc c h _).2 (.inl junk))
  obtain ⟨answers, seen⟩ := answersOn_eq (SentJunk.all before)
  obtain ⟨answers', seen'⟩ := answersOn_eq (SentJunk.all right)
  have le : (seenOn limits c (h ++ [.send c d])).length ≤ (requestsOn limits c h).length := by
    rw [← requestsOn_send c c h d]
    exact seenAll_length_le _ _
  simp only [uploadsAt, streamAt]
  rw [ite_eq_right (not_sentWrong before), ite_eq_right before, answers, seen, answers', seen',
    newAnswers, List.take_of_length_le le, List.getElem?_eq_none_iff.2 le]
  simp [eventsAt, before]

/-- **The same history.** If the server answers only complete requests, `uploadsOf` has the events
of `streamOf`, and the requests that were arriving. -/
theorem streamIn_uploadsOf {h : List NetEvent} (right : ∀ c, ¬ SentJunk limits c h) :
    streamIn (uploadsOf limits h) = streamOf limits h := by
  induction h using snocInduction with
  | nil => rfl
  | snoc h e ih =>
    have ih := ih fun c junk => right c ((sentJunk_snoc c h e).2 (.inl junk))
    rw [uploadsOf_snoc, streamOf_snoc, streamIn_append, ih]
    congr 1
    cases e with
    | accept c => rfl
    | close c => rfl
    | recv c d =>
      rw [uploadsAt_recv, streamIn_append, streamIn_stream]
      cases arrivingOn limits c (h ++ [.recv c d]) <;> simp [streamIn]
    | send c d => rw [uploadsAt_send (right c), streamIn_stream]

/-- The servers of `Serve` keep `httpOf` well-formed, so for them this is so. -/
theorem streamIn_uploadsOf_of_wf {h : List NetEvent} (wf : Wf (httpOf limits h)) :
    streamIn (uploadsOf limits h) = streamOf limits h :=
  streamIn_uploadsOf fun c => not_sentJunk_of_wf c h wf

/-! ## What has arrived -/

theorem arrivedIn_sent (h : List NetEvent) (c : Conn) (d : Bytes) (i : ReqId) :
    arrivedIn (uploadsAt limits h (.send c d)) i = none := by
  simp only [uploadsAt]
  split
  · rfl
  · rw [arrivedIn_append, ← Function.comp_def, ← List.map_map, arrivedIn_stream, newAnswers,
      arrivedIn_append, arrivedIn_stream]
    split
    · split <;> simp [arrivedIn]
    · simp [arrivedIn]

/-- `arrivedIn` says what has arrived of the request after the complete ones, if its head has. And
there is nothing for the requests after that. -/
theorem arrivedIn_uploadsOf (limits : Limits) (h : List NetEvent) (c : Conn) :
    arrivedIn (uploadsOf limits h) ⟨c, (requestsOn limits c h).length⟩ =
        arriving limits (afterMessages limits (received c h)) ∧
      ∀ k, (requestsOn limits c h).length < k → arrivedIn (uploadsOf limits h) ⟨c, k⟩ = none := by
  induction h using snocInduction with
  | nil =>
    refine ⟨?_, fun k _ => rfl⟩
    rw [show received c [] = [] from rfl, afterMessages_more parseRequest_nil]
    rfl
  | snoc h e ih =>
    have quiet : arrivedIn (uploadsAt limits h e) = (fun _ => none) →
        received c (h ++ [e]) = received c h →
        arrivedIn (uploadsOf limits (h ++ [e])) ⟨c, (requestsOn limits c (h ++ [e])).length⟩ =
            arriving limits (afterMessages limits (received c (h ++ [e]))) ∧
          ∀ k, (requestsOn limits c (h ++ [e])).length < k →
            arrivedIn (uploadsOf limits (h ++ [e])) ⟨c, k⟩ = none := by
      intro none same
      have same' : requestsOn limits c (h ++ [e]) = requestsOn limits c h := by
        unfold requestsOn; rw [same]
      rw [same, same', uploadsOf_snoc]
      simpa [arrivedIn_append, none] using ih
    cases e with
    | accept c' => exact quiet rfl (by simp [received_append, received])
    | close c' => exact quiet rfl (by simp [received_append, received])
    | send c' d => exact quiet (funext (arrivedIn_sent h c' d)) (by simp [received_append, received])
    | recv c' d =>
      by_cases here : c' = c
      case neg =>
        have same : received c (h ++ [.recv c' d]) = received c h := by
          simp [received_append, received, here]
        have same' : requestsOn limits c (h ++ [.recv c' d]) = requestsOn limits c h := by
          unfold requestsOn; rw [same]
        have other (k : Nat) : arrivedIn (uploadsAt limits h (.recv c' d)) ⟨c, k⟩ = none := by
          rw [uploadsAt_recv, arrivedIn_append, arrivedIn_stream]
          unfold arrivingOn
          cases arriving limits _ <;> simp [arrivedIn, here]
        rw [same, same', uploadsOf_snoc]
        simpa [arrivedIn_append, other] using ih
      subst here
      have bytes : received c' (h ++ [.recv c' d]) = received c' h ++ d := by
        simp [received_append, received]
      obtain ⟨more, hmore, -⟩ := requestsOn_append limits c' h [.recv c' d]
      have le : (requestsOn limits c' h).length ≤
          (requestsOn limits c' (h ++ [.recv c' d])).length := by rw [hmore]; simp
      have new (k : Nat) : arrivedIn (uploadsAt limits h (.recv c' d)) ⟨c', k⟩ =
          if k = (requestsOn limits c' (h ++ [.recv c' d])).length then
            arriving limits (afterMessages limits (received c' (h ++ [.recv c' d]))) else none := by
        rw [uploadsAt_recv, arrivedIn_append, arrivedIn_stream]
        unfold arrivingOn
        cases arriving limits _ with
        | none => simp [arrivedIn]
        | some r =>
          by_cases at' : k = (requestsOn limits c' (h ++ [.recv c' d])).length
          · simp [arrivedIn, at']
          · simp [arrivedIn, at', Ne.symm at']
      refine ⟨?_, fun k lt => ?_⟩
      · rw [uploadsOf_snoc, arrivedIn_append, new, ite_eq_left rfl]
        cases found : arriving limits (afterMessages limits (received c' (h ++ [.recv c' d]))) with
        | some r => rfl
        | none =>
          rw [Option.none_or]
          rcases Nat.lt_or_eq_of_le le with lt | same
          · exact ih.2 _ lt
          rw [← same, ih.1]
          -- nothing was arriving before either
          cases before : arriving limits (afterMessages limits (received c' h)) with
          | none => rfl
          | some r =>
            have joined : afterMessages limits (received c' h ++ d) =
                afterMessages limits (received c' h) ++ d :=
              afterMessages_append _ _ (by
                rw [← bytes]; exact same.symm)
            rw [bytes, joined] at found
            cases hp : parseRequest limits (afterMessages limits (received c' h) ++ d) with
            | more =>
              obtain ⟨r', found', -⟩ := arriving_append before d hp
              rw [found] at found'; cases found'
            | done r' rest => exact absurd (joined ▸ hp) (afterMessages_not_done _ _ _)
            | bad why =>
              exfalso
              have count := afterMessages_bad_count (limits := limits) (received c' h) d
                (arriving_some before).1 hp
              unfold requestsOn at same
              rw [bytes] at same
              unfold requests at count
              omega
      · rw [uploadsOf_snoc, arrivedIn_append, new, ite_eq_right (by omega), Option.none_or]
        exact ih.2 k (by omega)

end Wandler
