/-
What a program sends to another HTTP server reads back as the request, and what it makes of the answer is
the response of RFC 9112.

* `parseRequest_asSent`: the bytes of a request read back as the request, with the parser that the
  specification of a server uses. So does `isRequest_asSent` with the relation `IsRequest`.
* `readAnswer_iff`: `readAnswer` finds a response exactly if `IsAnswer` says that it is there.
* `readAnswer_render`: of what a server of Wandler writes for a response, `readAnswer` makes what a client
  gets of it (`Response.onWire`).
-/
module

public import Wandler.Http.Answer
public import Wandler.Http.Agree
public import Wandler.Http.Unique

@[expose] public section

set_option maxRecDepth 100000

namespace Wandler

open Rule Rfc5234 Rfc9110 Rfc9112

/-! ## Status lines -/

/-- `readVersionStatus` reads the status lines of HTTP/1.1 and HTTP/1.0. -/
theorem readVersionStatus_iff {line : Bytes} {version : Version} {status : Nat} :
    readVersionStatus line = some (version, status) ↔
      ∃ code reason : Bytes, IsStatusLine line ⟨version, code, reason⟩ ∧ decimal code = status ∧
        (version = .http11 ∨ version = .http10) := by
  have space : ascii " " = [32] := by decide
  constructor
  · intro h
    unfold readVersionStatus at h
    cases hc : cutByte 32 line with
    | none => rw [hc] at h; cases h
    | some x =>
      obtain ⟨v, rest⟩ := x
      rw [hc] at h
      simp only at h
      cases hc' : cutByte 32 rest with
      | none => rw [hc'] at h; cases h
      | some y =>
        obtain ⟨code, reason⟩ := y
        rw [hc'] at h
        simp only at h
        split at h
        · next hcond =>
          obtain ⟨hv, hlen, hdig, hreason⟩ := hcond
          obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
          obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc'
          have hr : opt reasonPhrase reason := by
            by_cases hne : reason = []
            · exact .inl hne
            · exact .inr ((reasonPhrase_iff reason).2 ⟨hne, hreason⟩)
          have hcode := (statusCode_iff code).2 ⟨hlen, hdig⟩
          rcases hv with rfl | rfl
          · rw [ite_eq_left rfl] at h
            cases h
            exact ⟨code, reason, by simpa [space] using IsStatusLine.mk isVersion_http11 hcode hr,
              rfl, .inl rfl⟩
          · rw [ite_eq_right (by decide)] at h
            cases h
            exact ⟨code, reason, by simpa [space] using IsStatusLine.mk isVersion_http10 hcode hr,
              rfl, .inr rfl⟩
        · cases h
  · rintro ⟨code, reason, hline, rfl, hversion⟩
    cases hline with
    | @mk v code' reason' version hV hcode hreason =>
      obtain ⟨hlen, hdig⟩ := (statusCode_iff code).1 hcode
      have h32c : (32 : Byte) ∉ code := fun hm =>
        absurd (List.all_eq_true.1 hdig 32 hm) (by decide)
      have hr : reason.all Byte.isFieldValue = true := by
        rcases hreason with rfl | hreason
        · rfl
        · exact ((reasonPhrase_iff reason).1 hreason).2
      have key : ∀ v : Bytes, (32 : Byte) ∉ v → v = ascii "HTTP/1.1" ∨ v = ascii "HTTP/1.0" →
          readVersionStatus (v ++ ascii " " ++ code ++ ascii " " ++ reason) =
            some (if v = ascii "HTTP/1.1" then .http11 else .http10, decimal code) := by
        intro v h32 hv
        unfold readVersionStatus
        rw [show v ++ ascii " " ++ code ++ ascii " " ++ reason =
          v ++ 32 :: (code ++ 32 :: reason) by simp [space], cutByte_append h32]
        simp only [cutByte_append h32c]
        rw [ite_eq_left ⟨hv, hlen, hdig, hr⟩]
      rw [hV.eq]
      rcases hversion with rfl | rfl
      · rw [show Version.http11.bytes = ascii "HTTP/1.1" by decide, key _ (by decide) (.inl rfl)]
        rfl
      · rw [show Version.http10.bytes = ascii "HTTP/1.0" by decide, key _ (by decide) (.inr rfl),
          ite_eq_right (by decide)]

/-! ## Bodies -/

/-- `answerFraming` is the framing that the rules of RFC 9112, 6.3 give a response, for the transfer
codings that are read. -/
theorem answerFraming_iff {method : Bytes} (hconnect : method ≠ ascii "CONNECT") {version : Version}
    (hversion : version = .http11 ∨ version = .http10) {status : Nat} {fields : List Field}
    {framing : Framing} :
    answerFraming method version status fields = some framing ↔
      (NoBody method status ∨ Coded fields) ∧
        ResponseFraming method version status fields framing := by
  have hT : ¬ Tunnel method status := fun h => hconnect h.1
  unfold answerFraming
  by_cases hN : NoBody method status
  · rw [ite_eq_left (show method = ascii "HEAD" ∨ _ from hN)]
    constructor
    · rintro ⟨⟩; exact ⟨.inl hN, .noBody hN⟩
    · rintro ⟨-, h⟩; cases h <;> first | rfl | contradiction
  rw [ite_eq_right (show ¬ (method = ascii "HEAD" ∨ _) from hN)]
  cases hte : Fields.values fields (ascii "transfer-encoding") with
  | nil =>
    have coded : NoBody method status ∨ Coded fields := .inr (.inl hte)
    cases hcl : Fields.values fields (ascii "content-length") with
    | nil =>
      rw [ite_eq_left ⟨rfl, rfl⟩]
      constructor
      · rintro ⟨⟩; exact ⟨coded, .close hN hT hte hcl⟩
      · rintro ⟨-, h⟩; cases h <;> first | rfl | contradiction | simp_all
    | cons value values =>
      rw [ite_eq_right (by simp)]
      simp only [Fields.bodyKind, Fields.bodyLength, hte, hcl]
      cases values with
      | nil =>
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        constructor
        · intro h
          cases hn : Bytes.toNat? value with
          | none => rw [hn] at h; cases h
          | some n =>
            rw [hn] at h
            cases h
            obtain ⟨hv, rfl⟩ := toNat?_iff.1 hn
            exact ⟨coded, .length hN hT hte hcl hv⟩
        · rintro ⟨-, h⟩
          cases h with
          | length _ _ _ hcl' hv =>
            rw [hcl] at hcl'
            cases hcl'
            rw [toNat?_iff.2 ⟨hv, rfl⟩]
            rfl
          | close _ _ _ hcl' => rw [hcl] at hcl'; cases hcl'
          | _ => contradiction
      | cons _ _ =>
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, Option.map_none]
        constructor
        · rintro ⟨⟩
        · rintro ⟨-, h⟩; cases h <;> first | contradiction | simp_all
  | cons value values =>
    rw [ite_eq_right (by simp)]
    have hne : Fields.values fields (ascii "transfer-encoding") ≠ [] := by simp [hte]
    simp only [Fields.bodyKind, hte]
    cases values with
    | cons _ _ =>
      constructor
      · rintro ⟨⟩
      · rintro ⟨h | h | ⟨⟨_, h, -⟩, -⟩, -⟩
        · contradiction
        · rw [hte] at h; cases h
        · rw [hte] at h; cases h
    | nil =>
      by_cases hc : Bytes.toLower value = ascii "chunked" ∧
          Fields.values fields (ascii "content-length") = []
      · simp only [ite_eq_left hc]
        have hfinal := finalChunked hte hc.1
        constructor
        · intro h
          split at h
          · next hv =>
            cases h
            exact ⟨.inr (.inr ⟨⟨value, hte, hc.1⟩, hc.2⟩),
              .chunked hN hT hne (by rw [hv]; decide) hfinal⟩
          · cases h
        · rintro ⟨-, h⟩
          cases h <;> first | contradiction | skip
          rcases hversion with rfl | rfl
          · rfl
          · contradiction
      · simp only [ite_eq_right hc]
        constructor
        · rintro ⟨⟩
        · rintro ⟨h | h | ⟨⟨_, h, hl⟩, hcl⟩, -⟩
          · contradiction
          · rw [hte] at h; cases h
          · rw [hte] at h; cases h; exact absurd ⟨hl, hcl⟩ hc

/-- `readAnswerBody` reads the body that is delimited as `framing` says. One that ends with the
connection is all that is left. -/
theorem readAnswerBody_iff {framing : Framing} {bs data : Bytes} :
    readAnswerBody framing bs = some data ↔
      ∃ bytes rest body, bs = bytes ++ rest ∧ IsBody framing bytes body ∧ body.data = data ∧
        (framing = .close → rest = []) := by
  cases framing with
  | none =>
    constructor
    · rintro ⟨⟩; exact ⟨[], bs, _, rfl, .none, rfl, nofun⟩
    · rintro ⟨_, _, _, rfl, hbody, rfl, -⟩; cases hbody; rfl
  | length n =>
    rw [readAnswerBody]
    constructor
    · intro h
      split at h
      · next hn =>
        cases h
        refine ⟨bs.take n, bs.drop n, .plain (bs.take n), (List.take_append_drop n bs).symm, ?_, rfl, nofun⟩
        have := IsBody.length (data := bs.take n)
        rwa [List.length_take, Nat.min_eq_left hn] at this
      · cases h
    · rintro ⟨_, _, _, rfl, hbody, rfl, -⟩
      cases hbody
      simp [Body.data]
  | chunked =>
    rw [readAnswerBody]
    constructor
    · intro h
      split at h
      · next hread =>
        cases h
        obtain ⟨bytes, body, hbs, hbody, hdata, -⟩ := readChunks_iff.1 hread
        exact ⟨bytes, _, body, hbs, .chunked hbody, hdata, nofun⟩
      · cases h
    · rintro ⟨bytes, rest, body, rfl, hbody, rfl, -⟩
      cases hbody with
      | chunked hbody =>
        have := chunked_length hbody
        have hread : readChunks (bytes ++ rest).length (bytes ++ rest).length [] (bytes ++ rest) =
            .done body.data rest :=
          readChunks_iff.2 ⟨bytes, body, rfl, hbody, rfl, by rw [List.length_append]; omega,
            by rw [List.length_append]; omega⟩
        simp only [hread]
  | close =>
    constructor
    · rintro ⟨⟩; exact ⟨bs, [], _, (List.append_nil _).symm, .close, rfl, fun _ => rfl⟩
    · rintro ⟨_, _, _, rfl, hbody, rfl, hrest⟩
      cases hbody
      rw [hrest rfl, List.append_nil]; rfl

/-! ## The answer -/

/-- What the functions read of the head of a response, whatever follows the response. -/
theorem Rfc9112.IsResponse.read {method message : Bytes} {tree : Rfc9112.Response}
    (h : IsResponse method message tree)
    (hversion : tree.line.version = .http11 ∨ tree.line.version = .http10) (rest : Bytes) :
    ∃ head start bytes framing,
      splitHead (message ++ rest) = some (head, bytes ++ rest) ∧
      readLines head = some (start, tree.fields) ∧
      readVersionStatus start = some (tree.line.version, decimal tree.line.status) ∧
      ResponseFraming method tree.line.version (decimal tree.line.status) tree.fields framing ∧
      IsBody framing bytes tree.body := by
  obtain ⟨start, lines, bytes, line, fields, framing, body, rfl, hline, hfl, hframing, hbody, rfl⟩ :=
    h.inv
  refine ⟨joinLines start lines, start, bytes, framing, ?_,
    readLines_iff.2 ⟨lines, rfl, hline.plain, hfl⟩,
    readVersionStatus_iff.2 ⟨_, _, hline, rfl, hversion⟩, hframing, hbody⟩
  rw [section_eq, List.append_assoc]
  exact splitHead_joinLines hline.plain hfl.plain _

/-- The other way round: what the functions have read is the head of a response with each body that is
delimited as this head says. -/
theorem isResponse_of_head {method received head after start : Bytes} {fields : List Field}
    {version : Version} {status : Nat} (hsplit : splitHead received = some (head, after))
    (hlines : readLines head = some (start, fields))
    (hstatus : readVersionStatus start = some (version, status)) :
    (version = .http11 ∨ version = .http10) ∧
    ∃ code reason, decimal code = status ∧
      ∀ framing bytes rest body, after = bytes ++ rest →
        ResponseFraming method version status fields framing → IsBody framing bytes body →
        ∃ message, received = message ++ rest ∧
          IsResponse method message ⟨⟨version, code, reason⟩, fields, body⟩ := by
  obtain ⟨code, reason, hline, rfl, hversion⟩ := readVersionStatus_iff.1 hstatus
  obtain ⟨lines, rfl, -, hfl⟩ := readLines_iff.1 hlines
  refine ⟨hversion, code, reason, rfl, ?_⟩
  rintro framing bytes rest body rfl hframing hbody
  refine ⟨joinLines start lines ++ crlf2 ++ bytes, by rw [splitHead_eq hsplit]; simp, ?_⟩
  rw [← section_eq]
  exact .mk hline (isFieldSection_iff.2 ⟨lines, rfl, hfl⟩) hframing hbody

/-- `readAnswer` finds the responses that `IsAnswer` says are there. -/
theorem readAnswer_iff {method received : Bytes} (hconnect : method ≠ ascii "CONNECT") {v : Response} :
    readAnswer method received = some v ↔
      ∃ tree, IsAnswer method received tree ∧ tree.toResponse = v := by
  constructor
  · intro h
    induction received using WellFounded.induction
      (r := InvImage (· < ·) List.length) (InvImage.wf _ Nat.lt_wfRel.wf) with
    | _ received ih =>
    unfold readAnswer at h
    split at h
    · cases h
    next head after hsplit =>
    split at h
    · cases h
    next start fields hlines =>
    split at h
    · cases h
    next version status hstatus =>
    obtain ⟨hversion, code, reason, rfl, hresponse⟩ := isResponse_of_head hsplit hlines hstatus
    split at h
    · next hinterim =>
      have hN : NoBody method (decimal code) := .inr (.inl hinterim)
      obtain ⟨message, rfl, hm⟩ := hresponse .none [] after _ rfl (.noBody hN) .none
      obtain ⟨tree, htree, hv⟩ := ih after (by
        have := splitHead_length hsplit
        show after.length < (message ++ after).length
        omega) h
      exact ⟨tree, .interim hm ⟨hversion, .inl hN⟩ hinterim htree, hv⟩
    · next hfinal =>
      obtain ⟨framing, hframing, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨data, hdata, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hcoded, hframing⟩ := (answerFraming_iff hconnect hversion).1 hframing
      obtain ⟨bytes, rest, body, rfl, hbody, rfl, hclose⟩ := readAnswerBody_iff.1 hdata
      obtain ⟨message, rfl, hm⟩ := hresponse framing bytes rest body rfl hframing hbody
      refine ⟨⟨⟨version, code, reason⟩, fields, body⟩, ?_, rfl⟩
      by_cases hc : framing = .close
      · rw [hclose hc, List.append_nil]
        subst hc
        exact .close hm ⟨hversion, hcoded⟩ hfinal hframing
      · exact .final hm ⟨hversion, hcoded⟩ hfinal fun h => hc (hframing.unique h)
  · rintro ⟨tree, h, rfl⟩
    induction h with
    | @interim message received first tree hm hreadable hinterim _ ih =>
      obtain ⟨head, start, bytes, framing, hsplit, hlines, hstatus, hframing, hbody⟩ :=
        hm.read hreadable.version received
      obtain rfl : framing = .none := hframing.unique (.noBody (.inr (.inl hinterim)))
      obtain rfl : bytes = [] := by
        generalize first.body = body at hbody; cases hbody; rfl
      unfold readAnswer
      split
      · next h => rw [h] at hsplit; cases hsplit
      next h =>
      rw [h] at hsplit
      cases hsplit
      simp only [hlines, hstatus]
      rw [ite_eq_left (show 100 ≤ _ ∧ _ ≤ 199 from hinterim)]
      exact ih
    | @final message rest tree hm hreadable hfinal hends =>
      obtain ⟨head, start, bytes, framing, hsplit, hlines, hstatus, hframing, hbody⟩ :=
        hm.read hreadable.version rest
      unfold readAnswer
      split
      · next h => rw [h] at hsplit; cases hsplit
      next h =>
      rw [h] at hsplit
      cases hsplit
      simp only [hlines, hstatus]
      rw [ite_eq_right (show ¬ (100 ≤ _ ∧ _ ≤ 199) from hfinal),
        (answerFraming_iff hconnect hreadable.version).2 ⟨hreadable.coding, hframing⟩, Option.bind_some,
        readAnswerBody_iff.2 ⟨bytes, rest, _, rfl, hbody, rfl, fun h => by
          subst h; exact absurd hframing hends⟩]
      rfl
    | @close message tree hm hreadable hfinal hends =>
      obtain ⟨head, start, bytes, framing, hsplit, hlines, hstatus, hframing, hbody⟩ :=
        hm.read hreadable.version []
      rw [List.append_nil] at hsplit
      unfold readAnswer
      split
      · next h => rw [h] at hsplit; cases hsplit
      next h =>
      rw [h] at hsplit
      cases hsplit
      simp only [hlines, hstatus]
      rw [ite_eq_right (show ¬ (100 ≤ _ ∧ _ ≤ 199) from hfinal),
        (answerFraming_iff hconnect hreadable.version).2 ⟨hreadable.coding, hframing⟩, Option.bind_some,
        readAnswerBody_iff.2 ⟨bytes, [], _, rfl, hbody, rfl, fun _ => rfl⟩]
      rfl

/-- Of what a server of Wandler writes for a response that a handler may give, a program that asks it with
Wandler makes what any client gets of that response. -/
theorem readAnswer_render (method : Bytes) (hconnect : method ≠ ascii "CONNECT") (now : Nat)
    (closing : Bool) {v : Response} (valid : v.Valid) :
    readAnswer method (v.render now closing (method = ascii "HEAD")) = some (v.onWire method) := by
  have hdone := parseResponse_render { method } now closing valid []
  rw [List.append_nil] at hdone
  obtain ⟨message, tree, e, hm, hunderstood, htree⟩ := (parseResponse_done hconnect).1 hdone
  rw [List.append_nil] at e
  rw [readAnswer_iff hconnect]
  refine ⟨tree, ?_, htree⟩
  have := IsAnswer.final (rest := []) hm
    ⟨.inl hunderstood.http11, .inr (hunderstood.coding.imp_right fun h => ⟨h.1, h.2.1⟩)⟩
    hunderstood.final hunderstood.delimited
  rwa [List.append_nil, ← e] at this

/-! ## The request -/

theorem values_one (name value key : Bytes) :
    Fields.values [⟨name, value⟩] key = if Bytes.toLower name = key then [value] else [] :=
  values_single _ _

theorem Request.Askable.hosts {address : Bytes} {request : Request} (h : request.Askable address) :
    Fields.values (request.asSent address).fields (ascii "host") = [request.hostAt address] := by
  have n1 : Fields.values [⟨ascii "connection", ascii "close"⟩] (ascii "host") = [] := by decide
  have n2 : ∀ value, Fields.values [⟨ascii "content-length", value⟩] (ascii "host") = [] := by
    exact fun value => (values_one _ _ _).trans (ite_eq_right (by decide))
  have n3 : ∀ value, Fields.values [⟨ascii "host", value⟩] (ascii "host") = [value] := by
    exact fun value => (values_one _ _ _).trans (ite_eq_left (by decide))
  have rest : Fields.values (if request.saysLength then
      [⟨ascii "content-length", Bytes.ofNat request.body.length⟩] else []) (ascii "host") = [] := by
    split
    · exact n2 _
    · rfl
  simp only [Request.asSent, values_append, rest, n1, List.append_nil, Request.hostAt]
  have hlen := h.host.1
  cases hv : Fields.values request.fields (ascii "host") with
  | nil => rw [ite_eq_left rfl, n3]; rfl
  | cons value values =>
    rw [ite_eq_right (by simp)]
    cases values with
    | nil => rfl
    | cons _ _ => rw [hv] at hlen; simp at hlen

theorem Request.Askable.lengths {address : Bytes} {request : Request} (h : request.Askable address) :
    Fields.values (request.asSent address).fields (ascii "transfer-encoding") = [] ∧
      Fields.values (request.asSent address).fields (ascii "content-length") =
        if request.saysLength then [Bytes.ofNat request.body.length] else [] := by
  have own {name : Bytes} (hn : name ∈ reservedNames) : Fields.values request.fields name = [] :=
    values_addable h.fields hn
  simp only [Request.asSent, values_append, own (show ascii "transfer-encoding" ∈ reservedNames by
    simp [reservedNames]), own (show ascii "content-length" ∈ reservedNames by simp [reservedNames])]
  have a1 : ∀ v, Fields.values [⟨ascii "host", v⟩] (ascii "transfer-encoding") = [] := fun v =>
    (values_one _ _ _).trans (ite_eq_right (by decide))
  have a2 : ∀ v, Fields.values [⟨ascii "host", v⟩] (ascii "content-length") = [] := fun v =>
    (values_one _ _ _).trans (ite_eq_right (by decide))
  have b1 : ∀ v, Fields.values [⟨ascii "content-length", v⟩] (ascii "transfer-encoding") = [] :=
    fun v => (values_one _ _ _).trans (ite_eq_right (by decide))
  have b2 : ∀ v, Fields.values [⟨ascii "content-length", v⟩] (ascii "content-length") = [v] :=
    fun v => (values_one _ _ _).trans (ite_eq_left (by decide))
  have c1 : Fields.values [⟨ascii "connection", ascii "close"⟩] (ascii "transfer-encoding") = [] := by
    decide
  have c2 : Fields.values [⟨ascii "connection", ascii "close"⟩] (ascii "content-length") = [] := by
    decide
  have nil : ∀ name, Fields.values [] name = [] := fun _ => rfl
  rw [c1, c2]
  constructor <;> split <;> split <;> simp only [a1, a2, b1, b2, nil, List.append_nil, List.nil_append]

theorem isHostPort_value {host : Bytes} (h : isHostPort host = true) :
    (⟨ascii "host", host⟩ : Field).WellFormed := by
  have value : ∀ b : Byte, Rfc3986.uriClass (ascii ":[]") b = true →
      Byte.isFieldValue b = true ∧ Byte.isBlank b = false := by decide
  have bytes := Rfc3986.isHostPort_bytes h
  have name : ascii "host" ≠ [] ∧ (ascii "host").all Byte.isToken := by decide
  refine ⟨name.1, name.2, List.all_eq_true.2 fun b hb => (value b (bytes b hb)).1, ?_⟩
  exact trim_eq (fun b hb => (value b (bytes b (List.mem_of_mem_head? hb))).2)
    (fun b hb => (value b (bytes b (List.mem_of_mem_getLast? hb))).2)

theorem Request.Askable.wellFormed {address : Bytes} {request : Request}
    (h : request.Askable address) : ∀ field ∈ (request.asSent address).fields, field.WellFormed := by
  intro field hfield
  simp only [Request.asSent, List.mem_append] at hfield
  rcases hfield with ((hf | hf) | hf) | hf
  · split at hf
    · next hnone =>
      have := h.host.2
      rw [Request.hostAt, hnone] at this
      rw [List.mem_singleton.1 hf]
      exact isHostPort_value this
    · simp at hf
  · exact (h.fields field hf).1
  · split at hf
    · rw [List.mem_singleton.1 hf]
      have digits : ∀ b ∈ Bytes.ofNat request.body.length, Byte.isDigit b := fun _ => Bytes.ofNat_digit
      have value : ∀ b : Byte, Byte.isDigit b = true → Byte.isFieldValue b = true := by decide
      have name : ascii "content-length" ≠ [] ∧ (ascii "content-length").all Byte.isToken := by decide
      exact ⟨name.1, name.2, List.all_eq_true.2 fun b hb => value b (digits b hb), trim_digits digits⟩
    · simp at hf
  · rw [List.mem_singleton.1 hf]; decide

theorem Request.Askable.isTarget {address : Bytes} {request : Request} (h : request.Askable address) :
    isTarget request.method request.target = true := by
  rcases h.target with ht | ⟨hm, ht⟩
  · simp [Wandler.isTarget, ht]
  · simp [Wandler.isTarget, hm, ht]

/-- The request line of a request. -/
def Request.startLine (request : Request) : Bytes :=
  request.method ++ ascii " " ++ request.target ++ ascii " " ++ request.proto

theorem Request.bytes_eq (request : Request) :
    request.bytes = renderHead request.startLine request.fields ++ crlf2 ++ request.body := by
  simp [Request.bytes, renderHead, Request.startLine]

theorem Request.Askable.requestLine {address : Bytes} {request : Request}
    (h : request.Askable address) :
    readRequestLine (request.asSent address).startLine =
      some (request.method, request.target, ascii "HTTP/1.1") := by
  have space : ascii " " = [32] := by decide
  have h32m : (32 : Byte) ∉ request.method := fun hmem =>
    absurd (List.all_eq_true.1 h.method.2.1 32 hmem) (by decide)
  have h32t : (32 : Byte) ∉ request.target := fun hmem => by
    have := isTarget_bytes h.isTarget 32 hmem
    revert this; decide
  unfold readRequestLine
  rw [show (request.asSent address).startLine =
    request.method ++ 32 :: (request.target ++ 32 :: ascii "HTTP/1.1") by
      simp [Request.startLine, Request.asSent, space], cutByte_append h32m]
  simp only [cutByte_append h32t]
  rw [ite_eq_left ⟨h.method, h.isTarget, .inl trivial⟩]

/-- The head of a request that can be sent reads back. -/
theorem Request.Askable.readHead {address : Bytes} {request : Request} (h : request.Askable address) :
    readRequestHead (renderHead (request.asSent address).startLine (request.asSent address).fields) =
      some ({ request.asSent address with body := [] }, .length request.body.length) := by
  have hplain : Plain (request.asSent address).startLine := readRequestLine_plain h.requestLine
  rw [readRequestHead_eq', readLines_renderHead hplain h.wellFormed]
  simp only [Option.bind_some, h.requestLine]
  refine requestWith_iff.2 ⟨?_, rfl, ?_, rfl, ?_⟩
  · show resolveTarget request.method request.target _ = some (request.target, _)
    rw [resolveTarget, ite_eq_left]
    rcases h.target with ht | ⟨-, ht⟩
    · left
      unfold isOriginForm at ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      exact ht.1
    · exact .inr ht
  · obtain ⟨hte, hcl⟩ := h.lengths
    rw [Fields.bodyKind, hte]
    simp only [Fields.bodyLength, hte, hcl]
    by_cases hs : request.saysLength = true
    · rw [ite_eq_left hs]; simp [Bytes.toNat?_ofNat]
    · rw [ite_eq_right hs]
      have : request.body = [] := by
        refine Classical.byContradiction fun hb => hs ?_
        simp [Request.saysLength, hb]
      simp [this]
  · rw [show Fields.values _ (ascii "host") = [request.hostAt address] from h.hosts, hostOk]
    simp [h.host.2]

/-- **What is sent reads back as the request.** A server with limits that are large enough, which reads
requests as the specification of a server of Wandler says, gets the request that was sent, and nothing
after it. -/
theorem parseRequest_asSent {address : Bytes} {request : Request} (askable : request.Askable address)
    {limits : Limits} (body : request.body.length ≤ limits.body)
    (head : (request.asSent address).bytes.length ≤ limits.head + request.body.length) :
    parseRequest limits (request.asSent address).bytes = .done (request.asSent address) [] := by
  have hplain : Plain (request.asSent address).startLine := readRequestLine_plain askable.requestLine
  have hsplit := splitHead_renderHead hplain askable.wellFormed request.body
  have hbytes := Request.bytes_eq (request.asSent address)
  rw [show (request.asSent address).body = request.body from rfl] at hbytes
  rw [hbytes] at head ⊢
  simp only [List.length_append, show crlf2.length = 4 from rfl] at head
  unfold parseRequest
  have hread : readBody limits (.length request.body.length) request.body = .done request.body [] :=
    (ite_eq_right (by omega)).trans (readLength_iff.2 ⟨(List.append_nil _).symm, rfl⟩)
  have hlimit : (some limits.head).any (· < (renderHead (request.asSent address).startLine
      (request.asSent address).fields).length + 4) = false := by
    simp only [Option.any_some, decide_eq_false_iff_not]; omega
  rw [parse_done_iff.2 ⟨_, _, _, hsplit, hlimit, askable.readHead, hread⟩]
  rfl

/-- The same with the relation of RFC 9112: the bytes that are sent are a request, and it is the one that
was to be sent. -/
theorem isRequest_asSent {address : Bytes} {request : Request} (askable : request.Askable address) :
    ∃ tree, IsRequest (request.asSent address).bytes tree ∧
      tree.toRequest = request.asSent address := by
  obtain ⟨message, tree, e, hrequest, -, htree⟩ := parseRequest_done.1
    (parseRequest_asSent askable
      (limits := { head := (request.asSent address).bytes.length, body := request.body.length,
                   overhead := 0 })
      (Nat.le_refl _) (Nat.le_add_right _ _))
  rw [List.append_nil] at e
  exact ⟨tree, e ▸ hrequest, htree⟩

/-- What is sent is one request only: no more bytes make it another one, and the start of it is not one.
So a server cannot take it for two requests. -/
theorem asSent_one {address : Bytes} {request : Request} (askable : request.Askable address)
    {message rest : Bytes} {tree : Rfc9112.Request} (split : (request.asSent address).bytes = message ++ rest)
    (isRequest : IsRequest message tree) : rest = [] := by
  obtain ⟨whole, hwhole, -⟩ := isRequest_asSent askable
  exact isRequest_prefix isRequest (split ▸ hwhole)

end Wandler
