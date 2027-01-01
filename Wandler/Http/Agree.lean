/-
The parsers read exactly the messages of RFC 9112 that Wandler supports.

`parseRequest` and `parseResponse` (`Wandler/Http/Message.lean`) are what the specification of a
server uses to read requests and responses off the bytes received and sent (`httpOf`). These
theorems say what they read, in terms of the relations of `Wandler/Http/Rfc9112.lean`:

* `parseRequest_done`: a request is read exactly where the bytes start with a request of the RFC
  that Wandler supports, and it is the request that the tree of those bytes stands for.
* `parseRequest_bad`: bytes that are refused do not start with a supported request, whatever
  follows them.
* `parseResponse_done`: the same for responses, with `Understood`.
* `render_isResponse`: what the server writes for a response is that response, by the RFC.

So the functions need no review: the relations do, with `Supported` and `Understood`
(`Wandler/Http/Supported.lean`).
-/
module

public import Wandler.Http.FieldAgree
public import Wandler.Http.Supported

@[expose] public section

set_option maxRecDepth 100000

namespace Wandler

open Rule Rfc5234 Rfc9110 Rfc9112

/-! ## Request lines -/

theorem bracket_iff (bs : Bytes) : ¬ ascii "[" ⊆ bs ↔ (91 : Byte) ∉ bs := by
  simp [show ascii "[" = [91] from by decide]

theorem Rfc9112.IsTarget.bytes {method target : Bytes} {tree : Target}
    (h : IsTarget method target tree) : tree.bytes = target := by
  cases h <;> rfl

theorem digit_one : DIGIT (ascii "1") := (digit_iff _).2 ⟨49, by decide, by decide⟩

theorem isVersion_http11 : IsVersion (ascii "HTTP/1.1") .http11 := by
  have := IsVersion.mk (name := ascii "HTTP") (major := ascii "1") (minor := ascii "1") rfl
    digit_one digit_one
  rwa [show ascii "HTTP" ++ ascii "/" ++ ascii "1" ++ ascii "." ++ ascii "1" = ascii "HTTP/1.1"
    from by decide] at this

theorem digit_zero : DIGIT (ascii "0") := (digit_iff _).2 ⟨48, by decide, by decide⟩

theorem isVersion_http10 : IsVersion (ascii "HTTP/1.0") .http10 := by
  have := IsVersion.mk (name := ascii "HTTP") (major := ascii "1") (minor := ascii "0") rfl
    digit_one digit_zero
  rwa [show ascii "HTTP" ++ ascii "/" ++ ascii "1" ++ ascii "." ++ ascii "0" = ascii "HTTP/1.0"
    from by decide] at this

theorem Rfc9112.IsVersion.eq {bs : Bytes} {version : Version} (h : IsVersion bs version) :
    bs = version.bytes := by
  cases h with
  | @mk name major minor hname hmajor hminor =>
    rw [show name = ascii "HTTP" from hname]
    simp [Version.bytes, show ascii "HTTP/" = ascii "HTTP" ++ ascii "/" from by decide]

theorem isVersion_http11_eq {bs : Bytes} (h : IsVersion bs .http11) : bs = ascii "HTTP/1.1" := by
  rw [h.eq]; decide

/-- The two versions that Wandler supports, as bytes. -/
theorem version_bytes {version : Version} {proto : Bytes} (h : version.bytes = proto) :
    (version = .http11 ∨ version = .http10) → proto = ascii "HTTP/1.1" ∨ proto = ascii "HTTP/1.0" := by
  rintro (rfl | rfl)
  · exact .inl (by rw [← h]; decide)
  · exact .inr (by rw [← h]; decide)

/-- `readRequestLine` reads the request lines that Wandler supports, of HTTP/1.1 and HTTP/1.0. -/
theorem readRequestLine_iff {line method target proto : Bytes} :
    readRequestLine line = some (method, target, proto) ↔
      ∃ (tree : Target) (version : Version),
        IsRequestLine line ⟨method, tree, version⟩ ∧ tree.bytes = target ∧
        version.bytes = proto ∧ (version = .http11 ∨ version = .http10) ∧
        method ≠ ascii "CONNECT" ∧ (91 : Byte) ∉ target := by
  have space : ascii " " = [32] := by decide
  constructor
  · intro h
    unfold readRequestLine at h
    cases hc : cutByte 32 line with
    | none => rw [hc] at h; cases h
    | some x =>
      obtain ⟨m, rest⟩ := x
      rw [hc] at h
      simp only at h
      cases hc' : cutByte 32 rest with
      | none => rw [hc'] at h; cases h
      | some y =>
        obtain ⟨t, v⟩ := y
        rw [hc'] at h
        simp only at h
        split at h
        · next hcond =>
          cases h
          obtain ⟨⟨hne, htok, hconnect⟩, htarget, hversion⟩ := hcond
          obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
          obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc'
          obtain ⟨⟨tree, hT⟩, hno⟩ := (isTarget_iff hconnect).1 htarget
          rcases hversion with rfl | rfl
          · refine ⟨tree, .http11, ?_, hT.bytes, by decide, .inl rfl, hconnect, hno⟩
            have := IsRequestLine.mk ((token_iff _).2 ⟨hne, htok⟩) hT isVersion_http11
            simpa [space] using this
          · refine ⟨tree, .http10, ?_, hT.bytes, by decide, .inr rfl, hconnect, hno⟩
            have := IsRequestLine.mk ((token_iff _).2 ⟨hne, htok⟩) hT isVersion_http10
            simpa [space] using this
        · cases h
  · rintro ⟨tree, version, hline, hbytes, hproto, hversion, hconnect, hno⟩
    cases hline with
    | @mk m t v tree' version' hm hT hV =>
      obtain rfl : t = target := by rw [← hT.bytes, hbytes]
      obtain rfl : v = proto := by rw [hV.eq, hproto]
      obtain ⟨hne, htok⟩ := (token_iff method).1 hm
      have htarget : isTarget method t = true := (isTarget_iff hconnect).2 ⟨⟨tree, hT⟩, hno⟩
      have h32m : (32 : Byte) ∉ method := fun hmem =>
        absurd (List.all_eq_true.1 htok 32 hmem) (by decide)
      have h32t : (32 : Byte) ∉ t := fun hmem => by
        have := isTarget_bytes htarget 32 hmem
        revert this; decide
      unfold readRequestLine
      rw [show method ++ ascii " " ++ t ++ ascii " " ++ v =
        method ++ 32 :: (t ++ 32 :: v) by simp [space], cutByte_append h32m]
      simp only [cutByte_append h32t]
      rw [ite_eq_left ⟨⟨hne, htok, hconnect⟩, htarget, version_bytes hproto hversion⟩]

/-- A request line that is read has no CR and no LF. -/
theorem readRequestLine_plain {line method target proto : Bytes}
    (h : readRequestLine line = some (method, target, proto)) : Plain line := by
  obtain ⟨tree, version, hline, hbytes, hproto, hversion, hconnect, hno⟩ := readRequestLine_iff.1 h
  cases hline with
  | @mk m t v tree' version' hm hT hV =>
    obtain rfl : t = target := by rw [← hT.bytes, hbytes]
    obtain rfl : v = proto := by rw [hV.eq, hproto]
    obtain ⟨-, htok⟩ := (token_iff method).1 hm
    have htarget : isTarget method t = true := (isTarget_iff hconnect).2 ⟨⟨tree, hT⟩, hno⟩
    have all : ∀ b : Byte, Rfc3986.uriClass (ascii ":@/?") b = true → b ≠ 13 ∧ b ≠ 10 := by decide
    have hplain : Plain v := by
      rcases version_bytes hproto hversion with rfl | rfl <;> (unfold Plain; decide)
    intro b hb
    simp only [List.mem_append] at hb
    rcases hb with (((hb | hb) | hb) | hb) | hb
    · exact Byte.isToken_plain (List.all_eq_true.1 htok b hb)
    · revert b; decide
    · exact all b (isTarget_bytes htarget b hb)
    · revert b; decide
    · exact hplain b hb

/-! ## The length of a body -/

theorem toNat?_iff {value : Bytes} {n : Nat} :
    Bytes.toNat? value = some n ↔ contentLength value ∧ decimal value = n := by
  unfold contentLength
  rw [many1_byte digit_iff, Bytes.toNat?]
  constructor
  · intro h
    split at h
    · next hc => cases h; exact ⟨hc, rfl⟩
    · cases h
  · rintro ⟨hc, rfl⟩
    rw [ite_eq_left hc]
    rfl

/-- The length that a framing gives a body, if it gives one. -/
def Rfc9112.Framing.length? : Framing → Option Nat
  | .none => some 0
  | .length n => some n
  | .chunked => Option.none
  | .close => Option.none

/-- `Fields.bodyLength` is the length that the rules of RFC 9112, 6.3 give the body of a request
without a `Transfer-Encoding`. -/
theorem bodyLength_iff {version : Version} {fields : List Field} {n : Nat} :
    Fields.bodyLength fields = some n ↔
      Fields.values fields (ascii "transfer-encoding") = [] ∧
        ∃ framing, RequestFraming version fields framing ∧ framing.length? = some n := by
  constructor
  · intro h
    unfold Fields.bodyLength at h
    split at h
    · cases h
    · next hte =>
      have hte := Decidable.not_not.1 hte
      refine ⟨hte, ?_⟩
      cases hcl : Fields.values fields (ascii "content-length") with
      | nil =>
        rw [hcl] at h
        cases h
        exact ⟨.none, .none hte hcl, rfl⟩
      | cons value values =>
        cases values with
        | nil =>
          rw [hcl] at h
          obtain ⟨hc, rfl⟩ := toNat?_iff.1 h
          exact ⟨_, .length hte hcl hc, rfl⟩
        | cons _ _ => rw [hcl] at h; cases h
  · rintro ⟨hte, framing, hf, hlen⟩
    unfold Fields.bodyLength
    rw [ite_eq_right (by simp [hte])]
    cases hf with
    | chunked hte' => exact absurd hte hte'
    | length _ hcl hc =>
      cases hlen
      rw [hcl]
      exact toNat?_iff.2 ⟨hc, rfl⟩
    | none _ hcl =>
      cases hlen
      rw [hcl]

/-- A body whose framing gives its length is its bytes, and has that length. -/
theorem isBody_iff {framing : Framing} {n : Nat} (h : framing.length? = some n) {bytes : Bytes}
    {body : Body} : IsBody framing bytes body ↔ body = .plain bytes ∧ bytes.length = n := by
  cases framing with
  | none =>
    cases h
    constructor
    · intro hb; cases hb; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, hlen⟩
      rw [List.length_eq_zero_iff.1 hlen]
      exact .none
  | length m =>
    cases h
    constructor
    · intro hb; cases hb; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact .length
  | chunked => cases h
  | close => cases h

/-! ## Host -/

/-- The parser's check of `Host` is the rule of RFC 9112, 3.2, without brackets: in HTTP/1.0 a
request need not have the field. -/
theorem hostValid_iff {version : Version} (hversion : version = .http11 ∨ version = .http10)
    {fields : List Field} :
    (HostValid version fields ∧
        ∀ value ∈ Fields.values fields (ascii "host"), ¬ ascii "[" ⊆ value) ↔
      hostOk version.bytes (Fields.values fields (ascii "host")) = true := by
  have h11 : version = .http11 → version.bytes ≠ ascii "HTTP/1.0" := by rintro rfl; decide
  have h10 : version = .http10 → version.bytes = ascii "HTTP/1.0" := by rintro rfl; decide
  generalize hvs : Fields.values fields (ascii "host") = values
  unfold hostOk
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp, ho, hv⟩, hno⟩
    rw [hvs] at hp ho hv
    match values, ho with
    | [], _ =>
      refine ⟨⟨by simp, by decide⟩, fun _ => ?_⟩
      rcases hversion with h | h
      · exact absurd rfl (hp h)
      · exact h10 h
    | [value], _ =>
      exact ⟨⟨by simp, (isHostPort_iff value).2
        ⟨hv value (by simp), (bracket_iff value).1 (hno value (by simp))⟩⟩, by simp⟩
  · rintro ⟨⟨hlen, hhost⟩, hzero⟩
    match values, hlen with
    | [], _ =>
      refine ⟨⟨fun h => absurd (hzero rfl) (h11 h), by simp [hvs], by simp [hvs]⟩, by simp⟩
    | [value], _ =>
      obtain ⟨hv, hno⟩ := (isHostPort_iff value).1 hhost
      refine ⟨⟨fun _ => by simp [hvs], by simp [hvs], ?_⟩, ?_⟩
      · rw [hvs]; intro v hv'; rw [List.mem_singleton.1 hv']; exact hv
      · intro v hv'; rw [List.mem_singleton.1 hv']; exact (bracket_iff value).2 hno

/-! ## Requests -/

theorem FieldLines.plain {lines : List Bytes} {fields : List Field} (h : FieldLines lines fields) :
    ∀ l ∈ lines, Plain l ∧ l ≠ [] := by
  induction h with
  | nil => simp
  | cons h1 _ ih =>
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact h1.plain
    · exact ih l hl

/-- What `parse` finds: a head before the first empty line, and a body of the length that the head
gives. -/
theorem parse_done_iff {α : Type} {limit : Option Nat} {f : Bytes → Option (α × Nat)}
    {bs rest body : Bytes} {a : α} :
    parse limit f bs = .done (a, body) rest ↔
      ∃ head, splitHead bs = some (head, body ++ rest) ∧
        limit.any (· < head.length + 4) = false ∧ f head = some (a, body.length) := by
  constructor
  · intro h
    unfold parse at h
    split at h
    · split at h <;> cases h
    · next head r hs =>
      split at h
      · cases h
      · next hlim =>
        split at h
        · cases h
        · next a' n hf =>
          split at h
          · next hn =>
            cases h
            refine ⟨head, by rw [hs, List.take_append_drop], by simpa using hlim, ?_⟩
            rw [hf, List.length_take, Nat.min_eq_left hn]
          · cases h
  · rintro ⟨head, hs, hlim, hf⟩
    unfold parse
    rw [hs]
    simp [hlim, hf]

theorem readRequestHead_eq' (head : Bytes) :
    readRequestHead head = (readLines head).bind fun x =>
      (readRequestLine x.1).bind fun y => requestWith y.1 y.2.1 y.2.2 x.2 := by
  rw [readRequestHead_eq, readLines_eq]
  cases cutLine head with
  | none => rfl
  | some x =>
    obtain ⟨line, rest⟩ := x
    simp only
    cases readFields [] rest with
    | none => cases readRequestLine line <;> rfl
    | some fields =>
      simp only [Option.map_some, Option.bind_some]
      cases readRequestLine line <;> rfl

theorem requestWith_iff {method target proto : Bytes} {fields : List Field} {r : Request}
    {n : Nat} :
    requestWith method target proto fields = some (r, n) ↔
      r = ⟨method, target, fields, [], proto⟩ ∧ Fields.bodyLength fields = some n ∧ n ≤ maxBody ∧
        hostOk proto (Fields.values fields (ascii "host")) = true := by
  constructor
  · intro h
    unfold requestWith at h
    cases hs : shortBodyLength fields with
    | none => rw [hs] at h; cases h
    | some k =>
      rw [hs] at h
      simp only at h
      split at h
      · next hh =>
        cases h
        obtain ⟨hb, hk⟩ := Option.filter_eq_some_iff.1 hs
        exact ⟨rfl, hb, by simpa using hk, hh⟩
      · cases h
  · rintro ⟨rfl, hb, hk, hh⟩
    unfold requestWith
    have hs : shortBodyLength fields = some n :=
      Option.filter_eq_some_iff.2 ⟨hb, by simpa using hk⟩
    rw [hs]
    simp only
    rw [ite_eq_left hh]

/-- The head of a request that Wandler supports: its lines, by the rules of the RFC. -/
theorem readRequestHead_iff {head : Bytes} {r : Request} {n : Nat} :
    readRequestHead head = some (r, n) ↔
      ∃ (start : Bytes) (lines : List Bytes) (target : Target) (version : Version)
        (framing : Framing),
        head = joinLines start lines ∧ FieldLines lines r.fields ∧
        IsRequestLine start ⟨r.method, target, version⟩ ∧ target.bytes = r.target ∧
        version.bytes = r.proto ∧ (version = .http11 ∨ version = .http10) ∧ r.body = [] ∧
        r.method ≠ ascii "CONNECT" ∧ (91 : Byte) ∉ r.target ∧
        Fields.values r.fields (ascii "transfer-encoding") = [] ∧
        RequestFraming version r.fields framing ∧ framing.length? = some n ∧ n ≤ maxBody ∧
        HostValid version r.fields ∧
        ∀ value ∈ Fields.values r.fields (ascii "host"), ¬ ascii "[" ⊆ value := by
  rw [readRequestHead_eq']
  constructor
  · intro h
    obtain ⟨⟨start, fields⟩, hlines, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨method, target, proto⟩, hline, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rfl, hb, hk, hhost⟩ := requestWith_iff.1 h
    obtain ⟨lines, rfl, -, hfl⟩ := readLines_iff.1 hlines
    obtain ⟨tree, version, hrl, hbytes, hproto, hversion, hconnect, hno⟩ :=
      readRequestLine_iff.1 hline
    obtain ⟨hte, framing, hframing, hlen⟩ := (bodyLength_iff (version := version)).1 hb
    subst hproto
    obtain ⟨hhv, hnb⟩ := (hostValid_iff hversion).2 hhost
    exact ⟨start, lines, tree, version, framing, rfl, hfl, hrl, hbytes, rfl, hversion, rfl,
      hconnect, hno, hte, hframing, hlen, hk, hhv, hnb⟩
  · rintro ⟨start, lines, target, version, framing, rfl, hfl, hrl, hbytes, hproto, hversion, hbody,
      hconnect, hno, hte, hframing, hlen, hk, hhv, hnb⟩
    have hline : readRequestLine start = some (r.method, r.target, r.proto) :=
      readRequestLine_iff.2 ⟨target, version, hrl, hbytes, hproto, hversion, hconnect, hno⟩
    have hlines : readLines (joinLines start lines) = some (start, r.fields) :=
      readLines_iff.2 ⟨lines, rfl, readRequestLine_plain hline, hfl⟩
    rw [hlines]
    simp only [Option.bind_some, hline]
    refine requestWith_iff.2 ⟨?_, bodyLength_iff.2 ⟨hte, framing, hframing, hlen⟩, hk,
      hproto ▸ (hostValid_iff hversion).1 ⟨hhv, hnb⟩⟩
    cases r
    dsimp only at hbody
    subst hbody
    rfl

/-- A request is read exactly where the bytes start with a request of RFC 9112 that Wandler
supports. It is the request that the tree of those bytes stands for, and `rest` is what follows
them. -/
theorem parseRequest_done {bs rest : Bytes} {r : Request} :
    parseRequest bs = .done r rest ↔
      ∃ (message : Bytes) (tree : Rfc9112.Request),
        bs = message ++ rest ∧ IsRequest message tree ∧ Supported message tree ∧
          tree.toRequest = r := by
  constructor
  · intro h
    unfold parseRequest at h
    cases hp : parse (some maxHead) readRequestHead bs with
    | more => rw [hp] at h; cases h
    | bad => rw [hp] at h; cases h
    | done a rest' =>
      obtain ⟨r0, body⟩ := a
      rw [hp] at h
      simp only [Parse.done.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨head, hs, hlim, hf⟩ := parse_done_iff.1 hp
      obtain ⟨start, lines, target, version, framing, rfl, hfl, hrl, hbytes, hproto, hversion,
        hbody, hconnect, hno, hte, hframing, hlen, hk, hhv, hnb⟩ := readRequestHead_iff.1 hf
      refine ⟨joinLines start lines ++ crlf2 ++ body,
        ⟨⟨r0.method, target, version⟩, r0.fields, .plain body⟩, ?_, ?_, ?_, ?_⟩
      · rw [splitHead_eq hs]; simp
      · rw [← section_eq]
        exact IsRequest.mk hrl (isFieldSection_iff.2 ⟨lines, rfl, hfl⟩) hhv hframing
          ((isBody_iff hlen).2 ⟨rfl, rfl⟩)
      · refine ⟨?_, hk, hversion, hconnect, hte, ?_, hnb⟩
        · simp only [Option.any_some, decide_eq_false_iff_not] at hlim
          simp only [List.length_append, show crlf2.length = 4 from rfl, Body.data]
          omega
        · rw [bracket_iff]
          show (91 : Byte) ∉ target.bytes
          rw [hbytes]
          exact hno
      · cases r0
        dsimp only at hbytes hproto
        simp [Rfc9112.Request.toRequest, hbytes, hproto, Body.data]
  · rintro ⟨message, tree, rfl, hreq, hsup, rfl⟩
    cases hreq with
    | @mk startLine fieldLines bodyBytes line fields framing body hline hsection hhost hframing
        hbody =>
      obtain ⟨lines, rfl, hfl⟩ := isFieldSection_iff.1 hsection
      obtain ⟨hhead, hbodylen, hv, hnc, hte, hnbt, hnbh⟩ := hsup
      obtain ⟨method, target, version⟩ := line
      dsimp only at hv hnc hte hnbt hnbh hhost hframing hhead hbodylen
      obtain ⟨n, hlen⟩ : ∃ n, framing.length? = some n := by
        cases hframing with
        | chunked hte' => exact absurd hte hte'
        | length => exact ⟨_, rfl⟩
        | none => exact ⟨_, rfl⟩
      obtain ⟨rfl, rfl⟩ := (isBody_iff hlen).1 hbody
      have hno : (91 : Byte) ∉ target.bytes := (bracket_iff _).1 hnbt
      have hf : readRequestHead (joinLines startLine lines) =
          some (⟨method, target.bytes, fields, [], version.bytes⟩, bodyBytes.length) :=
        readRequestHead_iff.2 ⟨startLine, lines, target, version, framing, rfl, hfl, hline, rfl,
          rfl, hv, rfl, hnc, hno, hte, hframing, hlen, hbodylen, hhost, hnbh⟩
      have hstart : Plain startLine :=
        readRequestLine_plain
          (readRequestLine_iff.2 ⟨target, version, hline, rfl, rfl, hv, hnc, hno⟩)
      have hs : splitHead (startLine ++ crlf ++ lines.flatMap (· ++ crlf) ++ crlf ++ bodyBytes ++
          rest) = some (joinLines startLine lines, bodyBytes ++ rest) := by
        rw [section_eq, List.append_assoc]
        exact splitHead_joinLines hstart hfl.plain _
      have hlim : (some maxHead).any (· < (joinLines startLine lines).length + 4) = false := by
        rw [section_eq, show (Body.plain bodyBytes).data = bodyBytes from rfl] at hhead
        simp only [List.length_append, show crlf2.length = 4 from rfl] at hhead
        simp only [Option.any_some, decide_eq_false_iff_not]
        omega
      unfold parseRequest
      rw [parse_done_iff.2 ⟨_, hs, hlim, hf⟩]
      rfl

/-- Bytes that are refused do not start with a request that Wandler supports, whatever follows
them. -/
theorem parseRequest_bad {bs later message rest : Bytes} {tree : Rfc9112.Request}
    (refused : parseRequest bs = .bad) (split : bs ++ later = message ++ rest)
    (isRequest : IsRequest message tree) : ¬ Supported message tree := by
  intro supported
  have done : parseRequest (bs ++ later) = .done tree.toRequest rest :=
    parseRequest_done.2 ⟨message, tree, split, isRequest, supported, rfl⟩
  have bad : parseRequest (bs ++ later) = .bad := by
    unfold parseRequest at refused ⊢
    split at refused
    · cases refused
    · next hp => rw [parse_append_bad later hp]
    · cases refused
  rw [bad] at done
  cases done

/-! ## Responses -/

theorem reasonPhrase_iff (bs : Bytes) :
    reasonPhrase bs ↔ bs ≠ [] ∧ bs.all Byte.isFieldValue = true := by
  have h : ∀ bs, (HTAB ||| SP ||| VCHAR ||| obsText) bs ↔
      ∃ b, bs = [b] ∧ Byte.isFieldValue b = true :=
    byte_iff (by unfold HTAB SP VCHAR obsText; single)
      (by unfold HTAB SP VCHAR obsText; simp only [alt_apply, range_single]; decide)
  exact many1_byte h bs

theorem statusCode_iff (bs : Bytes) :
    statusCode bs ↔ bs.length = 3 ∧ bs.all Byte.isDigit = true := times_byte digit_iff 3 bs

/-- `readStatusLine` reads the status lines of HTTP/1.1, as their status codes. -/
theorem readStatusLine_iff {line : Bytes} {status : Nat} :
    readStatusLine line = some status ↔
      ∃ code reason : Bytes, IsStatusLine line ⟨.http11, code, reason⟩ ∧ decimal code = status := by
  have space : ascii " " = [32] := by decide
  constructor
  · intro h
    unfold readStatusLine at h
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
          obtain ⟨rfl, hlen, hdig, hreason⟩ := hcond
          obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
          obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc'
          refine ⟨code, reason, ?_, (toNat?_iff.1 h).2⟩
          have hr : opt reasonPhrase reason := by
            by_cases hne : reason = []
            · exact .inl hne
            · exact .inr ((reasonPhrase_iff reason).2 ⟨hne, hreason⟩)
          have := IsStatusLine.mk isVersion_http11 ((statusCode_iff code).2 ⟨hlen, hdig⟩) hr
          simpa [space] using this
        · cases h
  · rintro ⟨code, reason, hline, rfl⟩
    cases hline with
    | @mk v code' reason' version hV hcode hreason =>
      obtain rfl := isVersion_http11_eq hV
      obtain ⟨hlen, hdig⟩ := (statusCode_iff code).1 hcode
      have h32c : (32 : Byte) ∉ code := fun hm =>
        absurd (List.all_eq_true.1 hdig 32 hm) (by decide)
      have hr : reason.all Byte.isFieldValue = true := by
        rcases hreason with rfl | hreason
        · rfl
        · exact ((reasonPhrase_iff reason).1 hreason).2
      have hne : code ≠ [] := by rintro rfl; cases hlen
      unfold readStatusLine
      rw [show ascii "HTTP/1.1" ++ ascii " " ++ code ++ ascii " " ++ reason =
        ascii "HTTP/1.1" ++ 32 :: (code ++ 32 :: reason) by simp [space],
        cutByte_append (by decide)]
      simp only [cutByte_append h32c]
      rw [ite_eq_left ⟨trivial, hlen, hdig, hr⟩]
      exact toNat?_iff.2 ⟨(many1_byte digit_iff code).2 ⟨hne, hdig⟩, rfl⟩

theorem readStatusLine_plain {line : Bytes} {status : Nat}
    (h : readStatusLine line = some status) : Plain line := by
  obtain ⟨code, reason, hline, -⟩ := readStatusLine_iff.1 h
  cases hline with
  | @mk v code' reason' version hV hcode hreason =>
    obtain rfl := isVersion_http11_eq hV
    obtain ⟨-, hdig⟩ := (statusCode_iff code).1 hcode
    have hr : reason.all Byte.isFieldValue = true := by
      rcases hreason with rfl | hreason
      · rfl
      · exact ((reasonPhrase_iff reason).1 hreason).2
    intro b hb
    simp only [List.mem_append] at hb
    rcases hb with (((hb | hb) | hb) | hb) | hb
    · revert b; decide
    · revert b; decide
    · exact digit_plain (fun c hc => List.all_eq_true.1 hdig c hc) b hb
    · revert b; decide
    · exact Byte.isFieldValue_plain (List.all_eq_true.1 hr b hb)

/-- The head of a response that the specification understands: its lines, by the rules of the
RFC. In answer to `HEAD`, and with the status 204 or 304, there is no body; otherwise one
`Content-Length` gives its length. -/
theorem readResponseHead_iff {method head : Bytes} {v : Response} {n : Nat} :
    readResponseHead method head = some (v, n) ↔
      ∃ (start : Bytes) (lines : List Bytes) (fields : List Field) (code reason : Bytes),
        head = joinLines start lines ∧ FieldLines lines fields ∧
        IsStatusLine start ⟨.http11, code, reason⟩ ∧
        v = ⟨decimal code, fields.filter (!·.isFraming), []⟩ ∧
        ¬ (100 ≤ decimal code ∧ decimal code ≤ 199) ∧
        Fields.values fields (ascii "transfer-encoding") = [] ∧
        (((method = ascii "HEAD" ∨ decimal code = 204 ∨ decimal code = 304) ∧ n = 0) ∨
          (¬ (method = ascii "HEAD" ∨ decimal code = 204 ∨ decimal code = 304) ∧
            ∃ value, Fields.values fields (ascii "content-length") = [value] ∧
              contentLength value ∧ decimal value = n)) := by
  constructor
  · intro h
    unfold readResponseHead at h
    cases hl : readLines head with
    | none => rw [hl] at h; cases h
    | some x =>
      obtain ⟨start, fields⟩ := x
      rw [hl] at h
      simp only at h
      obtain ⟨lines, rfl, -, hfl⟩ := readLines_iff.1 hl
      cases hst : readStatusLine start with
      | none => rw [hst] at h; cases h
      | some status =>
        rw [hst] at h
        simp only at h
        obtain ⟨code, reason, hsl, rfl⟩ := readStatusLine_iff.1 hst
        split at h
        · cases h
        · next hc =>
          obtain ⟨hfinal, hte⟩ := not_or.1 hc
          have hte := Decidable.not_not.1 hte
          split at h
          · next h204 =>
            cases h
            exact ⟨start, lines, fields, code, reason, rfl, hfl, hsl, rfl, hfinal, hte,
              .inl ⟨h204, rfl⟩⟩
          · next hn204 =>
            cases hcl : Fields.values fields (ascii "content-length") with
            | nil => rw [hcl] at h; cases h
            | cons value values =>
              cases values with
              | cons _ _ => rw [hcl] at h; cases h
              | nil =>
                rw [hcl] at h
                obtain ⟨k, hk, e⟩ := Option.map_eq_some_iff.1 h
                cases e
                obtain ⟨hcv, rfl⟩ := toNat?_iff.1 hk
                exact ⟨start, lines, fields, code, reason, rfl, hfl, hsl, rfl, hfinal, hte,
                  .inr ⟨hn204, value, hcl, hcv, rfl⟩⟩
  · rintro ⟨start, lines, fields, code, reason, rfl, hfl, hsl, rfl, hfinal, hte, hcase⟩
    have hst : readStatusLine start = some (decimal code) :=
      readStatusLine_iff.2 ⟨code, reason, hsl, rfl⟩
    unfold readResponseHead
    rw [readLines_iff.2 ⟨lines, rfl, readStatusLine_plain hst, hfl⟩]
    simp only [hst]
    rw [ite_eq_right (not_or.2 ⟨hfinal, by simp [hte]⟩)]
    rcases hcase with ⟨h204, rfl⟩ | ⟨hn204, value, hcl, hcv, rfl⟩
    · rw [ite_eq_left h204]
    · rw [ite_eq_right hn204, hcl]
      simp only [toNat?_iff.2 ⟨hcv, rfl⟩, Option.map_some]

/-- A response is read exactly where the bytes start with a response of RFC 9112 that the
specification understands, in answer to a request with the method `method`. It is the response that
the tree of those bytes stands for, and `rest` is what follows them. The request is not a `CONNECT`
request: Wandler refuses those, so no response to one is ever read. -/
theorem parseResponse_done {method bs rest : Bytes} {v : Response}
    (notConnect : method ≠ ascii "CONNECT") :
    parseResponse method bs = .done v rest ↔
      ∃ (message : Bytes) (tree : Rfc9112.Response),
        bs = message ++ rest ∧ IsResponse method message tree ∧ Understood method tree ∧
          tree.toResponse = v := by
  constructor
  · intro h
    unfold parseResponse at h
    cases hp : parse none (readResponseHead method) bs with
    | more => rw [hp] at h; cases h
    | bad => rw [hp] at h; cases h
    | done a rest' =>
      obtain ⟨v0, body⟩ := a
      rw [hp] at h
      simp only [Parse.done.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨head, hs, -, hf⟩ := parse_done_iff.1 hp
      obtain ⟨start, lines, fields, code, reason, rfl, hfl, hsl, rfl, hfinal, hte, hcase⟩ :=
        readResponseHead_iff.1 hf
      have hnt : ¬ Tunnel method (decimal code) := fun ht => notConnect ht.1
      refine ⟨joinLines start lines ++ crlf2 ++ body,
        ⟨⟨.http11, code, reason⟩, fields, .plain body⟩, ?_, ?_, ⟨rfl, hfinal, hte, ?_⟩, rfl⟩
      · rw [splitHead_eq hs]; simp
      · rw [← section_eq]
        rcases hcase with ⟨hno, hn⟩ | ⟨hbody, value, hcl, hcv, hn⟩
        · have hnb : NoBody method (decimal code) := hno.imp id .inr
          exact IsResponse.mk hsl (isFieldSection_iff.2 ⟨lines, rfl, hfl⟩)
            (.noBody hnb) ((isBody_iff (framing := .none) rfl).2 ⟨rfl, hn⟩)
        · have hnb : ¬ NoBody method (decimal code) := by
            rintro (h | h | h)
            · exact hbody (.inl h)
            · exact hfinal h
            · exact hbody (.inr h)
          exact IsResponse.mk hsl (isFieldSection_iff.2 ⟨lines, rfl, hfl⟩)
            (.length hnb hnt hte hcl hcv)
            ((isBody_iff (framing := .length (decimal value)) rfl).2 ⟨rfl, hn.symm⟩)
      · intro hclose
        cases hclose with
        | coded _ _ hte' => exact hte' hte
        | close hnb _ _ hcl' =>
          rcases hcase with ⟨hno, -⟩ | ⟨-, value, hcl, -, -⟩
          · exact hnb (hno.imp id .inr)
          · rw [hcl] at hcl'; cases hcl'
  · rintro ⟨message, tree, rfl, hresp, hund, rfl⟩
    cases hresp with
    | @mk startLine fieldLines bodyBytes line fields framing body hline hsection hframing hbody =>
      obtain ⟨lines, rfl, hfl⟩ := isFieldSection_iff.1 hsection
      obtain ⟨hv, hfinal, hte, hdelim⟩ := hund
      obtain ⟨version, code, reason⟩ := line
      dsimp only at hv hfinal hte hdelim hframing
      subst hv
      have key : ∃ n, body = .plain bodyBytes ∧ bodyBytes.length = n ∧
          (((method = ascii "HEAD" ∨ decimal code = 204 ∨ decimal code = 304) ∧ n = 0) ∨
            (¬ (method = ascii "HEAD" ∨ decimal code = 204 ∨ decimal code = 304) ∧
              ∃ value, Fields.values fields (ascii "content-length") = [value] ∧
                contentLength value ∧ decimal value = n)) := by
        cases hframing with
        | noBody hnb =>
          obtain ⟨rfl, hn⟩ := (isBody_iff (framing := .none) rfl).1 hbody
          rcases hnb with h | h | h
          · exact ⟨0, rfl, hn, .inl ⟨.inl h, rfl⟩⟩
          · exact absurd h hfinal
          · exact ⟨0, rfl, hn, .inl ⟨.inr h, rfl⟩⟩
        | tunnel _ ht => exact absurd ht.1 notConnect
        | chunked _ _ hte' => exact absurd hte hte'
        | coded _ _ hte' => exact absurd hte hte'
        | @length value hnb hnt _ hcl hcv =>
          obtain ⟨rfl, hn⟩ := (isBody_iff (framing := .length (decimal value)) rfl).1 hbody
          refine ⟨decimal value, rfl, hn, .inr ⟨?_, value, hcl, hcv, rfl⟩⟩
          rintro (h | h)
          · exact hnb (.inl h)
          · exact hnb (.inr (.inr h))
        | close hnb hnt hte' hcl => exact absurd (.close hnb hnt hte' hcl) hdelim
      obtain ⟨n, rfl, rfl, hcase⟩ := key
      have hf : readResponseHead method (joinLines startLine lines) =
          some (⟨decimal code, fields.filter (!·.isFraming), []⟩, bodyBytes.length) :=
        readResponseHead_iff.2 ⟨startLine, lines, fields, code, reason, rfl, hfl, hline, rfl,
          hfinal, hte, hcase⟩
      have hstart : Plain startLine :=
        readStatusLine_plain (readStatusLine_iff.2 ⟨code, reason, hline, rfl⟩)
      have hs : splitHead (startLine ++ crlf ++ lines.flatMap (· ++ crlf) ++ crlf ++ bodyBytes ++
          rest) = some (joinLines startLine lines, bodyBytes ++ rest) := by
        rw [section_eq, List.append_assoc]
        exact splitHead_joinLines hstart hfl.plain _
      unfold parseResponse
      rw [parse_done_iff.2 ⟨_, hs, rfl, hf⟩]
      rfl

/-- What the server writes for a response that a handler may give, in answer to a request with the
method `method`, is by the RFC a response to such a request, and it stands for what a client gets
of the handler's response: for `HEAD`, the response without its body. -/
theorem render_isResponse {method : Bytes} {v : Response} {closing : Bool} (valid : v.Valid)
    (notConnect : method ≠ ascii "CONNECT") :
    ∃ tree : Rfc9112.Response,
      IsResponse method (v.render closing (method = ascii "HEAD")) tree ∧
        Understood method tree ∧ tree.toResponse = v.onWire method := by
  have h := parseResponse_render method closing valid []
  rw [List.append_nil] at h
  obtain ⟨message, tree, e, hresp, hund, htree⟩ := (parseResponse_done notConnect).1 h
  rw [List.append_nil] at e
  exact ⟨tree, e ▸ hresp, hund, htree⟩

end Wandler
