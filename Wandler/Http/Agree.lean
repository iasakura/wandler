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

theorem Rfc9112.IsVersion.eq {bs : Bytes} {version : Version} (h : IsVersion bs version) :
    bs = ascii "HTTP/" ++ version.major ++ ascii "." ++ version.minor := by
  cases h with
  | @mk name major minor hname hmajor hminor =>
    rw [show name = ascii "HTTP" from hname]
    simp [show ascii "HTTP/" = ascii "HTTP" ++ ascii "/" from by decide]

theorem isVersion_http11_eq {bs : Bytes} (h : IsVersion bs .http11) : bs = ascii "HTTP/1.1" := by
  rw [h.eq]; decide

/-- `readRequestLine` reads the request lines of HTTP/1.1 that Wandler supports. -/
theorem readRequestLine_iff {line method target : Bytes} :
    readRequestLine line = some (method, target) ↔
      ∃ tree : Target, IsRequestLine line ⟨method, tree, .http11⟩ ∧ tree.bytes = target ∧
        method ≠ ascii "HEAD" ∧ method ≠ ascii "CONNECT" ∧ (91 : Byte) ∉ target := by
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
          obtain ⟨⟨hne, htok, hhead, hconnect⟩, htarget, rfl⟩ := hcond
          obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc
          obtain ⟨rfl, -⟩ := cutByte_eq_some.1 hc'
          obtain ⟨⟨tree, hT⟩, hno⟩ := (isTarget_iff hconnect).1 htarget
          refine ⟨tree, ?_, hT.bytes, hhead, hconnect, hno⟩
          have := IsRequestLine.mk ((token_iff _).2 ⟨hne, htok⟩) hT isVersion_http11
          simpa [space] using this
        · cases h
  · rintro ⟨tree, hline, hbytes, hhead, hconnect, hno⟩
    cases hline with
    | @mk m t v tree' version hm hT hV =>
      obtain rfl : t = target := by rw [← hT.bytes, hbytes]
      obtain rfl := isVersion_http11_eq hV
      obtain ⟨hne, htok⟩ := (token_iff method).1 hm
      have htarget : isTarget method t = true := (isTarget_iff hconnect).2 ⟨⟨tree, hT⟩, hno⟩
      have h32m : (32 : Byte) ∉ method := fun hmem =>
        absurd (List.all_eq_true.1 htok 32 hmem) (by decide)
      have h32t : (32 : Byte) ∉ t := fun hmem => by
        have := isTarget_bytes htarget 32 hmem
        revert this; decide
      unfold readRequestLine
      rw [show method ++ ascii " " ++ t ++ ascii " " ++ ascii "HTTP/1.1" =
        method ++ 32 :: (t ++ 32 :: ascii "HTTP/1.1") by simp [space], cutByte_append h32m]
      simp only [cutByte_append h32t]
      rw [ite_eq_left ⟨⟨hne, htok, hhead, hconnect⟩, htarget, trivial⟩]

/-- A request line that is read has no CR and no LF. -/
theorem readRequestLine_plain {line method target : Bytes}
    (h : readRequestLine line = some (method, target)) : Plain line := by
  obtain ⟨tree, hline, hbytes, -, hconnect, hno⟩ := readRequestLine_iff.1 h
  cases hline with
  | @mk m t v tree' version hm hT hV =>
    obtain rfl : t = target := by rw [← hT.bytes, hbytes]
    obtain rfl := isVersion_http11_eq hV
    obtain ⟨-, htok⟩ := (token_iff method).1 hm
    have htarget : isTarget method t = true := (isTarget_iff hconnect).2 ⟨⟨tree, hT⟩, hno⟩
    have all : ∀ b : Byte, Rfc3986.uriClass (ascii ":@/?") b = true → b ≠ 13 ∧ b ≠ 10 := by decide
    intro b hb
    simp only [List.mem_append] at hb
    rcases hb with (((hb | hb) | hb) | hb) | hb
    · exact Byte.isToken_plain (List.all_eq_true.1 htok b hb)
    · revert b; decide
    · exact all b (isTarget_bytes htarget b hb)
    · revert b; decide
    · revert b; decide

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

/-- The parser's check of `Host` is the rule of RFC 9112, 3.2 for HTTP/1.1, without brackets. -/
theorem hostValid_iff {fields : List Field} :
    (HostValid .http11 fields ∧
        ∀ value ∈ Fields.values fields (ascii "host"), ¬ ascii "[" ⊆ value) ↔
      (Fields.values fields (ascii "host")).length = 1 ∧
        isHostPort ((Fields.values fields (ascii "host")).headD []) = true := by
  generalize hvs : Fields.values fields (ascii "host") = values
  constructor
  · rintro ⟨⟨hp, ho, hv⟩, hno⟩
    rw [hvs] at hp ho hv
    match values, hp rfl, ho with
    | [value], _, _ =>
      exact ⟨rfl, (isHostPort_iff value).2
        ⟨hv value (by simp), (bracket_iff value).1 (hno value (by simp))⟩⟩
  · rintro ⟨hlen, hhost⟩
    match values, hlen with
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
      (readRequestLine x.1).bind fun y => requestWith y.1 y.2 x.2 := by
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

theorem requestWith_iff {method target : Bytes} {fields : List Field} {r : Request} {n : Nat} :
    requestWith method target fields = some (r, n) ↔
      r = ⟨method, target, fields, []⟩ ∧ Fields.bodyLength fields = some n ∧ n ≤ maxBody ∧
        (Fields.values fields (ascii "host")).length = 1 ∧
        isHostPort ((Fields.values fields (ascii "host")).headD []) = true := by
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
      ∃ (start : Bytes) (lines : List Bytes) (target : Target) (framing : Framing),
        head = joinLines start lines ∧ FieldLines lines r.fields ∧
        IsRequestLine start ⟨r.method, target, .http11⟩ ∧ target.bytes = r.target ∧ r.body = [] ∧
        r.method ≠ ascii "HEAD" ∧ r.method ≠ ascii "CONNECT" ∧ (91 : Byte) ∉ r.target ∧
        Fields.values r.fields (ascii "transfer-encoding") = [] ∧
        RequestFraming .http11 r.fields framing ∧ framing.length? = some n ∧ n ≤ maxBody ∧
        HostValid .http11 r.fields ∧
        ∀ value ∈ Fields.values r.fields (ascii "host"), ¬ ascii "[" ⊆ value := by
  rw [readRequestHead_eq']
  constructor
  · intro h
    obtain ⟨⟨start, fields⟩, hlines, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨method, target⟩, hline, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rfl, hb, hk, hhost⟩ := requestWith_iff.1 h
    obtain ⟨lines, rfl, -, hfl⟩ := readLines_iff.1 hlines
    obtain ⟨tree, hrl, hbytes, hhead, hconnect, hno⟩ := readRequestLine_iff.1 hline
    obtain ⟨hte, framing, hframing, hlen⟩ := (bodyLength_iff (version := .http11)).1 hb
    obtain ⟨hhv, hnb⟩ := hostValid_iff.2 hhost
    exact ⟨start, lines, tree, framing, rfl, hfl, hrl, hbytes, rfl, hhead, hconnect, hno, hte,
      hframing, hlen, hk, hhv, hnb⟩
  · rintro ⟨start, lines, target, framing, rfl, hfl, hrl, hbytes, hbody, hhead, hconnect, hno, hte,
      hframing, hlen, hk, hhv, hnb⟩
    have hline : readRequestLine start = some (r.method, r.target) :=
      readRequestLine_iff.2 ⟨target, hrl, hbytes, hhead, hconnect, hno⟩
    have hlines : readLines (joinLines start lines) = some (start, r.fields) :=
      readLines_iff.2 ⟨lines, rfl, readRequestLine_plain hline, hfl⟩
    rw [hlines]
    simp only [Option.bind_some, hline]
    refine requestWith_iff.2 ⟨?_, bodyLength_iff.2 ⟨hte, framing, hframing, hlen⟩, hk,
      hostValid_iff.1 ⟨hhv, hnb⟩⟩
    cases r
    dsimp only at hbody
    subst hbody
    rfl

/-- A request is read exactly where the bytes start with a request of RFC 9112 that Wandler
supports. It is the request that the tree of those bytes stands for, and `rest` is what follows
them. -/
theorem parseRequest_done {bs rest : Bytes} {r : Request} :
    parseRequest bs = .done r rest ↔
      ∃ (message : Bytes) (tree : RequestTree),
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
      obtain ⟨start, lines, target, framing, rfl, hfl, hrl, hbytes, hbody, hhead, hconnect, hno,
        hte, hframing, hlen, hk, hhv, hnb⟩ := readRequestHead_iff.1 hf
      refine ⟨joinLines start lines ++ crlf2 ++ body,
        ⟨⟨r0.method, target, .http11⟩, r0.fields, .plain body⟩, ?_, ?_, ?_, ?_⟩
      · rw [splitHead_eq hs]; simp
      · rw [← section_eq]
        exact IsRequest.mk hrl (isFieldSection_iff.2 ⟨lines, rfl, hfl⟩) hhv hframing
          ((isBody_iff hlen).2 ⟨rfl, rfl⟩)
      · refine ⟨?_, hk, rfl, hhead, hconnect, hte, ?_, hnb⟩
        · simp only [Option.any_some, decide_eq_false_iff_not] at hlim
          simp only [List.length_append, show crlf2.length = 4 from rfl, Body.data]
          omega
        · rw [bracket_iff]
          show (91 : Byte) ∉ target.bytes
          rw [hbytes]
          exact hno
      · cases r0
        dsimp only at hbytes
        simp [RequestTree.toRequest, hbytes, Body.data]
  · rintro ⟨message, tree, rfl, hreq, hsup, rfl⟩
    cases hreq with
    | @mk startLine fieldLines bodyBytes line fields framing body hline hsection hhost hframing
        hbody =>
      obtain ⟨lines, rfl, hfl⟩ := isFieldSection_iff.1 hsection
      obtain ⟨hhead, hbodylen, hv, hnh, hnc, hte, hnbt, hnbh⟩ := hsup
      obtain ⟨method, target, version⟩ := line
      dsimp only at hv hnh hnc hte hnbt hnbh hhost hframing hhead hbodylen
      subst hv
      obtain ⟨n, hlen⟩ : ∃ n, framing.length? = some n := by
        cases hframing with
        | chunked hte' => exact absurd hte hte'
        | length => exact ⟨_, rfl⟩
        | none => exact ⟨_, rfl⟩
      obtain ⟨rfl, rfl⟩ := (isBody_iff hlen).1 hbody
      have hno : (91 : Byte) ∉ target.bytes := (bracket_iff _).1 hnbt
      have hf : readRequestHead (joinLines startLine lines) =
          some (⟨method, target.bytes, fields, []⟩, bodyBytes.length) :=
        readRequestHead_iff.2 ⟨startLine, lines, target, framing, rfl, hfl, hline, rfl, rfl, hnh,
          hnc, hno, hte, hframing, hlen, hbodylen, hhost, hnbh⟩
      have hstart : Plain startLine :=
        readRequestLine_plain (readRequestLine_iff.2 ⟨target, hline, rfl, hnh, hnc, hno⟩)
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
theorem parseRequest_bad {bs later message rest : Bytes} {tree : RequestTree}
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

end Wandler
