/-
The parsers read exactly the messages of RFC 9112 that Wandler supports.

`parseRequest` and `parseResponse` (`Wandler/Http/Message.lean`) are what the specification of a
server uses to read requests and responses off the bytes received and sent (`httpOf`). These
theorems say what they read, in terms of the relations of `Wandler/Http/Rfc9112.lean`:

* `parseRequest_done`: a request is read exactly where the bytes start with a request of the RFC
  that Wandler supports, and it is the request that the tree of those bytes stands for.
* `parseRequest_bad`: bytes that are refused do not start with a supported request, whatever
  follows them.
* `parseRequest_why`: if a limit is the reason, a larger one would be needed, and if none is, no
  limits would do.
* `parseResponse_done`: the same for responses, with `Understood`.
* `render_isResponse`: what the server writes for a response is that response, by the RFC.

So the functions need no review: the relations do, with `Supported` and `Understood`
(`Wandler/Http/Supported.lean`).
-/
module

public import Wandler.Http.ChunkAgree
public import Wandler.Http.Larger
public import Wandler.Http.TargetAgree

@[expose] public section

set_option maxRecDepth 100000

namespace Wandler

open Rule Rfc5234 Rfc9110 Rfc9112

/-! ## Request lines -/

theorem Rfc9112.IsTarget.bytes {method target : Bytes} {tree : Target}
    (h : IsTarget method target tree) : tree.bytes = target := by
  cases h with
  | absolute _ hu =>
    have colon : ascii "://" = ascii ":" ++ ascii "//" := by decide
    cases hu with
    | noQuery _ hh => cases hh <;> simp [Target.bytes, withQuery, colon]
    | query _ hh _ => cases hh <;> simp [Target.bytes, withQuery, colon]
  | _ => rfl

theorem Rfc9112.IsRequestLine.target {line method : Bytes} {target : Target} {version : Version}
    (h : IsRequestLine line ⟨method, target, version⟩) : IsTarget method target.bytes target := by
  cases h with
  | mk _ hT _ => rw [hT.bytes]; exact hT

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
        method ≠ ascii "CONNECT" := by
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
          obtain ⟨tree, hT⟩ := (isTarget_iff hconnect).1 htarget
          rcases hversion with rfl | rfl
          · refine ⟨tree, .http11, ?_, hT.bytes, by decide, .inl rfl, hconnect⟩
            have := IsRequestLine.mk ((token_iff _).2 ⟨hne, htok⟩) hT isVersion_http11
            simpa [space] using this
          · refine ⟨tree, .http10, ?_, hT.bytes, by decide, .inr rfl, hconnect⟩
            have := IsRequestLine.mk ((token_iff _).2 ⟨hne, htok⟩) hT isVersion_http10
            simpa [space] using this
        · cases h
  · rintro ⟨tree, version, hline, hbytes, hproto, hversion, hconnect⟩
    cases hline with
    | @mk m t v tree' version' hm hT hV =>
      obtain rfl : t = target := by rw [← hT.bytes, hbytes]
      obtain rfl : v = proto := by rw [hV.eq, hproto]
      obtain ⟨hne, htok⟩ := (token_iff method).1 hm
      have htarget : isTarget method t = true := (isTarget_iff hconnect).2 ⟨tree, hT⟩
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
  obtain ⟨tree, version, hline, hbytes, hproto, hversion, hconnect⟩ := readRequestLine_iff.1 h
  cases hline with
  | @mk m t v tree' version' hm hT hV =>
    obtain rfl : t = target := by rw [← hT.bytes, hbytes]
    obtain rfl : v = proto := by rw [hV.eq, hproto]
    obtain ⟨-, htok⟩ := (token_iff method).1 hm
    have htarget : isTarget method t = true := (isTarget_iff hconnect).2 ⟨tree, hT⟩
    have all : ∀ b : Byte, Rfc3986.uriClass (ascii ":@/?[]") b = true → b ≠ 13 ∧ b ≠ 10 := by decide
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

/-- The parser's check of `Host` is the rule of RFC 9112, 3.2: in HTTP/1.0 a request need not have
the field. -/
theorem hostValid_iff {version : Version} (hversion : version = .http11 ∨ version = .http10)
    {fields : List Field} :
    HostValid version fields ↔
      hostOk version.bytes (Fields.values fields (ascii "host")) = true := by
  have h11 : version = .http11 → version.bytes ≠ ascii "HTTP/1.0" := by rintro rfl; decide
  have h10 : version = .http10 → version.bytes = ascii "HTTP/1.0" := by rintro rfl; decide
  generalize hvs : Fields.values fields (ascii "host") = values
  unfold hostOk
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, ho, hv⟩
    rw [hvs] at hp ho hv
    match values, ho with
    | [], _ =>
      refine ⟨⟨by simp, by decide⟩, fun _ => ?_⟩
      rcases hversion with h | h
      · exact absurd rfl (hp h)
      · exact h10 h
    | [value], _ =>
      exact ⟨⟨by simp, (isHostPort_iff value).2 (hv value (by simp))⟩, by simp⟩
  · rintro ⟨⟨hlen, hhost⟩, hzero⟩
    match values, hlen with
    | [], _ =>
      exact ⟨fun h => absurd (hzero rfl) (h11 h), by simp [hvs], by simp [hvs]⟩
    | [value], _ =>
      refine ⟨fun _ => by simp [hvs], by simp [hvs], ?_⟩
      rw [hvs]; intro v hv'; rw [List.mem_singleton.1 hv']; exact (isHostPort_iff value).1 hhost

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

/-- What `parse` finds: a head before the first empty line, and after it a body that is delimited
as the head says. -/
theorem parse_done_iff {α β : Type} {limit : Option Nat} {f : Bytes → Option (α × β)}
    {g : β → Bytes → Parse Bytes} {bs rest body : Bytes} {a : α} :
    parse limit f g bs = .done (a, body) rest ↔
      ∃ head after kind, splitHead bs = some (head, after) ∧
        limit.any (· < head.length + 4) = false ∧ f head = some (a, kind) ∧
        g kind after = .done body rest := by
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
        · next a' kind hf =>
          cases hg : g kind r with
          | more => rw [hg] at h; cases h
          | bad => rw [hg] at h; cases h
          | done body' rest' =>
            rw [hg] at h
            cases h
            exact ⟨head, r, kind, hs, by simpa using hlim, hf, hg⟩
  · rintro ⟨head, after, kind, hs, hlim, hf, hg⟩
    unfold parse
    rw [hs]
    simp [hlim, hf, hg]

theorem readLength_iff {n : Nat} {bs body rest : Bytes} :
    readLength n bs = .done body rest ↔ bs = body ++ rest ∧ body.length = n := by
  unfold readLength
  constructor
  · intro h
    split at h
    · next hn =>
      cases h
      exact ⟨(List.take_append_drop n bs).symm, by rw [List.length_take]; omega⟩
    · cases h
  · rintro ⟨rfl, rfl⟩
    simp

/-- The first empty line is the earliest. -/
theorem splitHead_first {h r h0 r0 : Bytes} (e : splitHead (h ++ crlf2 ++ r) = some (h0, r0)) :
    h0.length ≤ h.length := by
  induction h generalizing h0 with
  | nil =>
    rw [List.nil_append, splitHead_crlf2] at e
    cases e
    simp
  | cons b h ih =>
    rw [List.cons_append, List.cons_append, splitHead] at e
    split at e
    · cases e; simp
    · obtain ⟨⟨h', r'⟩, e', e⟩ := Option.map_eq_some_iff.1 e
      cases e
      have := ih e'
      simp only [List.length_cons]
      omega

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
    {kind : BodyKind} :
    requestWith method target proto fields = some (r, kind) ↔
      resolveTarget method target fields = some (r.target, r.fields) ∧
        r = ⟨method, r.target, r.fields, [], proto⟩ ∧ Fields.bodyKind fields = some kind ∧
        kind.ok proto = true ∧ hostOk proto (Fields.values fields (ascii "host")) = true := by
  unfold requestWith
  cases Fields.bodyKind fields with
  | none => simp
  | some k =>
    have hok : k.ok proto = true ↔ (k = .chunked → proto = ascii "HTTP/1.1") := by
      cases k <;> simp [BodyKind.ok]
    dsimp only
    constructor
    · intro h
      split at h
      · next hh =>
        obtain ⟨⟨path, out⟩, hresolve, h⟩ := Option.map_eq_some_iff.1 h
        cases h
        exact ⟨hresolve, rfl, rfl, hok.2 hh.2, hh.1⟩
      · cases h
    · rintro ⟨hresolve, hr, hk, hv, hh⟩
      cases hk
      rw [ite_eq_left ⟨hh, hok.1 hv⟩, hresolve, Option.map_some, ← hr]

/-- What the parser makes of the framing of a request: a length, or the chunked coding. -/
def KindOf (framing : Framing) : BodyKind → Prop
  | .length n => framing.length? = some n
  | .chunked => framing = .chunked

/-- The transfer codings that the parser reads: none, or `chunked` alone, without a
`Content-Length`. This is `Supported.coding`. -/
def Coded (fields : List Field) : Prop :=
  Fields.values fields (ascii "transfer-encoding") = [] ∨
    ((∃ value, Fields.values fields (ascii "transfer-encoding") = [value] ∧
        Bytes.toLower value = ascii "chunked") ∧
      Fields.values fields (ascii "content-length") = [])

/-- The one coding `chunked` is a list of transfer codings whose last is `chunked`. -/
theorem finalChunked {fields : List Field} {value : Bytes}
    (hte : Fields.values fields (ascii "transfer-encoding") = [value])
    (hvalue : Bytes.toLower value = ascii "chunked") : FinalChunked fields := by
  have letters : ∀ b : Byte, Byte.toLower b ∈ ascii "chunked" → Byte.isToken b = true := by decide
  have htoken : token value := by
    refine (token_iff value).2 ⟨?_, List.all_eq_true.2 fun b hb => letters b ?_⟩
    · rintro rfl; revert hvalue; decide
    · rw [← hvalue]; exact List.mem_map.2 ⟨b, hb, rfl⟩
  have hcoding : transferCoding value := ⟨value, [], by simp, htoken, many_nil _⟩
  refine ⟨[value], value, ?_, rfl, ?_⟩
  · unfold TransferCodings
    rw [hte, show combined [value] = value ++ [] by simp [combined]]
    exact .element hcoding .nil
  · show Bytes.toLower value = Bytes.toLower (ascii "chunked")
    rw [hvalue]; decide

theorem framing_chunked {version : Version} {fields : List Field}
    (h : RequestFraming version fields .chunked) :
    Fields.values fields (ascii "transfer-encoding") ≠ [] ∧ version ≠ .http10 := by
  cases h with
  | chunked hte hv _ => exact ⟨hte, hv⟩

/-- `Fields.bodyKind` reads the framing that the rules of RFC 9112, 6.3 give a request, for the
transfer codings that Wandler supports. -/
theorem bodyKind_iff {version : Version} (hversion : version = .http11 ∨ version = .http10)
    {fields : List Field} {kind : BodyKind} :
    (Fields.bodyKind fields = some kind ∧ kind.ok version.bytes = true) ↔
      Coded fields ∧ ∃ framing, RequestFraming version fields framing ∧ KindOf framing kind := by
  have h10 : version = .http10 → version.bytes ≠ ascii "HTTP/1.1" := by rintro rfl; decide
  have h11 : version = .http11 → version.bytes = ascii "HTTP/1.1" := by rintro rfl; decide
  constructor
  · rintro ⟨hkind, hok⟩
    unfold Fields.bodyKind at hkind
    cases hte : Fields.values fields (ascii "transfer-encoding") with
    | nil =>
      rw [hte] at hkind
      obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 hkind
      obtain ⟨-, framing, hframing, hlen⟩ := (bodyLength_iff (version := version)).1 hn
      exact ⟨.inl hte, framing, hframing, hlen⟩
    | cons value values =>
      cases values with
      | cons _ _ => rw [hte] at hkind; cases hkind
      | nil =>
        rw [hte] at hkind
        simp only at hkind
        split at hkind
        · next hc =>
          cases hkind
          have hv : version = .http11 := by
            rcases hversion with h | h
            · exact h
            · exact absurd (by simpa [BodyKind.ok] using hok) (h10 h)
          exact ⟨.inr ⟨⟨value, hte, hc.1⟩, hc.2⟩, .chunked,
            .chunked (by simp [hte]) (by rw [hv]; decide) (finalChunked hte hc.1), rfl⟩
        · cases hkind
  · rintro ⟨hcoded, framing, hframing, hkind⟩
    rcases hcoded with hte | ⟨⟨value, hte, hvalue⟩, hcl⟩
    · cases kind with
      | length n =>
        refine ⟨?_, rfl⟩
        rw [Fields.bodyKind, hte]
        simp only
        rw [bodyLength_iff.2 ⟨hte, framing, hframing, hkind⟩]
        rfl
      | chunked =>
        cases hkind
        exact absurd hte (framing_chunked hframing).1
    · have hne : Fields.values fields (ascii "transfer-encoding") ≠ [] := by simp [hte]
      have hchunked : framing = .chunked := by
        cases hframing with
        | chunked _ _ _ => rfl
        | length h _ _ => exact absurd h hne
        | none h _ => exact absurd h hne
      subst hchunked
      cases kind with
      | length n => cases hkind
      | chunked =>
        have hv : version = .http11 := by
          rcases hversion with h | h
          · exact h
          · exact absurd h (framing_chunked hframing).2
        refine ⟨?_, by simp [BodyKind.ok, h11 hv]⟩
        rw [Fields.bodyKind, hte]
        simp [hvalue, hcl]

/-- The head of a request that Wandler supports: its lines, by the rules of the RFC. -/
theorem readRequestHead_iff {head : Bytes} {r : Request} {kind : BodyKind} :
    readRequestHead head = some (r, kind) ↔
      ∃ (start : Bytes) (lines : List Bytes) (fields : List Field) (target : Target)
        (version : Version) (framing : Framing),
        head = joinLines start lines ∧ FieldLines lines fields ∧
        IsRequestLine start ⟨r.method, target, version⟩ ∧
        ((∀ scheme authority path query, target = .absolute scheme authority path query →
            IsHttpUri scheme authority) ∧
          target.forHandler r.method = r.target ∧ target.fieldsForHandler fields = r.fields) ∧
        version.bytes = r.proto ∧ (version = .http11 ∨ version = .http10) ∧ r.body = [] ∧
        r.method ≠ ascii "CONNECT" ∧
        Coded fields ∧ RequestFraming version fields framing ∧ KindOf framing kind ∧
        HostValid version fields := by
  rw [readRequestHead_eq']
  constructor
  · intro h
    obtain ⟨⟨start, fields⟩, hlines, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨method, target, proto⟩, hline, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hresolve, hr, hb, hk, hhost⟩ := requestWith_iff.1 h
    obtain ⟨rfl, rfl, hbody⟩ : method = r.method ∧ proto = r.proto ∧ r.body = [] := by
      rw [hr]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨lines, rfl, -, hfl⟩ := readLines_iff.1 hlines
    obtain ⟨tree, version, hrl, hbytes, hproto, hversion, hconnect⟩ :=
      readRequestLine_iff.1 hline
    subst hbytes
    rw [← hproto] at hk hhost
    obtain ⟨hcoded, framing, hframing, hkind⟩ := (bodyKind_iff hversion).1 ⟨hb, hk⟩
    exact ⟨start, lines, fields, tree, version, framing, rfl, hfl, hrl,
      (resolveTarget_iff hconnect hrl.target).1 hresolve, hproto, hversion, hbody,
      hconnect, hcoded, hframing, hkind, (hostValid_iff hversion).2 hhost⟩
  · rintro ⟨start, lines, fields, target, version, framing, rfl, hfl, hrl, hresolve, hproto,
      hversion, hbody, hconnect, hcoded, hframing, hkind, hhv⟩
    have hline : readRequestLine start = some (r.method, target.bytes, r.proto) :=
      readRequestLine_iff.2 ⟨target, version, hrl, rfl, hproto, hversion, hconnect⟩
    have hlines : readLines (joinLines start lines) = some (start, fields) :=
      readLines_iff.2 ⟨lines, rfl, readRequestLine_plain hline, hfl⟩
    rw [hlines]
    simp only [Option.bind_some, hline]
    obtain ⟨hb, hk⟩ := (bodyKind_iff hversion).2 ⟨hcoded, framing, hframing, hkind⟩
    refine requestWith_iff.2 ⟨(resolveTarget_iff hconnect hrl.target).2 hresolve, ?_, hb,
      hproto ▸ hk, hproto ▸ (hostValid_iff hversion).1 hhv⟩
    cases r
    dsimp only at hbody
    subst hbody
    rfl

/-- The first empty line leaves the most bytes: `body` is what follows it, and `body'` is what
follows any other. -/
theorem body_longest {head body head' body' : Bytes}
    (first : splitHead (head ++ crlf2 ++ body) = some (head, body))
    (e : head ++ crlf2 ++ body = head' ++ crlf2 ++ body') : body'.length ≤ body.length := by
  have hlen := congrArg List.length e
  rw [e] at first
  have := splitHead_first first
  simp only [List.length_append] at hlen
  omega

/-- A request is read exactly where the bytes start with a request of RFC 9112 that a server with
these limits supports. It is the request that the tree of those bytes stands for, and `rest` is what
follows them. -/
theorem parseRequest_done {limits : Limits} {bs rest : Bytes} {r : Request} :
    parseRequest limits bs = .done r rest ↔
      ∃ (message : Bytes) (tree : Rfc9112.Request),
        bs = message ++ rest ∧ IsRequest message tree ∧ Supported limits message tree ∧
          tree.toRequest = r := by
  constructor
  · intro h
    unfold parseRequest at h
    cases hp : parse (some limits.head) readRequestHead (readBody limits) bs with
    | more => rw [hp] at h; cases h
    | bad => rw [hp] at h; cases h
    | done a rest' =>
      obtain ⟨r0, body⟩ := a
      rw [hp] at h
      simp only [Parse.done.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨head, after, kind, hs, hlim, hf, hg⟩ := parse_done_iff.1 hp
      obtain ⟨start, lines, fields, target, version, framing, rfl, hfl, hrl,
        ⟨hserved, htarget, hfields⟩, hproto, hversion, hbody, hconnect, hcoded, hframing, hkind,
        hhv⟩ := readRequestHead_iff.1 hf
      simp only [Option.any_some, decide_eq_false_iff_not] at hlim
      have hbs := splitHead_eq hs
      have hstart : Plain start := readRequestLine_plain
        (readRequestLine_iff.2 ⟨target, version, hrl, rfl, rfl, hversion, hconnect⟩)
      -- the bytes after any empty line are at most those after the first
      have hlongest : ∀ body head' body' : Bytes,
          joinLines start lines ++ crlf2 ++ body = head' ++ crlf2 ++ body' →
            body'.length ≤ body.length := fun body _ _ => body_longest
        (splitHead_joinLines hstart hfl.plain body)
      have hreq : ∀ tree : Body,
          Rfc9112.Request.toRequest ⟨⟨r0.method, target, version⟩, fields, tree⟩ =
            { r0 with body := tree.data } := by
        intro tree
        rw [Rfc9112.Request.toRequest, htarget, hfields, hproto]
      cases kind with
      | length n =>
        simp only [readBody] at hg
        split at hg
        · cases hg
        next hshort =>
        obtain ⟨rfl, rfl⟩ := readLength_iff.1 hg
        refine ⟨joinLines start lines ++ crlf2 ++ body,
          ⟨⟨r0.method, target, version⟩, fields, .plain body⟩, by rw [hbs]; simp, ?_,
          ⟨⟨_, _, rfl, by omega⟩, Nat.le_of_not_lt hshort, hversion, hconnect, hserved, hcoded, ?_⟩,
          hreq _⟩
        · rw [← section_eq]
          exact IsRequest.mk hrl (isFieldSection_iff.2 ⟨lines, rfl, hfl⟩) hhv hframing
            ((isBody_iff hkind).2 ⟨rfl, rfl⟩)
        · exact fun head' body' e =>
            Nat.le_trans (hlongest body head' body' e) (by simp [Body.data])
      | chunked =>
        obtain ⟨bytes, tree, rfl, hchunked, rfl, hsize, hover⟩ := readChunks_iff.1 hg
        cases hkind
        refine ⟨joinLines start lines ++ crlf2 ++ bytes,
          ⟨⟨r0.method, target, version⟩, fields, tree⟩, by rw [hbs]; simp,
          ?_, ⟨⟨_, _, rfl, by omega⟩, hsize, hversion, hconnect, hserved, hcoded, ?_⟩,
          hreq _⟩
        · rw [← section_eq]
          exact IsRequest.mk hrl (isFieldSection_iff.2 ⟨lines, rfl, hfl⟩) hhv hframing
            (.chunked hchunked)
        · exact fun head' body' e => Nat.le_trans (hlongest bytes head' body' e) hover
  · rintro ⟨message, tree, rfl, hreq, hsup, rfl⟩
    cases hreq with
    | @mk startLine fieldLines bodyBytes line fields framing body hline hsection hhost hframing
        hbody =>
      obtain ⟨lines, rfl, hfl⟩ := isFieldSection_iff.1 hsection
      obtain ⟨⟨head', rest', hsplit, hheadlen⟩, hbodylen, hv, hnc, hserved, hcoded, hover⟩ :=
        hsup
      obtain ⟨method, target, version⟩ := line
      dsimp only at hv hnc hcoded hover hhost hframing hbodylen
      -- what the parser makes of the framing, and what it reads of the body
      have key : ∃ kind, KindOf framing kind ∧
          readBody limits kind (bodyBytes ++ rest) = .done body.data rest := by
        cases hbody with
        | none =>
          exact ⟨.length 0, rfl, (ite_eq_right (by omega)).trans (readLength_iff.2 ⟨rfl, rfl⟩)⟩
        | length =>
          exact ⟨.length bodyBytes.length, rfl,
            (ite_eq_right (Nat.not_lt.2 hbodylen)).trans (readLength_iff.2 ⟨rfl, rfl⟩)⟩
        | chunked hchunked =>
          exact ⟨.chunked, rfl, readChunks_iff.2 ⟨bodyBytes, _, rfl, hchunked, rfl, hbodylen,
            hover (joinLines startLine lines) bodyBytes (by rw [section_eq])⟩⟩
        | close => cases hframing
      obtain ⟨kind, hkind, hread⟩ := key
      have hf : readRequestHead (joinLines startLine lines) =
          some (⟨method, target.forHandler method, target.fieldsForHandler fields, [],
            version.bytes⟩, kind) :=
        readRequestHead_iff.2 ⟨startLine, lines, fields, target, version, framing, rfl, hfl, hline,
          ⟨hserved, rfl, rfl⟩, rfl, hv, rfl, hnc, hcoded, hframing, hkind, hhost⟩
      have hstart : Plain startLine :=
        readRequestLine_plain
          (readRequestLine_iff.2 ⟨target, version, hline, rfl, rfl, hv, hnc⟩)
      have hs : splitHead (startLine ++ crlf ++ lines.flatMap (· ++ crlf) ++ crlf ++ bodyBytes ++
          rest) = some (joinLines startLine lines, bodyBytes ++ rest) := by
        rw [section_eq, List.append_assoc]
        exact splitHead_joinLines hstart hfl.plain _
      have hlim : (some limits.head).any (· < (joinLines startLine lines).length + 4) = false := by
        have hs' := hs
        rw [hsplit, List.append_assoc] at hs'
        have := splitHead_first hs'
        simp only [Option.any_some, decide_eq_false_iff_not]
        omega
      unfold parseRequest
      rw [parse_done_iff.2 ⟨_, _, kind, hs, hlim, hf, hread⟩]
      rfl

/-- The reason for a refusal is right. If it is `.malformed`, then the bytes do not start with a
request that a server with any limits supports, whatever follows them. If it is a limit, then only
servers with a larger one support a request that starts there. -/
theorem parseRequest_why {limits larger : Limits} {bs later message rest : Bytes}
    {tree : Rfc9112.Request} {why : Refusal}
    (refused : parseRequest limits bs = .bad why) (split : bs ++ later = message ++ rest)
    (isRequest : IsRequest message tree) (supported : Supported larger message tree) :
    why.LiftedBy limits larger := by
  refine Classical.byContradiction fun notLifted => ?_
  have done : parseRequest larger (bs ++ later) = .done tree.toRequest rest :=
    parseRequest_done.2 ⟨message, tree, split, isRequest, supported, rfl⟩
  obtain ⟨why', bad⟩ := parseRequest_refused refused notLifted
  rw [parseRequest_stable.bad later bad] at done
  cases done

/-- Bytes that are refused do not start with a request that a server with these limits supports,
whatever follows them. -/
theorem parseRequest_bad {limits : Limits} {bs later message rest : Bytes} {tree : Rfc9112.Request}
    {why : Refusal} (refused : parseRequest limits bs = .bad why)
    (split : bs ++ later = message ++ rest) (isRequest : IsRequest message tree) :
    ¬ Supported limits message tree := by
  intro supported
  have lifted := parseRequest_why refused split isRequest supported
  cases why <;> simp [Refusal.LiftedBy] at lifted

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

/-- How the body of a response with the status `status` and these fields is delimited, for the
responses that the specification understands. In answer to `HEAD`, and with the status 204 or 304,
there is no body; otherwise one `Content-Length` gives its length, or it is chunked. -/
def BodyOf (question : Question) (status : Nat) (fields : List Field) (kind : BodyKind) : Prop :=
  (NoBody question.method status ∧ Fields.values fields (ascii "transfer-encoding") = [] ∧
      kind = .length 0) ∨
    (¬ NoBody question.method status ∧ Fields.values fields (ascii "transfer-encoding") = [] ∧
      ∃ value, Fields.values fields (ascii "content-length") = [value] ∧ contentLength value ∧
        kind = .length (decimal value)) ∨
    (¬ NoBody question.method status ∧
      (∃ value, Fields.values fields (ascii "transfer-encoding") = [value] ∧
        Bytes.toLower value = ascii "chunked") ∧
      Fields.values fields (ascii "content-length") = [] ∧
      question.version = ascii "HTTP/1.1" ∧ kind = .chunked)

theorem noBody_final {method : Bytes} {status : Nat} (final : ¬ (100 ≤ status ∧ status ≤ 199)) :
    NoBody method status ↔ method = ascii "HEAD" ∨ status = 204 ∨ status = 304 := by
  unfold NoBody
  constructor
  · rintro (h | h | h)
    · exact .inl h
    · exact absurd h final
    · exact .inr h
  · rintro (h | h)
    · exact .inl h
    · exact .inr (.inr h)

/-- The head of a response that the specification understands: its lines, by the rules of the
RFC, and how its body is delimited. -/
theorem readResponseHead_iff {question : Question} {head : Bytes} {v : Response}
    {kind : BodyKind} :
    readResponseHead question head = some (v, kind) ↔
      ∃ (start : Bytes) (lines : List Bytes) (fields : List Field) (code reason : Bytes),
        head = joinLines start lines ∧ FieldLines lines fields ∧
        IsStatusLine start ⟨.http11, code, reason⟩ ∧
        v = ⟨decimal code, fields.filter (!·.isReserved), []⟩ ∧
        ¬ (100 ≤ decimal code ∧ decimal code ≤ 199) ∧
        BodyOf question (decimal code) fields kind := by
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
        dsimp only at h
        obtain ⟨code, reason, hsl, rfl⟩ := readStatusLine_iff.1 hst
        split at h
        · cases h
        next hfinal =>
        suffices key : v = ⟨decimal code, fields.filter (!·.isReserved), []⟩ ∧
            BodyOf question (decimal code) fields kind from
          ⟨start, lines, fields, code, reason, rfl, hfl, hsl, key.1, hfinal, key.2⟩
        split at h
        · next hno =>
          split at h
          · next hte =>
            cases h
            exact ⟨rfl, .inl ⟨(noBody_final hfinal).2 hno, hte, rfl⟩⟩
          · cases h
        next hbody =>
        have hbody := mt (noBody_final hfinal).1 hbody
        split at h
        · next value hte hcl =>
          obtain ⟨k, hk, e⟩ := Option.map_eq_some_iff.1 h
          cases e
          obtain ⟨hcv, rfl⟩ := toNat?_iff.1 hk
          exact ⟨rfl, .inr (.inl ⟨hbody, hte, value, hcl, hcv, rfl⟩)⟩
        · next coding hte hcl =>
          split at h
          · next hc =>
            cases h
            exact ⟨rfl, .inr (.inr ⟨hbody, ⟨coding, hte, hc.1⟩, hcl, hc.2, rfl⟩)⟩
          · cases h
        · cases h
  · rintro ⟨start, lines, fields, code, reason, rfl, hfl, hsl, rfl, hfinal, hkind⟩
    have hst : readStatusLine start = some (decimal code) :=
      readStatusLine_iff.2 ⟨code, reason, hsl, rfl⟩
    unfold readResponseHead
    rw [readLines_iff.2 ⟨lines, rfl, readStatusLine_plain hst, hfl⟩]
    simp only [hst]
    rw [ite_eq_right hfinal]
    rcases hkind with ⟨hno, hte, rfl⟩ | ⟨hbody, hte, value, hcl, hcv, rfl⟩ |
      ⟨hbody, ⟨value, hte, hlow⟩, hcl, hversion, rfl⟩
    · rw [ite_eq_left ((noBody_final hfinal).1 hno), ite_eq_left hte]
    · rw [ite_eq_right (mt (noBody_final hfinal).2 hbody), hte, hcl]
      simp only [toNat?_iff.2 ⟨hcv, rfl⟩, Option.map_some]
    · rw [ite_eq_right (mt (noBody_final hfinal).2 hbody), hte, hcl]
      dsimp only
      rw [ite_eq_left ⟨hlow, hversion⟩]

/-- The body of a response that is read is a whole body, as the rules of RFC 9112, 6.3 delimit
it. -/
theorem readResponseBody_framing {question : Question} {status : Nat} {fields : List Field}
    {kind : BodyKind} (notConnect : question.method ≠ ascii "CONNECT")
    (hkind : BodyOf question status fields kind) {bs data rest : Bytes}
    (h : readResponseBody kind bs = .done data rest) :
    ∃ (framing : Framing) (bytes : Bytes) (body : Body), bs = bytes ++ rest ∧
      ResponseFraming question.method .http11 status fields framing ∧ IsBody framing bytes body ∧
      body.data = data ∧
      (∀ chunks last trailers, body = .chunked chunks last trailers →
        (∀ chunk ∈ chunks, chunk.ext = []) ∧ last.ext = [] ∧ trailers = []) := by
  have hnt : ¬ Tunnel question.method status := fun ht => notConnect ht.1
  rcases hkind with ⟨hno, hte, rfl⟩ | ⟨hbody, hte, value, hcl, hcv, rfl⟩ |
    ⟨hbody, ⟨value, hte, hlow⟩, hcl, hversion, rfl⟩
  · obtain ⟨rfl, hn⟩ := readLength_iff.1 h
    exact ⟨.none, data, .plain data, rfl, .noBody hno,
      (isBody_iff (framing := .none) rfl).2 ⟨rfl, hn⟩, rfl, by rintro _ _ _ ⟨⟩⟩
  · obtain ⟨rfl, hn⟩ := readLength_iff.1 h
    exact ⟨_, data, .plain data, rfl, .length hbody hnt hte hcl hcv,
      (isBody_iff (framing := .length (decimal value)) rfl).2 ⟨rfl, hn⟩, rfl, by rintro _ _ _ ⟨⟩⟩
  · rw [readResponseBody] at h
    split at h
    · cases h
    · cases h
    · next hp =>
      cases h
      obtain ⟨bytes, chunks, last, rfl, hchunked, exts, ext, rfl⟩ := readParts_iff.1 hp
      refine ⟨.chunked, bytes, _, rfl, .chunked hbody hnt (by simp [hte]) (by decide)
        (finalChunked hte hlow), .chunked hchunked, rfl, ?_⟩
      rintro _ _ _ ⟨⟩
      exact ⟨exts, ext, rfl⟩

/-- A response is read exactly where the bytes start with a response of RFC 9112 that the
specification understands, in answer to a request with `question`. It is the response that the tree
of those bytes stands for, and `rest` is what follows them. The request is not a `CONNECT` request:
Wandler refuses those, so no response to one is ever read. -/
theorem parseResponse_done {question : Question} {bs rest : Bytes} {v : Response}
    (notConnect : question.method ≠ ascii "CONNECT") :
    parseResponse question bs = .done v rest ↔
      ∃ (message : Bytes) (tree : Rfc9112.Response),
        bs = message ++ rest ∧ IsResponse question.method message tree ∧
          Understood question tree ∧ tree.toResponse = v := by
  constructor
  · intro h
    unfold parseResponse at h
    cases hp : parse none (readResponseHead question) readResponseBody bs with
    | more => rw [hp] at h; cases h
    | bad => rw [hp] at h; cases h
    | done a rest' =>
      obtain ⟨v0, body⟩ := a
      rw [hp] at h
      simp only [Parse.done.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨head, after, kind, hs, -, hf, hg⟩ := parse_done_iff.1 hp
      obtain ⟨start, lines, fields, code, reason, rfl, hfl, hsl, rfl, hfinal, hkind⟩ :=
        readResponseHead_iff.1 hf
      obtain ⟨framing, bytes, tree, rfl, hframing, hbody, rfl, hplain⟩ :=
        readResponseBody_framing notConnect hkind hg
      refine ⟨joinLines start lines ++ crlf2 ++ bytes, ⟨⟨.http11, code, reason⟩, fields, tree⟩,
        ?_, ?_, ⟨rfl, hfinal, ?_, hplain, ?_⟩, rfl⟩
      · rw [splitHead_eq hs]; simp
      · rw [← section_eq]
        exact IsResponse.mk hsl (isFieldSection_iff.2 ⟨lines, rfl, hfl⟩) hframing hbody
      · rcases hkind with ⟨-, hte, -⟩ | ⟨-, hte, -⟩ | ⟨hb, hte, hcl, hversion, -⟩
        · exact .inl hte
        · exact .inl hte
        · exact .inr ⟨hte, hcl, hb, hversion⟩
      · intro hclose
        cases hclose with
        | coded hb _ hte' _ hnf =>
          rcases hkind with ⟨-, hte, -⟩ | ⟨-, hte, -⟩ | ⟨-, ⟨value, hte, hlow⟩, -⟩
          · exact hte' hte
          · exact hte' hte
          · exact hnf (finalChunked hte hlow)
        | close hb _ hte' hcl' =>
          rcases hkind with ⟨hno, -⟩ | ⟨-, -, value, hcl, -⟩ | ⟨-, ⟨value, hte, -⟩, -⟩
          · exact hb hno
          · rw [hcl] at hcl'; cases hcl'
          · rw [hte] at hte'; cases hte'
  · rintro ⟨message, tree, rfl, hresp, hund, rfl⟩
    cases hresp with
    | @mk startLine fieldLines bodyBytes line fields framing body hline hsection hframing hbody =>
      obtain ⟨lines, rfl, hfl⟩ := isFieldSection_iff.1 hsection
      obtain ⟨hv, hfinal, hcoding, hplain, hdelim⟩ := hund
      obtain ⟨version, code, reason⟩ := line
      dsimp only at hv hfinal hcoding hplain hdelim hframing
      subst hv
      have key : ∃ kind, BodyOf question (decimal code) fields kind ∧
          readResponseBody kind (bodyBytes ++ rest) = .done body.data rest := by
        cases hframing with
        | noBody hnb =>
          obtain ⟨rfl, hn⟩ := (isBody_iff (framing := .none) rfl).1 hbody
          refine ⟨.length 0, .inl ⟨hnb, ?_, rfl⟩, readLength_iff.2 ⟨rfl, hn⟩⟩
          rcases hcoding with hte | ⟨-, -, hb, -⟩
          · exact hte
          · exact absurd hnb hb
        | tunnel _ ht => exact absurd ht.1 notConnect
        | chunked hnb _ hte' _ _ =>
          rcases hcoding with hte | ⟨hte, hcl, -, hversion⟩
          · exact absurd hte hte'
          refine ⟨.chunked, .inr (.inr ⟨hnb, hte, hcl, hversion, rfl⟩), ?_⟩
          cases hbody with
          | chunked hchunked =>
            obtain ⟨chunks, last, trailers, rfl⟩ : ∃ chunks last trailers,
                body = .chunked chunks last trailers := by cases hchunked <;> exact ⟨_, _, _, rfl⟩
            obtain ⟨exts, ext, rfl⟩ := hplain _ _ _ rfl
            rw [readResponseBody, readParts_iff.2
              ⟨bodyBytes, chunks, last, rfl, hchunked, exts, ext, rfl⟩]
            rfl
        | coded hnb hnt hte' hv' hnf => exact absurd (.coded hnb hnt hte' hv' hnf) hdelim
        | @length value hnb hnt hte hcl hcv =>
          obtain ⟨rfl, hn⟩ := (isBody_iff (framing := .length (decimal value)) rfl).1 hbody
          exact ⟨.length (decimal value), .inr (.inl ⟨hnb, hte, value, hcl, hcv, rfl⟩),
            readLength_iff.2 ⟨rfl, hn⟩⟩
        | close hnb hnt hte' hcl => exact absurd (.close hnb hnt hte' hcl) hdelim
      obtain ⟨kind, hkind, hread⟩ := key
      have hf : readResponseHead question (joinLines startLine lines) =
          some (⟨decimal code, fields.filter (!·.isReserved), []⟩, kind) :=
        readResponseHead_iff.2 ⟨startLine, lines, fields, code, reason, rfl, hfl, hline, rfl,
          hfinal, hkind⟩
      have hstart : Plain startLine :=
        readStatusLine_plain (readStatusLine_iff.2 ⟨code, reason, hline, rfl⟩)
      have hs : splitHead (startLine ++ crlf ++ lines.flatMap (· ++ crlf) ++ crlf ++ bodyBytes ++
          rest) = some (joinLines startLine lines, bodyBytes ++ rest) := by
        rw [section_eq, List.append_assoc]
        exact splitHead_joinLines hstart hfl.plain _
      unfold parseResponse
      rw [parse_done_iff.2 ⟨_, _, _, hs, rfl, hf, hread⟩]
      rfl

/-- What the server writes for a response that a handler may give, in answer to a request with
`question` and at the time `now`, is by the RFC a response to such a request, and it stands for what
a client gets of the handler's response (`Response.onWire`). -/
theorem render_isResponse {question : Question} {v : Response} {now : Nat} {closing : Bool}
    (valid : v.Valid) (notConnect : question.method ≠ ascii "CONNECT") :
    ∃ tree : Rfc9112.Response,
      IsResponse question.method (v.render now closing (question.method = ascii "HEAD")) tree ∧
        Understood question tree ∧ tree.toResponse = v.onWire question.method := by
  have h := parseResponse_render question now closing valid []
  rw [List.append_nil] at h
  obtain ⟨message, tree, e, hresp, hund, htree⟩ := (parseResponse_done notConnect).1 h
  rw [List.append_nil] at e
  exact ⟨tree, e ▸ hresp, hund, htree⟩

/-- `continueResponse` is by the RFC a whole response to any request. It has the status 100, no
field and no body. -/
theorem continueResponse_isResponse (method : Bytes) :
    IsResponse method continueResponse
      ⟨⟨.http11, ascii "100", ascii "Continue"⟩, [], .plain []⟩ := by
  have code : statusCode (ascii "100") := (statusCode_iff _).2 (by decide)
  have reason : reasonPhrase (ascii "Continue") := (reasonPhrase_iff _).2 (by decide)
  have line := IsStatusLine.mk isVersion_http11 code (.inr reason)
  exact .mk line .nil (.noBody (.inr (.inl (by decide)))) .none

end Wandler
