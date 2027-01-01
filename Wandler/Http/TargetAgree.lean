/-
What a handler gets for a target in absolute-form.

`resolveTarget` (`Wandler/Http/Message.lean`) cuts the bytes of a URI. `resolveTarget_iff` says that
this gives what the syntax tree of the target stands for (`Target.forHandler` and
`Target.fieldsForHandler` in `Wandler/Http/Supported.lean`), and that it refuses the same URIs as
`Supported`. `forHandler_path` and `withHost_host` say that a handler gets a path and one host, as
in HTTP/2.
-/
module

public import Wandler.Http.UriAgree
public import Wandler.Http.Cut
public import Wandler.Http.Supported

@[expose] public section

set_option maxRecDepth 100000

namespace Wandler

open Rule Rfc5234 Rfc9110 Rfc9112 Rfc3986

/-! ## The authority of a URL -/

theorem dropPrefixLower_eq_some {pre bs rest : Bytes} :
    dropPrefixLower pre bs = some rest ↔ ∃ start, bs = start ++ rest ∧ Bytes.toLower start = pre := by
  unfold dropPrefixLower
  constructor
  · intro h
    split at h
    · next hp => cases h; exact ⟨_, (List.take_append_drop _ _).symm, hp⟩
    · cases h
  · rintro ⟨start, rfl, rfl⟩
    have : (Bytes.toLower start).length = start.length := by simp [Bytes.toLower]
    rw [this, List.take_left, List.drop_left, ite_eq_left rfl]

theorem toLower_mem {bs : Bytes} {b : Byte} (h : b ∈ bs) : Byte.toLower b ∈ Bytes.toLower bs :=
  List.mem_map.2 ⟨b, h, rfl⟩

/-- A URL starts with `name` and `://` if its scheme is `name` and it has an authority. -/
theorem dropPrefixLower_scheme {name scheme after rest : Bytes} (hname : (58 : Byte) ∉ name)
    (hscheme : (58 : Byte) ∉ scheme) :
    dropPrefixLower (name ++ ascii "://") (scheme ++ 58 :: after) = some rest ↔
      Bytes.toLower scheme = name ∧ after = 47 :: 47 :: rest := by
  have colon : ∀ b : Byte, b.toLower = 58 → b = 58 := by decide
  have slash : ∀ b : Byte, b.toLower = 47 → b = 47 := by decide
  rw [dropPrefixLower_eq_some]
  constructor
  · rintro ⟨start, e, hstart⟩
    -- `start` is three bytes longer than `name`
    obtain ⟨first, last, rfl, hfirst, hlast⟩ : ∃ first last, start = first ++ last ∧
        Bytes.toLower first = name ∧ Bytes.toLower last = ascii "://" := by
      obtain ⟨first, last, e, h1, h2⟩ := List.map_eq_append_iff.1 hstart
      exact ⟨first, last, e, h1, h2⟩
    rw [show ascii "://" = [58, 47, 47] by decide] at hlast
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c, last = [a, b, c] := by
      rcases last with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, last⟩⟩⟩⟩ <;>
        first | exact ⟨_, _, _, rfl⟩ | simp [Bytes.toLower] at hlast
    simp only [Bytes.toLower, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hlast
    obtain ⟨ha, hb, hc⟩ := hlast
    obtain rfl := colon a ha
    obtain rfl := slash b hb
    obtain rfl := slash c hc
    have hno : (58 : Byte) ∉ first := fun h => hname (hfirst ▸ toLower_mem h)
    have e' := congrArg (cutByte 58) (show scheme ++ 58 :: after = first ++ 58 :: 47 :: 47 :: rest by
      rw [e]; simp)
    rw [cutByte_append hscheme, cutByte_append hno] at e'
    simp only [Option.some.injEq, Prod.mk.injEq] at e'
    exact ⟨e'.1 ▸ hfirst, e'.2⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨scheme ++ [58, 47, 47], by simp, ?_⟩
    rw [show ascii "://" = [58, 47, 47] by decide, Bytes.toLower, List.map_append]
    rfl

/-- The scheme of a URI that `Wandler` serves, and its bytes after the two slashes. -/
theorem cutUrl_scheme {scheme after : Bytes} (hscheme : (58 : Byte) ∉ scheme) :
    cutUrl (scheme ++ 58 :: after) =
      if (Bytes.toLower scheme = ascii "http" ∨ Bytes.toLower scheme = ascii "https") ∧
          [47, 47] <+: after then
        some ((after.drop 2).takeWhile Byte.inAuthority, (after.drop 2).dropWhile Byte.inAuthority)
      else none := by
  have key : ∀ name : Bytes, (58 : Byte) ∉ name →
      dropPrefixLower (name ++ ascii "://") (scheme ++ 58 :: after) =
        if Bytes.toLower scheme = name ∧ [47, 47] <+: after then some (after.drop 2) else none := by
    intro name hname
    split
    · next h =>
      obtain ⟨hs, rest, rfl⟩ := h
      exact (dropPrefixLower_scheme hname hscheme).2 ⟨hs, rfl⟩
    · next h =>
      cases hd : dropPrefixLower (name ++ ascii "://") (scheme ++ 58 :: after) with
      | none => rfl
      | some rest =>
        obtain ⟨hs, rfl⟩ := (dropPrefixLower_scheme hname hscheme).1 hd
        exact absurd ⟨hs, rest, rfl⟩ h
  rw [cutUrl, show ascii "http://" = ascii "http" ++ ascii "://" by decide,
    show ascii "https://" = ascii "https" ++ ascii "://" by decide, key _ (by decide),
    key _ (by decide)]
  by_cases h3 : [47, 47] <+: after
  case neg =>
    rw [ite_eq_right fun h => h3 h.2, ite_eq_right fun h => h3 h.2, ite_eq_right fun h => h3 h.2]
    rfl
  by_cases h1 : Bytes.toLower scheme = ascii "http"
  · rw [ite_eq_left ⟨h1, h3⟩, Option.some_or, ite_eq_left ⟨.inl h1, h3⟩]; rfl
  rw [ite_eq_right fun h => h1 h.1]
  by_cases h2 : Bytes.toLower scheme = ascii "https"
  · rw [ite_eq_left ⟨h2, h3⟩, ite_eq_left ⟨.inr h2, h3⟩]; rfl
  · rw [ite_eq_right fun h => h2 h.1, ite_eq_right fun h => h.1.elim h1 h2]; rfl

theorem cut_authority {name resource : Bytes} (hname : ∀ b ∈ name, Byte.inAuthority b = true)
    (hresource : ∀ b, resource.head? = some b → Byte.inAuthority b = false) :
    (name ++ resource).takeWhile Byte.inAuthority = name ∧
      (name ++ resource).dropWhile Byte.inAuthority = resource := by
  rw [List.takeWhile_append_of_pos hname, List.dropWhile_append_of_pos hname]
  cases resource with
  | nil => simp
  | cons b resource => simp [hresource b rfl]

/-! ## The host of a URL -/

theorem isHttpScheme_iff (scheme : Bytes) : isHttpScheme scheme = true ↔ IsHttpScheme scheme := by
  simp [isHttpScheme, IsHttpScheme]

/-- `http` and `https` are schemes (RFC 3986, 3.1). -/
theorem IsHttpScheme.scheme {scheme : Bytes} (h : IsHttpScheme scheme) :
    isScheme scheme = true := by
  have letters : ∀ b ∈ scheme, Byte.toLower b ∈ ascii "https" := by
    intro b hb
    have := toLower_mem hb
    rcases h with h | h
    · rw [h] at this
      exact (by decide : ∀ b ∈ ascii "http", b ∈ ascii "https") _ this
    · rwa [h] at this
  have alpha : ∀ b : Byte, Byte.toLower b ∈ ascii "https" →
      b.isAlpha = true ∧ Byte.isScheme b = true := by decide
  cases scheme with
  | nil => rcases h with h | h <;> cases h
  | cons b rest =>
    rw [Wandler.isScheme, Bool.and_eq_true, List.all_eq_true]
    exact ⟨(alpha b (letters b (.head _))).1, fun c hc => (alpha c (letters c (.tail _ hc))).2⟩

/-- It is a valid value of `Host` too (RFC 9110, 7.2). -/
theorem IsHttpAuthority.host {authority : Bytes} (h : IsHttpAuthority authority) :
    Rfc9110.host authority := by
  obtain ⟨host, port, rfl, isHost, -, isPort⟩ := h
  exact ⟨host, port, rfl, isHost, isPort⟩

theorem hasHost_iff (name : Bytes) : hasHost name = true ↔ IsHttpAuthority name := by
  have parts : hasHost name = true ↔
      ¬ (name = [] ∨ name.head? = some 58 ∨ isHostPort name = false) := by
    simp [hasHost, and_assoc]
  rw [parts]
  constructor
  · intro h
    obtain ⟨hne, hcolon, hvalid⟩ := not_or.1 h |>.imp id not_or.1
    obtain ⟨host, port, rfl, hhost, hport⟩ :=
      (isHostPort_iff name).1 (by simpa using hvalid)
    refine ⟨host, port, rfl, hhost, ?_, hport⟩
    rintro rfl
    rcases hport with rfl | ⟨c, digits, rfl, hc, -⟩
    · exact hne rfl
    · rw [(text_colon c).1 hc] at hcolon
      exact hcolon rfl
  · rintro ⟨host, port, rfl, hhost, hne, hport⟩
    have hvalid : isHostPort (host ++ port) = true :=
      (isHostPort_iff _).2 ⟨host, port, rfl, hhost, hport⟩
    cases host with
    | nil => exact absurd rfl hne
    | cons b host =>
      have hb : b ≠ 58 := by
        rintro rfl
        rcases (host_iff _).1 hhost with h | h
        · obtain ⟨_, _, e, ⟨o, _, rfl, ho, -⟩, -⟩ := h
          rw [(text_open o).1 ho] at e
          simp at e
        · have := isEncoded_bytes h 58 (by simp)
          revert this; decide
      rintro (h | h | h)
      · cases h
      · exact hb (Option.some.inj h)
      · rw [hvalid] at h; cases h

/-! ## What a handler gets -/

/-- The bytes of a URI after its scheme and the colon. -/
theorem absolute_after {uri scheme path : Bytes} {authority query : Option Bytes}
    (h : IsAbsoluteURI uri scheme authority path query) :
    ∃ after, uri = scheme ++ 58 :: after ∧ Wandler.isScheme scheme = true ∧
      match authority with
      | none => ¬ [47, 47] <+: after
      | some name => after = 47 :: 47 :: (name ++ withQuery path query) ∧
          isAuthority name = true ∧ (path = [] ∨ path.head? = some 47) := by
  have hier {hier : Bytes} (hh : IsHierPart hier authority path) :
      match (motive := Option Bytes → Prop) authority with
      | none => hier = path ∧ ¬ [47, 47] <+: path
      | some name => hier = 47 :: 47 :: (name ++ path) ∧ isAuthority name = true ∧
          (path = [] ∨ path.head? = some 47) := by
    cases hh with
    | @authority name _ hn hp =>
      exact ⟨by rw [show ascii "//" = [47, 47] by decide]; rfl, (authority_iff _).1 hn,
        ((pathAbempty_iff path).1 hp).2⟩
    | path hp => exact ⟨rfl, ((pathOther_iff path).1 (or_assoc.1 hp)).2⟩
  cases h with
  | @noQuery _ part _ _ hs hh =>
    refine ⟨part, by simp [show ascii ":" = [58] by decide], (scheme_iff _).1 hs, ?_⟩
    have := hier hh
    cases authority with
    | none => rw [this.1]; exact this.2
    | some name => exact this
  | @query _ part _ text _ hs hh hq =>
    refine ⟨part ++ 63 :: text, by
      simp [show ascii ":" = [58] by decide, show ascii "?" = [63] by decide],
      (scheme_iff _).1 hs, ?_⟩
    have := hier hh
    cases authority with
    | none =>
      obtain ⟨rfl, hno⟩ := this
      rintro ⟨rest, e⟩
      match part, hno, e with
      | [], _, e => simp at e
      | [b], _, e => simp at e
      | b :: c :: part, hno, e =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
        exact hno ⟨part, by rw [← e.1, ← e.2.1]; rfl⟩
    | some name =>
      obtain ⟨rfl, hn, hp⟩ := this
      exact ⟨by simp [withQuery, show ascii "?" = [63] by decide], hn, hp⟩

/-- `resolveTarget` gives what the tree of a target stands for, and refuses the URIs that are not
served. -/
theorem resolveTarget_iff {method target path : Bytes} {fields out : List Field} {tree : Target}
    (hconnect : method ≠ ascii "CONNECT") (h : IsTarget method target tree) :
    resolveTarget method target fields = some (path, out) ↔
      (∀ scheme authority path query, tree = .absolute scheme authority path query →
        IsHttpUri scheme authority) ∧
      tree.forHandler method = path ∧ tree.fieldsForHandler fields = out := by
  cases h with
  | origin _ hp =>
    rw [resolveTarget, ite_eq_left (.inl ((absolutePath_iff _).1 hp).2)]
    simp [Target.forHandler, Target.bytes, withQuery, Target.fieldsForHandler]
  | @originQuery p query _ hp _ =>
    have hhead : (p ++ ascii "?" ++ query).head? = some 47 := by
      have := ((absolutePath_iff _).1 hp).2
      cases p with
      | nil => simp at this
      | cons b p => simpa using this
    rw [resolveTarget, ite_eq_left (.inl hhead)]
    simp [Target.forHandler, Target.bytes, withQuery, Target.fieldsForHandler]
  | asterisk _ =>
    rw [resolveTarget, ite_eq_left (.inr rfl)]
    simp [Target.forHandler, Target.bytes, Target.fieldsForHandler]
  | authority hc _ _ => exact absurd hc hconnect
  | @absolute _ scheme p authority query _ hu =>
    obtain ⟨after, rfl, hscheme, hafter⟩ := absolute_after hu
    have hcolon : (58 : Byte) ∉ scheme := fun hm => by
      have := isScheme_bytes hscheme 58 hm
      revert this; decide
    have hstart : ¬ ((scheme ++ 58 :: after).head? = some 47 ∨
        scheme ++ 58 :: after = ascii "*") := by
      have alpha : ∀ b : Byte, b.isAlpha = true → b ≠ 47 ∧ b ≠ 42 := by decide
      cases scheme with
      | nil => cases hscheme
      | cons b scheme =>
        rw [Wandler.isScheme, Bool.and_eq_true] at hscheme
        rintro (h | h)
        · exact (alpha b hscheme.1).1 (Option.some.inj h)
        · rw [show ascii "*" = [42] by decide] at h
          exact (alpha b hscheme.1).2 (List.cons.inj h).1
    rw [resolveTarget, ite_eq_right hstart, cutUrl_scheme hcolon]
    have only : (∀ scheme' authority' path' query',
        Target.absolute scheme authority p query = .absolute scheme' authority' path' query' →
          IsHttpUri scheme' authority') ↔ IsHttpUri scheme authority :=
      ⟨fun h => h _ _ _ _ rfl, fun h _ _ _ _ e => by cases e; exact h⟩
    rw [only]
    cases authority with
    | none =>
      rw [ite_eq_right fun h => hafter h.2]
      simp [IsHttpUri]
    | some name =>
      obtain ⟨rfl, hname, hp⟩ := hafter
      by_cases hhttp : Bytes.toLower scheme = ascii "http" ∨ Bytes.toLower scheme = ascii "https"
      case neg =>
        rw [ite_eq_right fun h => hhttp h.1]
        simp [IsHttpUri, show ¬ IsHttpScheme scheme from hhttp]
      rw [ite_eq_left ⟨hhttp, ⟨_, rfl⟩⟩]
      have hin : ∀ b ∈ name, Byte.inAuthority b = true := by
        have inside : ∀ b : Byte, uriClass (ascii ":@[]") b = true → Byte.inAuthority b = true := by
          decide
        exact fun b hb => inside b (isAuthority_bytes hname b hb)
      have hresource : ∀ b, (withQuery p query).head? = some b → Byte.inAuthority b = false := by
        intro b hb
        cases p with
        | nil =>
          cases query with
          | none => cases hb
          | some query => cases hb; decide
        | cons c p =>
          obtain rfl : c = 47 := by simpa using hp
          cases query <;> (cases hb; decide)
      have cut := cut_authority hin hresource
      simp only [List.drop_succ_cons, List.drop_zero, cut.1, cut.2]
      have http : IsHttpUri scheme (some name) ↔ hasHost name = true := by
        rw [hasHost_iff]; simp [IsHttpUri, show IsHttpScheme scheme from hhttp]
      rw [http]
      cases hserved : hasHost name with
      | false =>
        rw [ite_eq_left rfl]
        constructor
        · intro h; cases h
        · intro h; cases h.1
      | true =>
      rw [ite_eq_right (by decide)]
      have hpath : (if withQuery p query = [] ∧ method = ascii "OPTIONS" then ascii "*"
          else if (withQuery p query).head? = some 47 then withQuery p query
          else 47 :: withQuery p query) =
          (Target.absolute scheme (some name) p query).forHandler method := by
        have slash : ascii "/" = [47] := by decide
        have question : ascii "?" = [63] := by decide
        cases p with
        | nil =>
          cases query with
          | none => by_cases hm : method = ascii "OPTIONS" <;> simp [Target.forHandler, withQuery, hm, slash]
          | some query => simp [Target.forHandler, withQuery, slash, question]
        | cons c p =>
          obtain rfl : c = 47 := by simpa using hp
          cases query <;> simp [Target.forHandler, withQuery]
      rw [hpath]
      constructor
      · intro h; cases h; exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨-, rfl, rfl⟩; rfl

/-! ## As in HTTP/2 -/

/-- A handler gets a path with or without a query, or `*` for OPTIONS. It is what HTTP/2 allows in
":path" (`H2.IsPath`, `Wandler/Http/H2/Message.lean`), so it is itself a target of one of two forms. -/
theorem forHandler_path {method target : Bytes} {tree : Target}
    (hconnect : method ≠ ascii "CONNECT") (h : IsTarget method target tree)
    (served : ∀ scheme authority path query, tree = .absolute scheme authority path query →
      IsHttpUri scheme authority) :
    IsTarget method (tree.forHandler method) .asterisk ∨
      ∃ path query, IsTarget method (tree.forHandler method) (.origin path query) := by
  cases h with
  | origin hm hp => exact .inr ⟨_, _, .origin hm hp⟩
  | originQuery hm hp hq => exact .inr ⟨_, _, .originQuery hm hp hq⟩
  | asterisk hm => exact .inl (.asterisk hm)
  | authority hc _ _ => exact absurd hc hconnect
  | @absolute _ scheme p authority query _ hu =>
    have slash : absolutePath (ascii "/") := (absolutePath_iff _).2 (by decide)
    -- the path, `/` if it is empty
    have path_ok : absolutePath (if p = [] then ascii "/" else p) := by
      obtain ⟨-, name, rfl, -⟩ := served _ _ _ _ rfl
      have hp : pathAbempty p := by
        cases hu with
        | noQuery _ hh => cases hh; assumption
        | query _ hh _ => cases hh; assumption
      split
      · exact slash
      · next hne =>
        obtain ⟨hE, hhead⟩ := (pathAbempty_iff p).1 hp
        exact (absolutePath_iff p).2 ⟨hE, hhead.resolve_left hne⟩
    rw [Target.forHandler]
    split
    · next hstar => exact .inl (.asterisk hstar.1)
    · cases hu with
      | noQuery _ _ => exact .inr ⟨_, _, .origin hconnect path_ok⟩
      | query _ _ hq => exact .inr ⟨_, _, .originQuery hconnect path_ok hq⟩

/-- There is one `host`, and it is the one given. -/
theorem withHost_host (name : Bytes) (fields : List Field) :
    Fields.values (Fields.withHost name fields) (ascii "host") = [name] := by
  have lower : Bytes.toLower (ascii "host") = ascii "host" := by decide
  simp [Fields.values, Fields.withHost, lower, List.filter_filter]

end Wandler
