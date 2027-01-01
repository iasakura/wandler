/-
What a handler can rely on in every request, whatever the version of HTTP is.

A client can name the target of a request in several ways: in HTTP/1.1 with a path and `Host`, or with
a URI, and in HTTP/2 with ":path" and ":authority". A handler sees one: a path in the target, and
the host in the field `host` (`ForHandler`).
-/
module

public import Wandler.Http.Agree
public import Wandler.Http.H2.Message

@[expose] public section

namespace Wandler

open Rfc9112

/-- A handler finds the path and the host of the request `r` in one place. -/
structure ForHandler (r : Request) : Prop where
  /-- The target is a path with or without a query, or `*` if the method is OPTIONS. -/
  path : H2.IsPath r.method r.target
  /-- There is exactly one `host`, and its value is `uri-host [ ":" port ]` (RFC 9110, 7.2). -/
  host : ∃ value, Fields.values r.fields (ascii "host") = [value] ∧ Rfc9110.host value

/-- HTTP/1.1. In HTTP/1.0 a request may have no `Host`, so this says nothing of it. -/
theorem parseRequest_forHandler {limits : Limits} {bs rest : Bytes} {r : Request}
    (read : parseRequest limits bs = .done r rest) (version : r.proto = ascii "HTTP/1.1") :
    ForHandler r := by
  obtain ⟨message, tree, -, isRequest, supported, rfl⟩ := parseRequest_done.1 read
  cases isRequest with
  | @mk start lines body line fields framing tree hline _ hhost _ _ =>
    obtain ⟨method, target, proto⟩ := line
    have served := supported.target
    have http11 : proto = .http11 := by
      rcases supported.version with h | h
      · exact h
      · obtain rfl : proto = .http10 := h
        exact absurd (show ascii "HTTP/1.0" = ascii "HTTP/1.1" from version) (by decide)
    constructor
    · rcases forHandler_path supported.notConnect hline.target served with h | ⟨_, _, h⟩
      · exact .asterisk h
      · exact .origin h
    · have sent : ∃ value, Fields.values fields (ascii "host") = [value] ∧ Rfc9110.host value := by
        have present := hhost.present http11
        have once := hhost.once
        have valid := hhost.valid
        match h : Fields.values fields (ascii "host") with
        | [] => exact absurd h present
        | [value] => exact ⟨value, rfl, valid value (by rw [h]; exact List.mem_singleton.2 rfl)⟩
        | _ :: _ :: _ => rw [h] at once; simp at once
      cases target with
      | absolute scheme authority path query =>
        obtain ⟨-, name, rfl, isHost⟩ := served _ _ _ _ rfl
        exact ⟨name, withHost_host _ _, isHost.host⟩
      | origin => exact sent
      | authority => exact sent
      | asterisk => exact sent

/-- HTTP/2. -/
theorem H2.forHandler {limits : Limits} {fields : List Field} {content : Bytes} {r : Request}
    (isRequest : H2.IsRequest fields content r) (supported : H2.Supported limits fields r) :
    ForHandler r where
  path := by
    cases isRequest with
    | request isSection =>
      obtain ⟨_, _, _, _, _, _, _, path, _⟩ := isSection
      exact path
  host :=
    let ⟨value, isValue, isHost⟩ := supported.host
    ⟨value, isValue, isHost.host⟩

end Wandler
