/-
The history with the requests that are arriving, of a server whose connections speak HTTP/1.1 or
HTTP/2.

`uploadsOf` (`Wandler/Http/Uploads.lean`) reads every connection as HTTP/1.1, and `streamAllOf`
(`Wandler/Http/VersionsStream.lean`) reads each in the version that its client speaks, but has a
request only when it is complete. `uploadsAllOf` has both. If the server never answers early, it is
`streamAllOf` without its `arriving` events (`streamIn_uploadsAllOf` in
`Wandler/Http/VersionsUploadsFacts.lean`).
-/
module

public import Wandler.Http.H2.Uploads
public import Wandler.Http.VersionsStream

@[expose] public section

namespace Wandler

/-- What the network event `e` adds to the history with arriving requests, after the events `own` in
which octets were received or sent on its connection. The cases are those of `versionEventsAt`:

* The version is known: what `uploadsOf` adds, or what `H2.Uploading.step` adds.
* `e` decides the version: all that is read of the connection so far.
* The version is not known after `e` either: nothing, if `e` is of the client. The server may not
  send before it knows the version. -/
noncomputable def versionUploadsAt (limits : Limits) (hpack : H2.Compression)
    (own : List NetEvent) (e : NetEvent) : List UploadEvent :=
  match versionOf (received e.conn own), versionOf (received e.conn (own ++ [e])) with
  | .http1, _ => uploadsAt limits own e
  | .http2, _ =>
    (((H2.Uploading.initial hpack).run limits hpack e.conn own).1.step limits hpack e.conn e).2
  | .undecided, .http1 => uploadsOf limits (own ++ [e])
  | .undecided, .http2 => ((H2.Uploading.initial hpack).run limits hpack e.conn (own ++ [e])).2
  | .undecided, .undecided =>
    match e with
    | .send c _ => [.stream (.whole (.junk ⟨c, 0⟩))]
    | _ => []

/-- The events with arriving requests of the network events `h`, after `past`. -/
noncomputable def uploadsAllFrom (limits : Limits) (hpack : H2.Compression) (past : List NetEvent) :
    List NetEvent → List UploadEvent
  | [] => []
  | e :: h =>
    versionUploadsAt limits hpack (octetsOn e.conn past) e ++
      uploadsAllFrom limits hpack (past ++ [e]) h

/-- The history with arriving requests of a history of octets, for a server with the limits `limits`
whose connections speak HTTP/1.1 or HTTP/2, each as its client chooses. -/
noncomputable def uploadsAllOf (limits : Limits) (hpack : H2.Compression) (h : List NetEvent) :
    List UploadEvent :=
  uploadsAllFrom limits hpack [] h

end Wandler
