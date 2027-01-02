/-
Checked examples: the history with arriving requests of a server whose connections speak HTTP/1.1 or
HTTP/2.

`uploadsAllRun` is `uploadsAllOf` (`Wandler/Http/VersionsUploads.lean`) as a program
(`uploadsAllRun_eq`). So these lines say what `uploadsAllOf` is for some octets.
-/
import Wandler.Http.UploadsTests
import Wandler.Http.VersionsStreamTests
import Wandler.Http.VersionsUploadsRun

namespace Wandler.VersionsUploadsTests

open H2 (clientPreface Frame)
open H2.Tests (settingsOctets headers field asks)
open VersionsStreamTests (head data)

/-- The header section of a request with a body, and the request when `body` has arrived. -/
def put (length : String) : List Field :=
  asks "PUT" "/a" (some "example.org") [field "content-length" length]
def putRequest (length : String) (body : String) : Request :=
  { method := ascii "PUT", target := ascii "/a", proto := ascii "HTTP/2.0", body := ascii body,
    fields := [field "host" "example.org", field "content-length" length] }

/-- The response 403 without content, and 200 with the content `hello`. -/
def no : Response := { status := 403, body := [] }
def noOctets (stream : Nat) : Bytes := headers stream true [field ":status" "403"]
def ok : Response := { status := 200, body := ascii "hello" }

/-- On the connection 2, a client of HTTP/2 begins requests on the streams 1 and 3, of 6 and of 2
octets. Then `events` happen. -/
def http2 (events : List NetEvent) : List NetEvent :=
  [.accept 2, .recv 2 (clientPreface ++ settingsOctets ++ headers 1 false (put "6")),
    .send 2 (settingsOctets ++ Frame.settingsAck.encode), .recv 2 (headers 3 false (put "2"))] ++
    events

def begun : List UploadEvent :=
  [.arriving ⟨2, 1⟩ (putRequest "6" ""), .arriving ⟨2, 3⟩ (putRequest "2" "")]

#guard uploadsAllRun .default (http2 []) = begun

/-! The content of both requests arrives at the same time. There is an event for each DATA frame,
with all that has arrived so far of its request. A request is there when it is complete. -/

def both : List NetEvent :=
  http2 [.recv 2 (data 1 false "ab" ++ data 3 false "x"), .recv 2 (data 1 false "cd"),
    .recv 2 (data 3 true "y" ++ data 1 true "ef"), .send 2 (noOctets 3)]

#guard uploadsAllRun .default both = begun ++
  [.arriving ⟨2, 1⟩ (putRequest "6" "ab"), .arriving ⟨2, 3⟩ (putRequest "2" "x"),
    .arriving ⟨2, 1⟩ (putRequest "6" "abcd"),
    .stream (.whole (.req ⟨2, 3⟩ (putRequest "2" "xy"))),
    .stream (.whole (.req ⟨2, 1⟩ (putRequest "6" "abcdef"))),
    .stream (.head ⟨2, 3⟩ no.head), .stream (.whole (.resp ⟨2, 3⟩ no))]
-- The server has answered only a complete request, so this is the history with parts.
#guard streamIn (uploadsAllRun .default both) = streamAllRun .default both

/-! Half of a DATA frame has not arrived. -/

#guard uploadsAllRun .default (http2 [.recv 2 ((data 1 false "ab").take 10)]) = begun
#guard uploadsAllRun .default (http2 [.recv 2 ((data 1 false "ab").take 10),
    .recv 2 ((data 1 false "ab").drop 10)]) =
  begun ++ [.arriving ⟨2, 1⟩ (putRequest "6" "ab")]

/-! The server answers the stream 1 when a part of the content has arrived, and then it resets the
stream. For `streamAllOf` the answer is `junk`. The other stream goes on. -/

def refused : List NetEvent :=
  http2 [.recv 2 (data 1 false "ab"), .send 2 (noOctets 1),
    .send 2 (Frame.rstStream 1 0).encode, .recv 2 (data 3 true "xy"), .send 2 (noOctets 3)]

#guard uploadsAllRun .default refused = begun ++
  [.arriving ⟨2, 1⟩ (putRequest "6" "ab"), .early ⟨2, 1⟩ ⟨no.head, [], false⟩,
    .early ⟨2, 1⟩ (.complete no), .stream (.whole (.req ⟨2, 3⟩ (putRequest "2" "xy"))),
    .stream (.head ⟨2, 3⟩ no.head), .stream (.whole (.resp ⟨2, 3⟩ no))]
#guard .whole (.junk ⟨2, 0⟩) ∈ streamAllRun .default refused

/-! What the client sends after an early answer has begun is discarded, also the end of the request,
and also if the server does not reset the stream. The rest of the answer is early too. -/

#guard uploadsAllRun .default (http2 [.send 2 (head 1 ++ data 1 false "he"),
    .recv 2 (data 1 true "abcdef"), .send 2 (data 1 true "llo")]) = begun ++
  [.early ⟨2, 1⟩ ⟨ok.head, [], false⟩, .early ⟨2, 1⟩ ⟨ok.head, ascii "he", false⟩,
    .early ⟨2, 1⟩ ⟨ok.head, ascii "hello", false⟩, .early ⟨2, 1⟩ (.complete ok)]

/-! The server may not send two responses, and it may not answer before a header section has arrived
that is that of a request: here the length is no number. -/

#guard uploadsAllRun .default (http2 [.send 2 (noOctets 1 ++ noOctets 1)]) = begun ++
  [.early ⟨2, 1⟩ ⟨no.head, [], false⟩, .early ⟨2, 1⟩ (.complete no),
    .stream (.whole (.junk ⟨2, 0⟩))]
#guard uploadsAllRun .default (http2 [.recv 2 (headers 5 false (put "x")), .send 2 (noOctets 5)]) =
  begun ++ [.stream (.whole (.junk ⟨2, 0⟩))]

/-! A message that turns out to be none is refused as before: its content ends too early. -/

#guard uploadsAllRun .default (http2 [.recv 2 (data 1 true "ab")]) =
  begun ++ [.stream (.whole (.bad ⟨2, 1⟩ .malformed))]

/-! The client resets a stream. There is no event, and the request never arrives. -/

#guard uploadsAllRun .default (http2 [.recv 2 (Frame.rstStream 1 8).encode,
    .recv 2 (data 1 true "abcdef")]) = begun

/-! A connection of HTTP/1.1 has the history of `uploadsOf`. -/

#guard uploadsAllRun .default UploadsTests.refused = uploadsOf .default UploadsTests.refused
#guard uploadsAllRun .default (UploadsTests.pieces ++ refused) =
  uploadsOf .default UploadsTests.pieces ++ uploadsAllRun .default refused

end Wandler.VersionsUploadsTests
