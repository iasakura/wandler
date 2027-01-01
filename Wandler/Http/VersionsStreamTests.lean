/-
Checked examples: the history with the parts of responses of a server whose connections speak
HTTP/1.1 or HTTP/2.

`streamAllRun` is `streamAllOf` (`Wandler/Http/VersionsStream.lean`) as a program
(`streamAllRun_eq`). So these lines say what `streamAllOf` is for some octets.
-/
import Wandler.Http.VersionsStreamRun
import Wandler.Http.StreamTests
import Wandler.Http.VersionsTests

namespace Wandler.VersionsStreamTests

open H2 (clientPreface Frame)
open H2.Tests (settingsOctets c31 get headers field)

/-- The request of RFC 7541, C.3.1, on the stream `stream`. -/
def asks (stream : Nat) : Bytes := (Frame.headers stream true true none c31 none).encode

/-- The head of a response without a length, and content of it. `ends` says that the stream ends. -/
def head (stream : Nat) : Bytes := headers stream false [field ":status" "200"]
def data (stream : Nat) (ends : Bool) (content : String) : Bytes :=
  (Frame.data stream ends (ascii content) none).encode

/-- On the connection 2, a client of HTTP/2 asks on the streams 1 and 3. The server sends `sent`. -/
def http2 (sent : List Bytes) : List NetEvent :=
  [.accept 2, .recv 2 (clientPreface ++ settingsOctets ++ asks 1 ++ asks 3),
    .send 2 (settingsOctets ++ Frame.settingsAck.encode)] ++ sent.map (.send 2 ·)

def asked : List StreamEvent := [.whole (.req ⟨2, 1⟩ get), .whole (.req ⟨2, 3⟩ get)]

/-! Two responses at the same time. Their parts are mixed, and each ends on its own. -/

def mixed : List NetEvent :=
  http2 [head 1, data 1 false "he", head 3 ++ data 3 false "a", data 1 true "llo", data 3 true ""]

#guard streamAllRun .default mixed = asked ++
  [.head ⟨2, 1⟩ { status := 200 }, .data ⟨2, 1⟩ (ascii "he"),
    .head ⟨2, 3⟩ { status := 200 }, .data ⟨2, 3⟩ (ascii "a"),
    .data ⟨2, 1⟩ (ascii "llo"), .whole (.resp ⟨2, 1⟩ { status := 200, body := ascii "hello" }),
    .whole (.resp ⟨2, 3⟩ { status := 200, body := ascii "a" })]
-- Without the parts it is the history of whole messages (`wholeOf_streamAllOf`).
#guard wholeOf (streamAllRun .default mixed) = historyRun .default mixed

/-! No response has ended yet. `historyOf` has none, and the history with parts says what the client
has of them. -/

def begun : List NetEvent := http2 [head 1 ++ data 1 false "he", head 3]

#guard historyRun .default begun = [.req ⟨2, 1⟩ get, .req ⟨2, 3⟩ get]
#guard headOf (streamAllRun .default begun) ⟨2, 1⟩ = some { status := 200 }
#guard shownOf (streamAllRun .default begun) ⟨2, 1⟩ = ascii "he"
#guard headOf (streamAllRun .default begun) ⟨2, 3⟩ = some { status := 200 }
#guard shownOf (streamAllRun .default begun) ⟨2, 3⟩ = []

/-! Half of a frame is no part. The rest of it makes it one. -/

#guard streamAllRun .default (http2 [head 1, (data 1 false "he").take 10]) =
  asked ++ [.head ⟨2, 1⟩ { status := 200 }]
#guard streamAllRun .default (http2 [head 1, (data 1 false "he").take 10,
    (data 1 false "he").drop 10]) =
  asked ++ [.head ⟨2, 1⟩ { status := 200 }, .data ⟨2, 1⟩ (ascii "he")]

/-! A connection of HTTP/1.1 is read as `streamOf` reads it, also next to one of HTTP/2. -/

#guard streamAllRun .default StreamTests.pieces = streamOf .default StreamTests.pieces
#guard streamAllRun .default (begun ++ StreamTests.chunked) =
  streamAllRun .default begun ++ streamOf .default StreamTests.chunked

end Wandler.VersionsStreamTests
