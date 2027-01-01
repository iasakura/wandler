/-
Checked examples: what `streamOf` (`Wandler/Http/Stream.lean`) reads off concrete bytes.
-/
import Wandler.Http.Stream

namespace Wandler.StreamTests

def c1 : Conn := ⟨⟨0, 0⟩, 1⟩
def get : Bytes := ascii "GET /a HTTP/1.1\r\nHost: x\r\n\r\n"
def getReq : Request :=
  { method := ascii "GET", target := ascii "/a", fields := [⟨ascii "Host", ascii "x"⟩], body := [] }
def head : Bytes := ascii "HEAD /a HTTP/1.1\r\nHost: x\r\n\r\n"
def headReq : Request := { getReq with method := ascii "HEAD" }
def ok : Response := { status := 200, body := ascii "hello" }
def bytes : Bytes := ascii "HTTP/1.1 200 \r\nContent-Length: 5\r\n\r\nhello"

#guard bytes.length = 41

/-! A response that leaves in one piece: its head, its content, and then the response. -/

#guard streamOf .default [.accept c1, .recv c1 get, .send c1 bytes] =
  [.whole (.req ⟨c1, 0⟩ getReq), .head ⟨c1, 0⟩ { status := 200 }, .data ⟨c1, 0⟩ (ascii "hello"),
    .whole (.resp ⟨c1, 0⟩ ok)]

/-! The same response in three pieces: 10 bytes of the head, the rest of the head with `he`, and
`llo`. The head has left with the second piece, and content leaves with every piece that
has some. -/

def pieces : List NetEvent :=
  [.accept c1, .recv c1 get, .send c1 (bytes.take 10), .send c1 ((bytes.drop 10).take 28),
    .send c1 (bytes.drop 38)]

#guard streamOf .default pieces =
  [.whole (.req ⟨c1, 0⟩ getReq), .head ⟨c1, 0⟩ { status := 200 }, .data ⟨c1, 0⟩ (ascii "he"),
    .data ⟨c1, 0⟩ (ascii "llo"), .whole (.resp ⟨c1, 0⟩ ok)]
#guard wholeOf (streamOf .default pieces) = httpOf .default pieces
#guard headOf (streamOf .default pieces) ⟨c1, 0⟩ = some ok.head
#guard shownOf (streamOf .default pieces) ⟨c1, 0⟩ = ok.body

/-! The connection is lost after the second piece. No response is complete, so `httpOf` has none.
The history with parts says what the client has: the head, and `he`. -/

#guard streamOf .default (pieces.take 4) =
  [.whole (.req ⟨c1, 0⟩ getReq), .head ⟨c1, 0⟩ { status := 200 }, .data ⟨c1, 0⟩ (ascii "he")]
#guard httpOf .default (pieces.take 4) = [.req ⟨c1, 0⟩ getReq]
#guard shownOf (streamOf .default (pieces.take 4)) ⟨c1, 0⟩ = ascii "he"

/-! A chunked response. The content of a chunk counts as it leaves, also before the chunk is whole,
and the sizes of the chunks are no content. The response is complete with its last chunk. -/

def chunked : List NetEvent :=
  [.accept c1, .recv c1 get,
    .send c1 (ascii "HTTP/1.1 200 \r\nTransfer-Encoding: chunked\r\n\r\n3\r\nhel\r\n"),
    .send c1 (ascii "5\r\nlo, "), .send c1 (ascii "w\r"), .send c1 (ascii "\n"),
    .send c1 (ascii "0\r\n\r\n")]

#guard streamOf .default chunked =
  [.whole (.req ⟨c1, 0⟩ getReq), .head ⟨c1, 0⟩ { status := 200 }, .data ⟨c1, 0⟩ (ascii "hel"),
    .data ⟨c1, 0⟩ (ascii "lo, "), .data ⟨c1, 0⟩ (ascii "w"),
    .whole (.resp ⟨c1, 0⟩ { status := 200, body := ascii "hello, w" })]
#guard wholeOf (streamOf .default chunked) = httpOf .default chunked

/-! Responses without content: to a `HEAD` request, and with the status 204. -/

#guard streamOf .default [.accept c1, .recv c1 head, .send c1 (bytes.take 36)] =
  [.whole (.req ⟨c1, 0⟩ headReq), .head ⟨c1, 0⟩ { status := 200 },
    .whole (.resp ⟨c1, 0⟩ { ok with body := [] })]

def noContent : Response := { status := 204, body := [] }

#guard streamOf .default [.accept c1, .recv c1 get, .send c1 (noContent.render endOfDates false)] =
  [.whole (.req ⟨c1, 0⟩ getReq), .head ⟨c1, 0⟩ { status := 204 },
    .whole (.resp ⟨c1, 0⟩ noContent)]

/-! What a server sends: the fields that the server adds to those of the handler are in the head,
except the ones that `Response` leaves out. -/

#guard streamOf .default [.accept c1, .recv c1 get, .send c1 (ok.render 784111777 true)] =
  [.whole (.req ⟨c1, 0⟩ getReq), .head ⟨c1, 0⟩ (ok.onWire (ascii "GET")).head,
    .data ⟨c1, 0⟩ (ascii "hello"), .whole (.resp ⟨c1, 0⟩ (ok.onWire (ascii "GET")))]

/-! A client that waits for `100 Continue` before it sends the body. The interim response is no part
of the response. -/

def post : Bytes :=
  ascii "POST /a HTTP/1.1\r\nHost: x\r\nExpect: 100-continue\r\nContent-Length: 2\r\n\r\n"
def postReq : Request where
  method := ascii "POST"
  target := ascii "/a"
  fields := [⟨ascii "Host", ascii "x"⟩, ⟨ascii "Expect", ascii "100-continue"⟩,
    ⟨ascii "Content-Length", ascii "2"⟩]
  body := ascii "hi"

#guard streamOf .default [.accept c1, .recv c1 post, .send c1 (continueResponse.take 9),
    .send c1 (continueResponse.drop 9), .recv c1 (ascii "hi"), .send c1 (bytes.take 38)] =
  [.whole (.req ⟨c1, 0⟩ postReq), .head ⟨c1, 0⟩ { status := 200 }, .data ⟨c1, 0⟩ (ascii "he")]

/-! Two requests, and a piece that ends the first response and begins the second: the parts of one
response do not mix with those of the next. -/

def two : List NetEvent :=
  [.accept c1, .recv c1 (get ++ get), .send c1 (bytes.take 38),
    .send c1 (bytes.drop 38 ++ bytes.take 39), .send c1 (bytes.drop 39)]

#guard streamOf .default two =
  [.whole (.req ⟨c1, 0⟩ getReq), .whole (.req ⟨c1, 1⟩ getReq),
    .head ⟨c1, 0⟩ { status := 200 }, .data ⟨c1, 0⟩ (ascii "he"),
    .data ⟨c1, 0⟩ (ascii "llo"), .whole (.resp ⟨c1, 0⟩ ok),
    .head ⟨c1, 1⟩ { status := 200 }, .data ⟨c1, 1⟩ (ascii "hel"),
    .data ⟨c1, 1⟩ (ascii "lo"), .whole (.resp ⟨c1, 1⟩ ok)]
#guard wholeOf (streamOf .default two) = httpOf .default two

/-! What the server may not send. Bytes that are sent when no request is left to answer are a
`junk`, and nothing is read after it. Bytes that stop being a response are a `junk` after the parts
that were read of them. -/

#guard streamOf .default
    [.accept c1, .send c1 (bytes.take 38), .recv c1 get, .send c1 (bytes.drop 38)] =
  [.whole (.junk ⟨c1, 0⟩), .whole (.req ⟨c1, 0⟩ getReq)]
#guard streamOf .default [.accept c1, .recv c1 get, .send c1 (bytes ++ ascii "more")] =
  [.whole (.req ⟨c1, 0⟩ getReq), .head ⟨c1, 0⟩ { status := 200 }, .data ⟨c1, 0⟩ (ascii "hello"),
    .whole (.resp ⟨c1, 0⟩ ok), .whole (.junk ⟨c1, 1⟩)]

end Wandler.StreamTests
