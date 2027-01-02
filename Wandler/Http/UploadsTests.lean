/-
Checked examples: what `uploadsOf` (`Wandler/Http/Uploads.lean`) reads off concrete bytes.
-/
import Wandler.Http.Uploads

namespace Wandler.UploadsTests

def c1 : Conn := ⟨⟨0, 0⟩, 1⟩

/-- A request with a body of `length` bytes, of which `body` has arrived. -/
def post (length : String) (body : Bytes) : Request :=
  { method := ascii "POST", target := ascii "/a",
    fields := [⟨ascii "Host", ascii "x"⟩, ⟨ascii "Content-Length", ascii length⟩], body }

def postHead (length : String) : Bytes :=
  ascii ("POST /a HTTP/1.1\r\nHost: x\r\nContent-Length: " ++ length ++ "\r\n\r\n")

def ok : Response := { status := 200, body := ascii "hello" }
def okBytes : Bytes := ascii "HTTP/1.1 200 \r\nContent-Length: 5\r\n\r\nhello"
def no : Response := { status := 403, body := [] }
def noBytes : Bytes := ascii "HTTP/1.1 403 \r\nContent-Length: 0\r\n\r\n"

/-! A body arrives in three pieces. While it is not complete, there is an event for each piece, with
all that has arrived so far. Then the request is there, as in `streamOf`, and its response. -/

def pieces : List NetEvent :=
  [.accept c1, .recv c1 ((postHead "6").take 20), .recv c1 ((postHead "6").drop 20),
    .recv c1 (ascii "ab"), .recv c1 (ascii "cdef"), .send c1 okBytes]

#guard uploadsOf .default pieces =
  [.arriving ⟨c1, 0⟩ (post "6" []), .arriving ⟨c1, 0⟩ (post "6" (ascii "ab")),
    .stream (.whole (.req ⟨c1, 0⟩ (post "6" (ascii "abcdef")))),
    .stream (.head ⟨c1, 0⟩ ok.head), .stream (.data ⟨c1, 0⟩ ok.body),
    .stream (.whole (.resp ⟨c1, 0⟩ ok))]
#guard streamIn (uploadsOf .default pieces) = streamOf .default pieces
#guard arrivedIn (uploadsOf .default pieces) ⟨c1, 0⟩ = some (post "6" (ascii "ab"))

/-! A body that arrives with its head is never arriving. -/

#guard uploadsOf .default [.accept c1, .recv c1 (postHead "2" ++ ascii "ab")] =
  [.stream (.whole (.req ⟨c1, 0⟩ (post "2" (ascii "ab"))))]

/-! The server answers when a part of the body has arrived, in two pieces. For `streamOf` this is
`junk`. -/

def refused : List NetEvent :=
  [.accept c1, .recv c1 (postHead "6" ++ ascii "ab"), .send c1 (noBytes.take 20),
    .send c1 (noBytes.drop 20), .close c1]

#guard uploadsOf .default refused =
  [.arriving ⟨c1, 0⟩ (post "6" (ascii "ab")), .early ⟨c1, 0⟩ (.complete no)]
#guard streamOf .default refused = [.whole (.junk ⟨c1, 0⟩)]

/-! Parts of such an answer leave. The event has all of it that has left. -/

#guard uploadsOf .default [.accept c1, .recv c1 (postHead "6"), .send c1 (okBytes.take 38),
    .send c1 (okBytes.drop 38)] =
  [.arriving ⟨c1, 0⟩ (post "6" []), .early ⟨c1, 0⟩ ⟨ok.head, ascii "he", false⟩,
    .early ⟨c1, 0⟩ (.complete ok)]

/-! It may not answer before the head has arrived, or twice. -/

#guard uploadsOf .default [.accept c1, .recv c1 ((postHead "6").take 20), .send c1 noBytes] =
  [.stream (.whole (.junk ⟨c1, 0⟩))]
#guard uploadsOf .default [.accept c1, .recv c1 (postHead "6"), .send c1 (noBytes ++ noBytes)] =
  [.arriving ⟨c1, 0⟩ (post "6" []), .early ⟨c1, 0⟩ (.complete no),
    .stream (.whole (.junk ⟨c1, 1⟩))]

/-! A complete request is answered, and then one that is arriving. Its number is 1. -/

#guard uploadsOf .default [.accept c1, .recv c1 (postHead "1" ++ ascii "x" ++ postHead "6"),
    .send c1 okBytes, .send c1 noBytes] =
  [.stream (.whole (.req ⟨c1, 0⟩ (post "1" (ascii "x")))), .arriving ⟨c1, 1⟩ (post "6" []),
    .stream (.head ⟨c1, 0⟩ ok.head), .stream (.data ⟨c1, 0⟩ ok.body),
    .stream (.whole (.resp ⟨c1, 0⟩ ok)), .early ⟨c1, 1⟩ (.complete no)]

/-! A client that waits for `100 Continue` gets it, or the answer. -/

def waitHead : Bytes :=
  ascii "POST /a HTTP/1.1\r\nHost: x\r\nContent-Length: 2\r\nExpect: 100-continue\r\n\r\n"
def waiting (body : Bytes) : Request :=
  { post "2" body with fields := (post "2" []).fields ++ [⟨ascii "Expect", ascii "100-continue"⟩] }

#guard uploadsOf .default [.accept c1, .recv c1 waitHead, .send c1 continueResponse,
    .recv c1 (ascii "ab"), .send c1 okBytes] =
  [.arriving ⟨c1, 0⟩ (waiting []), .stream (.whole (.req ⟨c1, 0⟩ (waiting (ascii "ab")))),
    .stream (.head ⟨c1, 0⟩ ok.head), .stream (.data ⟨c1, 0⟩ ok.body),
    .stream (.whole (.resp ⟨c1, 0⟩ ok))]
#guard uploadsOf .default [.accept c1, .recv c1 waitHead, .send c1 noBytes] =
  [.arriving ⟨c1, 0⟩ (waiting []), .early ⟨c1, 0⟩ (.complete no)]

/-! A chunked body. The data of a chunk counts as it arrives, also before the chunk is complete. The
sizes of the chunks, their extensions and the trailer fields are no data. A chunk without a size is
refused, also when data has arrived before it. -/

def chunkedHead : Bytes :=
  ascii "POST /a HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n"
def chunkedPost (body : Bytes) : Request :=
  { post "" body with
    fields := [⟨ascii "Host", ascii "x"⟩, ⟨ascii "Transfer-Encoding", ascii "chunked"⟩] }

#guard uploadsOf .default [.accept c1, .recv c1 (chunkedHead ++ ascii "3;a=b\r\nab"),
    .recv c1 (ascii "c\r"), .recv c1 (ascii "\n2\r\nde\r\n0\r\nT: "), .recv c1 (ascii "v\r\n\r\n")] =
  [.arriving ⟨c1, 0⟩ (chunkedPost (ascii "ab")), .arriving ⟨c1, 0⟩ (chunkedPost (ascii "abc")),
    .arriving ⟨c1, 0⟩ (chunkedPost (ascii "abcde")),
    .stream (.whole (.req ⟨c1, 0⟩ (chunkedPost (ascii "abcde"))))]
#guard uploadsOf .default [.accept c1, .recv c1 (chunkedHead ++ ascii "3\r\nabc\r\n"),
    .recv c1 (ascii "x\r\n")] =
  [.arriving ⟨c1, 0⟩ (chunkedPost (ascii "abc")), .stream (.whole (.bad ⟨c1, 0⟩ .malformed))]

end Wandler.UploadsTests
