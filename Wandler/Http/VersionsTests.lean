/-
Checked examples: the history of a server whose connections speak HTTP/1.1 or HTTP/2.

`historyRun` is `historyOf` as a program (`historyRun_eq`). So these lines say what `historyOf` is
for some octets.
-/
import Wandler.Http.VersionsRun
import Wandler.Http.Tests
import Wandler.Http.H2.HpackTests

namespace Wandler.VersionsTests

open H2 (clientPreface Frame h2Run)
open H2.Tests (settingsOctets requestOctets responseOctets found)

/-! ## The version of a connection -/

#guard versionOf [] = .undecided
#guard versionOf (clientPreface.take 23) = .undecided
#guard versionOf clientPreface = .http2
#guard versionOf (clientPreface ++ settingsOctets) = .http2
#guard versionOf (ascii "G") = .http1
-- The methods `POST` and `PUT` differ from the preface at their second octet.
#guard versionOf (ascii "P") = .undecided
#guard versionOf (ascii "PO") = .http1
#guard versionOf (ascii "PRI * HTTP/1.1") = .http1

/-! ## Histories -/

/-- The exchange of `Wandler/Http/H2/HpackTests.lean` on the connection 2: a request of RFC 7541,
C.3.1, and a response of C.5.1. -/
def http2 : List NetEvent :=
  [.accept 2, .recv 2 (clientPreface ++ settingsOctets ++ requestOctets),
    .send 2 (settingsOctets ++ Frame.settingsAck.encode ++ responseOctets), .close 2]

-- A connection alone is read as `httpOf` reads it, or as `h2Of` does (`historyOf_single`).
#guard historyRun .default Tests.simple = httpOf .default Tests.simple
#guard historyRun .default http2 = h2Run .default http2
#guard historyRun .default http2 = [.req ⟨2, 1⟩ H2.Tests.get, .resp ⟨2, 1⟩ found]

/-- A connection of each version at the same time. The preface of the connection 2 comes in two
reads. -/
def both : List NetEvent :=
  [.accept 1, .accept 2, .recv 1 (Tests.get.take 9), .recv 2 (clientPreface.take 10),
    .recv 2 (clientPreface.drop 10 ++ settingsOctets ++ requestOctets),
    .recv 1 (Tests.get.drop 9),
    .send 2 (settingsOctets ++ Frame.settingsAck.encode ++ responseOctets),
    .send 1 (Tests.ok.render Tests.now false), .close 1, .close 2]

#guard historyRun .default both =
  [.req ⟨2, 1⟩ H2.Tests.get, .req ⟨1, 0⟩ Tests.getReq, .resp ⟨2, 1⟩ found,
    .resp ⟨1, 0⟩ Tests.sent]
-- The events of a connection are the history of that connection alone (`historyOf_conn`).
#guard (historyRun .default both).filter (·.conn = 2) = historyRun .default http2
#guard (historyRun .default both).filter (·.conn = 1) = historyRun .default Tests.simple
-- The history is well-formed. It is not in the order of HTTP/1.1: the first request of the
-- connection 2 has the number of its stream, 1. So a server of both versions keeps a `Contract`,
-- and no `OrderedContract`.
#guard Wf (historyRun .default both)
#guard ¬ InOrder (historyRun .default both)

-- Nothing is read while the version is not known. The first 18 octets of the preface are a
-- whole head of HTTP/1.1, which `httpOf` refuses at once. They may still become the preface.
#guard httpOf .default [.recv 1 (clientPreface.take 18)] = [.bad ⟨1, 0⟩ .malformed]
#guard historyRun .default [.recv 1 (clientPreface.take 18)] = []
-- The octets after them decide. If they are not those of the preface, the connection speaks
-- HTTP/1.1, and all that the client has sent on it is read.
#guard historyRun .default [.recv 1 (clientPreface.take 18), .recv 1 (ascii "x")] =
  [.bad ⟨1, 0⟩ .malformed]
-- If they are, it speaks HTTP/2.
#guard historyRun .default
    [.recv 1 (clientPreface.take 18),
      .recv 1 (clientPreface.drop 18 ++ settingsOctets ++ requestOctets)] =
  [.req ⟨1, 1⟩ H2.Tests.get]

def post : Request :=
  { method := ascii "POST", target := ascii "/a",
    fields := [⟨ascii "Host", ascii "x"⟩, ⟨ascii "Content-Length", ascii "2"⟩],
    body := ascii "hi" }

-- A request of HTTP/1.1 whose first octet is that of the preface.
#guard historyRun .default
    [.recv 1 (ascii "P"),
      .recv 1 (ascii "OST /a HTTP/1.1\r\nHost: x\r\nContent-Length: 2\r\n\r\nhi")] =
  [.req ⟨1, 0⟩ post]

-- The server may send nothing before it knows the version: it could not say what it sends.
#guard historyRun .default [.accept 1, .send 1 settingsOctets] = [.junk ⟨1, 0⟩]

/-- The response of HTTP/1.1 to octets that are no request. -/
def refusal : Bytes := (Response.refusal .malformed).render Tests.now true

#guard historyRun .default [.recv 1 (clientPreface.take 18), .send 1 refusal] = [.junk ⟨1, 0⟩]
#guard ¬ Wf (historyRun .default
    [.recv 1 (clientPreface.take 18), .send 1 refusal, .recv 1 (ascii "x")])
-- After the octet that decides, the same response is allowed.
#guard historyRun .default
    [.recv 1 (clientPreface.take 18), .recv 1 (ascii "x"), .send 1 refusal] =
  [.bad ⟨1, 0⟩ .malformed, .resp ⟨1, 0⟩ (.refusal .malformed)]

end Wandler.VersionsTests
