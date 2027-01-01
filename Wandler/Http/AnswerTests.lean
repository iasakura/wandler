/-
Checked examples: what `readAnswer` and `Request.asSent` say about concrete bytes. The tests of the
function `Ask` (`httpclient_test.go`) have the same kinds of cases, and compare it with both.
-/
import Wandler.Http.AnswerAgree

namespace Wandler.AnswerTests

/-- The response to a `GET` in these bytes, if there is one. -/
def get (received : String) : Option Response := readAnswer (ascii "GET") (ascii received)

/-- A response without fields. -/
def plain (status : Nat) (body : String) : Option Response := some ⟨status, [], ascii body⟩

/-! The three ways to say where a body ends. What follows the response does not matter. -/

#guard get "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhi" = plain 200 "hi"
#guard get "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhi there" = plain 200 "hi"
#guard get "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1\r\nh\r\n1;x=y\r\ni\r\n0\r\nA: b\r\n\r\n" =
  plain 200 "hi"
#guard get "HTTP/1.1 200 \r\n\r\nhi" = plain 200 "hi"
#guard get "HTTP/1.0 200 OK\r\n\r\n" = plain 200 ""

/-! Responses without a body, whatever the fields say. -/

#guard get "HTTP/1.1 204 No Content\r\nContent-Length: 2\r\n\r\nhi" = plain 204 ""
#guard get "HTTP/1.1 304 Not Modified\r\nContent-Length: 2\r\n\r\n" = plain 304 ""
#guard readAnswer (ascii "HEAD") (ascii "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\n") = plain 200 ""

/-! Interim responses come before the response. -/

#guard get "HTTP/1.1 103 Early Hints\r\nLink: </a>\r\n\r\nHTTP/1.1 404 Not Found\r\nContent-Length: 0\r\n\r\n" =
  plain 404 ""
#guard get "HTTP/1.1 100 Continue\r\n\r\n" = none

/-! Fields are kept, except those about the message and the connection. -/

#guard get "HTTP/1.1 302 Found\r\nLocation: /b\r\nConnection: close\r\nDate: x\r\nContent-Length: 0\r\n\r\n" =
  some ⟨302, [⟨ascii "Location", ascii "/b"⟩], []⟩

/-! Responses that are cut off, or not valid, or that two readers could read in two ways. -/

#guard get "" = none
#guard get "HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\nhi" = none
#guard get "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nhi\r\n" = none
#guard get "HTTP/1.1 200 OK\r\nContent-Length: 2\r\nContent-Length: 3\r\n\r\nhi" = none
#guard get "HTTP/1.1 200 OK\r\nContent-Length: 2\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n" = none
#guard get "HTTP/1.0 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n" = none
#guard get "HTTP/2.0 200 OK\r\nContent-Length: 0\r\n\r\n" = none
#guard get "HTTP/1.1 20 OK\r\nContent-Length: 0\r\n\r\n" = none
#guard get "HTTP/1.1 200\r\nContent-Length: 0\r\n\r\n" = none

/-! Requests: what the server gets. -/

def order : Request where
  method := ascii "POST"
  target := ascii "/orders?dry=1"
  fields := [⟨ascii "accept", ascii "*/*"⟩]
  body := ascii "{}"

#guard (order.asSent (ascii "shop:80")).bytes =
  ascii "POST /orders?dry=1 HTTP/1.1\r\nhost: shop:80\r\naccept: */*\r\ncontent-length: 2\r\nconnection: close\r\n\r\n{}"
#guard ({ order with method := ascii "GET", body := [], fields := [⟨ascii "Host", ascii "a"⟩] }.asSent
    (ascii "shop:80")).bytes =
  ascii "GET /orders?dry=1 HTTP/1.1\r\nHost: a\r\nconnection: close\r\n\r\n"
#guard order.Askable (ascii "shop:80")
#guard ¬ order.Askable (ascii "a b")
#guard ¬ { order with method := ascii "CONNECT" }.Askable (ascii "shop:80")
#guard ¬ { order with target := ascii "/a b" }.Askable (ascii "shop:80")
#guard ¬ { order with fields := [⟨ascii "a", ascii "1\r\nb: 2"⟩] }.Askable (ascii "shop:80")
#guard ¬ { order with fields := [⟨ascii "content-length", ascii "0"⟩] }.Askable (ascii "shop:80")

end Wandler.AnswerTests
