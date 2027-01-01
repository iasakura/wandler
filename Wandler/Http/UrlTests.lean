/-
Checked examples: what `Wandler/Http/Url.lean` says about concrete targets and forms. The tests of the
Go code (`url_test.go`) use the same cases.
-/
import Wandler.Http.UrlFacts

namespace Wandler.Tests.Url

def segments (target : String) : Option (List Bytes) :=
  Request.pathSegments { method := ascii "GET", target := ascii target, fields := [], body := [] }

def segmentsAre (target : String) (expected : List String) : Bool :=
  segments target = some (expected.map ascii)

#guard segmentsAre "/" [""]
#guard segmentsAre "/docs" ["docs"]
#guard segmentsAre "/docs/" ["docs", ""]
#guard segmentsAre "//docs" ["", "docs"]
#guard segmentsAre "/docs/plan?x=/1" ["docs", "plan"]
#guard segmentsAre "/a%20b/%7e+%7E" ["a b", "~+~"]
-- `%2F` does not separate segments, and what is decoded is not decoded again.
#guard segmentsAre "/a%2Fb/c" ["a/b", "c"]
#guard segmentsAre "/%252F" ["%2F"]
-- Dots are names like others.
#guard segmentsAre "/a/../%2e%2E" ["a", "..", ".."]
#guard segments "/%00%ff" = some [[0, 255]]
-- A URL has the same segments as its path.
#guard segmentsAre "http://host:80/a%20b/c?x=1" ["a b", "c"]
#guard segmentsAre "HTTPS://host" [""]
#guard segmentsAre "http://host?x=/1" [""]
-- No reading: a bad `%`, a fragment, and targets that are not for a path.
#guard segments "/%" = none
#guard segments "/a%2" = none
#guard segments "/a%2/b" = none
#guard segments "/a%2g" = none
#guard segments "/a#b" = none
#guard segments "*" = none
#guard segments "docs" = none
#guard segments "host:80" = none
#guard segments "http:///a" = none
#guard segments "ftp://host/a" = none

def query (target : String) : Option (List Param) :=
  Request.query { method := ascii "GET", target := ascii target, fields := [], body := [] }

def queryIs (target : String) (expected : List (String × String)) : Bool :=
  query target = some (expected.map fun (name, value) => ⟨ascii name, ascii value⟩)

#guard queryIs "/a" []
#guard queryIs "/a?" []
#guard queryIs "/a?x=1&y=2&x=3" [("x", "1"), ("y", "2"), ("x", "3")]
#guard queryIs "http://host?x=1" [("x", "1")]
#guard queryIs "/a?x=a+b%2Bc%20d" [("x", "a b+c d")]
#guard queryIs "/a?x%3D=%26%3d" [("x=", "&=")]
#guard queryIs "/a?x&=y&x=&&x=a=b?c&" [("x", ""), ("", "y"), ("x", ""), ("x", "a=b?c")]
#guard queryIs "/a?x=1;y=2" [("x", "1;y=2")]
#guard query "/a?x=1&y=%" = none
#guard query "/a?%x=1" = none
#guard query "*" = none

def form (contentType body : String) : Option (List Param) :=
  Request.form
    { method := ascii "POST", target := ascii "/", body := ascii body
      fields := [⟨ascii "content-TYPE", ascii contentType⟩] }

#guard form "application/x-www-form-urlencoded" "a=1&b=x+y" =
  some [⟨ascii "a", ascii "1"⟩, ⟨ascii "b", ascii "x y"⟩]
#guard form "Application/X-WWW-Form-Urlencoded ; charset=UTF-8" "" = some []
#guard form "application/x-www-form-urlencoded" "a=%" = none
#guard form "text/plain" "a=1" = none
#guard form "application/x-www-form-urlencoded-2" "a=1" = none
#guard Request.form
  { method := ascii "POST", target := ascii "/", fields := [], body := ascii "a=1" } = none

#guard Param.values [⟨ascii "x", ascii "1"⟩, ⟨ascii "X", ascii "2"⟩, ⟨ascii "x", ascii "3"⟩] (ascii "x") =
  [ascii "1", ascii "3"]

def fields : List Field :=
  [⟨ascii "Accept", ascii "a"⟩, ⟨ascii "accept", ascii "b"⟩, ⟨ascii "Host", ascii "h"⟩]

#guard Request.header { method := [], target := [], fields, body := [] } (ascii "ACCEPT") =
  [ascii "a", ascii "b"]
#guard Request.header { method := [], target := [], fields, body := [] } (ascii "Accep") = []

#guard encodePath [ascii "a b", ascii "c/d%", []] = ascii "/a%20b/c%2Fd%25/"
#guard encodeForm [⟨ascii "a b", ascii "=&"⟩, ⟨[], []⟩] = ascii "a+b=%3D%26&="

end Wandler.Tests.Url
