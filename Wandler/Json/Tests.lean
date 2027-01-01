/-
Checked examples: what `Wandler/Json/Meaning.lean` says about concrete texts, computed with `Json.parse`
(`Json.parse_eq_some`), what `Json.encode` writes, and what `Request.json` reads. The tests of the Go
code (`json/json_test.go`, `mediatype_test.go`) have these cases and more.
-/
import Wandler.Json.Http

namespace Wandler.Tests.JsonTexts

open Wandler (Json)

/-- The value of a text in ASCII, where arrays and objects are nested at most three deep. -/
def parse (text : String) : Option Json := Json.parse 3 (ascii text)

/-! ## Values -/

#guard parse "null" = some .null
#guard parse " \t\r\n[ true , false ]\n" = some (.array [.bool true, .bool false])
#guard parse "[]" = some (.array [])
#guard parse "{}" = some (.object [])
#guard parse "{\"b\": 1, \"a\": \"x\"}" =
  some (.object [(ascii "b", .number (ascii "1")), (ascii "a", .string (ascii "x"))])
-- A number is kept as it is written.
#guard parse "-0.10e+05" = some (.number (ascii "-0.10e+05"))
#guard parse "1e999999999999" = some (.number (ascii "1e999999999999"))

/-! ## Strings -/

#guard parse "\"\\\"\\\\\\/\\b\\f\\n\\r\\t\"" = some (.string [0x22, 0x5C, 0x2F, 8, 12, 10, 13, 9])
#guard parse "\"\\u0041\\u00e9\\u20AC\"" = some (.string [0x41, 0xC3, 0xA9, 0xE2, 0x82, 0xAC])
-- The G clef of RFC 8259, 7.
#guard parse "\"\\uD834\\uDD1E\"" = some (.string [0xF0, 0x9D, 0x84, 0x9E])
#guard parse "\"\\u0000\"" = some (.string [0])
#guard Json.parse 0 [0x22, 0xC3, 0xA9, 0x22] = some (.string [0xC3, 0xA9])

/-! ## What the grammar allows, and is refused -/

#guard parse "{\"a\":1,\"a\":1}" = none
#guard parse "{\"a\":1,\"\\u0061\":2}" = none
#guard parse "{\"a\":1,\"A\":2}" ≠ none
#guard parse "\"\\ud800\"" = none
#guard parse "\"\\uDD1E\\uD834\"" = none
#guard parse "[[[1]]]" ≠ none
#guard parse "[[[[1]]]]" = none
#guard parse "[[{\"a\":[]}]]" = none

/-! ## What the grammar does not allow -/

#guard ["", " ", "nul", "True", "01", "-", "+1", "1.", ".5", "1e", "0x1", "[1,]", "[,1]", "[1 2]", "[1",
  "{\"a\"}", "{\"a\":}", "{\"a\":1,}", "{a:1}", "{1:1}", "'a'", "\"a", "\"\\x41\"", "\"\\u12g4\"", "[] []",
  "// a\n1", "\"\t\"", "NaN"].all fun text => parse text = none
-- A byte order mark, an octet that is no UTF-8, an encoding that is too long, and a surrogate.
#guard Json.parse 1 (0xEF :: 0xBB :: 0xBF :: ascii "[]") = none
#guard Json.parse 1 [0x22, 0xFF, 0x22] = none
#guard Json.parse 1 [0x22, 0xC0, 0xAF, 0x22] = none
#guard Json.parse 1 [0x22, 0xED, 0xA0, 0x80, 0x22] = none

/-! ## Writing -/

def encodesAs (value : Json) (text : String) : Bool := value.encode = ascii text

#guard encodesAs .null "null"
#guard encodesAs (.array [.bool true, .int (-12), .int 0]) "[true,-12,0]"
#guard encodesAs (.object [(ascii "a", .array []), (ascii "b", .object [])]) "{\"a\":[],\"b\":{}}"
#guard encodesAs (.string [0x22, 0x5C, 0x2F, 8, 10, 13, 9, 0x1F]) "\"\\\"\\\\/\\u0008\\n\\r\\t\\u001f\""
#guard (Json.string [0xC3, 0xA9]).encode = [0x22, 0xC3, 0xA9, 0x22]
-- What is not in UTF-8 is replaced, one octet at a time.
#guard encodesAs (.string [0x61, 0xFF, 0xC3, 0x62]) "\"a\\ufffd\\ufffdb\""

/-! ## Taking values apart -/

#guard (Json.number (ascii "-9223372036854775808")).int64? = some (-9223372036854775808)
#guard (Json.number (ascii "9223372036854775808")).int64? = none
#guard (Json.number (ascii "9223372036854775808")).int? = some 9223372036854775808
#guard (Json.number (ascii "1.0")).int? = none
#guard ((parse "{\"a\":{\"b\":\"c\"}}").map fun json => ((json.get (ascii "a")).get (ascii "b")).string?) =
  some (some (ascii "c"))
#guard ((parse "[1]").map fun json => json.get (ascii "a")) = some .null

/-! ## Requests -/

/-- A request with the body `1` and these values of `Content-Type`. -/
def withTypes (contentTypes : List String) : Request where
  method := ascii "POST"
  target := ascii "/"
  fields := contentTypes.map fun value => ⟨ascii "content-type", ascii value⟩
  body := ascii "1"

def isJson (contentTypes : List String) : Bool := (withTypes contentTypes).json = some (.int 1)

#guard isJson ["application/json"]
#guard isJson ["Application/JSON; charset=utf-8"]
#guard isJson ["application/json ;x"]
#guard !isJson []
#guard !isJson ["application/json", "application/json"]
#guard !isJson ["text/plain"]
#guard !isJson ["text/plain; application/json"]
#guard !isJson ["application/jsonp"]
#guard !isJson ["application/problem+json"]

end Wandler.Tests.JsonTexts
