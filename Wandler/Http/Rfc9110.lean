/-
RFC 9110, "HTTP Semantics": the rules that the syntax of HTTP/1.1 messages (RFC 9112) refers to.

Each definition is one rule of the RFC, under the number of its section, with the rule as the RFC
prints it. The notation is that of `Wandler/Http/Abnf.lean`. This file has no theorems.
-/
module

public import Wandler.Http.Rfc3986

@[expose] public section

namespace Wandler.Rfc9110

open Rule Rfc5234

/-! ## 4. Identifiers in HTTP -/

/-- 4.1: `absolute-path = 1*( "/" segment )` -/
def absolutePath : Rule := many1 ("/" ++ Rfc3986.segment)

/-- 4.1: `uri-host = <host, see [URI], Section 3.2.2>` -/
def uriHost : Rule := Rfc3986.host

/-! ## 5. Fields -/

/-- 5.6.2: `tchar = "!" / "#" / "$" / "%" / "&" / "'" / "*" / "+" / "-" / "." / "^" / "_" / "`" /
"|" / "~" / DIGIT / ALPHA ; any VCHAR, except delimiters` -/
def tchar : Rule :=
  "!" ||| "#" ||| "$" ||| "%" ||| "&" ||| "'" ||| "*" ||| "+" ||| "-" ||| "." ||| "^" ||| "_"
  ||| "`" ||| "|" ||| "~" ||| DIGIT ||| ALPHA

/-- 5.6.2: `token = 1*tchar` -/
def token : Rule := many1 tchar

/-- 5.1: `field-name = token` -/
def fieldName : Rule := token

/-- 5.6.3: `OWS = *( SP / HTAB ) ; optional whitespace` -/
def OWS : Rule := many (SP ||| HTAB)

/-- 5.6.3: `BWS = OWS ; "bad" whitespace` -/
def BWS : Rule := OWS

/-- 5.5: `obs-text = %x80-FF` -/
def obsText : Rule := range 0x80 0xFF

/-- 5.5: `field-vchar = VCHAR / obs-text` -/
def fieldVchar : Rule := VCHAR ||| obsText

/-- 5.5: `field-content = field-vchar [ 1*( SP / HTAB / field-vchar ) field-vchar ]` -/
def fieldContent : Rule := fieldVchar ++ opt (many1 (SP ||| HTAB ||| fieldVchar) ++ fieldVchar)

/-- 5.5: `field-value = *field-content` -/
def fieldValue : Rule := many fieldContent

/-- 5.6.4: `qdtext = HTAB / SP / %x21 / %x23-5B / %x5D-7E / obs-text` -/
def qdtext : Rule :=
  HTAB ||| SP ||| range 0x21 0x21 ||| range 0x23 0x5B ||| range 0x5D 0x7E ||| obsText

/-- 5.6.4: `quoted-pair = "\" ( HTAB / SP / VCHAR / obs-text )` -/
def quotedPair : Rule := "\\" ++ (HTAB ||| SP ||| VCHAR ||| obsText)

/-- 5.6.4: `quoted-string = DQUOTE *( qdtext / quoted-pair ) DQUOTE` -/
def quotedString : Rule := DQUOTE ++ many (qdtext ||| quotedPair) ++ DQUOTE

/-- 5.6.1.2, the first part of the rule below: `*( OWS "," OWS [ element ] )`, with the elements
that it has, in order. -/
inductive IsListTail (element : Rule) : Bytes → List Bytes → Prop
  | nil : IsListTail element [] []
  | empty {before after rest : Bytes} {elements : List Bytes} :
      OWS before → OWS after → IsListTail element rest elements →
      IsListTail element (before ++ ascii "," ++ after ++ rest) elements
  | element {before after first rest : Bytes} {elements : List Bytes} :
      OWS before → OWS after → element first → IsListTail element rest elements →
      IsListTail element (before ++ ascii "," ++ after ++ first ++ rest) (first :: elements)

/-- 5.6.1.2: a recipient reads `#element` as `[ element ] *( OWS "," OWS [ element ] )`: "A
recipient MUST parse and ignore a reasonable number of empty list elements". `IsList element
value elements` says that `value` is such a list, with these elements, in order. -/
inductive IsList (element : Rule) : Bytes → List Bytes → Prop
  | empty {rest : Bytes} {elements : List Bytes} :
      IsListTail element rest elements → IsList element rest elements
  | element {first rest : Bytes} {elements : List Bytes} :
      element first → IsListTail element rest elements →
      IsList element (first ++ rest) (first :: elements)

/-- 5.3, on field lines with the same name: "a recipient MAY combine multiple field lines within a
field section that have the same field name into one field line, without changing the semantics of
the message, by appending each subsequent field line value to the initial field line value in order,
separated by a comma (",") and optional whitespace". The values `values` of these lines, as one. -/
def combined (values : List Bytes) : Bytes := (ascii ", ").intercalate values

/-- 5.6.7: `day-name = %s"Mon" / %s"Tue" / %s"Wed" / %s"Thu" / %s"Fri" / %s"Sat" / %s"Sun"` -/
def dayName : Rule :=
  exact "Mon" ||| exact "Tue" ||| exact "Wed" ||| exact "Thu" ||| exact "Fri" ||| exact "Sat"
  ||| exact "Sun"

/-- 5.6.7: `day = 2DIGIT` -/
def day : Rule := times 2 DIGIT

/-- 5.6.7: `month = %s"Jan" / %s"Feb" / %s"Mar" / %s"Apr" / %s"May" / %s"Jun" / %s"Jul" / %s"Aug" /
%s"Sep" / %s"Oct" / %s"Nov" / %s"Dec"` -/
def month : Rule :=
  exact "Jan" ||| exact "Feb" ||| exact "Mar" ||| exact "Apr" ||| exact "May" ||| exact "Jun"
  ||| exact "Jul" ||| exact "Aug" ||| exact "Sep" ||| exact "Oct" ||| exact "Nov" ||| exact "Dec"

/-- 5.6.7: `year = 4DIGIT` -/
def year : Rule := times 4 DIGIT

/-- 5.6.7: `date1 = day SP month SP year ; e.g., 02 Jun 1982` -/
def date1 : Rule := day ++ SP ++ month ++ SP ++ year

/-- 5.6.7: `hour = 2DIGIT`, `minute = 2DIGIT`, `second = 2DIGIT`, and
`time-of-day = hour ":" minute ":" second ; 00:00:00 - 23:59:60 (leap second)` -/
def timeOfDay : Rule := times 2 DIGIT ++ ":" ++ times 2 DIGIT ++ ":" ++ times 2 DIGIT

/-- 5.6.7: `IMF-fixdate = day-name "," SP date1 SP time-of-day SP GMT`, where `GMT = %s"GMT"`. "When a
sender generates a field that contains one or more timestamps defined as HTTP-date, the sender MUST
generate those timestamps in the IMF-fixdate format." The other formats of `HTTP-date` are obsolete. -/
def imfFixdate : Rule := dayName ++ "," ++ SP ++ date1 ++ SP ++ timeOfDay ++ SP ++ exact "GMT"

/-! ## 7. Routing HTTP Messages -/

/-- 7.2: `Host = uri-host [ ":" port ]` -/
def host : Rule := uriHost ++ opt (":" ++ Rfc3986.port)

/-! ## 8. Representation Data and Metadata -/

/-- 8.6: `Content-Length = 1*DIGIT` -/
def contentLength : Rule := many1 DIGIT

/-! ## 10. Message Context -/

/-- 10.1.4: `transfer-parameter = token BWS "=" BWS ( token / quoted-string )` -/
def transferParameter : Rule := token ++ BWS ++ "=" ++ BWS ++ (token ||| quotedString)

/-- 10.1.4: `transfer-coding = token *( OWS ";" OWS transfer-parameter )` -/
def transferCoding : Rule := token ++ many (OWS ++ ";" ++ OWS ++ transferParameter)

end Wandler.Rfc9110
