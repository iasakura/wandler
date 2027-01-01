/-
The type of the body of a request.
-/
module

public import Wandler.Http.Url

@[expose] public section

namespace Wandler

/-- The value of a `Content-Type` field is the media type `mediaType`, which is in lower case, with any
parameters. "The type and subtype tokens are case-insensitive" (RFC 9110, 8.3.1). -/
def isMediaType (mediaType contentType : Bytes) : Bool :=
  Bytes.toLower (Bytes.trim ((Bytes.splitAt Byte.semicolon contentType).headD [])) = mediaType

/-- The request says with one `Content-Type` field that its body has the type `mediaType`. -/
def Request.hasType (r : Request) (mediaType : Bytes) : Bool :=
  match Fields.values r.fields (ascii "content-type") with
  | [contentType] => isMediaType mediaType contentType
  | _ => false

end Wandler
