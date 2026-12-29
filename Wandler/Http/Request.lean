/-
What handlers ask of a request: its route and its cookies.
-/
module

public import Wandler.Http.Cut

@[expose] public section

namespace Wandler

/-- What follows `pre` in the target, if the request has this method and its target starts so. -/
def Request.match? (r : Request) (method pre : Bytes) : Option Bytes :=
  if r.method = method ∧ pre <+: r.target then some (r.target.drop pre.length) else none

/-- The value in the first of `pairs` that has the form `name=value`. -/
def cookieValue (name : Bytes) : List Bytes → Bytes
  | [] => []
  | pair :: pairs =>
    match cutByte 61 (Bytes.trim pair) with
    | some (key, value) => if key = name then value else cookieValue name pairs
    | none => cookieValue name pairs

/-- The value of the first cookie with this name, or nothing. Clients send one field with all
cookies, separated by semicolons (RFC 6265). -/
def Request.cookie (r : Request) (name : Bytes) : Bytes :=
  cookieValue name (Bytes.splitAt 59 ((Fields.values r.fields (ascii "cookie")).headD []))

theorem cookieValue_cons {name pair key value : Bytes} {pairs : List Bytes} {ok : Bool}
    (h : cutByte 61 (Bytes.trim pair) = if ok then some (key, value) else none) :
    cookieValue name (pair :: pairs) =
      if ok ∧ key = name then value else cookieValue name pairs := by
  rw [cookieValue.eq_2, h]
  cases ok <;> simp

end Wandler
