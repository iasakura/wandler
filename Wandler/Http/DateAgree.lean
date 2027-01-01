/-
What the server sends has a `Date`, in the format of the RFC. A client reads it off the tree of the
response, not off what the handler answered: `Response.onWire` has no date (see there).
-/
module

public import Wandler.Http.Unique
public import Wandler.Http.DateFacts

@[expose] public section

namespace Wandler
open Rfc9110 Rfc9112

/-- What the server writes at the time `now`, read by the rules of the RFC, has one `Date` field. Its
value is the date and time of `now`, written as an `IMF-fixdate`. -/
theorem render_date {method : Bytes} {v : Response} {now : Nat} {closing : Bool}
    {tree : Rfc9112.Response} (valid : v.Valid) (clock : now < endOfDates)
    (response : IsResponse method (v.render now closing (method = ascii "HEAD")) tree) :
    Fields.values tree.fields (ascii "date") = [httpDate now] ∧ imfFixdate (httpDate now) := by
  refine ⟨?_, httpDate_imfFixdate clock⟩
  obtain ⟨startLine, lines, bodyBytes, line, fields, _, _, message, hline, hfields, -, -, rfl⟩ :=
    response.inv
  -- The head is that of `renderedFields`, and a head has one list of fields.
  have cut := splitHead_renderHead (statusLine_plain v)
    (renderedFields_wellFormed now closing valid (method = ascii "HEAD"))
    (sentBody v (method = ascii "HEAD"))
  rw [← render_eq now closing v (decide (method = ascii "HEAD")), message, section_eq,
    splitHead_joinLines hline.plain hfields.plain] at cut
  have same := readLines_renderHead (statusLine_plain v)
    (renderedFields_wellFormed now closing valid (method = ascii "HEAD"))
  rw [← (Prod.mk.inj (Option.some.inj cut)).1,
    readLines_iff.2 ⟨lines, rfl, hline.plain, hfields⟩] at same
  obtain rfl : fields = _ := congrArg Prod.snd (Option.some.inj same)
  rw [(values_rendered now closing valid _).2.2, ite_eq_left clock]

end Wandler
