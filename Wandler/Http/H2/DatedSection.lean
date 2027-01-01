/-
The header section of a response with `date`.

`responseSection` (`Wandler/Http/H2/Message.lean`) has no `date`, and the rules do not require one
of a server. RFC 9110 does, of a server with a clock (6.6.1). `datedSection` is `responseSection`
with that field, and a client reads the same response of it (`isResponse_datedSection`). The Go
function `h2ResponseFields` computes it (`Wandler/Proof/H2Message.lean`).
-/
module

public import Wandler.Http.H2.ReadMessage

@[expose] public section

namespace Wandler.H2

/-- RFC 9110, 6.6.1: the field `date` of a response that is sent at the time `now`. As in HTTP/1.1
(`Response.render`), there is none if the clock shows a time after the year 9999. -/
def dateFields (now : Nat) : List Field :=
  if now < endOfDates then [⟨ascii "date", httpDate now⟩] else []

/-- The header section that Wandler writes for a response at the time `now`: `responseSection` with
the date before the fields of the handler, which is the order of HTTP/1.1. -/
def datedSection (now : Nat) (response : Response) (sized : Bool := true) : List Field :=
  ⟨ascii ":status", Bytes.ofNat response.status⟩ ::
    ((if sized && !response.noBody then
          [⟨ascii "content-length", Bytes.ofNat response.body.length⟩] else []) ++ dateFields now ++
      response.sentFields.map fun field => ⟨Bytes.toLower field.name, field.value⟩)

theorem dateFields_valid {now : Nat} {field : Field} (mem : field ∈ dateFields now) :
    field.name = ascii "date" ∧ ValidField field := by
  unfold dateFields at mem
  split at mem
  · obtain rfl := List.mem_singleton.1 mem
    obtain ⟨-, -, value, trimmed⟩ := dateField_wellFormed now
    exact ⟨rfl, ⟨show ascii "date" ≠ [] by decide,
      show (ascii "date").all Byte.isToken = true by decide, value, trimmed⟩,
      show Bytes.toLower (ascii "date") = ascii "date" by decide⟩
  · cases mem

/-- A client reads the same response if fields called `date` are added after the status: they are
the framework's, and no part of a `Response`. -/
theorem IsResponse.insert_dates {method content : Bytes} {status : Field}
    {before dates after : List Field} {response : Response}
    (read : IsResponse method (status :: (before ++ after)) content response)
    (isDate : ∀ field ∈ dates, field.name = ascii "date" ∧ ValidField field) :
    IsResponse method (status :: (before ++ dates ++ after)) content response := by
  generalize section_eq : status :: (before ++ after) = fields at read
  obtain ⟨⟨code, split, three, isStatus, plain⟩, final, valid, noConnection, noTe, length,
    noLength⟩ := read
  rw [split] at section_eq
  obtain ⟨rfl, rfl⟩ := List.cons.inj section_eq
  have either : ∀ field ∈ before ++ dates ++ after, field ∈ before ++ after ∨ field ∈ dates := by
    intro field mem
    simp only [List.mem_append] at mem ⊢
    rcases mem with (h | h) | h
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)
  have noValues : Fields.values dates (ascii "content-length") = [] := by
    simp only [Fields.values, List.map_eq_nil_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
    intro field mem isLength
    rw [(isDate field mem).1] at isLength
    exact absurd isLength (by decide)
  have sameLength : Fields.values (before ++ dates ++ after) (ascii "content-length") =
      Fields.values (before ++ after) (ascii "content-length") := by
    rw [values_append, values_append, noValues, List.append_nil, ← values_append]
  have sameFields : (before ++ dates ++ after).filter (!·.isReserved) =
      (before ++ after).filter (!·.isReserved) := by
    have dropped : dates.filter (!·.isReserved) = [] := by
      rw [List.filter_eq_nil_iff]
      intro field mem
      rw [show field.isReserved = true by
        unfold Field.isReserved; rw [(isDate field mem).1]; decide]
      decide
    rw [List.filter_append, List.filter_append, dropped, List.append_nil, ← List.filter_append]
  rw [← sameFields]
  refine .response ⟨code, rfl, three, isStatus, fun field mem => ?_⟩ final (fun field mem => ?_)
    (fun field mem => ?_) (fun field mem => ?_) ?_ (by rw [sameLength]; exact noLength)
  · exact (either field mem).elim (plain field) fun h => isPseudo_wellFormed (isDate field h).2.1
  · exact (either field mem).elim (valid field) fun h => (isDate field h).2
  · refine (either field mem).elim (noConnection field) fun h => ?_
    rw [(isDate field h).1]
    exact ⟨by decide, fun isTe => absurd isTe (by decide)⟩
  · refine (either field mem).elim (noTe field) fun h => ?_
    rw [(isDate field h).1]
    decide
  · unfold ContentLengthIs at length ⊢
    rw [sameLength]
    exact length

/-- A client reads the response of `datedSection` as it reads that of `responseSection`
(`isResponse_responseSection`). -/
theorem isResponse_datedSection {method : Bytes} {v : Response} (now : Nat) (valid : v.Valid)
    (sized : Bool := true) :
    IsResponse method (datedSection now v sized) (v.onWire method).body (v.onWire method) :=
  (isResponse_responseSection valid sized).insert_dates fun _ mem => dateFields_valid mem

end Wandler.H2
