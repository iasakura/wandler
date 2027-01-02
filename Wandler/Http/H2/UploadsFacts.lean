/-
Facts about the requests that are arriving on a connection of HTTP/2
(`Wandler/Http/H2/Uploads.lean`).

* `beginning_iff`: `beginning` is the one request that `Begins` says.
* `beginning_eq_readRequest`: it is a program.
* `Uploading.run_of_right`: a server that answers only complete requests adds the events of
  `Wandler/Http/H2/Stream.lean`, and the requests that were arriving.
-/
module

public import Wandler.Http.H2.ReadMessage
public import Wandler.Http.H2.StreamFacts
public import Wandler.Http.H2.Uploads
public import Wandler.Http.UploadsFacts

@[expose] public section

namespace Wandler.H2

variable {limits : Limits} {hpack : Compression}

/-! ## What has arrived of a request -/

/-- At most one request has arrived. -/
theorem Begins.unique {fields : List Field} {content : Bytes} {r r' : Request}
    (h : Begins limits fields content r) (h' : Begins limits fields content r') : r = r' := by
  obtain ⟨whole, ⟨isRequest, -⟩, rfl⟩ := h
  obtain ⟨whole', ⟨isRequest', -⟩, rfl⟩ := h'
  generalize whole.body = body at isRequest
  generalize whole'.body = body' at isRequest'
  obtain ⟨isSection, -⟩ := isRequest
  obtain ⟨isSection', -⟩ := isRequest'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := isSection.unique isSection'
  rfl

theorem beginning_iff {fields : List Field} {content : Bytes} {r : Request} :
    beginning limits fields content = some r ↔ Begins limits fields content r := by
  unfold beginning
  constructor
  · intro h
    split at h
    · next found => cases h; exact found.choose_spec
    · cases h
  · intro h
    have found : ∃ r, Begins limits fields content r := ⟨r, h⟩
    rw [dite_eq_left found]
    exact congrArg some (found.choose_spec.unique h)

theorem beginning_none {fields : List Field} {content : Bytes} :
    beginning limits fields content = none ↔ ∀ r, ¬ Begins limits fields content r := by
  rw [Option.eq_none_iff_forall_ne_some]
  exact forall_congr' fun r => not_congr beginning_iff

/-- A request that is complete had begun, and with the same head. -/
theorem begins_of_arrives {fields : List Field} {content : Bytes} {whole : Request}
    (arrives : Arrives limits fields content (.ok whole)) (before : Bytes) :
    Begins limits fields before { whole with body := before } := by
  have isBody := arrives.1.body_eq
  subst isBody
  exact ⟨whole, arrives, rfl⟩

/-- More content is more of the same request. -/
theorem Begins.more {fields : List Field} {content : Bytes} {r : Request}
    (h : Begins limits fields content r) (more : Bytes) :
    Begins limits fields more { r with body := more } := by
  obtain ⟨whole, arrives, rfl⟩ := h
  exact ⟨whole, arrives, rfl⟩

theorem Begins.body {fields : List Field} {content : Bytes} {r : Request}
    (h : Begins limits fields content r) : r.body = content := by
  obtain ⟨whole, -, rfl⟩ := h; rfl

/-- The length that the header section says, or else 0. -/
def saidLength (fields : List Field) : Nat :=
  match Fields.values fields (ascii "content-length") with
  | value :: _ => (Bytes.toNat? value).getD 0
  | [] => 0

theorem values_pseudo {pseudo regular : List Field} (isPseudo : ∀ field ∈ pseudo,
    H2.isPseudo field = true) :
    Fields.values (pseudo ++ regular) (ascii "content-length") =
      Fields.values regular (ascii "content-length") := by
  have none : Fields.values pseudo (ascii "content-length") = [] := by
    unfold Fields.values
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro field mem same
    have same : Bytes.toLower field.name = ascii "content-length" := by simpa using same
    have colon := isPseudo field mem
    unfold H2.isPseudo at colon
    have colon : field.name.head? = some 0x3a := by simpa using colon
    cases isName : field.name with
    | nil => rw [isName] at colon; cases colon
    | cons first rest =>
      rw [isName] at colon same
      cases colon
      exact absurd same (by
        unfold Bytes.toLower
        rw [List.map_cons]
        intro same
        exact absurd (congrArg List.head? same) (by
          rw [List.head?_cons]; decide))
  unfold Fields.values at none ⊢
  rw [List.filter_append, List.map_append, none, List.nil_append]

/-- `beginning` is the request that the header section is with some content that is as long as it
says. -/
theorem beginning_eq_readRequest (limits : Limits) (fields : List Field) (content : Bytes) :
    beginning limits fields content =
      match readRequest limits fields (List.replicate (saidLength fields) 0) with
      | .ok whole => some { whole with body := content }
      | .error _ => none := by
  split
  · next whole read =>
    rw [beginning_iff]
    have both := readRequest_iff.1 read
    refine ⟨whole, ?_, rfl⟩
    rw [both.1.body_eq]; exact both
  · next why read =>
    rw [beginning_none]
    rintro r ⟨whole, ⟨isRequest, supported⟩, -⟩
    have fits := supported.body
    generalize whole.body = body at isRequest fits
    obtain ⟨isSection, valid, noConnection, agrees, length⟩ := isRequest
    next regular method path authority =>
    obtain ⟨pseudo, scheme, split, plain, perm, rest⟩ := isSection
    have same : Fields.values fields (ascii "content-length") =
        Fields.values regular (ascii "content-length") := by
      rw [split]
      exact values_pseudo fun field mem => controlData_isPseudo field (perm.subset mem)
    have isLength : ContentLengthIs regular (List.replicate (saidLength fields) (0 : Byte)).length ∧
        saidLength fields ≤ limits.body := by
      rw [List.length_replicate]
      unfold saidLength
      rw [same]
      cases values : Fields.values regular (ascii "content-length") with
      | nil => exact ⟨fun value mem => (by rw [values] at mem; cases mem), Nat.zero_le _⟩
      | cons value more =>
        have said := length value (by rw [values]; exact List.mem_cons_self)
        dsimp only
        rw [said]
        exact ⟨length, fits⟩
    have read' : readRequest limits fields (List.replicate (saidLength fields) 0) = .ok
        ⟨method, path, handlerFields authority regular, List.replicate (saidLength fields) 0,
          ascii "HTTP/2.0"⟩ :=
      readRequest_iff.2 ⟨.request ⟨pseudo, scheme, split, plain, perm, rest⟩ valid noConnection
        agrees isLength.1, supported.head, supported.scheme, supported.host, supported.length, by
          rw [List.length_replicate]; exact isLength.2⟩
    rw [read'] at read; cases read

end Wandler.H2
