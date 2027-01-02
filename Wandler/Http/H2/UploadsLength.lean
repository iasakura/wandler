/-
How long the content of a request over HTTP/2 may be, by its header section. A server needs that when a
handler gets the request before its content has arrived (`h2Head` in `h2message.go`).

* `Sized`: what the client has said of the length of the content.
* `Opens`: the request that a header section begins, and the contents that it may have.
* `Opens.begins`, `Opens.whole`, `Opens.malformed`, `Opens.tooLong`: what the request is when more of its
  content, or all of it, has arrived.
-/
module

public import Wandler.Http.H2.Uploads
public import Wandler.Http.H2.UploadsFacts
public import Wandler.Http.H2.ReadMessage

@[expose] public section

namespace Wandler.H2

/-- If `sized` is true, the first Content-Length of `fields` says that the content has `length` octets, or it
is no number. If not, there is none. -/
def Sized (fields : List Field) (sized : Bool) (length : Nat) : Prop :=
  (sized = false ∧ ∀ field ∈ fields, Bytes.toLower field.name ≠ ascii "content-length") ∨
    (sized = true ∧ ∃ field ∈ fields, Bytes.toLower field.name = ascii "content-length" ∧
      ∀ n, Bytes.toNat? field.value = some n → n = length)

/-- `fields` is the header section of the request `request` without its content. If `sized` is true, its
content has `length` octets. Otherwise it may have any length that the server allows. -/
structure Opens (limits : Limits) (fields : List Field) (request : Request) (sized : Bool)
    (length : Nat) : Prop where
  reads : ∀ content : Bytes, content.length ≤ limits.body →
    readRequest limits fields content =
      if sized = true → content.length = length then .ok { request with body := content }
      else .error .malformed
  small : sized = true → length ≤ limits.body
  head : Hpack.listSize fields ≤ limits.head

theorem readMessage_sized {fields : List Field} {sized : Bool} {length : Nat}
    (isSized : Sized fields sized length) {whole : Bytes} {request : Request}
    (isLength : sized = true → whole.length = length) (made : readMessage fields whole = some request)
    (content : Bytes) :
    readMessage fields content =
      if sized = true → content.length = length then some { request with body := content } else none := by
  have same : sized = true → ∀ n, ContentLengthIs (fields.dropWhile isPseudo) n → n = length := by
    intro isTrue n isN
    rcases isSized with ⟨isFalse, -⟩ | ⟨-, field, mem, isName, says⟩
    · rw [isFalse] at isTrue; cases isTrue
    have notPseudo : isPseudo field = false := by
      cases is : isPseudo field with
      | false => rfl
      | true =>
        unfold isPseudo at is
        cases name : field.name with
        | nil => rw [name] at is; simp at is
        | cons b rest =>
          rw [name] at is isName
          have isColon : b = 0x3a := by simpa using is
          subst isColon
          have first := congrArg List.head? isName
          have isHead : (Bytes.toLower (0x3a :: rest)).head? = some 0x3a := by
            simp [Bytes.toLower, Byte.toLower]
          rw [isHead] at first
          exact absurd first (by decide)
    have isRegular : field ∈ fields.dropWhile isPseudo := by
      have split : field ∈ fields.takeWhile isPseudo ++ fields.dropWhile isPseudo := by
        rw [List.takeWhile_append_dropWhile]; exact mem
      rcases List.mem_append.1 split with first | rest
      · have := List.all_eq_true.1 (List.all_takeWhile (p := isPseudo) (l := fields)) field first
        rw [notPseudo] at this; cases this
      · exact rest
    refine says n (isN field.value ?_)
    unfold Fields.values
    exact List.mem_map.2 ⟨field, List.mem_filter.2 ⟨isRegular, by simpa using isName⟩, rfl⟩
  have any : sized = false → ∀ n, ContentLengthIs (fields.dropWhile isPseudo) n := by
    intro isFalse n value mem
    rcases isSized with ⟨-, none⟩ | ⟨isTrue, -⟩
    · unfold Fields.values at mem
      obtain ⟨field, isField, -⟩ := List.mem_map.1 mem
      obtain ⟨isRegular, isName⟩ := List.mem_filter.1 isField
      exact absurd (by simpa using isName) (none field (List.dropWhile_subset _ isRegular))
    · rw [isFalse] at isTrue; cases isTrue
  unfold readMessage at made ⊢
  dsimp only at made ⊢
  split at made
  case h_2 => cases made
  next method scheme path isMethod isScheme isPath =>
  split at made
  case isFalse => cases made
  next checks =>
  cases made
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, isContent, h10⟩ := checks
  have iff : ContentLengthIs (fields.dropWhile isPseudo) content.length ↔
      (sized = true → content.length = length) := by
    constructor
    · exact fun is isTrue => same isTrue _ is
    · intro is
      cases h : sized with
      | false => exact any h _
      | true => rw [is h, ← isLength h]; exact isContent
  by_cases is : sized = true → content.length = length
  · rw [ite_eq_left is, ite_eq_left ⟨h1, h2, h3, h4, h5, h6, h7, h8, iff.2 is, h10⟩]
  · rw [ite_eq_right is, ite_eq_right fun checks => is (iff.1 checks.2.2.2.2.2.2.2.2.1)]

theorem Sized.opens {limits : Limits} {fields : List Field} {sized : Bool} {length : Nat}
    (isSized : Sized fields sized length) (small : sized = true → length ≤ limits.body)
    (head : Hpack.listSize fields ≤ limits.head) {whole : Bytes} {request : Request}
    (isLength : sized = true → whole.length = length)
    (made : readMessage fields whole = some request) : Opens limits fields request sized length where
  reads content fits := by
    unfold readRequest
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      readMessage_sized isSized isLength made content]
    by_cases is : sized = true → content.length = length
    · rw [ite_eq_left is, ite_eq_left is]
    · rw [ite_eq_right is, ite_eq_right is]
  small := small
  head := head

variable {limits : Limits} {fields : List Field} {request : Request} {sized : Bool} {length : Nat}

/-- The request goes on with its content. -/
theorem Opens.begins (opens : Opens limits fields request sized length) (content : Bytes) :
    Begins limits fields content { request with body := content } := by
  have reads : readRequest limits fields (List.replicate (if sized then length else 0) 0) =
      .ok { request with body := List.replicate (if sized then length else 0) 0 } := by
    rw [opens.reads _ (by
      rw [List.length_replicate]
      cases h : sized with
      | true => simpa using opens.small h
      | false => simp), ite_eq_left (by
      intro h; rw [List.length_replicate, h]; rfl)]
  refine ⟨{ request with body := List.replicate (if sized then length else 0) 0 }, ?_, rfl⟩
  have arrives := readRequest_arrives limits fields (List.replicate (if sized then length else 0) 0)
  rw [reads] at arrives
  exact arrives

/-- The content has the length that the client has said. -/
theorem Opens.whole (opens : Opens limits fields request sized length) {content : Bytes}
    (fits : content.length ≤ limits.body) (isLength : sized = true → content.length = length) :
    readRequest limits fields content = .ok { request with body := content } := by
  rw [opens.reads content fits, ite_eq_left isLength]

theorem Opens.malformed (opens : Opens limits fields request sized length) {content : Bytes}
    (fits : content.length ≤ limits.body) (isSized : sized = true) (other : content.length ≠ length) :
    readRequest limits fields content = .error .malformed := by
  rw [opens.reads content fits, ite_eq_right fun is => other (is isSized)]

end Wandler.H2
