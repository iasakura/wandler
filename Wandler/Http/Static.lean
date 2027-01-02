/-
Files that are a part of the program, such as a style sheet, as the Go package static serves them
(`Wandler/Proof/Static.lean`): a browser that has the file already gets a 304 without the content (RFC 9110, 13.1.2 and
15.4.5).

* `StaticFile.response_cases`: a response is the whole content, or a 304 if the request names the tag of this content;
* `names_writeTags`: what "the request names a tag" means for a list of tags as the RFC writes it;
* `StaticFile.response_tag`: the tag that came with a response gets a 304 from every server with the same content;
* `StaticFile.not_modified_digest`: a 304 to a tag of another content comes only if both contents have one digest.
-/
module

public import Wandler.Http.Input
public import Wandler.Secret.Impl

@[expose] public section

noncomputable section

namespace Wandler

open Perennial

structure StaticFile where
  /-- The value of Content-Type. -/
  contentType : Bytes
  content : Bytes
  /-- For how many seconds a browser may use the file without asking whether it is still the same. -/
  maxAge : Nat

/-! ## Entity tags -/

/-- `"digest"` -/
def quoted (digest : Bytes) : Bytes := ascii "\"" ++ digest ++ ascii "\""

/-- The entity tag of the file, which is made from the SHA-256 of the content. So two contents with one digest have the
same tag. The digest is 64 hexadecimal digits, but all that the model of package secret says is that it depends only on
the content. If it were something else than a name, the file would have no tag. -/
def StaticFile.tag (file : StaticFile) : Option Bytes :=
  if IsName (Secret.digest file.content) then some (quoted (Secret.digest file.content)) else none

theorem StaticFile.tag_eq {file : StaticFile} {tag : Bytes} (isTag : file.tag = some tag) :
    IsName (Secret.digest file.content) ∧ tag = quoted (Secret.digest file.content) := by
  unfold StaticFile.tag at isTag
  split at isTag
  · next isName => cases isTag; exact ⟨isName, rfl⟩
  · cases isTag

/-- The request says in If-None-Match that the client has a file with this tag. The value is `*` for any file, or a list
of tags. `names_writeTags` says why it is enough to look for the tag anywhere in the list. -/
def Request.Names (request : Request) (tag : Bytes) : Prop :=
  let value := (request.header (ascii "if-none-match")).headD []
  value = ascii "*" ∨ tag <:+: value

instance (request : Request) (tag : Bytes) : Decidable (request.Names tag) := by
  unfold Request.Names; infer_instance

/-- The client has the content of the file. -/
def StaticFile.IsHadBy (file : StaticFile) (request : Request) : Prop :=
  ∃ tag ∈ file.tag, request.Names tag

instance (file : StaticFile) (request : Request) : Decidable (file.IsHadBy request) :=
  match same : file.tag with
  | none => .isFalse fun ⟨_, mem, _⟩ => by rw [same] at mem; cases mem
  | some tag => decidable_of_iff (request.Names tag) ⟨fun names => ⟨tag, same, names⟩, fun ⟨_, mem, names⟩ => by
      rw [same] at mem; cases mem; exact names⟩

/-! ## The response -/

/-- The fields that a 304 has too. -/
def StaticFile.cacheFields (file : StaticFile) : List Field :=
  ⟨ascii "cache-control", ascii "max-age=" ++ Bytes.ofNat file.maxAge⟩ ::
    file.tag.toList.map fun tag => ⟨ascii "etag", tag⟩

def StaticFile.response (file : StaticFile) (request : Request) : Response :=
  if file.IsHadBy request then { status := 304, fields := file.cacheFields, body := [] }
  else
    { status := 200
      fields := file.cacheFields ++
        [⟨ascii "content-type", file.contentType⟩, ⟨ascii "x-content-type-options", ascii "nosniff"⟩]
      body := file.content }

theorem trim_between {first last : Byte} {middle : Bytes} (isFirst : Byte.isBlank first = false)
    (isLast : Byte.isBlank last = false) : Bytes.trim (first :: middle ++ [last]) = first :: middle ++ [last] := by
  simp [Bytes.trim, isFirst, isLast]

/-- The type is the value of a field. -/
def StaticFile.HasType (file : StaticFile) : Prop := (⟨ascii "content-type", file.contentType⟩ : Field).Addable

theorem StaticFile.cacheField_valid (file : StaticFile) :
    (⟨ascii "cache-control", ascii "max-age=" ++ Bytes.ofNat file.maxAge⟩ : Field).Addable := by
  have digit : ∀ byte : Byte, Byte.isDigit byte = true → Byte.isFieldValue byte = true ∧ Byte.isBlank byte = false := by
    decide +kernel
  refine ⟨⟨List.cons_ne_nil _ _, rfl, ?_, ?_⟩, rfl⟩
  · rw [List.all_append, Bool.and_eq_true]
    exact ⟨rfl, List.all_eq_true.2 fun byte mem => (digit byte (Bytes.ofNat_digit mem)).1⟩
  · obtain ⟨digits, last, same⟩ : ∃ digits last, Bytes.ofNat file.maxAge = digits ++ [last] :=
      ⟨_, _, (List.dropLast_concat_getLast (Bytes.ofNat_ne_nil _)).symm⟩
    have isLast := (digit last (Bytes.ofNat_digit (same ▸ List.mem_append_right _ (List.mem_singleton.2 rfl)))).2
    dsimp only
    rw [same, ← List.append_assoc]
    exact trim_between (first := 109) rfl isLast

theorem quoted_valid {digest : Bytes} (isName : IsName digest) : (⟨ascii "etag", quoted digest⟩ : Field).Addable := by
  have name : ∀ byte : Byte, Byte.isAlpha byte ∨ Byte.isDigit byte ∨ byte ∈ ascii "-_" →
      Byte.isFieldValue byte = true := by
    decide +kernel
  refine ⟨⟨List.cons_ne_nil _ _, rfl, ?_, trim_between (first := 34) rfl rfl⟩, rfl⟩
  simp only [quoted, List.all_append, Bool.and_eq_true]
  exact ⟨⟨rfl, List.all_eq_true.2 fun byte mem => name byte (isName.2.2 byte mem)⟩, rfl⟩

theorem StaticFile.response_valid {file : StaticFile} (hasType : file.HasType) (request : Request) :
    (file.response request).Valid := by
  have cache : ∀ field ∈ file.cacheFields, field.Addable ∧ Bytes.toLower field.name = field.name := by
    intro field mem
    rcases List.mem_cons.1 mem with rfl | isTag
    · exact ⟨file.cacheField_valid, rfl⟩
    · obtain ⟨tag, hasTag, rfl⟩ := List.mem_map.1 isTag
      obtain ⟨isName, rfl⟩ := StaticFile.tag_eq (Option.mem_toList.1 hasTag)
      exact ⟨quoted_valid isName, rfl⟩
  unfold StaticFile.response
  split
  · exact ⟨⟨show 200 ≤ 304 by decide, show 304 ≤ 599 by decide, fun _ => rfl⟩, cache⟩
  · refine ⟨⟨Nat.le_refl 200, show 200 ≤ 599 by decide, nofun⟩, fun field mem => ?_⟩
    rcases List.mem_append.1 mem with mem | mem
    · exact cache field mem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨hasType, rfl⟩
      · decide +kernel

/-- The client gets the content as it is, or it gets a 304 and has named the tag of the present content. -/
theorem StaticFile.response_cases (file : StaticFile) (request : Request) :
    ((file.response request).status = 200 ∧ (file.response request).body = file.content) ∨
    ((file.response request).status = 304 ∧ ∃ tag, file.tag = some tag ∧ request.Names tag) := by
  unfold StaticFile.response
  split
  · next isHad => exact .inr ⟨rfl, isHad⟩
  · exact .inl ⟨rfl, rfl⟩

/-! ## Lists of tags -/

/-- An entity tag (RFC 9110, 8.8.3). A proxy makes it weak if it changes how the content is sent. -/
structure EntityTag where
  isWeak : Bool
  /-- What is between the quotes. -/
  text : Bytes

def EntityTag.write (tag : EntityTag) : Bytes := (if tag.isWeak then ascii "W/" else []) ++ quoted tag.text

/-- A list of tags as in `If-None-Match: "a", W/"b"`. -/
def writeTags : List EntityTag → Bytes
  | [] => []
  | [tag] => tag.write
  | tag :: tags => tag.write ++ ascii ", " ++ writeTags tags

section lists
variable {digest : Bytes}

/-- The quote. -/
local notation "q" => (34 : Byte)

theorem quoted_eq (digest : Bytes) : quoted digest = q :: (digest ++ [q]) := rfl

theorem infix_skip {skip text : Bytes} (noQuote : q ∉ skip) :
    quoted digest <:+: skip ++ text ↔ quoted digest <:+: text := by
  induction skip with
  | nil => exact Iff.rfl
  | cons byte skip ih =>
    rw [List.mem_cons, not_or] at noQuote
    rw [List.cons_append, List.infix_cons_iff, ih noQuote.2, quoted_eq, List.cons_prefix_cons]
    exact ⟨fun h => h.resolve_left fun h => noQuote.1 h.1, .inr⟩

/-- What is found at a quote is all up to the next quote, or comes later. -/
theorem infix_quote {between text : Bytes} (isText : q ∉ digest) (noQuote : q ∉ between) :
    quoted digest <:+: q :: (between ++ q :: text) ↔ digest = between ∨ quoted digest <:+: q :: text := by
  rw [List.infix_cons_iff, infix_skip noQuote, quoted_eq, List.cons_prefix_cons]
  refine or_congr_left ?_
  constructor
  · rintro ⟨-, rest, same⟩
    rw [List.append_assoc] at same
    have first := cutByte_append isText ([] ++ rest)
    rw [show q :: ([] ++ rest) = [q] ++ rest from rfl, same, cutByte_append noQuote] at first
    cases first; rfl
  · rintro rfl
    exact ⟨rfl, text, by simp⟩

theorem not_infix_end : ¬ quoted digest <:+: [q] := by
  intro h
  have := h.length_le
  simp [quoted_eq] at this

theorem IsName.noQuote (isName : IsName digest) : q ∉ digest := fun mem => by
  exact absurd (isName.2.2 _ mem) (by decide +kernel)

/-- The first tag of a list. -/
theorem infix_write (isText : q ∉ digest) {tag : EntityTag} (isTag : q ∉ tag.text) (text : Bytes) :
    quoted digest <:+: tag.write ++ text ↔ tag.text = digest ∨ quoted digest <:+: q :: text := by
  have weak : q ∉ if tag.isWeak then ascii "W/" else [] := by cases tag.isWeak <;> decide
  rw [show tag.write ++ text = (if tag.isWeak then ascii "W/" else []) ++ q :: (tag.text ++ q :: text) by
    simp [EntityTag.write, quoted_eq], infix_skip weak, infix_quote isText isTag]
  exact or_congr_left eq_comm

/-- The digest is not what is between two tags. -/
theorem infix_between (isName : IsName digest) (tag : EntityTag) (text : Bytes) :
    quoted digest <:+: q :: (ascii ", " ++ (tag.write ++ text)) ↔ quoted digest <:+: tag.write ++ text := by
  have weak : q ∉ if tag.isWeak then ascii "W/" else [] := by cases tag.isWeak <;> decide
  have between : q ∉ ascii ", " ++ if tag.isWeak then ascii "W/" else [] := by cases tag.isWeak <;> decide
  have same : tag.write ++ text = (if tag.isWeak then ascii "W/" else []) ++ q :: (tag.text ++ q :: text) := by
    simp [EntityTag.write, quoted_eq]
  rw [same, ← List.append_assoc, infix_quote isName.noQuote between, infix_skip weak]
  refine ⟨fun h => h.resolve_left fun isBetween => ?_, .inr⟩
  have comma : (44 : Byte) ∈ digest := isBetween ▸ List.mem_cons_self
  exact absurd (isName.2.2 _ comma) (by decide +kernel)

/-- For a list as the RFC writes it, a request names the tag of a digest if one of the tags has it, weak or not. -/
theorem names_writeTags (isName : IsName digest) {tags : List EntityTag} (areTags : ∀ tag ∈ tags, q ∉ tag.text) :
    quoted digest <:+: writeTags tags ↔ ∃ tag ∈ tags, tag.text = digest := by
  induction tags with
  | nil => simp [writeTags, quoted_eq]
  | cons tag tags ih =>
    have isTag := areTags tag List.mem_cons_self
    cases tags with
    | nil =>
      rw [writeTags, ← List.append_nil tag.write, infix_write isName.noQuote isTag]
      have := not_infix_end (digest := digest)
      simp only [this, or_false, List.mem_singleton, exists_eq_left]
    | cons next tags =>
      have ih := ih fun tag mem => areTags tag (List.mem_cons_of_mem _ mem)
      obtain ⟨text, same⟩ : ∃ text, writeTags (next :: tags) = next.write ++ text := by
        cases tags with
        | nil => exact ⟨[], (List.append_nil _).symm⟩
        | cons => exact ⟨_, List.append_assoc ..⟩
      rw [show writeTags (tag :: next :: tags) = tag.write ++ ascii ", " ++ writeTags (next :: tags) from rfl,
        List.append_assoc, infix_write isName.noQuote isTag, same, infix_between isName, ← same, ih]
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

end lists

/-! ## The tag of a response -/

/-- A client that sends the tag which it has got gets a 304 from every server with the same content, also if a proxy has
made the tag weak. -/
theorem StaticFile.response_tag {file : StaticFile} {request : Request} {tag : Bytes} (isTag : file.tag = some tag)
    (sent : request.header (ascii "if-none-match") = [tag] ∨
      request.header (ascii "if-none-match") = [ascii "W/" ++ tag]) : (file.response request).status = 304 := by
  have isHad : file.IsHadBy request := by
    refine ⟨tag, isTag, .inr ?_⟩
    rcases sent with sent | sent <;> rw [sent]
    · exact List.infix_rfl
    · exact (List.suffix_append _ _).isInfix
  rw [StaticFile.response, ite_eq_left isHad]

/-- A client that has the content of `old` and sends its tag gets a 304 only if the present content has the same
SHA-256. Otherwise it gets the present content (`StaticFile.response_cases`). -/
theorem StaticFile.not_modified_digest {file old : StaticFile} {request : Request} {tag : Bytes}
    (isTag : old.tag = some tag) (sent : request.header (ascii "if-none-match") = [tag])
    (notModified : (file.response request).status = 304) : Secret.digest old.content = Secret.digest file.content := by
  rcases file.response_cases request with ⟨ok, -⟩ | ⟨-, present, isPresent, names⟩
  · rw [ok] at notModified; cases notModified
  obtain ⟨isOld, rfl⟩ := StaticFile.tag_eq isTag
  obtain ⟨isName, rfl⟩ := StaticFile.tag_eq isPresent
  unfold Request.Names at names
  rw [sent] at names
  rcases names with any | found
  · cases any
  · obtain ⟨_, mem, same⟩ := (names_writeTags isName (tags := [⟨false, Secret.digest old.content⟩]) fun tag mem => by
      cases List.mem_singleton.1 mem; exact isOld.noQuote).1 found
    cases List.mem_singleton.1 mem; exact same

/-- Without the field If-None-Match the client gets the content. -/
theorem StaticFile.response_first {file : StaticFile} {request : Request}
    (first : request.header (ascii "if-none-match") = []) :
    (file.response request).status = 200 ∧ (file.response request).body = file.content := by
  rcases file.response_cases request with content | ⟨-, tag, isTag, names⟩
  · exact content
  obtain ⟨-, rfl⟩ := StaticFile.tag_eq isTag
  unfold Request.Names at names
  rw [first] at names
  rcases names with any | found
  · cases any
  · cases List.infix_nil.1 found

end Wandler
