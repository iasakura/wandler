/-
The pages that Wandler writes. The functions of the Go package `html` compute what is here (`Wandler/Proof/Html.lean`), so the
model of an application can say with it which page a request gets.

`Document.reads` says that a reader of the page finds the elements that it was made from (`Document.root`), by the grammar of
`Wandler/Html/Whatwg.lean`. There is one reading (`IsDocument.unique`). So what a user has sent, and the application has put
into the page with `text`, is found as text: whatever it is, it makes no element, no attribute and no script.
-/
module

public import Wandler.Html.Unique
public import Wandler.Http.Message

@[expose] public section

set_option maxRecDepth 100000

namespace Wandler.Html

/-! ## Values -/

/-- What a page shows for a text: U+FFFD, the replacement character, for each control character that no page may have. -/
def shown (text : Bytes) : Bytes := text.flatMap fun byte => if IsControl byte then [0xEF, 0xBF, 0xBD] else [byte]

/-- A text. -/
def text (text : Bytes) : Content := (shown text).map .byte

/-- An element with its content. -/
def element (name : Bytes) (attributes : List Attribute) (children : Content) : Content :=
  [.element name attributes children]

/-- An element without content, such as `br`. -/
def void (name : Bytes) (attributes : List Attribute) : Content := element name attributes []

/-- A field of a form for a text of several lines. -/
def textArea (attributes : List Attribute) (value : Bytes) : Content := element (ascii "textarea") attributes (text value)

/-- An attribute. Instead of a URL that is not safe it has `#`. -/
def attr (name value : Bytes) : Attribute :=
  ⟨name, if name ∈ urlAttributes ∧ ¬ IsSafeUrl value then ascii "#" else shown value⟩

/-- A page. -/
structure Document where
  language : Bytes
  title : Bytes
  /-- what is in `head` beside the encoding and the title -/
  head : Content
  body : Content

/-- The element `html` of a page. -/
def Document.root (page : Document) : Node :=
  .element (ascii "html") [attr (ascii "lang") page.language]
    (element (ascii "head") []
      (void (ascii "meta") [⟨ascii "charset", ascii "utf-8"⟩] ++ element (ascii "title") [] (text page.title) ++ page.head) ++
    element (ascii "body") [] page.body)

/-! ## Bytes -/

/-- How a byte is written, in a text and in the value of an attribute. -/
def escapeByte (byte : Byte) : Bytes :=
  if byte = 0x22 then ascii "&quot;"
  else if byte = 0x26 then ascii "&amp;"
  else if byte = 0x3C then ascii "&lt;"
  else if byte = 0x3E then ascii "&gt;"
  else if byte = 0x0D then ascii "&#13;"
  else [byte]

/-- A start tag. -/
def startTag (name : Bytes) (attributes : List Attribute) : Bytes :=
  ascii "<" ++ name ++
    attributes.flatMap (fun attr => ascii " " ++ attr.name ++ ascii "=\"" ++ attr.value.flatMap escapeByte ++ ascii "\"") ++
    ascii ">"

mutual

/-- The bytes of a part of a page. -/
def Node.encode : Node → Bytes
  | .byte byte => escapeByte byte
  | .element name attributes children =>
    if name ∈ voidElements then startTag name attributes
    else startTag name attributes ++ (if name = ascii "textarea" then ascii "\n" else []) ++ encode children ++ endTag name

def encode : List Node → Bytes
  | [] => []
  | node :: rest => node.encode ++ encode rest

end

/-- The bytes of a page. -/
def Document.encode (page : Document) : Bytes := ascii "<!DOCTYPE html>" ++ Html.encode [page.root]

/-! ## What can be written

`valid content` says that `content` is of the part of HTML that the grammar has. For an application this is a matter of the
names in it, and `html_valid` proves it. -/

/-- No two attributes have the same name, and all are ones that a page may have. -/
def validAttributes (attributes : List Attribute) : Bool :=
  attributes.all (fun attr => attr.Allowed && !attr.value.any fun byte => IsControl byte) &&
    (attributes.map Attribute.name).Nodup

mutual

def Node.valid : Node → Bool
  | .byte byte => !decide (IsControl byte)
  | .element name attributes children =>
    validAttributes attributes &&
      if name ∈ voidElements then children matches []
      else if name ∈ normalElements then valid children
      else (name = ascii "title" || name = ascii "textarea") && validText children

def valid : List Node → Bool
  | [] => true
  | node :: rest => node.valid && valid rest

/-- Only text. -/
def validText : List Node → Bool
  | [] => true
  | .byte byte :: rest => !decide (IsControl byte) && validText rest
  | .element .. :: _ => false

end

/-! ## Texts -/

theorem encode_append (content rest : Content) : encode (content ++ rest) = encode content ++ encode rest := by
  induction content with
  | nil => rfl
  | cons node content ih => rw [List.cons_append, encode, encode, ih, List.append_assoc]

theorem encode_bytes (bytes : Bytes) : encode (bytes.map .byte) = bytes.flatMap escapeByte := by
  induction bytes with
  | nil => rfl
  | cons byte bytes ih => rw [List.map_cons, encode, Node.encode, ih, List.flatMap_cons]

theorem valid_append (content rest : Content) : valid (content ++ rest) = (valid content && valid rest) := by
  induction content with
  | nil => simp [valid]
  | cons node content ih => rw [List.cons_append, valid, valid, ih, Bool.and_assoc]

theorem shown_noControl (text : Bytes) : ∀ byte ∈ shown text, ¬ IsControl byte := by
  intro byte mem
  obtain ⟨byte', -, mem⟩ := List.mem_flatMap.1 mem
  split at mem
  · have all : ∀ byte ∈ ([0xEF, 0xBF, 0xBD] : Bytes), ¬ IsControl byte := by decide
    exact all _ mem
  · next no => rwa [List.mem_singleton.1 mem]

/-- A text without control characters is shown as it is. -/
theorem shown_eq {text : Bytes} (noControl : ∀ byte ∈ text, ¬ IsControl byte) : shown text = text := by
  induction text with
  | nil => rfl
  | cons byte text ih =>
    rw [shown, List.flatMap_cons, ite_eq_right (noControl _ List.mem_cons_self)]
    exact congrArg (byte :: ·) (ih fun byte mem => noControl byte (List.mem_cons_of_mem _ mem))

theorem validText_bytes {bytes : Bytes} (noControl : ∀ byte ∈ bytes, ¬ IsControl byte) :
    validText (bytes.map .byte) = true ∧ valid (bytes.map .byte) = true := by
  induction bytes with
  | nil => exact ⟨rfl, rfl⟩
  | cons byte bytes ih =>
    have here := noControl _ List.mem_cons_self
    have rest := ih fun byte mem => noControl byte (List.mem_cons_of_mem _ mem)
    rw [List.map_cons, validText, valid, Node.valid]
    simp [here, rest]

theorem valid_text (t : Bytes) : valid (text t) = true := (validText_bytes (shown_noControl t)).2

/-! ## What is written is read -/

theorem isByte_escape {byte : Byte} (noControl : ¬ IsControl byte) : IsByte (escapeByte byte) byte := by
  unfold escapeByte
  repeat' split
  all_goals first
    | subst_vars; exact .reference (by decide)
    | skip
  refine .plain noControl ?_
  simp only [show ascii "\"&<>\r" = [0x22, 0x26, 0x3C, 0x3E, 0x0D] by decide, List.mem_cons, List.not_mem_nil, or_false]
  rintro (h | h | h | h | h) <;> contradiction

theorem isText_escape {bytes : Bytes} (noControl : ∀ byte ∈ bytes, ¬ IsControl byte) :
    IsText (bytes.flatMap escapeByte) bytes := by
  induction bytes with
  | nil => exact .nothing
  | cons byte bytes ih =>
    exact .more (isByte_escape (noControl _ List.mem_cons_self)) (ih fun byte mem => noControl byte (List.mem_cons_of_mem _ mem))

theorem isStartTag_startTag (name : Bytes) {attributes : List Attribute} (isValid : validAttributes attributes = true) :
    IsStartTag name (startTag name attributes) attributes := by
  simp only [validAttributes, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.any_eq_false] at isValid
  refine .mk ?_ isValid.2
  have each := isValid.1
  clear isValid
  induction attributes with
  | nil => exact .nothing
  | cons attr attributes ih =>
    have here := each _ List.mem_cons_self
    exact .more here.1 (isText_escape here.2) (ih fun attr mem => each attr (List.mem_cons_of_mem _ mem))

theorem validText_eq {content : Content} (isText : validText content = true) :
    ∃ bytes : Bytes, content = bytes.map .byte ∧ ∀ byte ∈ bytes, ¬ IsControl byte := by
  induction content with
  | nil => exact ⟨[], rfl, nofun⟩
  | cons node content ih =>
    cases node with
    | byte byte =>
      simp only [validText, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at isText
      obtain ⟨bytes, rfl, each⟩ := ih isText.2
      exact ⟨byte :: bytes, rfl, List.forall_mem_cons.2 ⟨isText.1, each⟩⟩
    | element => simp [validText] at isText

theorem isContent_encode : (content : List Node) → valid content = true → IsContent (encode content) content
  | [], _ => .nothing
  | .byte byte :: rest, isValid => by
    simp only [valid, Node.valid, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at isValid
    exact .byte (isByte_escape isValid.1) (isContent_encode rest isValid.2)
  | .element name attributes children :: rest, isValid => by
    simp only [valid, Node.valid, Bool.and_eq_true] at isValid
    obtain ⟨⟨areValid, inside⟩, isRest⟩ := isValid
    have isTag := isStartTag_startTag name areValid
    have isRest := isContent_encode rest isRest
    rw [encode, Node.encode]
    by_cases isVoid : name ∈ voidElements
    · rw [ite_eq_left isVoid] at inside ⊢
      cases children with
      | nil => exact .void isVoid isTag isRest
      | cons => cases inside
    rw [ite_eq_right isVoid] at inside ⊢
    by_cases isNormal : name ∈ normalElements
    · rw [ite_eq_left isNormal] at inside
      rw [ite_eq_right (names_differ.2.1 _ isNormal).2, List.append_nil]
      exact .normal isNormal isTag (isContent_encode children inside) isRest
    rw [ite_eq_right isNormal] at inside
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at inside
    obtain ⟨isTextual, isText⟩ := inside
    obtain ⟨bytes, rfl, each⟩ := validText_eq isText
    rw [encode_bytes]
    rcases isTextual with rfl | rfl
    · rw [ite_eq_right names_differ.2.2, List.append_nil]
      exact .title isTag (isText_escape each) isRest
    · rw [ite_eq_left rfl]
      exact .textarea isTag (isText_escape each) isRest

/-! ## Proving `valid` -/

theorem valid_nil : valid [] = true := rfl

theorem valid_both {content rest : Content} (isValid : valid content = true) (isRest : valid rest = true) :
    valid (content ++ rest) = true := by rw [valid_append, isValid, isRest]; rfl

theorem valid_flatten {parts : List Content} (each : ∀ part ∈ parts, valid part = true) : valid parts.flatten = true := by
  induction parts with
  | nil => rfl
  | cons part parts ih =>
    exact valid_both (each _ List.mem_cons_self) (ih fun part mem => each part (List.mem_cons_of_mem _ mem))

theorem valid_flatMap {Item : Type} {items : List Item} {part : Item → Content}
    (each : ∀ item ∈ items, valid (part item) = true) : valid (items.flatMap part) = true :=
  valid_flatten (List.forall_mem_map.2 each)

theorem valid_element {name : Bytes} {attributes : List Attribute} {children : Content} (isNormal : name ∈ normalElements)
    (areValid : validAttributes attributes = true) (inside : valid children = true) :
    valid (element name attributes children) = true := by
  have notVoid : name ∉ voidElements := fun isVoid => (names_differ.1 _ isVoid).1 isNormal
  simp [element, valid, Node.valid, areValid, inside, isNormal, notVoid]

theorem valid_void {name : Bytes} {attributes : List Attribute} (isVoid : name ∈ voidElements)
    (areValid : validAttributes attributes = true) : valid (void name attributes) = true := by
  simp [void, element, valid, Node.valid, areValid, isVoid]

theorem valid_textual {name : Bytes} {attributes : List Attribute} {value : Bytes}
    (isTextual : name = ascii "title" ∨ name = ascii "textarea") (areValid : validAttributes attributes = true) :
    valid (element name attributes (text value)) = true := by
  have notNormal : name ∉ normalElements ∧ name ∉ voidElements := by
    constructor <;> intro mem
    · rcases isTextual with rfl | rfl
      · exact (names_differ.2.1 _ mem).1 rfl
      · exact (names_differ.2.1 _ mem).2 rfl
    · rcases isTextual with rfl | rfl
      · exact (names_differ.1 _ mem).2.1 rfl
      · exact (names_differ.1 _ mem).2.2 rfl
  have isText := (validText_bytes (shown_noControl value)).1
  simp [element, valid, Node.valid, areValid, notNormal, isTextual, text, isText]

theorem valid_textArea {attributes : List Attribute} {value : Bytes} (areValid : validAttributes attributes = true) :
    valid (textArea attributes value) = true := valid_textual (.inr rfl) areValid

theorem validAttributes_nil : validAttributes [] = true := rfl

theorem attr_name (name value : Bytes) : (attr name value).name = name := rfl

theorem validAttributes_cons {name value : Bytes} {attributes : List Attribute}
    (isName : name ∈ plainAttributes ∨ name ∈ urlAttributes) (isNew : name ∉ attributes.map Attribute.name)
    (areValid : validAttributes attributes = true) : validAttributes (attr name value :: attributes) = true := by
  have isAllowed : (attr name value).Allowed := by
    rcases isName with isPlain | isUrl
    · exact .inl isPlain
    · refine .inr ⟨isUrl, ?_⟩
      unfold attr
      dsimp only
      split
      · exact ⟨ascii "#", by decide, List.prefix_rfl⟩
      · next isSafe =>
        have isSafe : IsSafeUrl value := Classical.byContradiction fun no => isSafe ⟨isUrl, no⟩
        have same : shown value = value ∨ ∃ start ∈ ["/", "?", "#", "http://", "https://", "mailto:"].map ascii,
            start <+: shown value := by
          obtain ⟨start, isStart, rest, rfl⟩ := isSafe
          refine .inr ⟨start, isStart, ?_⟩
          have starts : ∀ start ∈ ["/", "?", "#", "http://", "https://", "mailto:"].map ascii, shown start = start := by
            decide +kernel
          rw [shown, List.flatMap_append]
          exact ⟨_, congrArg (· ++ _) (starts _ isStart).symm⟩
        rcases same with same | found
        · rwa [same]
        · exact found
  have noControl : ((attr name value).value.any fun byte => decide (IsControl byte)) = false := by
    rw [List.any_eq_false]
    intro byte mem
    unfold attr at mem
    dsimp only at mem
    split at mem
    · have all : ∀ byte ∈ ascii "#", ¬ IsControl byte := by decide
      simpa using all _ mem
    · simpa using shown_noControl _ _ mem
  simp only [validAttributes, Bool.and_eq_true, decide_eq_true_eq] at areValid ⊢
  rw [List.all_cons, List.map_cons, attr_name, List.nodup_cons]
  exact ⟨by simp [isAllowed, noControl, areValid.1], isNew, areValid.2⟩

theorem Document.valid_root {page : Document} (head : valid page.head = true) (body : valid page.body = true) :
    valid [page.root] = true := by
  have charset : validAttributes [⟨ascii "charset", ascii "utf-8"⟩] = true := by decide +kernel
  exact valid_element (by decide) (validAttributes_cons (by decide) nofun validAttributes_nil)
    (valid_both (valid_element (by decide) validAttributes_nil
      (valid_both (valid_both (valid_void (by decide) charset) (valid_textual (.inl rfl) validAttributes_nil)) head))
      (valid_element (by decide) validAttributes_nil body))

/-- `html_valid` proves `valid content = true`. Name the definitions that it has to unfold: `html_valid [postItem]`. It uses
the hypotheses. It leaves a goal for each part that it cannot prove. For `items.flatMap part` the goal is about `part item` for
an `item ∈ items`. -/
syntax "html_valid" (" [" ident,* "]")? : tactic

macro_rules
  | `(tactic| html_valid) => `(tactic| html_valid [])
  | `(tactic| html_valid [$names,*]) => do
    let names : Lean.Syntax.TSepArray `ident "," := names
    let simps ← names.getElems.mapM fun name => `(Lean.Parser.Tactic.simpLemma| $name:ident)
    `(tactic| (
      try dsimp only [$simps,*]
      repeat' first
        | assumption
        | exact valid_nil
        | exact valid_text _
        | exact validAttributes_nil
        | refine valid_both ?_ ?_
        | refine valid_element (by decide +kernel) ?_ ?_
        | refine valid_void (by decide +kernel) ?_
        | refine valid_textArea ?_
        | refine validAttributes_cons (by decide +kernel) (by simp only [List.map_cons, List.map_nil, attr_name]; decide +kernel) ?_
        | refine valid_flatMap fun _ _ => ?_
        | split))

/-- A reader of a page finds the elements that the page was made from. -/
theorem Document.reads {page : Document} (isValid : valid [page.root] = true) : IsDocument page.encode page.root :=
  .mk (isContent_encode _ isValid)

end Wandler.Html
