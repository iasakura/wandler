/-
The requests and responses of HTTP/2, as functions.

`readRequest` computes the request that a header section and content are, if Wandler serves it, and
else the reason to refuse it: `IsRequest` and `Supported` of `Wandler/Http/H2/Message.lean`
(`readRequest_iff`), and `Arrives` of `Wandler/Http/H2/Connection.lean` (`readRequest_arrives`).
`readResponse` computes `IsResponse` (`readResponse_iff`). So the functions need no review: the
relations do.
-/
module

public import Wandler.Http.Agree
public import Wandler.Http.H2.ConnectionFacts

@[expose] public section

namespace Wandler.H2

open Rfc3986 Rfc9110 Rfc9112

/-! ## The functions -/

/-- The value of the first field with this name. -/
def pseudoValue (name : Bytes) (fields : List Field) : Option Bytes :=
  (fields.find? (·.name = name)).map (·.value)

/-- 8.3.1: `IsPath`, as a function. -/
def isPath (method path : Bytes) : Bool :=
  (method ≠ ascii "CONNECT" && isOriginForm path) ||
    (method = ascii "OPTIONS" && path = ascii "*")

/-- `Supported.host`, as a function: exactly one `host`, which is a host that is not empty. -/
def hostSupported (fields : List Field) : Bool :=
  match Fields.values fields (ascii "host") with
  | [value] => hasHost value
  | _ => false

/-- The request that a header section and content are, if a server with some limits serves it. -/
def readMessage (fields : List Field) (content : Bytes) : Option Request :=
  let pseudo := fields.takeWhile isPseudo
  let regular := fields.dropWhile isPseudo
  match pseudoValue (ascii ":method") pseudo, pseudoValue (ascii ":scheme") pseudo,
      pseudoValue (ascii ":path") pseudo with
  | some method, some scheme, some path =>
    let authority := pseudoValue (ascii ":authority") pseudo
    if pseudo.isPerm (controlData method scheme path authority) = true ∧
        (∀ field ∈ regular, isPseudo field = false) ∧
        (method ≠ [] ∧ method.all Byte.isToken = true) ∧ isHttpScheme scheme = true ∧
        isPath method path = true ∧
        (∀ field ∈ regular, ValidField field) ∧ NoConnectionFields regular ∧
        HostAgrees authority regular ∧ ContentLengthIs regular content.length ∧
        hostSupported (handlerFields authority regular) = true ∧
        (Fields.values regular (ascii "content-length")).length ≤ 1 then
      some ⟨method, path, handlerFields authority regular, content, ascii "HTTP/2.0"⟩
    else none
  | _, _, _ => none

/-- The request that a header section and content are, if a server with the limits `limits` serves
it, or the reason to refuse it. -/
def readRequest (limits : Limits) (fields : List Field) (content : Bytes) :
    Except Refusal Request :=
  if limits.head < Hpack.listSize fields then .error .headTooLong
  else if limits.body < content.length then .error .bodyTooLong
  else
    match readMessage fields content with
    | some request => .ok request
    | none => .error .malformed

/-- 8.1.1: the content of a response: none, if the response is defined to have none, and else as
long as `content-length` says. This is the condition of `IsResponse`, with a name. -/
def ContentFits (method : Bytes) (status : Nat) (regular : List Field) (content : Bytes) : Prop :=
  if WithoutContent method status then content = [] else ContentLengthIs regular content.length

instance (method : Bytes) (status : Nat) (regular : List Field) (content : Bytes) :
    Decidable (ContentFits method status regular content) := by
  unfold ContentFits; infer_instance

/-- The response that a header section and content are, to a request with the method `method`. -/
def readResponse (method : Bytes) (fields : List Field) (content : Bytes) : Option Response :=
  match fields with
  | [] => none
  | first :: regular =>
    match Bytes.toNat? first.value with
    | none => none
    | some status =>
      if first.name = ascii ":status" ∧ first.value.length = 3 ∧
          (∀ field ∈ regular, isPseudo field = false) ∧ 200 ≤ status ∧
          (∀ field ∈ regular, ValidField field) ∧ NoConnectionFields regular ∧
          (∀ field ∈ regular, field.name ≠ ascii "te") ∧
          ContentFits method status regular content ∧
          (status = 204 → Fields.values regular (ascii "content-length") = []) then
        some ⟨status, regular.filter (!·.isReserved), content⟩
      else none

/-! ## The header section of a request -/

/-- A list that begins with the elements where `p` holds is cut there by `takeWhile`. -/
theorem takeWhile_split {α : Type} (p : α → Bool) :
    ∀ {first rest : List α}, (∀ x ∈ first, p x = true) → (∀ x ∈ rest, p x = false) →
      (first ++ rest).takeWhile p = first ∧ (first ++ rest).dropWhile p = rest
  | [], [], _, _ => ⟨rfl, rfl⟩
  | [], x :: rest, _, no => by
    have fails := no x List.mem_cons_self
    simp [fails]
  | x :: first, rest, yes, no => by
    have holds := yes x List.mem_cons_self
    obtain ⟨taken, dropped⟩ := takeWhile_split p (first := first) (rest := rest)
      (fun y h => yes y (List.mem_cons_of_mem _ h)) no
    simp [holds, taken, dropped]

theorem pseudoValue_of_mem {name value : Bytes} {fields : List Field}
    (mem : ⟨name, value⟩ ∈ fields)
    (only : ∀ field ∈ fields, field.name = name → field.value = value) :
    pseudoValue name fields = some value := by
  unfold pseudoValue
  cases found : fields.find? (·.name = name) with
  | none =>
    have absent := List.find?_eq_none.1 found ⟨name, value⟩ mem
    simp at absent
  | some field =>
    have isName : field.name = name := by simpa using List.find?_some found
    exact congrArg some (only field (List.mem_of_find?_eq_some found) isName)

theorem pseudoValue_eq_none {name : Bytes} {fields : List Field}
    (absent : ∀ field ∈ fields, field.name ≠ name) : pseudoValue name fields = none := by
  unfold pseudoValue
  rw [List.find?_eq_none.2 fun field mem => by simpa using absent field mem]
  rfl

theorem pseudoValue_mem {name value : Bytes} {fields : List Field}
    (h : pseudoValue name fields = some value) : ⟨name, value⟩ ∈ fields := by
  unfold pseudoValue at h
  cases found : fields.find? (·.name = name) with
  | none => rw [found] at h; cases h
  | some field =>
    rw [found] at h
    have isName : field.name = name := by simpa using List.find?_some found
    have isValue : field.value = value := Option.some.inj h
    have mem := List.mem_of_find?_eq_some found
    cases field
    cases isName
    cases isValue
    exact mem

/-- What the pseudo-header fields of a request say, field by field. -/
theorem controlData_value {method scheme path : Bytes} {authority : Option Bytes} {field : Field}
    (mem : field ∈ controlData method scheme path authority) :
    (field.name = ascii ":method" → field.value = method) ∧
      (field.name = ascii ":scheme" → field.value = scheme) ∧
      (field.name = ascii ":path" → field.value = path) ∧
      (field.name = ascii ":authority" → authority = some field.value) := by
  have methodScheme : ascii ":method" ≠ ascii ":scheme" := by decide
  have methodPath : ascii ":method" ≠ ascii ":path" := by decide
  have methodAuthority : ascii ":method" ≠ ascii ":authority" := by decide
  have schemePath : ascii ":scheme" ≠ ascii ":path" := by decide
  have schemeAuthority : ascii ":scheme" ≠ ascii ":authority" := by decide
  have pathAuthority : ascii ":path" ≠ ascii ":authority" := by decide
  rcases mem_controlData.1 mem with rfl | rfl | rfl | ⟨isAuthority, name⟩
  · exact ⟨fun _ => rfl, fun h => absurd h methodScheme, fun h => absurd h methodPath,
      fun h => absurd h methodAuthority⟩
  · exact ⟨fun h => absurd h methodScheme.symm, fun _ => rfl, fun h => absurd h schemePath,
      fun h => absurd h schemeAuthority⟩
  · exact ⟨fun h => absurd h methodPath.symm, fun h => absurd h schemePath.symm, fun _ => rfl,
      fun h => absurd h pathAuthority⟩
  · exact ⟨fun h => absurd (name.symm.trans h) methodAuthority.symm,
      fun h => absurd (name.symm.trans h) schemeAuthority.symm,
      fun h => absurd (name.symm.trans h) pathAuthority.symm, fun _ => isAuthority⟩

/-- The pseudo-header fields of a request are found by their names. -/
theorem pseudoValue_controlData {pseudo : List Field} {method scheme path : Bytes}
    {authority : Option Bytes} (perm : pseudo.Perm (controlData method scheme path authority)) :
    pseudoValue (ascii ":method") pseudo = some method ∧
      pseudoValue (ascii ":scheme") pseudo = some scheme ∧
      pseudoValue (ascii ":path") pseudo = some path ∧
      pseudoValue (ascii ":authority") pseudo = authority := by
  have value := fun field (mem : field ∈ pseudo) => controlData_value (perm.subset mem)
  refine ⟨pseudoValue_of_mem (perm.symm.subset (mem_controlData.2 (.inl rfl)))
      fun field mem => (value field mem).1,
    pseudoValue_of_mem (perm.symm.subset (mem_controlData.2 (.inr (.inl rfl))))
      fun field mem => (value field mem).2.1,
    pseudoValue_of_mem (perm.symm.subset (mem_controlData.2 (.inr (.inr (.inl rfl)))))
      fun field mem => (value field mem).2.2.1, ?_⟩
  cases authority with
  | none =>
    exact pseudoValue_eq_none fun field mem isName => by
      have := (value field mem).2.2.2 isName
      cases this
  | some given =>
    exact pseudoValue_of_mem
      (perm.symm.subset (mem_controlData.2 (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
      fun field mem isName => (Option.some.inj ((value field mem).2.2.2 isName)).symm

/-! ## Paths and hosts -/

theorem isPath_iff {method path : Bytes} : isPath method path = true ↔ IsPath method path := by
  unfold isPath
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨notConnect, origin⟩ | ⟨rfl, rfl⟩)
    · rcases (isOriginForm_iff path).1 origin with plain | ⟨front, query, rfl, isFront, isQuery⟩
      · exact .origin (.origin notConnect plain)
      · exact .origin (.originQuery notConnect isFront isQuery)
    · exact .asterisk (.asterisk rfl)
  · rintro (⟨isTarget⟩ | ⟨isTarget⟩)
    · generalize tree : Target.origin _ _ = target at isTarget
      cases isTarget with
      | origin notConnect plain => exact .inl ⟨notConnect, (isOriginForm_iff _).2 (.inl plain)⟩
      | originQuery notConnect isFront isQuery =>
        exact .inl ⟨notConnect, (isOriginForm_iff _).2 (.inr ⟨_, _, rfl, isFront, isQuery⟩)⟩
      | absolute => cases tree
      | authority => cases tree
      | asterisk => cases tree
    · generalize tree : Target.asterisk = target at isTarget
      cases isTarget with
      | origin => cases tree
      | originQuery => cases tree
      | absolute => cases tree
      | authority => cases tree
      | asterisk options => exact .inr ⟨options, rfl⟩

/-- A host with a port is an authority without userinfo (RFC 3986, 3.2). -/
theorem authority_of_host {value : Bytes} (h : Rfc9110.host value) : Rfc3986.authority value := by
  obtain ⟨name, port, rfl, isName, isPort⟩ := h
  exact ⟨name, port, rfl, ⟨[], name, rfl, .inl rfl, isName⟩, isPort⟩

theorem isAuthority_of_host {scheme value : Bytes} (h : Rfc9110.host value) :
    IsAuthority scheme value := by
  unfold IsAuthority
  split
  · exact h
  · exact authority_of_host h

theorem hostSupported_iff {fields : List Field} :
    hostSupported fields = true ↔
      ∃ value, Fields.values fields (ascii "host") = [value] ∧ IsHttpAuthority value := by
  unfold hostSupported
  constructor
  · intro h
    split at h
    · next value isValue => exact ⟨value, isValue, (hasHost_iff value).1 h⟩
    · cases h
  · rintro ⟨value, isValue, isHost⟩
    rw [isValue]
    exact (hasHost_iff value).2 isHost

/-! ## The `host` of the fields that a handler sees -/

theorem values_append (first rest : List Field) (name : Bytes) :
    Fields.values (first ++ rest) name = Fields.values first name ++ Fields.values rest name := by
  simp [Fields.values, List.filter_append]

/-- Fields that are left out by a name that is not `name` are not among the values of `name`. -/
theorem values_filter_ne {fields : List Field} {name other : Bytes}
    (differ : Bytes.toLower other ≠ name) :
    Fields.values (fields.filter (·.name ≠ other)) name = Fields.values fields name := by
  unfold Fields.values
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro field _
  by_cases isName : Bytes.toLower field.name = name
  · have kept : field.name ≠ other := fun same => differ (same ▸ isName)
    simp [isName, kept]
  · simp [isName]

theorem values_joinCookies {fields : List Field} {name : Bytes}
    (notCookie : name ≠ ascii "cookie") :
    Fields.values (joinCookies fields) name = Fields.values fields name := by
  have lower : Bytes.toLower (ascii "cookie") ≠ name := fun same =>
    notCookie ((show Bytes.toLower (ascii "cookie") = ascii "cookie" from by decide) ▸ same.symm)
  unfold joinCookies
  dsimp only
  split
  · rfl
  · have dropped :
        fields.drop (fields.takeWhile (·.name ≠ ascii "cookie")).length =
          fields.dropWhile (·.name ≠ ascii "cookie") := by
      have cut := congrArg (List.drop (fields.takeWhile (·.name ≠ ascii "cookie")).length)
        (List.takeWhile_append_dropWhile (p := (·.name ≠ ascii "cookie")) (l := fields))
      rw [List.drop_left' rfl] at cut
      exact cut.symm
    have whole : fields =
        fields.takeWhile (·.name ≠ ascii "cookie") ++
          fields.drop (fields.takeWhile (·.name ≠ ascii "cookie")).length := by
      rw [dropped]
      exact List.takeWhile_append_dropWhile.symm
    conv => rhs; rw [whole]
    rw [values_append, values_append]
    congr 1
    rw [show ∀ (field : Field) (rest : List Field), field :: rest = [field] ++ rest from
      fun _ _ => rfl, values_append, values_filter_ne lower]
    simp [Fields.values, lower]

/-- 8.3.1: with an authority, the `host` that a handler sees is the authority. -/
theorem hostValues_handlerFields {authority : Bytes} {regular : List Field}
    (valid : ∀ field ∈ regular, ValidField field) :
    Fields.values (handlerFields (some authority) regular) (ascii "host") = [authority] := by
  unfold handlerFields
  dsimp only
  rw [values_joinCookies (by decide),
    show ∀ (field : Field) (rest : List Field), field :: rest = [field] ++ rest from
      fun _ _ => rfl, values_append]
  have none : Fields.values (regular.filter (·.name ≠ ascii "host")) (ascii "host") = [] := by
    simp only [Fields.values, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.mem_filter,
      decide_eq_true_eq]
    rintro field ⟨mem, notHost⟩ isHost
    exact notHost ((valid field mem).2 ▸ isHost)
  rw [none]
  simp [Fields.values, show Bytes.toLower (ascii "host") = ascii "host" from by decide]

/-- The `content-length` fields that a handler sees are those that the client sent. -/
theorem lengthValues_handlerFields (authority : Option Bytes) (regular : List Field) :
    Fields.values (handlerFields authority regular) (ascii "content-length") =
      Fields.values regular (ascii "content-length") := by
  unfold handlerFields
  rw [values_joinCookies (by decide)]
  cases authority with
  | none => rfl
  | some authority =>
    dsimp only
    rw [show ∀ (field : Field) (rest : List Field), field :: rest = [field] ++ rest from
      fun _ _ => rfl, values_append, values_filter_ne (by decide)]
    simp [Fields.values, show Bytes.toLower (ascii "host") ≠ ascii "content-length" by decide]

/-! ## The functions compute the relations -/

/-- The ":scheme" of a header section that starts with these pseudo-header fields. -/
theorem mem_scheme {fields pseudo regular : List Field} {method scheme path value : Bytes}
    {authority : Option Bytes} (split : fields = pseudo ++ regular)
    (plain : ∀ field ∈ regular, isPseudo field = false)
    (perm : pseudo.Perm (controlData method scheme path authority)) :
    ⟨ascii ":scheme", value⟩ ∈ fields ↔ value = scheme := by
  have names : ascii ":scheme" ≠ ascii ":method" ∧ ascii ":scheme" ≠ ascii ":path" ∧
      ascii ":scheme" ≠ ascii ":authority" := by decide
  rw [split, List.mem_append, perm.mem_iff]
  constructor
  · rintro (mem | mem)
    · cases authority <;> simpa [controlData, names] using mem
    · exact absurd (plain _ mem) (by simp [isPseudo]; decide)
  · rintro rfl
    exact .inl (by simp [controlData])

/-- `readMessage` reads exactly the requests that a server with some limits serves. -/
theorem readMessage_iff {fields : List Field} {content : Bytes} {request : Request} :
    readMessage fields content = some request ↔
      IsRequest fields content request ∧
        (∀ scheme, ⟨ascii ":scheme", scheme⟩ ∈ fields → IsHttpScheme scheme) ∧
        (∃ value, Fields.values request.fields (ascii "host") = [value] ∧ IsHttpAuthority value) ∧
        (Fields.values request.fields (ascii "content-length")).length ≤ 1 := by
  constructor
  · intro read
    unfold readMessage at read
    dsimp only at read
    split at read
    · next method scheme path isMethod isScheme isPath =>
      split at read
      · next ok =>
        obtain ⟨perm, plain, token, schemeOk, pathOk, valid, noConnection, agrees, length, host,
          lengths⟩ := ok
        cases read
        have isHost := hostSupported_iff.1 host
        have isHttp := (isHttpScheme_iff scheme).1 schemeOk
        refine ⟨.request ⟨fields.takeWhile isPseudo, scheme,
            List.takeWhile_append_dropWhile.symm, plain, List.isPerm_iff.1 perm,
            (token_iff method).2 token, (scheme_iff scheme).2 isHttp.scheme, isPath_iff.1 pathOk,
            fun value isValue => ?_⟩ valid noConnection agrees length, fun value mem => by
              rwa [(mem_scheme List.takeWhile_append_dropWhile.symm plain
                (List.isPerm_iff.1 perm)).1 mem], isHost, by
            rwa [lengthValues_handlerFields]⟩
        obtain ⟨found, isFound, foundHost⟩ := isHost
        rw [Option.mem_def.1 isValue, hostValues_handlerFields valid] at isFound
        cases isFound
        exact isAuthority_of_host foundHost.host
      · cases read
    · cases read
  · rintro ⟨⟨⟨pseudo, scheme, split, plain, perm, token, -, pathOk, -⟩, valid,
      noConnection, agrees, length⟩, schemes, isHost, lengths⟩
    rw [lengthValues_handlerFields] at lengths
    have isPseudo : ∀ field ∈ pseudo, isPseudo field = true := fun field mem =>
      controlData_isPseudo field (perm.subset mem)
    obtain ⟨taken, dropped⟩ := takeWhile_split H2.isPseudo isPseudo plain
    obtain ⟨isMethod, isScheme, isPath, isAuthority⟩ := pseudoValue_controlData perm
    unfold readMessage
    dsimp only
    rw [split, taken, dropped, isMethod, isScheme, isPath, isAuthority]
    dsimp only
    rw [ite_eq_left ⟨List.isPerm_iff.2 perm, plain, (token_iff _).1 token,
      (isHttpScheme_iff _).2 (schemes _ ((mem_scheme split plain perm).2 rfl)), isPath_iff.2 pathOk, valid, noConnection, agrees, length,
      hostSupported_iff.2 isHost, lengths⟩]

/-- `readRequest` says what a message that has ended is for a server with the limits `limits`. -/
theorem readRequest_arrives (limits : Limits) (fields : List Field) (content : Bytes) :
    Arrives limits fields content (readRequest limits fields content) := by
  unfold readRequest
  split
  · next long => exact long
  · next fits =>
    split
    · next long => exact ⟨Nat.not_lt.1 fits, long⟩
    · next fitsBody =>
      split
      · next request read =>
        obtain ⟨isRequest, schemes, isHost, lengths⟩ := readMessage_iff.1 read
        exact ⟨isRequest, Nat.not_lt.1 fits, schemes, isHost, lengths, by
          rw [isRequest.body_eq]; exact Nat.not_lt.1 fitsBody⟩
      · next unread =>
        refine ⟨Nat.not_lt.1 fits, Nat.not_lt.1 fitsBody, fun request both => ?_⟩
        rw [readMessage_iff.2 ⟨both.1, both.2.scheme, both.2.host, both.2.length⟩] at unread
        cases unread

/-- `arrival`, which `receive` reads a request with, is the function `readRequest`. -/
theorem arrival_eq_readRequest (limits : Limits) (fields : List Field) (content : Bytes) :
    arrival limits fields content = readRequest limits fields content :=
  (arrives_iff.1 (readRequest_arrives limits fields content)).symm

/-- `readRequest` reads exactly the requests that a server with the limits `limits` serves. -/
theorem readRequest_iff {limits : Limits} {fields : List Field} {content : Bytes}
    {request : Request} :
    readRequest limits fields content = .ok request ↔
      IsRequest fields content request ∧ Supported limits fields request := by
  rw [← arrival_eq_readRequest]
  exact eq_comm.trans (arrives_iff (request := .ok request)).symm

/-- `readResponse` reads exactly the responses. -/
theorem readResponse_iff {method : Bytes} {fields : List Field} {content : Bytes}
    {response : Response} :
    readResponse method fields content = some response ↔
      IsResponse method fields content response := by
  constructor
  · intro read
    unfold readResponse at read
    split at read
    · cases read
    · next first regular =>
      split at read
      · cases read
      · next status isStatus =>
        split at read
        · next ok =>
          obtain ⟨name, three, plain, final, valid, noConnection, noTe, length, noLength⟩ := ok
          cases read
          obtain ⟨firstName, code⟩ := first
          cases name
          exact .response ⟨code, rfl, three, isStatus, plain⟩ final valid noConnection noTe length
            noLength
        · cases read
  · rintro ⟨⟨code, rfl, three, isStatus, plain⟩, final, valid, noConnection, noTe, length,
      noLength⟩
    unfold readResponse
    dsimp only
    rw [isStatus]
    dsimp only
    rw [ite_eq_left ⟨rfl, three, plain, final, valid, noConnection, noTe, length, noLength⟩]

/-! ## What Wandler writes for a response -/

/-- The name of a well-formed field does not begin with a colon. -/
theorem isPseudo_wellFormed {field : Field} (h : field.WellFormed) : isPseudo field = false := by
  obtain ⟨notEmpty, tokens, -⟩ := h
  unfold isPseudo
  cases name : field.name with
  | nil => exact absurd name notEmpty
  | cons first rest =>
    rw [name] at tokens
    have isToken : Byte.isToken first = true := (List.all_eq_true.1 tokens) first List.mem_cons_self
    have notColon : first ≠ 0x3a := fun same => by rw [same] at isToken; revert isToken; decide
    simp only [List.head?_cons, Option.some.injEq, decide_eq_false_iff_not]
    exact notColon

/-- A field that a handler may add is one that HTTP/2 allows in a response: it is not about the
connection (8.2.2), and it is not `te`. -/
theorem not_connectionSpecific_of_addable {field : Field} (addable : field.Addable) :
    field.name ∉ connectionSpecific ∧ field.name ≠ ascii "te" := by
  have names : ∀ name ∈ ascii "te" :: connectionSpecific,
      Field.isReserved ⟨name, []⟩ = true ∨ Field.isOfConnection ⟨name, []⟩ = true := by decide
  have notIn : field.name ∉ ascii "te" :: connectionSpecific := fun mem => by
    rcases names field.name mem with reserved | connection
    · exact absurd (addable.not_reserved.symm.trans reserved) (by decide)
    · exact absurd (addable.not_ofConnection.symm.trans connection) (by decide)
  exact ⟨fun mem => notIn (List.mem_cons_of_mem _ mem),
    fun isTe => notIn (isTe ▸ List.mem_cons_self)⟩

/-- What Wandler writes for the response `v` of a handler (`responseSection`) is read as what a
client gets of `v` (`Response.onWire`, as in HTTP/1.1): with its type, and without its content if the
request was HEAD. -/
theorem isResponse_responseSection {method : Bytes} {v : Response} (valid : v.Valid)
    (sized : Bool := true) :
    IsResponse method (responseSection v sized) (v.onWire method).body (v.onWire method) := by
  have addable : ∀ field ∈ v.sentFields, field.Addable := sentFields_addable valid
  have sent : ∀ field ∈ v.sentFields, field ∈ v.fields ∨ field = defaultType := fun field mem => by
    unfold Response.sentFields at mem
    split at mem
    · exact .inl mem
    · simpa using mem
  have noTe : ∀ field ∈ v.sentFields, field.name ≠ ascii "te" := fun field mem =>
    (not_connectionSpecific_of_addable (addable field mem)).2
  have noConnection : NoConnectionFields v.sentFields := fun field mem =>
    ⟨(not_connectionSpecific_of_addable (addable field mem)).1,
      fun isTe => absurd isTe (noTe field mem)⟩
  have status : (Bytes.ofNat v.status).length = 3 := status_length valid
  obtain ⟨⟨final, bounded, empty⟩, fields⟩ := valid
  have lowerCase : ∀ field ∈ v.sentFields, Bytes.toLower field.name = field.name := fun field mem =>
    (sent field mem).elim (fun mem => (fields field mem).2) (by rintro rfl; decide)
  have lower : (v.sentFields.map fun field => (⟨Bytes.toLower field.name, field.value⟩ : Field)) =
      v.sentFields := by
    conv => rhs; rw [← List.map_id v.sentFields]
    exact List.map_congr_left fun field mem => by rw [lowerCase field mem]; rfl
  have noLength : Fields.values v.sentFields (ascii "content-length") = [] :=
    values_addable addable (by decide)
  have kept : v.sentFields.filter (!·.isReserved) = v.sentFields :=
    List.filter_eq_self.2 fun field mem => by simp [(addable field mem).not_reserved]
  have plain : ∀ field ∈ v.sentFields, isPseudo field = false := fun field mem =>
    isPseudo_wellFormed (addable field mem).1
  have validFields : ∀ field ∈ v.sentFields, ValidField field := fun field mem =>
    ⟨(addable field mem).1, lowerCase field mem⟩
  unfold responseSection
  rw [lower]
  by_cases says : (sized && !v.noBody) = true
  rotate_left
  · -- No `content-length`.
    rw [ite_eq_right says, List.nil_append]
    have same : v.onWire method =
        ⟨v.status, v.sentFields.filter (!·.isReserved), (v.onWire method).body⟩ := by
      rw [kept]
      rfl
    conv => rhs; rw [same]
    refine .response ⟨_, rfl, status, Bytes.toNat?_ofNat _, plain⟩ final validFields noConnection
      noTe ?_ (fun _ => noLength)
    split
    · next without =>
      unfold Response.onWire
      split
      · rfl
      · next notHead => exact empty (without.resolve_left notHead)
    · intro value mem
      rw [noLength] at mem
      cases mem
  · -- `content-length` is the length of the handler's content.
    have noBody : ¬ v.noBody = true := by
      intro h; rw [h, Bool.not_true, Bool.and_false] at says; cases says
    rw [ite_eq_left says]
    have length : (lengthField v).WellFormed := lengthField_wellFormed v
    have lowerName : Bytes.toLower (ascii "content-length") = ascii "content-length" := by decide
    have notTe : ascii "content-length" ≠ ascii "te" := by decide
    have isLength : ValidField ⟨ascii "content-length", Bytes.ofNat v.body.length⟩ :=
      ⟨⟨(show ascii "content-length" ≠ [] from by decide),
        (show (ascii "content-length").all Byte.isToken = true from by decide), length.2.2.1,
        length.2.2.2⟩, lowerName⟩
    have values :
        Fields.values
          ([(⟨ascii "content-length", Bytes.ofNat v.body.length⟩ : Field)] ++ v.sentFields)
          (ascii "content-length") = [Bytes.ofNat v.body.length] := by
      rw [values_append, noLength]
      simp [Fields.values, lowerName]
    have same : v.onWire method =
        ⟨v.status,
          ([(⟨ascii "content-length", Bytes.ofNat v.body.length⟩ : Field)] ++ v.sentFields).filter
            (!·.isReserved), (v.onWire method).body⟩ := by
      have dropped : ([(⟨ascii "content-length", Bytes.ofNat v.body.length⟩ : Field)] ++
          v.sentFields).filter (!·.isReserved) = v.sentFields := by
        rw [List.filter_append, kept]
        simp [Field.isReserved, reservedNames, lowerName]
      rw [dropped]
      rfl
    have notStatus : v.status ≠ 204 := fun is204 => noBody (by simp [Response.noBody, is204])
    conv => rhs; rw [same]
    refine .response ⟨_, rfl, status, Bytes.toNat?_ofNat _, fun field mem => ?_⟩ final
      (fun field mem => ?_) (fun field mem => ?_) (fun field mem => ?_) ?_
      (fun is204 => absurd is204 notStatus)
    · rcases List.mem_append.1 mem with first | rest
      · cases List.mem_singleton.1 first
        exact isPseudo_wellFormed isLength.1
      · exact plain field rest
    · rcases List.mem_append.1 mem with first | rest
      · cases List.mem_singleton.1 first
        exact isLength
      · exact validFields field rest
    · rcases List.mem_append.1 mem with first | rest
      · cases List.mem_singleton.1 first
        exact ⟨(show ascii "content-length" ∉ connectionSpecific from by decide),
          fun isTe => absurd isTe notTe⟩
      · exact noConnection field rest
    · rcases List.mem_append.1 mem with first | rest
      · cases List.mem_singleton.1 first
        exact notTe
      · exact noTe field rest
    · by_cases head : method = ascii "HEAD"
      · rw [ite_eq_left (.inl head)]
        unfold Response.onWire
        rw [ite_eq_left head]
      · have hasContent : ¬ WithoutContent method v.status := fun without =>
          without.elim head (fun isNone => noBody isNone)
        rw [ite_eq_right hasContent]
        intro value mem
        rw [values] at mem
        cases List.mem_singleton.1 mem
        have whole : (v.onWire method).body = v.body := by
          unfold Response.onWire
          rw [ite_eq_right head]
        rw [whole]
        exact Bytes.toNat?_ofNat _

end Wandler.H2
