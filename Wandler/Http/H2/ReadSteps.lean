/-
`readMessage`, in the order of the Go code.

The Go functions of `h2message.go` read a request in small steps, each in time proportional to the
fields. Here are functions that say what each step computes, and proofs that the steps together
compute `readMessage` (`readMessage_steps`). They are about Lean's functions only: that the Go
functions compute them is in `Wandler/Proof/H2Message.lean`.
-/
module

public import Batteries.Data.List.Perm
public import Wandler.Http.H2.ReadMessage

@[expose] public section

namespace Wandler.H2

/-! ## The pseudo-header fields -/

/-- What a field after the pseudo-header fields of a request has to be (8.2.1, 8.2.2, 8.3). -/
def IsRegular (field : Field) : Prop :=
  isPseudo field = false ∧ ValidField field ∧ field.name ∉ connectionSpecific ∧
    (field.name = ascii "te" → field.value = ascii "trailers")

instance (field : Field) : Decidable (IsRegular field) := by unfold IsRegular; infer_instance

/-- A request has no field after the pseudo-header fields that is not regular. -/
theorem readMessage_irregular {fields : List Field} {content : Bytes} {field : Field}
    (mem : field ∈ fields.dropWhile isPseudo) (irregular : ¬ IsRegular field) :
    readMessage fields content = none := by
  unfold readMessage
  dsimp only
  split
  · rw [ite_eq_right]
    rintro ⟨-, plain, -, -, -, valid, noConnection, -⟩
    exact irregular ⟨plain field mem, valid field mem, noConnection field mem⟩
  · rfl

/-- Where the first field is that is no pseudo-header field, and what follows it. -/
theorem mem_dropWhile_pseudo {before middle after : List Field} {field : Field}
    (isBefore : ∀ field ∈ before, isPseudo field = true)
    (isMiddle : ∀ field ∈ middle, isPseudo field = false)
    (ended : middle ≠ [] ∨ isPseudo field = false) :
    field ∈ (before ++ middle ++ field :: after).dropWhile isPseudo := by
  rw [List.append_assoc, List.dropWhile_append_of_pos isBefore]
  cases middle with
  | nil =>
    have notPseudo := ended.resolve_left fun h => h rfl
    simp [notPseudo]
  | cons first middle => simp [isMiddle first List.mem_cons_self]

/-- The fields in `controlData` are different. -/
theorem controlData_nodup {method scheme path : Bytes} {authority : Option Bytes} :
    (controlData method scheme path authority).Nodup := by
  have methodScheme : ascii ":method" ≠ ascii ":scheme" := by decide
  have methodPath : ascii ":method" ≠ ascii ":path" := by decide
  have methodAuthority : ascii ":method" ≠ ascii ":authority" := by decide
  have schemePath : ascii ":scheme" ≠ ascii ":path" := by decide
  have schemeAuthority : ascii ":scheme" ≠ ascii ":authority" := by decide
  have pathAuthority : ascii ":path" ≠ ascii ":authority" := by decide
  cases authority <;>
    simp [controlData, methodScheme, methodPath, methodAuthority, schemePath, schemeAuthority,
      pathAuthority]

/-- The pseudo-header fields are those of a request if the three are there, and no more than these
and the authority: their number says so. -/
theorem isPerm_controlData {pseudo : List Field} {method scheme path : Bytes}
    (isMethod : pseudoValue (ascii ":method") pseudo = some method)
    (isScheme : pseudoValue (ascii ":scheme") pseudo = some scheme)
    (isPath : pseudoValue (ascii ":path") pseudo = some path) :
    pseudo.isPerm (controlData method scheme path (pseudoValue (ascii ":authority") pseudo)) =
        true ↔
      pseudo.length = if (pseudoValue (ascii ":authority") pseudo).isSome then 4 else 3 := by
  have count : (controlData method scheme path (pseudoValue (ascii ":authority") pseudo)).length =
      if (pseudoValue (ascii ":authority") pseudo).isSome then 4 else 3 := by
    cases pseudoValue (ascii ":authority") pseudo <;> rfl
  rw [List.isPerm_iff, ← count]
  constructor
  · exact List.Perm.length_eq
  · intro same
    refine (List.Subperm.perm_of_length_le (List.subperm_of_subset controlData_nodup ?_)
      (Nat.le_of_eq same)).symm
    intro field mem
    rcases mem_controlData.1 mem with rfl | rfl | rfl | ⟨isAuthority, name⟩
    · exact pseudoValue_mem isMethod
    · exact pseudoValue_mem isScheme
    · exact pseudoValue_mem isPath
    · cases field
      cases name
      exact pseudoValue_mem isAuthority

/-! ## The fields that a handler sees -/

/-- The fields with the authority as the field `host` (`handlerFields`), without joined cookies. -/
def withHost (authority : Option Bytes) (regular : List Field) : List Field :=
  match authority with
  | some authority => ⟨ascii "host", authority⟩ :: regular.filter (·.name ≠ ascii "host")
  | none => regular

/-- The rest of the fields, where the first `cookie` gets the value `value` and the others are left
out. `found` says that the first has been there. -/
def joinWith (value : Bytes) : (found : Bool) → List Field → List Field
  | _, [] => []
  | found, field :: rest =>
    if field.name ≠ ascii "cookie" then field :: joinWith value found rest
    else if found then joinWith value true rest
    else ⟨ascii "cookie", value⟩ :: joinWith value true rest

/-- The rest of the joined value of the cookies. `found` says that one has been there. -/
def cookieRest : (found : Bool) → List Field → Bytes
  | _, [] => []
  | found, field :: rest =>
    if field.name = ascii "cookie" then
      (if found then ascii "; " else []) ++ field.value ++ cookieRest true rest
    else cookieRest found rest

theorem joinWith_found (value : Bytes) (fields : List Field) :
    joinWith value true fields = fields.filter (·.name ≠ ascii "cookie") := by
  induction fields with
  | nil => rfl
  | cons field rest ih =>
    unfold joinWith
    by_cases isCookie : field.name = ascii "cookie" <;> simp [isCookie, ih]

theorem joinWith_first (value : Bytes) {before rest : List Field} {cookie : Field}
    (absent : ∀ field ∈ before, field.name ≠ ascii "cookie")
    (isCookie : cookie.name = ascii "cookie") :
    joinWith value false (before ++ cookie :: rest) =
      before ++ ⟨ascii "cookie", value⟩ :: rest.filter (·.name ≠ ascii "cookie") := by
  induction before with
  | nil =>
    rw [List.nil_append, joinWith, ite_eq_right (not_not_intro isCookie), joinWith_found]
    rfl
  | cons field before ih =>
    rw [List.cons_append, joinWith, ite_eq_left (absent field List.mem_cons_self),
      ih fun other mem => absent other (List.mem_cons_of_mem _ mem)]
    rfl

theorem joinWith_none (value : Bytes) {fields : List Field}
    (absent : ∀ field ∈ fields, field.name ≠ ascii "cookie") :
    joinWith value false fields = fields := by
  induction fields with
  | nil => rfl
  | cons field rest ih =>
    rw [joinWith, ite_eq_left (absent field List.mem_cons_self),
      ih fun other mem => absent other (List.mem_cons_of_mem _ mem)]

/-- The values of the cookies are found by the name as it is, because it is in lower case. -/
theorem cookieRest_eq {fields : List Field}
    (lower : ∀ field ∈ fields, Bytes.toLower field.name = field.name) :
    cookieRest true fields =
        (Fields.values fields (ascii "cookie")).flatMap (ascii "; " ++ ·) ∧
      cookieRest false fields =
        ((Fields.values fields (ascii "cookie")).intersperse (ascii "; ")).flatten := by
  have joined : ∀ (separator : Bytes) (values : List Bytes) (value : Bytes),
      ((value :: values).intersperse separator).flatten =
        value ++ values.flatMap (separator ++ ·) := by
    intro separator values
    induction values with
    | nil => intro value; simp
    | cons next values ih =>
      intro value
      rw [show (value :: next :: values).intersperse separator =
        value :: separator :: (next :: values).intersperse separator from rfl]
      simp [ih next]
  induction fields with
  | nil => exact ⟨rfl, rfl⟩
  | cons field rest ih =>
    obtain ⟨more, first⟩ := ih fun other mem => lower other (List.mem_cons_of_mem _ mem)
    have isLower := lower field List.mem_cons_self
    unfold cookieRest
    by_cases isCookie : field.name = ascii "cookie"
    · have values : Fields.values (field :: rest) (ascii "cookie") =
          field.value :: Fields.values rest (ascii "cookie") := by
        simp [Fields.values, isLower.trans isCookie]
      rw [values, ite_eq_left isCookie, ite_eq_left isCookie, joined, more]
      simp
    · have values : Fields.values (field :: rest) (ascii "cookie") =
          Fields.values rest (ascii "cookie") := by
        simp [Fields.values, isLower, isCookie]
      rw [values, ite_eq_right isCookie, ite_eq_right isCookie]
      exact ⟨more, first⟩

/-- `joinCookies`, in one pass over the fields. -/
theorem joinCookies_eq {fields : List Field}
    (lower : ∀ field ∈ fields, Bytes.toLower field.name = field.name) :
    joinCookies fields = joinWith (cookieRest false fields) false fields := by
  rw [(cookieRest_eq lower).2]
  have whole : fields.takeWhile (·.name ≠ ascii "cookie") ++
      fields.dropWhile (·.name ≠ ascii "cookie") = fields := List.takeWhile_append_dropWhile
  have before : ∀ field ∈ fields.takeWhile (·.name ≠ ascii "cookie"),
      field.name ≠ ascii "cookie" := fun field mem => by
    simpa using List.all_eq_true.1 List.all_takeWhile field mem
  have rest : fields.drop (fields.takeWhile (·.name ≠ ascii "cookie")).length =
      fields.dropWhile (·.name ≠ ascii "cookie") := by
    have cut := congrArg (List.drop (fields.takeWhile (·.name ≠ ascii "cookie")).length) whole
    rw [List.drop_left' rfl] at cut
    exact cut.symm
  unfold joinCookies
  dsimp only
  cases split : fields.dropWhile (·.name ≠ ascii "cookie") with
  | nil =>
    have absent : ∀ field ∈ fields, field.name ≠ ascii "cookie" := by
      rw [split, List.append_nil] at whole
      rw [← whole]
      exact before
    have noValues : Fields.values fields (ascii "cookie") = [] := by
      simp only [Fields.values, List.map_eq_nil_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
      intro field mem isCookie
      exact absent field mem (lower field mem ▸ isCookie)
    rw [joinWith_none _ absent, noValues, ite_eq_left (by decide)]
  | cons cookie others =>
    have isCookie : cookie.name = ascii "cookie" := by
      have := List.head?_dropWhile_not (fun field : Field => decide (field.name ≠ ascii "cookie"))
        fields
      rw [split] at this
      simpa using this
    rw [rest, split]
    rw [split] at whole
    clear rest split
    generalize fields.takeWhile (·.name ≠ ascii "cookie") = front at *
    subst whole
    obtain ⟨name, value⟩ := cookie
    dsimp only at isCookie
    subst isCookie
    have frontValues : Fields.values front (ascii "cookie") = [] := by
      simp only [Fields.values, List.map_eq_nil_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
      intro field mem same
      exact before field mem (lower field (by simp [mem]) ▸ same)
    have values : Fields.values (front ++ ⟨ascii "cookie", value⟩ :: others) (ascii "cookie") =
        value :: Fields.values others (ascii "cookie") := by
      rw [values_append, frontValues]
      simp [Fields.values, show Bytes.toLower (ascii "cookie") = ascii "cookie" by decide]
    rw [joinWith_first _ before rfl]
    split
    · next one =>
      have noOthers : Fields.values others (ascii "cookie") = [] := by
        rw [values, List.length_cons] at one
        exact List.eq_nil_of_length_eq_zero (by omega)
      have kept : others.filter (·.name ≠ ascii "cookie") = others := by
        rw [List.filter_eq_self]
        intro field mem
        simp only [Fields.values, List.map_eq_nil_iff, List.filter_eq_nil_iff,
          decide_eq_true_eq] at noOthers
        have := noOthers field mem
        rw [lower field (by simp [mem])] at this
        simpa using this
      rw [values, noOthers, kept]
      simp
    · simp

/-! ## The steps together -/

/-- What `readMessage` checks once it has the values of the pseudo-header fields, in the order of
the Go code. `regular` are the fields after them, and `length` is the length of the content. -/
def Checks (pseudo regular : List Field) (method scheme path : Bytes) (authority : Option Bytes)
    (length : Nat) : Prop :=
  pseudo.length = (if authority.isSome then 4 else 3) ∧
    (method ≠ [] ∧ method.all Byte.isToken = true) ∧ isHttpScheme scheme = true ∧
    isPath method path = true ∧
    ((Fields.values regular (ascii "content-length")).length ≤ 1 ∧
      ContentLengthIs regular length) ∧
    HostAgrees authority regular ∧ hostSupported (withHost authority regular) = true

instance (pseudo regular : List Field) (method scheme path : Bytes) (authority : Option Bytes)
    (length : Nat) : Decidable (Checks pseudo regular method scheme path authority length) := by
  unfold Checks; infer_instance

/-- `readMessage` of fields that are cut into the pseudo-header fields and regular ones. -/
theorem readMessage_steps {pseudo regular : List Field} {content : Bytes}
    (isPseudo : ∀ field ∈ pseudo, isPseudo field = true)
    (isRegular : ∀ field ∈ regular, IsRegular field) :
    readMessage (pseudo ++ regular) content =
      match pseudoValue (ascii ":method") pseudo, pseudoValue (ascii ":scheme") pseudo,
          pseudoValue (ascii ":path") pseudo with
      | some method, some scheme, some path =>
        let authority := pseudoValue (ascii ":authority") pseudo
        if Checks pseudo regular method scheme path authority content.length then
          some ⟨method, path, joinCookies (withHost authority regular), content, ascii "HTTP/2.0"⟩
        else none
      | _, _, _ => none := by
  have plain := fun field mem => (isRegular field mem).1
  obtain ⟨taken, dropped⟩ := takeWhile_split H2.isPseudo isPseudo plain
  unfold readMessage
  dsimp only
  rw [taken, dropped]
  cases isMethod : pseudoValue (ascii ":method") pseudo with
  | none => rfl
  | some method =>
  cases isScheme : pseudoValue (ascii ":scheme") pseudo with
  | none => rfl
  | some scheme =>
  cases isPath : pseudoValue (ascii ":path") pseudo with
  | none => rfl
  | some path =>
  dsimp only
  have fields : handlerFields (pseudoValue (ascii ":authority") pseudo) regular =
      joinCookies (withHost (pseudoValue (ascii ":authority") pseudo) regular) := rfl
  have host : hostSupported (handlerFields (pseudoValue (ascii ":authority") pseudo) regular) =
      hostSupported (withHost (pseudoValue (ascii ":authority") pseudo) regular) := by
    unfold hostSupported
    rw [fields, values_joinCookies (by decide)]
  rw [host, fields]
  congr 1
  rw [isPerm_controlData isMethod isScheme isPath]
  simp only [eq_iff_iff, Checks]
  constructor
  · rintro ⟨count, -, token, schemeOk, pathOk, -, -, agrees, length, host, lengths⟩
    exact ⟨count, token, schemeOk, pathOk, ⟨lengths, length⟩, agrees, host⟩
  · rintro ⟨count, token, schemeOk, pathOk, ⟨lengths, length⟩, agrees, host⟩
    exact ⟨count, plain, token, schemeOk, pathOk, fun field mem => (isRegular field mem).2.1,
      fun field mem => (isRegular field mem).2.2, agrees, length, host, lengths⟩

/-- In HTTP/2 the field `host` is replaced as in HTTP/1.1, where its name may be in upper case. -/
theorem withHost_eq {authority : Bytes} {regular : List Field}
    (isRegular : ∀ field ∈ regular, IsRegular field) :
    Fields.withHost authority regular = withHost (some authority) regular := by
  refine congrArg (_ :: ·) (List.filter_congr fun field mem => ?_)
  rw [(isRegular field mem).2.1.2]

/-- The names of these fields are in lower case, as `joinCookies_eq` needs them. -/
theorem lower_withHost {authority : Option Bytes} {regular : List Field}
    (isRegular : ∀ field ∈ regular, IsRegular field) :
    ∀ field ∈ withHost authority regular, Bytes.toLower field.name = field.name := by
  have lower : ∀ field ∈ regular, Bytes.toLower field.name = field.name := fun field mem =>
    (isRegular field mem).2.1.2
  cases authority with
  | none => exact lower
  | some authority =>
    intro field mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact show Bytes.toLower (ascii "host") = ascii "host" by decide
    · exact lower field (List.mem_filter.1 mem).1

end Wandler.H2
