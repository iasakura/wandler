/-
What an application for browsers does besides its pages, and what browsers do with it. Package browser computes
these definitions (`Wandler/Proof/Browser.lean`).

* `Response.seeOther`: the answer to a form, which leads to a path of this site;
* `Cookie`: what a server asks a browser to keep. `Cookie.reads`: the algorithm of RFC 6265, 5.2, with which a browser
  reads the field Set-Cookie, finds the same name, value and attributes;
* `Request.isFromOtherSite`: whether a page of another site has made the browser send the request.
  `Request.IsFromPage` is what the Fetch Standard says that the browser sends, and `isFromOtherSite_of_page` and
  `isFromOtherSite_of_own` say that the function tells the two apart. `guarded` answers such requests without an action.
-/
module

public import Wandler.Account.App
public import Wandler.Http.Input
public import Wandler.Http.UrlFacts

@[expose] public section

namespace Wandler

/-! ## Moving on -/

/-- A visible ASCII character. -/
def Byte.IsVisible (byte : Byte) : Prop := 32 < byte.toNat ∧ byte.toNat < 127

instance (byte : Byte) : Decidable byte.IsVisible := by unfold Byte.IsVisible; infer_instance

/-- The path is one of this site: it begins with one slash, and has only visible ASCII characters. A browser takes what
follows `//` or `/\` for the name of another site, and leaves out tabs and line breaks (URL Standard, 4.4). -/
def IsPath (path : Bytes) : Prop :=
  ascii "/" <+: path ∧ ¬ ascii "//" <+: path ∧ ¬ ascii "/\\" <+: path ∧ ∀ byte ∈ path, byte.IsVisible

instance (path : Bytes) : Decidable (IsPath path) := by unfold IsPath; infer_instance

/-- "303 (See Other) status code indicates that the server is redirecting the user agent to a different resource"
(RFC 9110, 15.4.4): the browser sends a GET to `path`, or to `/` if that is not a path of this site. -/
def Response.seeOther (path : Bytes) : Response :=
  { status := 303, fields := [⟨ascii "location", if IsPath path then path else ascii "/"⟩], body := [] }

theorem trim_visible {text : Bytes} (visible : ∀ byte ∈ text, byte.IsVisible) : Bytes.trim text = text := by
  have notBlank : ∀ byte : Byte, byte.IsVisible → Byte.isBlank byte = false := by decide +kernel
  exact trim_eq (fun byte mem => notBlank byte (visible byte (List.mem_of_mem_head? mem)))
    fun byte mem => notBlank byte (visible byte (List.mem_of_mem_getLast? mem))

/-- Visible characters may be in a field. -/
theorem visible_field {name value : Bytes} (isName : (⟨name, []⟩ : Field).Addable)
    (visible : ∀ byte ∈ value, byte.IsVisible) : (⟨name, value⟩ : Field).Addable := by
  have isValue : ∀ byte : Byte, byte.IsVisible → Byte.isFieldValue byte = true := by decide +kernel
  exact ⟨⟨isName.1.1, isName.1.2.1, List.all_eq_true.2 fun byte mem => isValue byte (visible byte mem),
    trim_visible visible⟩, isName.2⟩

theorem Response.seeOther_valid (path : Bytes) : (Response.seeOther path).Valid := by
  refine ⟨by simp [seeOther, Response.noBody], fun field mem => ?_⟩
  obtain rfl := List.mem_singleton.1 mem
  refine ⟨visible_field (by decide +kernel) ?_, show Bytes.toLower (ascii "location") = ascii "location" by decide⟩
  split
  · next isPath => exact isPath.2.2.2
  · decide +kernel

/-! ## Cookies -/

/-- What a server asks a browser to keep, and to send with each request to this host. Scripts cannot read it. -/
structure Cookie where
  name : Bytes
  value : Bytes
  /-- How many seconds the browser keeps it, or else until it is closed. -/
  maxAge : Option Nat := none
  /-- The browser sends it only over TLS, and to localhost. -/
  isSecure : Bool := false
  /-- The browser sends it also when a link of another site leads here. -/
  isLax : Bool := false

/-- The characters of a value: `cookie-octet` of RFC 6265, 4.1.1. They are the visible ASCII characters except `"`, `,`,
`;` and `\`. -/
def IsCookieValue (value : Bytes) : Prop :=
  ∀ byte ∈ value, byte.IsVisible ∧ byte ∉ ascii "\",;\\"

instance (value : Bytes) : Decidable (IsCookieValue value) := by unfold IsCookieValue; infer_instance

structure Cookie.Valid (cookie : Cookie) : Prop where
  name : IsName cookie.name
  value : IsCookieValue cookie.value

/-- The attributes of a cookie. One without a value, such as `HttpOnly`, has `[]`. -/
def Cookie.attributes (cookie : Cookie) : List (Bytes × Bytes) :=
  [(ascii "Path", ascii "/"), (ascii "HttpOnly", []),
    (ascii "SameSite", if cookie.isLax then ascii "Lax" else ascii "Strict")] ++
  (if cookie.isSecure then [(ascii "Secure", [])] else []) ++
  (cookie.maxAge.map fun seconds => (ascii "Max-Age", Bytes.ofNat seconds)).toList

/-- An attribute, as it follows a semicolon. -/
def writeAttribute (field : Bytes × Bytes) : Bytes :=
  ascii " " ++ field.1 ++ if field.2 = [] then [] else ascii "=" ++ field.2

/-- The value of the field Set-Cookie. -/
def Cookie.encode (cookie : Cookie) : Bytes :=
  cookie.name ++ ascii "=" ++ cookie.value ++
    cookie.attributes.flatMap fun field => ascii ";" ++ writeAttribute field

/-- One of the attributes: "If the cookie-av string contains a %x3D ("=") character: The (possibly empty) attribute-name
string consists of the characters up to, but not including, the first %x3D ("=") character, and the (possibly empty)
attribute-value string consists of the characters after the first %x3D ("=") character. Otherwise: The attribute-name
string consists of the entire cookie-av string, and the attribute-value string is empty. Remove any leading or trailing
WSP characters" (RFC 6265, 5.2). -/
def readAttribute (text : Bytes) : Bytes × Bytes :=
  match cutByte 61 text with
  | some (name, value) => (Bytes.toLower (Bytes.trim name), Bytes.trim value)
  | none => (Bytes.toLower (Bytes.trim text), [])

/-- How a browser reads the value of Set-Cookie (RFC 6265, 5.2): the name, the value and the attributes, which are
between semicolons. The case of the name of an attribute has no meaning. Without a `=` (61) before the first semicolon
(59) it "MUST ignore the set-cookie-string entirely". -/
def readSetCookie (text : Bytes) : Option (Bytes × Bytes × List (Bytes × Bytes)) :=
  match Bytes.splitAt 59 text with
  | [] => none
  | pair :: attributes =>
    (cutByte 61 pair).map fun (name, value) =>
      (Bytes.trim name, Bytes.trim value, attributes.map readAttribute)

theorem readAttribute_write {name value : Bytes} (isName : ∀ byte ∈ name, byte.IsVisible ∧ byte ≠ 61)
    (isValue : ∀ byte ∈ value, byte.IsVisible) : readAttribute (writeAttribute (name, value)) = (Bytes.toLower name, value) := by
  have blank {text : Bytes} (visible : ∀ byte ∈ text, byte.IsVisible) : Bytes.trim (32 :: text) = text := by
    have tight : Tight text := by rw [← trim_visible visible]; exact trim_tight text
    rw [show (32 :: text : Bytes) = [32] ++ text ++ [] by rw [List.append_nil]; rfl, trim_append (by decide) tight rfl]
  have noEquals : (61 : Byte) ∉ (32 :: name : Bytes) := by
    rw [List.mem_cons, not_or]; exact ⟨by decide, fun mem => (isName _ mem).2 rfl⟩
  unfold readAttribute writeAttribute
  dsimp only
  by_cases empty : value = []
  · rw [ite_eq_left empty]
    rw [show ascii " " ++ name ++ [] = 32 :: name by rw [List.append_nil]; rfl, cutByte_eq_none.2 noEquals]
    dsimp only
    rw [blank fun byte mem => (isName byte mem).1, empty]
  · rw [ite_eq_right empty, show ascii " " ++ name ++ (ascii "=" ++ value) = (32 :: name) ++ 61 :: value from rfl, cutByte_append noEquals]
    dsimp only
    rw [blank fun byte mem => (isName byte mem).1, trim_visible isValue]

theorem splitAt_parts {first : Bytes} {parts : List Bytes} (isFirst : (59 : Byte) ∉ first)
    (areParts : ∀ part ∈ parts, (59 : Byte) ∉ part) :
    Bytes.splitAt 59 (first ++ parts.flatMap (ascii ";" ++ ·)) = first :: parts := by
  induction parts generalizing first with
  | nil => rw [List.flatMap_nil, List.append_nil]; exact splitAt_of_not_mem isFirst
  | cons part parts ih =>
    rw [List.flatMap_cons, show first ++ (ascii ";" ++ part ++ parts.flatMap (ascii ";" ++ ·)) =
      first ++ 59 :: (part ++ parts.flatMap (ascii ";" ++ ·)) from rfl, splitAt_append _ isFirst,
      ih (areParts part List.mem_cons_self) fun other mem => areParts other (List.mem_cons_of_mem _ mem)]

theorem Cookie.attributes_visible {cookie : Cookie} : ∀ field ∈ cookie.attributes,
    (∀ byte ∈ field.1, byte.IsVisible ∧ byte ≠ 61 ∧ byte ≠ 59) ∧ ∀ byte ∈ field.2, byte.IsVisible ∧ byte ≠ 59 := by
  have digits : ∀ byte : Byte, Byte.isDigit byte = true → byte.IsVisible ∧ byte ≠ 59 := by decide +kernel
  have fixed : ∀ isLax isSecure : Bool, ∀ field ∈ ([(ascii "Path", ascii "/"), (ascii "HttpOnly", []),
      (ascii "SameSite", if isLax then ascii "Lax" else ascii "Strict")] ++
      (if isSecure then [(ascii "Secure", [])] else []) : List (Bytes × Bytes)),
      (∀ byte ∈ field.1, byte.IsVisible ∧ byte ≠ 61 ∧ byte ≠ 59) ∧ ∀ byte ∈ field.2, byte.IsVisible ∧ byte ≠ 59 := by
    decide +kernel
  intro field mem
  rcases List.mem_append.1 mem with mem | mem
  · exact fixed _ _ _ mem
  · rw [Option.mem_toList, Option.map_eq_some_iff] at mem
    obtain ⟨seconds, -, rfl⟩ := mem
    exact ⟨show ∀ byte ∈ ascii "Max-Age", byte.IsVisible ∧ byte ≠ 61 ∧ byte ≠ 59 by decide +kernel,
      fun byte mem => digits byte (Bytes.ofNat_digit mem)⟩

theorem Cookie.Valid.name_visible {cookie : Cookie} (valid : cookie.Valid) :
    ∀ byte ∈ cookie.name, byte.IsVisible ∧ byte ≠ 61 ∧ byte ≠ 59 := by
  have all : ∀ byte : Byte, Byte.isAlpha byte ∨ Byte.isDigit byte ∨ byte ∈ ascii "-_" →
      byte.IsVisible ∧ byte ≠ 61 ∧ byte ≠ 59 := by decide +kernel
  exact fun byte mem => all byte (valid.name.2.2 byte mem)

/-- A browser reads the cookie that was written. -/
theorem Cookie.reads {cookie : Cookie} (valid : cookie.Valid) : readSetCookie cookie.encode =
    some (cookie.name, cookie.value, cookie.attributes.map fun (name, value) => (Bytes.toLower name, value)) := by
  have name := valid.name_visible
  have octet : ∀ byte : Byte, byte ∉ ascii "\",;\\" → byte ≠ 59 := by decide +kernel
  have pair : (59 : Byte) ∉ cookie.name ++ ascii "=" ++ cookie.value := by
    simp only [List.mem_append, not_or]
    exact ⟨⟨fun mem => (name _ mem).2.2 rfl, by decide⟩, fun mem => octet _ (valid.value _ mem).2 rfl⟩
  have parts : ∀ part ∈ cookie.attributes.map writeAttribute, (59 : Byte) ∉ part := by
    intro part mem
    obtain ⟨field, isField, rfl⟩ := List.mem_map.1 mem
    obtain ⟨isName, isValue⟩ := Cookie.attributes_visible field isField
    have isValue : (59 : Byte) ∉ field.2 := fun mem => (isValue _ mem).2 rfl
    unfold writeAttribute
    simp only [List.mem_append, not_or]
    refine ⟨⟨by decide, fun mem => (isName _ mem).2.2 rfl⟩, ?_⟩
    split
    · exact List.not_mem_nil
    · rw [List.mem_append, not_or]; exact ⟨by decide, isValue⟩
  unfold readSetCookie Cookie.encode
  rw [show (cookie.attributes.flatMap fun field => ascii ";" ++ writeAttribute field) =
    (cookie.attributes.map writeAttribute).flatMap (ascii ";" ++ ·) by rw [List.flatMap_map], splitAt_parts pair parts]
  dsimp only
  rw [List.append_assoc, show ascii "=" ++ cookie.value = 61 :: cookie.value from rfl,
    cutByte_append fun mem => (name _ mem).2.1 rfl, Option.map_some]
  dsimp only
  rw [trim_visible fun byte mem => (name byte mem).1, trim_visible fun byte mem => (valid.value byte mem).1, List.map_map]
  congr 3
  refine List.map_congr_left fun field mem => ?_
  obtain ⟨isName, isValue⟩ := Cookie.attributes_visible field mem
  exact readAttribute_write (fun byte mem => ⟨(isName byte mem).1, (isName byte mem).2.1⟩) fun byte mem => (isValue byte mem).1

/-- The last byte of some parts after `first` is the last of one of them. -/
theorem last_flatMap {first : Bytes} {parts : List Bytes} (isFirst : ∃ byte ∈ first.getLast?, byte.IsVisible)
    (areParts : ∀ part ∈ parts, ∃ byte ∈ part.getLast?, byte.IsVisible) :
    ∃ byte ∈ (first ++ parts.flatten).getLast?, byte.IsVisible := by
  induction parts generalizing first with
  | nil => rw [List.flatten_nil, List.append_nil]; exact isFirst
  | cons part parts ih =>
    rw [List.flatten_cons, ← List.append_assoc]
    refine ih ?_ fun other mem => areParts other (List.mem_cons_of_mem _ mem)
    obtain ⟨byte, isLast, visible⟩ := areParts part List.mem_cons_self
    exact ⟨byte, by rw [List.getLast?_append, Option.mem_def.1 isLast]; rfl, visible⟩

/-- A cookie may be in a response. -/
theorem Cookie.field_valid {cookie : Cookie} (valid : cookie.Valid) :
    (⟨ascii "set-cookie", cookie.encode⟩ : Field).Addable := by
  have isValue : ∀ byte : Byte, byte.IsVisible ∨ byte = 32 → Byte.isFieldValue byte = true := by decide +kernel
  have notBlank : ∀ byte : Byte, byte.IsVisible → Byte.isBlank byte = false := by decide +kernel
  have name := fun byte mem => (valid.name_visible byte mem).1
  have written {field : Bytes × Bytes} (mem : field ∈ cookie.attributes) : ∀ byte ∈ writeAttribute field, byte.IsVisible ∨ byte = 32 := by
    obtain ⟨isName, isValue⟩ := Cookie.attributes_visible field mem
    intro byte mem
    unfold writeAttribute at mem
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_append.1 mem with mem | mem
      · exact .inr (List.mem_singleton.1 mem)
      · exact .inl (isName byte mem).1
    · split at mem
      · cases mem
      · rcases List.mem_append.1 mem with mem | mem
        · cases List.mem_singleton.1 mem; exact .inl (by decide)
        · exact .inl (isValue byte mem).1
  refine ⟨⟨List.cons_ne_nil _ _, rfl, List.all_eq_true.2 fun byte mem => isValue byte ?_,
    trim_eq (fun byte mem => notBlank byte ?_) fun byte mem => notBlank byte ?_⟩, rfl⟩
  · unfold Cookie.encode at mem
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_append.1 mem with mem | mem
      · rcases List.mem_append.1 mem with mem | mem
        · exact .inl (name byte mem)
        · cases List.mem_singleton.1 mem; exact .inl (by decide)
      · exact .inl (valid.value byte mem).1
    · obtain ⟨field, isField, mem⟩ := List.mem_flatMap.1 mem
      rcases List.mem_append.1 mem with mem | mem
      · cases List.mem_singleton.1 mem; exact .inl (by decide)
      · exact written isField byte mem
  · unfold Cookie.encode at mem
    cases isName : cookie.name with
    | nil => have := valid.name.1; rw [isName] at this; cases this
    | cons first rest =>
      rw [isName] at mem
      obtain rfl : first = byte := Option.some.inj mem
      exact name first (by rw [isName]; exact List.mem_cons_self)
  · unfold Cookie.encode at mem
    rw [List.flatMap_def] at mem
    obtain ⟨last, isLast, visible⟩ := last_flatMap (first := cookie.name ++ ascii "=" ++ cookie.value)
      (parts := cookie.attributes.map fun field => ascii ";" ++ writeAttribute field) (by
        rcases List.eq_nil_or_concat cookie.value with none | ⟨before, last, isValue⟩
        · refine ⟨61, ?_, by decide⟩
          rw [none, List.append_nil, List.getLast?_append]; rfl
        · refine ⟨last, ?_, (valid.value last (by rw [isValue]; simp)).1⟩
          rw [isValue]; simp) fun part mem => by
        obtain ⟨field, isField, rfl⟩ := List.mem_map.1 mem
        obtain ⟨isName, isValue⟩ := Cookie.attributes_visible field isField
        have named : field.1 ≠ [] := by
          rcases List.mem_append.1 isField with mem | mem
          · have fixed : ∀ isLax isSecure : Bool, ∀ field ∈ ([(ascii "Path", ascii "/"), (ascii "HttpOnly", []),
                (ascii "SameSite", if isLax then ascii "Lax" else ascii "Strict")] ++
                (if isSecure then [(ascii "Secure", [])] else []) : List (Bytes × Bytes)), field.1 ≠ [] := by decide +kernel
            exact fixed _ _ _ mem
          · rw [Option.mem_toList, Option.map_eq_some_iff] at mem
            obtain ⟨_, -, rfl⟩ := mem
            exact List.cons_ne_nil _ _
        unfold writeAttribute
        split
        · rw [List.append_nil, ← List.append_assoc]
          refine ⟨field.1.getLast named, ?_, (isName _ (List.getLast_mem named)).1⟩
          rw [List.getLast?_append, List.getLast?_eq_some_getLast named]; rfl
        · next some =>
          simp only [← List.append_assoc]
          refine ⟨field.2.getLast some, ?_, (isValue _ (List.getLast_mem some)).1⟩
          rw [List.getLast?_append, List.getLast?_eq_some_getLast some]; rfl
    cases (Option.mem_def.1 isLast).symm.trans (Option.mem_def.1 mem)
    exact visible

/-- The cookie of a session of package account is one of these. -/
theorem Account.sessionCookie_eq (isSecure : Bool) (token : Account.Token) :
    Account.sessionCookie isSecure token =
      ⟨ascii "set-cookie", ({ name := ascii "token", value := token, isSecure } : Cookie).encode⟩ := by
  unfold Account.sessionCookie Cookie.encode
  cases isSecure <;> simp [Cookie.attributes, writeAttribute, ascii]

/-! ## Requests from pages of other sites

"CSRF is an attack that tricks the victim into submitting a malicious request" (OWASP): a page of another site has a form
that leads here, and the browser sends the cookies of the user with it. -/

/-- The origin of a page: how it came, and from which host, with the port if it is not the usual one. Some pages have an
opaque origin, such as those in a sandbox (HTML Standard, 7.1.1). -/
inductive Origin where
  | of (isTls : Bool) (host : Bytes)
  | isOpaque

/-- "serialize an origin" of the HTML Standard, 7.1.1. -/
def Origin.write : Origin → Bytes
  | .of isTls host => (if isTls then ascii "https://" else ascii "http://") ++ host
  | .isOpaque => ascii "null"

/-- The host for which the request came. -/
def Request.host (request : Request) : Bytes := (request.header (ascii "Host")).headD []

/-- The page is one of this host. -/
def Origin.IsAt (page : Origin) (host : Bytes) : Prop := ∃ isTls : Bool, page = .of isTls host

/-- What a browser sends if a page of the origin `page` has made it send a POST request, with a form or a script.

* "Append a request `Origin` header" of the Fetch Standard, 3.1: a POST has the origin of the page, or `null`, which the
  page can choose with a referrer policy.
* "Set the `Sec-Fetch-Site` header" of Fetch Metadata, 2.3: the value is `same-origin` only if the page is of this
  origin, and `none` only if no page has made the request. A browser without Fetch Metadata does not send the field, nor
  does any browser to a server that speaks no TLS and is not on the same machine. -/
structure Request.IsFromPage (request : Request) (page : Origin) : Prop where
  origin : request.header (ascii "Origin") = [page.write] ∨ request.header (ascii "Origin") = [ascii "null"]
  site : ∀ value ∈ request.header (ascii "Sec-Fetch-Site"), value ≠ ascii "none" ∧
    (value = ascii "same-origin" → page.IsAt request.host)

/-- A page of another site has made the browser send the request, or it may have. -/
def Request.isFromOtherSite (request : Request) : Bool :=
  match request.header (ascii "Sec-Fetch-Site") with
  | site :: _ => site ≠ ascii "same-origin" ∧ site ≠ ascii "none"
  | [] =>
    match request.header (ascii "Origin") with
    | origin :: _ => origin ≠ ascii "http://" ++ request.host ∧ origin ≠ ascii "https://" ++ request.host
    | [] => false

/-- A request that a page of another site has made the browser send is found out. -/
theorem Request.isFromOtherSite_of_page {request : Request} {page : Origin} (isFrom : request.IsFromPage page)
    (other : ¬ page.IsAt request.host) : request.isFromOtherSite = true := by
  unfold Request.isFromOtherSite
  split
  · next site _ sites =>
    obtain ⟨notNone, own⟩ := isFrom.site site (by rw [sites]; exact List.mem_cons_self)
    exact decide_eq_true ⟨fun same => other (own same), notNone⟩
  · have isNull : ∀ host : Bytes, ascii "null" ≠ ascii "http://" ++ host ∧ ascii "null" ≠ ascii "https://" ++ host :=
      fun _ => ⟨nofun, nofun⟩
    rcases isFrom.origin with origin | origin <;> rw [origin] <;> dsimp only
    · refine decide_eq_true ?_
      cases page with
      | isOpaque => exact isNull _
      | of isTls host =>
        have differ : host ≠ request.host := fun same => other ⟨isTls, by rw [same]⟩
        cases isTls with
        | false => exact ⟨fun same => differ (List.append_cancel_left same), nofun⟩
        | true => exact ⟨nofun, fun same => differ (List.append_cancel_left same)⟩
    · exact decide_eq_true (isNull _)

/-- A request that a page of this host has made the browser send is not taken for one of another site. -/
theorem Request.isFromOtherSite_of_own {request : Request} {page : Origin} (own : page.IsAt request.host)
    (origin : request.header (ascii "Origin") = [page.write])
    (site : ∀ value ∈ request.header (ascii "Sec-Fetch-Site"), value = ascii "same-origin") :
    request.isFromOtherSite = false := by
  unfold Request.isFromOtherSite
  split
  · next value _ sites =>
    rw [site value (by rw [sites]; exact List.mem_cons_self)]; rfl
  · obtain ⟨isTls, rfl⟩ := own
    rw [origin]
    dsimp only
    refine decide_eq_false fun h => ?_
    cases isTls with
    | false => exact h.1 rfl
    | true => exact h.2 rfl

/-- A program that is no browser sends neither field. -/
theorem Request.isFromOtherSite_of_none {request : Request} (origin : request.header (ascii "Origin") = [])
    (site : request.header (ascii "Sec-Fetch-Site") = []) : request.isFromOtherSite = false := by
  unfold Request.isFromOtherSite; rw [site, origin]

/-- The answer to a request of another site. -/
def crossSite : Response := { status := 403, body := ascii "This request was not made on a page of this site.\n" }

/-- What a route does with a guard: a request of another site gets a 403, and does nothing. -/
def guarded {Action Result : Type} (next : Request → List Param → Procedure Action Result) (request : Request)
    (values : List Param) : Procedure Action Result :=
  if request.isFromOtherSite then .respond crossSite else next request values

end Wandler
