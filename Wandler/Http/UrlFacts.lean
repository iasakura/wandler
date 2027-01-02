/-
Whatever a client encodes in a request, it is read as that (`Wandler/Http/Url.lean`).

The first section says how a client encodes parameters. How it encodes the segments of a path is in
`Wandler/Http/Url.lean`. The theorems are at the end: `read_encoded_target`, `read_encoded_form` and
`splitTarget_url`.
-/
module

public import Wandler.Http.Cut
public import Wandler.Http.Url

@[expose] public section

namespace Wandler

/-! ## Encoding -/

/-- A name or a value, as a browser encodes it (URL Standard, section 5.2). -/
def encodeFormText (bs : Bytes) : Bytes :=
  bs.flatMap fun b =>
    if b = Byte.space then [Byte.plus]
    else if b.isAlpha || b.isDigit || (ascii "*-._").contains b then [b]
    else b.escape

def encodeForm (params : List Param) : Bytes :=
  (ascii "&").intercalate
    (params.map fun param => encodeFormText param.name ++ ascii "=" ++ encodeFormText param.value)

/-! ## Reading what was encoded -/

theorem percentDecode_cons {b : Byte} (h : b ≠ Byte.percent) (rest : Bytes) :
    percentDecode (b :: rest) = (percentDecode rest).map (b :: ·) := by
  rw [percentDecode.eq_def]; simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]

theorem hexDigit?_hexDigit : ∀ n < 16, Byte.hexDigit? (Byte.hexDigit n) = some n := by decide

theorem percentDecode_escape (b : Byte) (rest : Bytes) :
    percentDecode (b.escape ++ rest) = (percentDecode rest).map (b :: ·) := by
  have value : BitVec.ofNat 8 (16 * (b.toNat / 16) + b.toNat % 16) = b := by
    rw [Nat.div_add_mod]; simp
  rw [Byte.escape, percentDecode.eq_def]
  simp only [List.cons_append, List.nil_append, ne_eq, not_true_eq_false, ↓reduceIte,
    hexDigit?_hexDigit (b.toNat / 16) (by omega), hexDigit?_hexDigit (b.toNat % 16) (by omega), value]

/-- Decoding undoes any encoding that escapes `%` and may escape anything else. -/
theorem percentDecode_flatMap {encode : Byte → Bytes} (bs : Bytes)
    (h : ∀ b, encode b = b.escape ∨ (encode b = [b] ∧ b ≠ Byte.percent)) :
    percentDecode (bs.flatMap encode) = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons]
    rcases h b with h | ⟨h, hb⟩
    · rw [h, percentDecode_escape, ih]; rfl
    · rw [h, List.singleton_append, percentDecode_cons hb, ih]; rfl

theorem percentDecode_percentEncode (bs : Bytes) : percentDecode (percentEncode bs) = some bs := by
  refine percentDecode_flatMap bs fun b => ?_
  split
  · next h => exact .inr ⟨rfl, by rintro rfl; revert h; decide⟩
  · exact .inl rfl

theorem splitAt_append {sep : Byte} {before : Bytes} (after : Bytes) (h : sep ∉ before) :
    Bytes.splitAt sep (before ++ sep :: after) = before :: Bytes.splitAt sep after := by
  induction before with
  | nil => simp [Bytes.splitAt]
  | cons b before ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, Bytes.splitAt, ih h.2]
    simp [Ne.symm h.1]

theorem splitAt_of_not_mem {sep : Byte} {bs : Bytes} (h : sep ∉ bs) : Bytes.splitAt sep bs = [bs] := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.mem_cons, not_or] at h
    rw [Bytes.splitAt, ih h.2]
    simp [Ne.symm h.1]

/-- The bytes of an escape. -/
theorem mem_escape {a b : Byte} (h : b ∈ a.escape) :
    b = Byte.percent ∨ ∃ n < 16, b = Byte.hexDigit n := by
  simp only [Byte.escape, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · exact .inl h
  · exact .inr ⟨_, by omega, h⟩
  · exact .inr ⟨_, by omega, h⟩

/-- An encoding does not have `sep` if it escapes `sep`. -/
theorem not_mem_flatMap {encode : Byte → Bytes} {sep : Byte} (bs : Bytes)
    (h : ∀ a, encode a = a.escape ∨ sep ∉ encode a)
    (hsep : sep ≠ Byte.percent ∧ ∀ n < 16, sep ≠ Byte.hexDigit n) : sep ∉ bs.flatMap encode := by
  intro hmem
  obtain ⟨a, -, hmem⟩ := List.mem_flatMap.1 hmem
  rcases h a with h | h
  · rcases mem_escape (h ▸ hmem) with h | ⟨n, hn, h⟩
    · exact hsep.1 h
    · exact hsep.2 n hn h
  · exact h hmem

theorem not_mem_percentEncode {sep : Byte} (bs : Bytes) (reserved : sep.isUnreserved = false)
    (hsep : sep ≠ Byte.percent ∧ ∀ n < 16, sep ≠ Byte.hexDigit n) : sep ∉ percentEncode bs := by
  refine not_mem_flatMap bs (fun a => ?_) hsep
  split
  · next h =>
    refine .inr fun hmem => ?_
    rw [← List.mem_singleton.1 hmem, reserved] at h; cases h
  · exact .inl rfl

theorem not_mem_encodeFormText {sep : Byte} (bs : Bytes)
    (reserved : (sep.isAlpha || sep.isDigit || (ascii "*-._").contains sep) = false)
    (hsep : sep ≠ Byte.plus ∧ sep ≠ Byte.percent ∧ ∀ n < 16, sep ≠ Byte.hexDigit n) :
    sep ∉ encodeFormText bs := by
  refine not_mem_flatMap bs (fun a => ?_) hsep.2
  split
  · exact .inr fun hmem => hsep.1 (List.mem_singleton.1 hmem)
  split
  · next h =>
    refine .inr fun hmem => ?_
    rw [← List.mem_singleton.1 hmem, reserved] at h; cases h
  · exact .inl rfl

theorem decodePath_encodePath {segments : List Bytes} (h : segments ≠ []) :
    decodePath (encodePath segments) = some segments := by
  have noSlash (segment : Bytes) : Byte.slash ∉ percentEncode segment :=
    not_mem_percentEncode segment (by decide) (by decide)
  have split : ∀ segment : Bytes, ∀ segments : List Bytes,
      Bytes.splitAt Byte.slash (percentEncode segment ++ encodePath segments) =
        (segment :: segments).map percentEncode := by
    intro segment segments
    induction segments generalizing segment with
    | nil => rw [encodePath, List.flatMap_nil, List.append_nil, splitAt_of_not_mem (noSlash _)]; rfl
    | cons next segments ih =>
      rw [encodePath, List.flatMap_cons, List.cons_append, splitAt_append _ (noSlash _), ← encodePath,
        ih]
      rfl
  have all : ∀ segments : List Bytes, (segments.map percentEncode).mapM percentDecode = some segments := by
    intro segments
    induction segments with
    | nil => rfl
    | cons segment segments ih =>
      rw [List.map_cons, List.mapM_cons, percentDecode_percentEncode, ih]; rfl
  match segments, h with
  | segment :: segments, _ =>
    rw [encodePath, List.flatMap_cons, decodePath, List.cons_append, List.drop_one, List.tail_cons,
      ← encodePath, split, all]

/-- What `decodeFormText` does with `+` does not touch an escape. -/
theorem map_escape (b : Byte) :
    b.escape.map (fun b => if b = Byte.plus then Byte.space else b) = b.escape := by
  have digit : ∀ n < 16, Byte.hexDigit n ≠ Byte.plus := by decide
  rw [Byte.escape, List.map_cons, List.map_cons, List.map_cons, ite_eq_right (by decide),
    ite_eq_right (digit _ (by omega)), ite_eq_right (digit _ (by omega))]
  rfl

theorem decodeFormText_encodeFormText (bs : Bytes) : decodeFormText (encodeFormText bs) = some bs := by
  rw [decodeFormText, encodeFormText, List.map_flatMap]
  -- A space becomes `+` and then a space again.
  refine percentDecode_flatMap bs fun b => ?_
  split
  · next h => subst h; exact .inr ⟨rfl, by decide⟩
  split
  · next h =>
    have hplus : b ≠ Byte.plus := by rintro rfl; revert h; decide
    have hpercent : b ≠ Byte.percent := by rintro rfl; revert h; decide
    exact .inr ⟨by rw [List.map_singleton, ite_eq_right hplus], hpercent⟩
  · exact .inl (map_escape b)

theorem decodeParam_encode (param : Param) :
    decodeParam (encodeFormText param.name ++ ascii "=" ++ encodeFormText param.value) = some param := by
  have h : Byte.equalsSign ∉ encodeFormText param.name :=
    not_mem_encodeFormText _ (by decide) (by decide)
  rw [show ascii "=" = [Byte.equalsSign] from rfl, List.append_assoc, List.singleton_append, decodeParam,
    cutByte_append h]
  simp [decodeFormText_encodeFormText]

theorem encodeForm_cons (param next : Param) (params : List Param) :
    encodeForm (param :: next :: params) =
      encodeFormText param.name ++ ascii "=" ++ encodeFormText param.value ++
        Byte.ampersand :: encodeForm (next :: params) := by
  simp [encodeForm, List.intercalate]; rfl

theorem decodeForm_encodeForm (params : List Param) : decodeForm (encodeForm params) = some params := by
  let encode (param : Param) : Bytes :=
    encodeFormText param.name ++ ascii "=" ++ encodeFormText param.value
  have noAmpersand (param : Param) : Byte.ampersand ∉ encode param := fun h => by
    simp only [encode, List.mem_append] at h
    rcases h with (h | h) | h
    · exact not_mem_encodeFormText _ (by decide) (by decide) h
    · revert h; decide
    · exact not_mem_encodeFormText _ (by decide) (by decide) h
  have split : ∀ param : Param, ∀ params : List Param,
      Bytes.splitAt Byte.ampersand (encodeForm (param :: params)) = (param :: params).map encode := by
    intro param params
    induction params generalizing param with
    | nil =>
      rw [show encodeForm [param] = encode param by simp [encodeForm, List.intercalate, encode],
        splitAt_of_not_mem (noAmpersand param)]
      rfl
    | cons next params ih =>
      rw [encodeForm_cons, splitAt_append _ (noAmpersand param), ih]; rfl
  have all : ∀ params : List Param, (params.map encode).mapM decodeParam = some params := by
    intro params
    induction params with
    | nil => rfl
    | cons param params ih => rw [List.map_cons, List.mapM_cons, decodeParam_encode, ih]; rfl
  match params with
  | [] => rfl
  | param :: params =>
    rw [decodeForm, split, List.filter_eq_self.2, all]
    intro pair h
    obtain ⟨param, -, rfl⟩ := List.mem_map.1 h
    simp [encode, ascii]

/-! ## The theorems -/

theorem isEncoded_cons {extra : Bytes} {b : Byte} (h : b ≠ 37) (bs : Bytes) :
    isEncoded extra (b :: bs) =
      ((b.isUnreserved || b.isSubDelim || extra.contains b) && isEncoded extra bs) := by
  rw [isEncoded.eq_def]; simp only [h, ↓reduceIte]

theorem isEncoded_percentEncode {extra : Bytes} (bs rest : Bytes) :
    isEncoded extra (percentEncode bs ++ rest) = isEncoded extra rest := by
  have isHex : ∀ n < 16, (Byte.hexDigit n).isHex = true := by decide
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [percentEncode, List.flatMap_cons, ← percentEncode, List.append_assoc]
    split
    · next unreserved =>
      have notPercent : b ≠ 37 := by rintro rfl; revert unreserved; decide
      rw [List.singleton_append, isEncoded_cons notPercent, unreserved, ih]; simp
    · rw [Byte.escape, List.cons_append, List.cons_append, List.cons_append, List.nil_append, isEncoded,
        ite_eq_left rfl]
      simp only [isHex _ (show b.toNat / 16 < 16 by omega), isHex _ (show b.toNat % 16 < 16 by omega), ih,
        Bool.true_and]

/-- Whatever the segments are, `encodePath` makes a path that a request can have. -/
theorem isOriginForm_encodePath {segments : List Bytes} (h : segments ≠ []) :
    isOriginForm (encodePath segments) = true := by
  have noQuery : Byte.questionMark ∉ encodePath segments := fun mem => by
    obtain ⟨segment, -, mem⟩ := List.mem_flatMap.1 mem
    rcases List.mem_cons.1 mem with mem | mem
    · exact absurd mem (by decide)
    · exact not_mem_percentEncode segment (by decide) (by decide) mem
  have isPath : ∀ segments : List Bytes, isEncoded (ascii ":@/") (encodePath segments) = true := by
    intro segments
    induction segments with
    | nil => rfl
    | cons segment segments ih =>
      rw [encodePath, List.flatMap_cons, ← encodePath, List.cons_append,
        isEncoded_cons (by decide), isEncoded_percentEncode, ih]
      decide
  obtain ⟨segment, rest, rfl⟩ := List.exists_cons_of_ne_nil h
  rw [isOriginForm, cutByte_eq_none.2 noQuery]
  simp only [isPath, Bool.and_true]
  simp [encodePath]

/-- Whatever segments and parameters a client puts in a target, the handler finds these. -/
theorem read_encoded_target {r : Request} {segments : List Bytes} {params : List Param}
    (some_segment : segments ≠ [])
    (target : r.target = encodePath segments ++ ascii "?" ++ encodeForm params) :
    r.pathSegments = some segments ∧ r.query = some params := by
  have notInPath {sep : Byte} (reserved : sep.isUnreserved = false)
      (hsep : sep ≠ Byte.percent ∧ ∀ n < 16, sep ≠ Byte.hexDigit n) (hslash : sep ≠ Byte.slash) :
      sep ∉ encodePath segments := by
    intro h
    obtain ⟨segment, -, h⟩ := List.mem_flatMap.1 h
    rcases List.mem_cons.1 h with h | h
    · exact hslash h
    · exact not_mem_percentEncode segment reserved hsep h
  have notInQuery : ∀ params : List Param, Byte.numberSign ∉ encodeForm params := by
    intro params
    have notInParam (param : Param) : Byte.numberSign ∉
        encodeFormText param.name ++ ascii "=" ++ encodeFormText param.value := by
      simp only [List.mem_append, not_or]
      exact ⟨⟨not_mem_encodeFormText _ (by decide) (by decide), by decide⟩,
        not_mem_encodeFormText _ (by decide) (by decide)⟩
    induction params with
    | nil => exact List.not_mem_nil
    | cons param params ih =>
      cases params with
      | nil => simpa [encodeForm, List.intercalate] using notInParam param
      | cons next params =>
        rw [encodeForm_cons, List.mem_append, List.mem_cons, not_or, not_or]
        exact ⟨notInParam param, by decide, ih⟩
  obtain ⟨segment, rest, rfl⟩ := List.exists_cons_of_ne_nil some_segment
  have split : splitTarget r.target = some (encodePath (segment :: rest), encodeForm params) := by
    rw [target, show ascii "?" = [Byte.questionMark] from rfl, List.append_assoc, List.singleton_append,
      splitTarget, ite_eq_right, withoutAuthority, ite_eq_left (by simp [encodePath]), Option.map_some,
      cutByte_append (notInPath (by decide) (by decide) (by decide))]
    · simp [encodePath]
    · simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨notInPath (by decide) (by decide) (by decide), by decide, notInQuery params⟩
  constructor
  · rw [Request.pathSegments, split]; exact decodePath_encodePath some_segment
  · rw [Request.query, split]; exact decodeForm_encodeForm params

/-- Whatever parameters a client puts in a form, the handler finds these. -/
theorem read_encoded_form {r : Request} {contentType : Bytes} {params : List Param}
    (header : r.header (ascii "Content-Type") = [contentType]) (form : isFormType contentType)
    (body : r.body = encodeForm params) : r.form = some params := by
  have header : Fields.values r.fields (ascii "content-type") = [contentType] := header
  rw [Request.form, header]
  simp only [form, ↓reduceIte, body, decodeForm_encodeForm]

/-- A URL is read as what follows its host. -/
theorem splitTarget_url {authority resource : Bytes}
    (host : authority ≠ [] ∧
      ∀ b ∈ authority, b ≠ Byte.slash ∧ b ≠ Byte.questionMark ∧ b ≠ Byte.numberSign)
    (path : resource.head? = some Byte.slash) :
    splitTarget (ascii "http://" ++ authority ++ resource) = splitTarget resource := by
  obtain ⟨hne, host⟩ := host
  obtain ⟨rest, rfl⟩ : ∃ rest, resource = Byte.slash :: rest := by
    cases resource with
    | nil => cases path
    | cons b rest => cases path; exact ⟨rest, rfl⟩
  have hfragment : Byte.numberSign ∈ ascii "http://" ++ authority ++ Byte.slash :: rest ↔
      Byte.numberSign ∈ Byte.slash :: rest := by
    rw [List.mem_append, List.mem_append]
    refine ⟨fun h => ?_, .inr⟩
    rcases h with (h | h) | h
    · exact absurd h (by decide)
    · exact absurd rfl (host _ h).2.2
    · exact h
  have hauthority : withoutAuthority (ascii "http://" ++ authority ++ Byte.slash :: rest) =
      withoutAuthority (Byte.slash :: rest) := by
    have hall : ∀ b ∈ authority, (b ≠ Byte.slash && b ≠ Byte.questionMark : Bool) = true := by
      intro b hb
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨(host b hb).1, (host b hb).2.1⟩
    have hscheme : dropPrefixLower (ascii "http://") (ascii "http://" ++ (authority ++ Byte.slash :: rest)) =
        some (authority ++ Byte.slash :: rest) := by
      rw [dropPrefixLower, List.take_left, ite_eq_left (by decide), List.drop_left]
    rw [withoutAuthority, ite_eq_right (by simp [ascii]), List.append_assoc, hscheme]
    simp only [Option.some_or]
    rw [List.takeWhile_append_of_pos hall, List.dropWhile_append_of_pos hall]
    simp [hne, withoutAuthority]
  rw [splitTarget, splitTarget, hauthority]
  simp only [hfragment]

end Wandler
