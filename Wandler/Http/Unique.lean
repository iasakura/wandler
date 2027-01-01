/-
A message of RFC 9112 can be read in one way only.

* `isRequest_unique`, `isResponse_unique`: bytes have at most one syntax tree.
* `isRequest_prefix`, `isResponse_prefix`: a message that says where it ends is not the start of
  another message. So what a client reads is the message that was sent, whatever is sent after it.
  Only a response that lasts until the connection is closed (6.3, rule 8) does not say where it
  ends.
-/
module

public import Wandler.Http.Agree

@[expose] public section

set_option maxRecDepth 100000

namespace Wandler

open Rule Rfc5234 Rfc9110 Rfc9112

/-! ## The bytes of a target are visible characters -/

namespace Rfc3986

theorem digit_visible : Within DIGIT Byte.isVisible := by unfold DIGIT; within
theorem alpha_visible : Within ALPHA Byte.isVisible := by unfold ALPHA; within
theorem hexdig_visible : Within HEXDIG Byte.isVisible := by
  unfold HEXDIG; within [digit_visible]
theorem unreserved_visible : Within unreserved Byte.isVisible := by
  unfold unreserved; within [digit_visible, alpha_visible]
theorem subDelims_visible : Within subDelims Byte.isVisible := by unfold subDelims; within
theorem pctEncoded_visible : Within pctEncoded Byte.isVisible := by
  unfold pctEncoded; within [hexdig_visible]
theorem pchar_visible : Within pchar Byte.isVisible := by
  unfold pchar; within [unreserved_visible, pctEncoded_visible, subDelims_visible]
theorem segment_visible : Within segment Byte.isVisible := by
  unfold segment; within [pchar_visible]
theorem segmentNz_visible : Within segmentNz Byte.isVisible := by
  unfold segmentNz; within [pchar_visible]
theorem pathAbempty_visible : Within pathAbempty Byte.isVisible := by
  unfold pathAbempty; within [segment_visible]
theorem pathAbsolute_visible : Within pathAbsolute Byte.isVisible := by
  unfold pathAbsolute; within [segment_visible, segmentNz_visible]
theorem pathRootless_visible : Within pathRootless Byte.isVisible := by
  unfold pathRootless; within [segment_visible, segmentNz_visible]
theorem pathEmpty_visible : Within pathEmpty Byte.isVisible := by
  unfold pathEmpty; within [pchar_visible]
theorem query_visible : Within query Byte.isVisible := by
  unfold query; within [pchar_visible]
theorem scheme_visible : Within scheme Byte.isVisible := by
  unfold scheme; within [digit_visible, alpha_visible]
theorem userinfo_visible : Within userinfo Byte.isVisible := by
  unfold userinfo; within [unreserved_visible, pctEncoded_visible, subDelims_visible]
theorem decOctet_visible : Within decOctet Byte.isVisible := by
  unfold decOctet; within [digit_visible]
theorem ipv4address_visible : Within ipv4address Byte.isVisible := by
  unfold ipv4address; within [decOctet_visible]
theorem h16_visible : Within h16 Byte.isVisible := by unfold h16; within [hexdig_visible]
theorem ls32_visible : Within ls32 Byte.isVisible := by
  unfold ls32; within [h16_visible, ipv4address_visible]
theorem ipv6address_visible : Within ipv6address Byte.isVisible := by
  unfold ipv6address; within [h16_visible, ls32_visible]
theorem ipvFuture_visible : Within ipvFuture Byte.isVisible := by
  unfold ipvFuture; within [hexdig_visible, unreserved_visible, subDelims_visible]
theorem ipLiteral_visible : Within ipLiteral Byte.isVisible := by
  unfold ipLiteral; within [ipv6address_visible, ipvFuture_visible]
theorem regName_visible : Within regName Byte.isVisible := by
  unfold regName; within [unreserved_visible, pctEncoded_visible, subDelims_visible]
theorem host_visible : Within host Byte.isVisible := by
  unfold host; within [ipLiteral_visible, ipv4address_visible, regName_visible]
theorem port_visible : Within port Byte.isVisible := by unfold port; within [digit_visible]
theorem authority_visible : Within authority Byte.isVisible := by
  unfold authority; within [userinfo_visible, host_visible, port_visible]
theorem hierPart_visible : Within hierPart Byte.isVisible := by
  unfold hierPart
  within [authority_visible, pathAbempty_visible, pathAbsolute_visible, pathRootless_visible,
    pathEmpty_visible]
theorem absoluteURI_visible : Within absoluteURI Byte.isVisible := by
  unfold absoluteURI; within [scheme_visible, hierPart_visible, query_visible]
theorem absolutePath_visible : Within Rfc9110.absolutePath Byte.isVisible := by
  unfold Rfc9110.absolutePath; within [segment_visible]

end Rfc3986

open Rfc3986

theorem visible_plain {bs : Bytes} (h : ∀ b ∈ bs, Byte.isVisible b = true) :
    Plain bs ∧ (32 : Byte) ∉ bs := by
  have all : ∀ b : Byte, Byte.isVisible b = true → b ≠ 13 ∧ b ≠ 10 ∧ b ≠ 32 := by decide
  exact ⟨fun b hb => ⟨(all b (h b hb)).1, (all b (h b hb)).2.1⟩,
    fun hm => (all 32 (h 32 hm)).2.2 rfl⟩

/-! ## Lines -/

theorem cutLine_plain {line : Bytes} (hl : Plain line) (rest : Bytes) :
    cutLine (line ++ (crlf ++ rest)) = some (line, some rest) := by
  induction line with
  | nil => simp [cutLine, crlf]
  | cons b l ih =>
    have hb := hl b (by simp)
    have ih := ih fun x hx => hl x (by simp [hx])
    cases hm : l ++ (crlf ++ rest) with
    | nil => simp [crlf] at hm
    | cons b' m =>
      rw [List.cons_append, hm, cutLine, ite_eq_right hb.1, ite_eq_right hb.2, ← hm, ih]
      rfl

/-- A line that ends in CRLF is read in one way. -/
theorem line_unique {l l' x x' : Bytes} (hl : Plain l) (hl' : Plain l')
    (e : l ++ (crlf ++ x) = l' ++ (crlf ++ x')) : l = l' ∧ x = x' := by
  have h := congrArg cutLine e
  rw [cutLine_plain hl, cutLine_plain hl'] at h
  simpa using h

/-- Lines that each end in CRLF, and then an empty line, are read in one way. -/
theorem lines_unique {lines lines' : List Bytes} {x x' : Bytes}
    (hl : ∀ l ∈ lines, Plain l ∧ l ≠ []) (hl' : ∀ l ∈ lines', Plain l ∧ l ≠ [])
    (e : lines.flatMap (· ++ crlf) ++ (crlf ++ x) = lines'.flatMap (· ++ crlf) ++ (crlf ++ x')) :
    lines = lines' ∧ x = x' := by
  have empty : Plain ([] : Bytes) := by simp [Plain]
  induction lines generalizing lines' with
  | nil =>
    cases lines' with
    | nil => simpa using e
    | cons l' ls' =>
      simp only [List.flatMap_nil, List.flatMap_cons, List.append_assoc] at e
      have := (line_unique (l := []) empty (hl' l' (by simp)).1 e).1
      exact absurd this.symm (hl' l' (by simp)).2
  | cons l ls ih =>
    cases lines' with
    | nil =>
      simp only [List.flatMap_nil, List.flatMap_cons, List.append_assoc] at e
      have := (line_unique (l' := []) (hl l (by simp)).1 empty e).1
      exact absurd this (hl l (by simp)).2
    | cons l' ls' =>
      simp only [List.flatMap_cons, List.append_assoc] at e
      obtain ⟨rfl, etail⟩ := line_unique (hl l (by simp)).1 (hl' l' (by simp)).1 e
      obtain ⟨rfl, rfl⟩ := ih (fun m hm => hl m (by simp [hm]))
        (fun m hm => hl' m (by simp [hm])) etail
      exact ⟨rfl, rfl⟩

/-- A head and what follows it are read in one way. -/
theorem head_unique {start start' : Bytes} {lines lines' : List Bytes} {x x' : Bytes}
    (hs : Plain start) (hs' : Plain start')
    (hl : ∀ l ∈ lines, Plain l ∧ l ≠ []) (hl' : ∀ l ∈ lines', Plain l ∧ l ≠ [])
    (e : start ++ crlf ++ lines.flatMap (· ++ crlf) ++ crlf ++ x =
      start' ++ crlf ++ lines'.flatMap (· ++ crlf) ++ crlf ++ x') :
    start = start' ∧ lines = lines' ∧ x = x' := by
  simp only [List.append_assoc] at e
  obtain ⟨rfl, etail⟩ := line_unique hs hs' e
  exact ⟨rfl, lines_unique hl hl' etail⟩

theorem FieldLines.unique {lines : List Bytes} {fields fields' : List Field}
    (h : FieldLines lines fields) (h' : FieldLines lines fields') : fields = fields' := by
  have e := (mapM_readField_iff.2 h).symm.trans (mapM_readField_iff.2 h')
  exact Option.some.inj e

/-! ## Versions -/

theorem Rfc9112.IsVersion.digits {bs : Bytes} {version : Version} (h : IsVersion bs version) :
    (∃ major, version.major = [major] ∧ major.isDigit = true) ∧
      ∃ minor, version.minor = [minor] ∧ minor.isDigit = true := by
  cases h with
  | @mk name major minor hname hmajor hminor =>
    exact ⟨(digit_iff major).1 hmajor, (digit_iff minor).1 hminor⟩

theorem Rfc9112.IsVersion.unique {bs : Bytes} {version version' : Version}
    (h : IsVersion bs version) (h' : IsVersion bs version') : version = version' := by
  obtain ⟨⟨a, ha, -⟩, ⟨b, hb, -⟩⟩ := h.digits
  obtain ⟨⟨a', ha', -⟩, ⟨b', hb', -⟩⟩ := h'.digits
  have e := h.eq.symm.trans h'.eq
  cases version; cases version'
  dsimp only [Version.bytes] at ha hb ha' hb' e
  subst ha hb ha' hb'
  simp only [List.append_assoc] at e
  have e := List.append_cancel_left e
  rw [show ascii "." = [46] from by decide] at e
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true, true_and] at e
  rw [e.1, e.2]

/-- The bytes of a version: visible characters. -/
theorem Rfc9112.IsVersion.visible {bs : Bytes} {version : Version} (h : IsVersion bs version) :
    ∀ b ∈ bs, Byte.isVisible b = true := by
  have digit : ∀ b : Byte, b.isDigit = true → b.isVisible = true := by decide
  obtain ⟨⟨a, ha, hda⟩, ⟨c, hc, hdc⟩⟩ := h.digits
  rw [h.eq, Version.bytes, ha, hc]
  intro b hb
  simp only [List.mem_append, List.mem_singleton] at hb
  rcases hb with ((hb | rfl) | hb) | rfl
  · revert b; decide
  · exact digit _ hda
  · revert b; decide
  · exact digit _ hdc

/-! ## Targets -/

/-- The tree of a target, from the method and the bytes. -/
def classify (method target : Bytes) : Target :=
  if method = ascii "CONNECT" then
    match cutByte 58 target.reverse with
    | some (digits, name) => .authority name.reverse digits.reverse
    | none => .asterisk
  else if target = ascii "*" then .asterisk
  else if target.head? = some 47 then
    match cutByte 63 target with
    | some (path, rest) => .origin path (some rest)
    | none => .origin target none
  else .absolute target

theorem absoluteURI_head {uri : Bytes} (h : absoluteURI uri) :
    ∃ b rest, uri = b :: rest ∧ b.isAlpha = true := by
  obtain ⟨shc, q, rfl, ⟨sc, hier, rfl, ⟨s, c, rfl, hs, -⟩, -⟩, -⟩ := h
  obtain ⟨a, rest, rfl, ha, -⟩ := hs
  obtain ⟨b, rfl, hb⟩ := (alpha_iff a).1 ha
  exact ⟨b, rest ++ c ++ hier ++ q, by simp, hb⟩

theorem absolutePath_question {path : Bytes} (h : Rfc9110.absolutePath path) :
    path.head? = some 47 ∧ (63 : Byte) ∉ path := by
  obtain ⟨hE, hhead⟩ := (absolutePath_iff path).1 h
  refine ⟨hhead, fun hm => ?_⟩
  have := isEncoded_bytes hE 63 hm
  revert this; decide

/-- The tree of a target is determined by the method and the bytes. -/
theorem Rfc9112.IsTarget.classify {method target : Bytes} {tree : Target}
    (h : IsTarget method target tree) : tree = classify method target := by
  unfold Wandler.classify
  cases h with
  | @origin path hm hp =>
    obtain ⟨hhead, hq⟩ := absolutePath_question hp
    rw [ite_eq_right hm, ite_eq_right (by rintro rfl; revert hhead; decide), ite_eq_left hhead,
      cutByte_eq_none.2 hq]
  | @originQuery path query hm hp hq =>
    obtain ⟨hhead, hno⟩ := absolutePath_question hp
    have hhead' : (path ++ ascii "?" ++ query).head? = some 47 := by
      cases path with
      | nil => simp at hhead
      | cons b path => simpa using hhead
    rw [ite_eq_right hm, ite_eq_right (by intro e; rw [e] at hhead'; revert hhead'; decide),
      ite_eq_left hhead', show path ++ ascii "?" ++ query = path ++ 63 :: query by
        simp [show ascii "?" = [63] from by decide], cutByte_append hno]
  | @absolute uri hm hu =>
    obtain ⟨b, rest, rfl, hb⟩ := absoluteURI_head hu
    have star : ∀ b : Byte, b.isAlpha = true → b ≠ 42 ∧ b ≠ 47 := by decide
    rw [ite_eq_right hm, ite_eq_right (by
        rw [show ascii "*" = [42] from by decide]
        intro e
        simp only [List.cons.injEq] at e
        exact (star b hb).1 e.1),
      ite_eq_right (by simpa using (star b hb).2)]
  | @authority h0 port hm hh hp =>
    have hport : (58 : Byte) ∉ port.reverse := fun hmem => by
      have := List.all_eq_true.1 ((port_iff port).1 hp) 58 (by simpa using hmem)
      revert this; decide
    rw [ite_eq_left hm, show (h0 ++ ascii ":" ++ port).reverse = port.reverse ++ 58 :: h0.reverse
      by simp [show ascii ":" = [58] from by decide], cutByte_append hport]
    simp
  | asterisk ho =>
    rw [ite_eq_right (by rw [ho]; decide), ite_eq_left rfl]

/-- The bytes of a target: visible characters. -/
theorem Rfc9112.IsTarget.visible {method target : Bytes} {tree : Target}
    (h : IsTarget method target tree) : ∀ b ∈ target, Byte.isVisible b = true := by
  cases h with
  | origin _ hp => exact absolutePath_visible _ hp
  | @originQuery path query _ hp hq =>
    intro b hb
    simp only [List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · exact absolutePath_visible _ hp b hb
    · revert b; decide
    · exact query_visible _ hq b hb
  | absolute _ hu => exact absoluteURI_visible _ hu
  | @authority h0 port _ hh hp =>
    intro b hb
    simp only [List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · exact host_visible _ hh b hb
    · revert b; decide
    · exact port_visible _ hp b hb
  | asterisk _ => decide

/-! ## Start lines -/

theorem Rfc9112.IsRequestLine.inv {line : Bytes} {tree : RequestLine} (h : IsRequestLine line tree) :
    ∃ m t v target version, line = m ++ (32 :: (t ++ 32 :: v)) ∧ Rfc9112.method m ∧
      IsTarget m t target ∧ IsVersion v version ∧ tree = ⟨m, target, version⟩ := by
  cases h with
  | @mk m t v target version hm hT hV =>
    exact ⟨m, t, v, target, version, by simp [show ascii " " = [32] from by decide], hm, hT, hV,
      rfl⟩

theorem Rfc9112.IsRequestLine.plain {line : Bytes} {tree : RequestLine}
    (h : IsRequestLine line tree) : Plain line := by
  obtain ⟨m, t, v, target, version, rfl, hm, hT, hV, -⟩ := h.inv
  have htok := ((token_iff m).1 hm).2
  intro b hb
  simp only [List.mem_append, List.mem_cons] at hb
  rcases hb with hb | rfl | hb | rfl | hb
  · exact Byte.isToken_plain (List.all_eq_true.1 htok b hb)
  · decide
  · exact (visible_plain hT.visible).1 b hb
  · decide
  · exact (visible_plain hV.visible).1 b hb

theorem Rfc9112.IsRequestLine.unique {line : Bytes} {tree tree' : RequestLine}
    (h : IsRequestLine line tree) (h' : IsRequestLine line tree') : tree = tree' := by
  obtain ⟨m, t, v, target, version, rfl, hm, hT, hV, rfl⟩ := h.inv
  obtain ⟨m', t', v', target', version', e, hm', hT', hV', rfl⟩ := h'.inv
  have space : ∀ {m : Bytes}, Rfc9112.method m → (32 : Byte) ∉ m := fun hm hmem =>
    absurd (List.all_eq_true.1 ((token_iff _).1 hm).2 32 hmem) (by decide)
  have e1 := congrArg (cutByte 32) e
  rw [cutByte_append (space hm), cutByte_append (space hm')] at e1
  simp only [Option.some.injEq, Prod.mk.injEq] at e1
  obtain ⟨rfl, e2⟩ := e1
  have e2 := congrArg (cutByte 32) e2
  rw [cutByte_append (visible_plain hT.visible).2, cutByte_append (visible_plain hT'.visible).2] at e2
  simp only [Option.some.injEq, Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  rw [hT.classify, hT'.classify, hV.unique hV']

theorem Rfc9112.IsStatusLine.inv {line : Bytes} {tree : StatusLine} (h : IsStatusLine line tree) :
    ∃ v code reason version, line = v ++ (32 :: (code ++ 32 :: reason)) ∧ IsVersion v version ∧
      statusCode code ∧ opt reasonPhrase reason ∧ tree = ⟨version, code, reason⟩ := by
  cases h with
  | @mk v code reason version hV hcode hreason =>
    exact ⟨v, code, reason, version, by simp [show ascii " " = [32] from by decide], hV, hcode,
      hreason, rfl⟩

theorem Rfc9112.IsStatusLine.plain {line : Bytes} {tree : StatusLine}
    (h : IsStatusLine line tree) : Plain line := by
  obtain ⟨v, code, reason, version, rfl, hV, hcode, hreason, -⟩ := h.inv
  have hr : reason.all Byte.isFieldValue = true := by
    rcases hreason with rfl | hreason
    · rfl
    · exact ((reasonPhrase_iff reason).1 hreason).2
  intro b hb
  simp only [List.mem_append, List.mem_cons] at hb
  rcases hb with hb | rfl | hb | rfl | hb
  · exact (visible_plain hV.visible).1 b hb
  · decide
  · exact digit_plain (fun c hc => List.all_eq_true.1 ((statusCode_iff code).1 hcode).2 c hc) b hb
  · decide
  · exact Byte.isFieldValue_plain (List.all_eq_true.1 hr b hb)

theorem Rfc9112.IsStatusLine.unique {line : Bytes} {tree tree' : StatusLine}
    (h : IsStatusLine line tree) (h' : IsStatusLine line tree') : tree = tree' := by
  obtain ⟨v, code, reason, version, rfl, hV, hcode, hreason, rfl⟩ := h.inv
  obtain ⟨v', code', reason', version', e, hV', hcode', hreason', rfl⟩ := h'.inv
  have digits : ∀ {code : Bytes}, statusCode code → (32 : Byte) ∉ code := fun hc hmem =>
    absurd (List.all_eq_true.1 ((statusCode_iff _).1 hc).2 32 hmem) (by decide)
  have e1 := congrArg (cutByte 32) e
  rw [cutByte_append (visible_plain hV.visible).2, cutByte_append (visible_plain hV'.visible).2] at e1
  simp only [Option.some.injEq, Prod.mk.injEq] at e1
  obtain ⟨rfl, e2⟩ := e1
  have e2 := congrArg (cutByte 32) e2
  rw [cutByte_append (digits hcode), cutByte_append (digits hcode')] at e2
  simp only [Option.some.injEq, Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  rw [hV.unique hV']

/-! ## The length of a body is determined -/

theorem Rfc9112.RequestFraming.unique {version : Version} {fields : List Field}
    {framing framing' : Framing} (h : RequestFraming version fields framing)
    (h' : RequestFraming version fields framing') : framing = framing' := by
  cases h <;> cases h' <;> first | rfl | contradiction | simp_all

theorem Rfc9112.ResponseFraming.unique {method : Bytes} {version : Version} {status : Nat}
    {fields : List Field} {framing framing' : Framing}
    (h : ResponseFraming method version status fields framing)
    (h' : ResponseFraming method version status fields framing') : framing = framing' := by
  cases h <;> cases h' <;> first | rfl | contradiction | simp_all

/-! ## Chunked bodies -/

/-- No CR and no LF. -/
def unbroken (b : Byte) : Bool := b != 13 && b != 10

theorem unbroken_plain {bs : Bytes} (h : ∀ b ∈ bs, unbroken b = true) : Plain bs := by
  intro b hb
  have := h b hb
  simp only [unbroken, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  exact this

theorem tchar_unbroken : Within tchar unbroken := by unfold tchar DIGIT ALPHA; within
theorem token_unbroken : Within token unbroken := by unfold token; within [tchar_unbroken]
theorem ows_unbroken : Within OWS unbroken := by unfold OWS SP HTAB; within
theorem quotedString_unbroken : Within quotedString unbroken := by
  unfold quotedString qdtext quotedPair DQUOTE HTAB SP VCHAR obsText; within
theorem chunkExt_unbroken : Within chunkExt unbroken := by
  unfold chunkExt chunkExtName chunkExtVal BWS
  within [token_unbroken, ows_unbroken, quotedString_unbroken]

theorem hex_unbroken {bs : Bytes} (h : bs.all Byte.isHex = true) : ∀ b ∈ bs, unbroken b = true := by
  have all : ∀ b : Byte, b.isHex = true → unbroken b = true := by decide
  exact fun b hb => all b (List.all_eq_true.1 h b hb)

theorem chunkSize_iff (bs : Bytes) : chunkSize bs ↔ bs ≠ [] ∧ bs.all Byte.isHex = true :=
  many1_byte hexdig_iff bs

theorem zeros_iff (bs : Bytes) : many1 (text "0") bs ↔ bs ≠ [] ∧ bs.all (· == 48) = true := by
  have h : ∀ bs, (text "0") bs ↔ ∃ b, bs = [b] ∧ (b == 48) = true :=
    byte_iff (Single.text "0") (by simp only [text_single]; decide)
  exact many1_byte h bs

theorem hexadecimal_zeros {bs : Bytes} (h : bs.all (· == 48) = true) : hexadecimal bs = 0 := by
  unfold hexadecimal
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.foldl_cons, h.1]
    exact ih h.2

/-- A chunk extension is empty or starts with a byte that is not a hexadecimal digit. -/
theorem chunkExt_head {ext : Bytes} (h : opt chunkExt ext) :
    ∀ b, ext.head? = some b → b.isHex = false := by
  have blank : ∀ b : Byte, b.isBlank = true → b.isHex = false := by decide
  rcases h with rfl | h
  · simp
  · refine many_induction (P := fun ext => ∀ b, ext.head? = some b → b.isHex = false) (by simp) ?_ h
    rintro part rest ⟨p1, o, rfl, ⟨p2, name, rfl, ⟨p3, bws2, rfl, ⟨bws1, semi, rfl, hb1, hsemi⟩, -⟩,
      -⟩, -⟩ - - b hb
    rw [show semi = [59] from by
      rw [(text_eq ";" semi).1 hsemi]; decide] at hb
    cases bws1 with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.head?_cons, Option.some.injEq] at hb
      subst hb; decide
    | cons c bws1 =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hb
      subst hb
      exact blank c (List.all_eq_true.1 ((ows_iff _).1 hb1) c (by simp))

/-- Hexadecimal digits before a chunk extension are found again. -/
theorem hex_split {digits ext digits' ext' : Bytes} (hd : digits.all Byte.isHex = true)
    (he : ∀ b, ext.head? = some b → b.isHex = false) (hd' : digits'.all Byte.isHex = true)
    (he' : ∀ b, ext'.head? = some b → b.isHex = false) (e : digits ++ ext = digits' ++ ext') :
    digits = digits' ∧ ext = ext' := by
  have key : ∀ {digits ext : Bytes}, digits.all Byte.isHex = true →
      (∀ b, ext.head? = some b → b.isHex = false) →
      (digits ++ ext).takeWhile Byte.isHex = digits := by
    intro digits ext hd he
    rw [List.takeWhile_append_of_pos fun b hb => List.all_eq_true.1 hd b hb]
    cases ext with
    | nil => simp
    | cons b ext => rw [List.takeWhile_cons_of_neg (by simp [he b rfl]), List.append_nil]
  have h1 := key hd he
  rw [e, key hd' he'] at h1
  subst h1
  exact ⟨rfl, List.append_cancel_left e⟩

theorem Rfc9112.IsChunk.inv {bytes : Bytes} {chunk : Chunk} (h : IsChunk bytes chunk) :
    ∃ size ext data, bytes = (size ++ ext) ++ (crlf ++ (data ++ crlf)) ∧ chunkSize size ∧
      opt chunkExt ext ∧ data ≠ [] ∧ data.length = hexadecimal size ∧ chunk = ⟨size, ext, data⟩ := by
  cases h with
  | @mk size ext data hsize hext hne hlen =>
    exact ⟨size, ext, data, by simp, hsize, hext, hne, hlen, rfl⟩

theorem Rfc9112.IsLastChunk.inv {bytes : Bytes} {last : LastChunk} (h : IsLastChunk bytes last) :
    ∃ zeros ext, bytes = (zeros ++ ext) ++ crlf ∧ many1 (text "0") zeros ∧ opt chunkExt ext ∧
      last = ⟨zeros, ext⟩ := by
  cases h with
  | @mk zeros ext hzeros hext => exact ⟨zeros, ext, rfl, hzeros, hext, rfl⟩

theorem Rfc9112.IsChunkedBody.inv {bytes : Bytes} {body : Body} (h : IsChunkedBody bytes body) :
    (∃ lastBytes trailerBytes last trailers, bytes = lastBytes ++ trailerBytes ++ crlf ∧
        IsLastChunk lastBytes last ∧ IsFieldSection trailerBytes trailers ∧
        body = .chunked [] last trailers) ∨
      ∃ chunkBytes rest chunk chunks last trailers, bytes = chunkBytes ++ rest ∧
        IsChunk chunkBytes chunk ∧ IsChunkedBody rest (.chunked chunks last trailers) ∧
        body = .chunked (chunk :: chunks) last trailers := by
  cases h with
  | last hlast htrailers => exact .inl ⟨_, _, _, _, rfl, hlast, htrailers, rfl⟩
  | chunk hchunk hrest => exact .inr ⟨_, _, _, _, _, _, rfl, hchunk, hrest, rfl⟩

/-- The first line of a chunk or of a last chunk: its digits and its extension. -/
theorem chunkLine_plain {digits ext : Bytes} (hd : digits.all Byte.isHex = true)
    (he : opt chunkExt ext) : Plain (digits ++ ext) := by
  refine unbroken_plain fun b hb => ?_
  rcases List.mem_append.1 hb with hb | hb
  · exact hex_unbroken hd b hb
  · rcases he with rfl | he
    · simp at hb
    · exact chunkExt_unbroken ext he b hb

theorem zeros_hex {zeros : Bytes} (h : zeros.all (· == 48) = true) :
    zeros.all Byte.isHex = true := by
  rw [List.all_eq_true] at h ⊢
  intro b hb
  have := h b hb
  rw [beq_iff_eq] at this
  subst this
  decide

/-- A chunked body is read in one way, and is not the start of another. -/
theorem isChunkedBody_prefix {bytes more : Bytes} {body body' : Body}
    (h : IsChunkedBody bytes body) (h' : IsChunkedBody (bytes ++ more) body') :
    more = [] ∧ body = body' := by
  induction h generalizing more body' with
  | @last lastBytes trailerBytes last trailers hlast htrailers =>
    obtain ⟨zeros, ext, rfl, hzeros, hext, rfl⟩ := hlast.inv
    obtain ⟨hzne, hzall⟩ := (zeros_iff zeros).1 hzeros
    obtain ⟨lines, rfl, hfl⟩ := isFieldSection_iff.1 htrailers
    rcases h'.inv with ⟨lastBytes', trailerBytes', last', trailers', e, hlast', htrailers', rfl⟩ |
      ⟨chunkBytes', rest', chunk', chunks', last', trailers', e, hchunk', -, rfl⟩
    · obtain ⟨zeros', ext', rfl, hzeros', hext', rfl⟩ := hlast'.inv
      obtain ⟨-, hzall'⟩ := (zeros_iff zeros').1 hzeros'
      obtain ⟨lines', rfl, hfl'⟩ := isFieldSection_iff.1 htrailers'
      simp only [List.append_assoc] at e
      rw [← List.append_assoc zeros, ← List.append_assoc zeros'] at e
      obtain ⟨e1, e2⟩ := line_unique (chunkLine_plain (zeros_hex hzall) hext)
        (chunkLine_plain (zeros_hex hzall') hext') e
      obtain ⟨rfl, rfl⟩ := hex_split (zeros_hex hzall) (chunkExt_head hext) (zeros_hex hzall')
        (chunkExt_head hext') e1
      obtain ⟨rfl, hmore⟩ := lines_unique (x' := []) hfl.plain hfl'.plain (by simpa using e2)
      exact ⟨hmore, by rw [hfl.unique hfl']⟩
    · obtain ⟨size, ext', data, rfl, hsize, hext', hne, hlen, rfl⟩ := hchunk'.inv
      obtain ⟨-, hsall⟩ := (chunkSize_iff size).1 hsize
      simp only [List.append_assoc] at e
      rw [← List.append_assoc zeros, ← List.append_assoc size] at e
      obtain ⟨e1, -⟩ := line_unique (chunkLine_plain (zeros_hex hzall) hext)
        (chunkLine_plain hsall hext') e
      obtain ⟨rfl, -⟩ := hex_split (zeros_hex hzall) (chunkExt_head hext) hsall
        (chunkExt_head hext') e1
      rw [hexadecimal_zeros hzall] at hlen
      exact absurd (List.length_eq_zero_iff.1 hlen) hne
  | @chunk chunkBytes rest chunk chunks last trailers hchunk hrest ih =>
    obtain ⟨size, ext, data, rfl, hsize, hext, hne, hlen, rfl⟩ := hchunk.inv
    obtain ⟨-, hsall⟩ := (chunkSize_iff size).1 hsize
    rcases h'.inv with ⟨lastBytes', trailerBytes', last', trailers', e, hlast', -, rfl⟩ |
      ⟨chunkBytes', rest', chunk', chunks', last', trailers', e, hchunk', hrest', rfl⟩
    · obtain ⟨zeros', ext', rfl, hzeros', hext', rfl⟩ := hlast'.inv
      obtain ⟨-, hzall'⟩ := (zeros_iff zeros').1 hzeros'
      simp only [List.append_assoc] at e
      rw [← List.append_assoc size, ← List.append_assoc zeros'] at e
      obtain ⟨e1, -⟩ := line_unique (chunkLine_plain hsall hext)
        (chunkLine_plain (zeros_hex hzall') hext') e
      obtain ⟨rfl, -⟩ := hex_split hsall (chunkExt_head hext) (zeros_hex hzall')
        (chunkExt_head hext') e1
      rw [hexadecimal_zeros hzall'] at hlen
      exact absurd (List.length_eq_zero_iff.1 hlen) hne
    · obtain ⟨size', ext', data', rfl, hsize', hext', -, hlen', rfl⟩ := hchunk'.inv
      obtain ⟨-, hsall'⟩ := (chunkSize_iff size').1 hsize'
      simp only [List.append_assoc] at e
      rw [← List.append_assoc size, ← List.append_assoc size'] at e
      obtain ⟨e1, e2⟩ := line_unique (chunkLine_plain hsall hext) (chunkLine_plain hsall' hext') e
      obtain ⟨rfl, rfl⟩ := hex_split hsall (chunkExt_head hext) hsall' (chunkExt_head hext') e1
      obtain ⟨rfl, e3⟩ := List.append_inj e2 (by rw [hlen, hlen'])
      have e4 : rest ++ more = rest' := List.append_cancel_left e3
      subst e4
      obtain ⟨rfl, hbody⟩ := ih hrest'
      cases hbody
      exact ⟨rfl, rfl⟩

/-! ## Bodies -/

/-- A body with a framing other than "until the connection is closed" is read in one way, and is
not the start of another body with that framing. -/
theorem isBody_prefix {framing : Framing} {bytes more : Bytes} {body body' : Body}
    (h : IsBody framing bytes body) (h' : IsBody framing (bytes ++ more) body')
    (hclose : framing = .close → more = []) : more = [] ∧ body = body' := by
  cases framing with
  | none =>
    obtain ⟨rfl, hn⟩ := (isBody_iff (framing := .none) rfl).1 h
    obtain ⟨rfl, hn'⟩ := (isBody_iff (framing := .none) rfl).1 h'
    have hmore : more = [] := by
      rw [List.length_append, hn] at hn'
      exact List.length_eq_zero_iff.1 (by omega)
    subst hmore
    simp
  | length n =>
    obtain ⟨rfl, hn⟩ := (isBody_iff (framing := .length n) rfl).1 h
    obtain ⟨rfl, hn'⟩ := (isBody_iff (framing := .length n) rfl).1 h'
    have hmore : more = [] := by
      rw [List.length_append, hn] at hn'
      exact List.length_eq_zero_iff.1 (by omega)
    subst hmore
    simp
  | chunked =>
    cases h with
    | chunked hc =>
      cases h' with
      | chunked hc' => exact isChunkedBody_prefix hc hc'
  | close =>
    obtain rfl := hclose rfl
    rw [List.append_nil] at h'
    cases h
    cases h'
    exact ⟨rfl, rfl⟩

/-! ## Messages -/

theorem Rfc9112.IsRequest.inv {message : Bytes} {tree : Rfc9112.Request}
    (h : IsRequest message tree) :
    ∃ startLine lines bodyBytes line fields framing body,
      message = startLine ++ crlf ++ lines.flatMap (· ++ crlf) ++ crlf ++ bodyBytes ∧
      IsRequestLine startLine line ∧ FieldLines lines fields ∧
      RequestFraming line.version fields framing ∧ IsBody framing bodyBytes body ∧
      tree = ⟨line, fields, body⟩ := by
  cases h with
  | @mk startLine fieldLines bodyBytes line fields framing body hline hsection hhost hframing
      hbody =>
    obtain ⟨lines, rfl, hfl⟩ := isFieldSection_iff.1 hsection
    exact ⟨startLine, lines, bodyBytes, line, fields, framing, body, rfl, hline, hfl, hframing,
      hbody, rfl⟩

theorem Rfc9112.IsResponse.inv {method message : Bytes} {tree : Rfc9112.Response}
    (h : IsResponse method message tree) :
    ∃ startLine lines bodyBytes line fields framing body,
      message = startLine ++ crlf ++ lines.flatMap (· ++ crlf) ++ crlf ++ bodyBytes ∧
      IsStatusLine startLine line ∧ FieldLines lines fields ∧
      ResponseFraming method line.version (decimal line.status) fields framing ∧
      IsBody framing bodyBytes body ∧ tree = ⟨line, fields, body⟩ := by
  cases h with
  | @mk startLine fieldLines bodyBytes line fields framing body hline hsection hframing hbody =>
    obtain ⟨lines, rfl, hfl⟩ := isFieldSection_iff.1 hsection
    exact ⟨startLine, lines, bodyBytes, line, fields, framing, body, rfl, hline, hfl, hframing,
      hbody, rfl⟩

theorem isRequest_both {message more : Bytes} {tree tree' : Rfc9112.Request}
    (h : IsRequest message tree) (h' : IsRequest (message ++ more) tree') :
    more = [] ∧ tree = tree' := by
  obtain ⟨startLine, lines, bodyBytes, line, fields, framing, body, rfl, hline, hfl, hframing,
    hbody, rfl⟩ := h.inv
  obtain ⟨startLine', lines', bodyBytes', line', fields', framing', body', e, hline', hfl',
    hframing', hbody', rfl⟩ := h'.inv
  rw [List.append_assoc] at e
  obtain ⟨rfl, rfl, rfl⟩ := head_unique hline.plain hline'.plain hfl.plain hfl'.plain e
  obtain rfl := hline.unique hline'
  obtain rfl := hfl.unique hfl'
  obtain rfl := hframing.unique hframing'
  obtain ⟨rfl, rfl⟩ := isBody_prefix hbody hbody' (by rintro rfl; cases hframing)
  exact ⟨rfl, rfl⟩

theorem isResponse_both {method message more : Bytes} {tree tree' : Rfc9112.Response}
    (h : IsResponse method message tree) (h' : IsResponse method (message ++ more) tree')
    (hclose : ResponseFraming method tree.line.version (decimal tree.line.status) tree.fields
      .close → more = []) : more = [] ∧ tree = tree' := by
  obtain ⟨startLine, lines, bodyBytes, line, fields, framing, body, rfl, hline, hfl, hframing,
    hbody, rfl⟩ := h.inv
  obtain ⟨startLine', lines', bodyBytes', line', fields', framing', body', e, hline', hfl',
    hframing', hbody', rfl⟩ := h'.inv
  rw [List.append_assoc] at e
  obtain ⟨rfl, rfl, rfl⟩ := head_unique hline.plain hline'.plain hfl.plain hfl'.plain e
  obtain rfl := hline.unique hline'
  obtain rfl := hfl.unique hfl'
  obtain rfl := hframing.unique hframing'
  obtain ⟨rfl, rfl⟩ := isBody_prefix hbody hbody' (by rintro rfl; exact hclose hframing)
  exact ⟨rfl, rfl⟩

/-- The bytes of a request have one tree. -/
theorem isRequest_unique {message : Bytes} {tree tree' : Rfc9112.Request}
    (h : IsRequest message tree) (h' : IsRequest message tree') : tree = tree' :=
  (isRequest_both (more := []) h (by rwa [List.append_nil])).2

/-- A request is not the start of another request: what follows a request is not part of it. -/
theorem isRequest_prefix {message more : Bytes} {tree tree' : Rfc9112.Request}
    (h : IsRequest message tree) (h' : IsRequest (message ++ more) tree') : more = [] :=
  (isRequest_both h h').1

/-- The bytes of a response have one tree. -/
theorem isResponse_unique {method message : Bytes} {tree tree' : Rfc9112.Response}
    (h : IsResponse method message tree) (h' : IsResponse method message tree') : tree = tree' :=
  (isResponse_both (more := []) h (by rwa [List.append_nil]) fun _ => rfl).2

/-- A response that says where it ends is not the start of another response. The only responses
that do not say it are those that last until the connection is closed (6.3, rule 8, and rule 4 for
a transfer coding that is not chunked). -/
theorem isResponse_prefix {method message more : Bytes} {tree tree' : Rfc9112.Response}
    (h : IsResponse method message tree)
    (declared : ¬ ResponseFraming method tree.line.version (decimal tree.line.status) tree.fields
      .close)
    (h' : IsResponse method (message ++ more) tree') : more = [] :=
  (isResponse_both h h' fun hclose => absurd hclose declared).1

end Wandler
