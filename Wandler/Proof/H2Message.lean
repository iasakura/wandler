/-
The Go functions of `h2message.go` read a request of HTTP/2 and write the header section of a
response as the specification says.

To review it, read the statements of `wp_readH2Request` here, of `wp_isH2Trailer` in
`Wandler/Proof/H2Message/Fields.lean`, and of `wp_h2ResponseFields` in
`Wandler/Proof/H2Message/Respond.lean`. `readRequest` is the function that `Arrives` of
`Wandler/Http/H2/Connection.lean` defines (`readRequest_arrives`), and a client reads the response
that a handler gave from `datedSection` (`isResponse_datedSection`).
-/
module

public import Wandler.Proof.H2Message.Fields
public import Wandler.Proof.H2Message.Handler
public import Wandler.Proof.H2Message.Respond
public import Wandler.Proof.Reader
public import Wandler.Proof.Uri

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

namespace github_com.iasakura.wandler

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

theorem wp_isH2Path (method path : GoString) :
    {{ (True : IProp GF) }} (App (App (Val (@! isH2Path)) (Val #method)) (Val #path))
    {{ RET #(H2.isPath method path); (True : IProp GF) }} := by
  wp_start
  have Hpath : H2.isPath method path =
      ((decide (method = go!"OPTIONS") && decide (path = go!"*")) ||
        (!decide (method = go!"CONNECT") && Wandler.isOriginForm path)) := by
    rw [H2.isPath, Bool.or_comm, show ascii "OPTIONS" = go!"OPTIONS" by decide,
      show ascii "*" = go!"*" by decide, show ascii "CONNECT" = go!"CONNECT" by decide]
    simp
  rw [Hpath]
  wp_auto
  wp_join (v := #(decide (method = go!"OPTIONS") && decide (path = go!"*"))) at
    (if: _ then _ else #false) with [method s]
  · cases decide (method = go!"OPTIONS") with
    | false => wp_auto; iframe; ipureintro; rfl
    | true => wp_auto; iframe; ipureintro; rfl
  cases (decide (method = go!"OPTIONS") && decide (path = go!"*")) with
  | true =>
    simp only [Bool.true_or]
    wp_auto; iapply HΦ; ipureintro; trivial
  | false =>
  simp only [Bool.false_or]
  wp_auto
  cases decide (method = go!"CONNECT") with
  | true =>
    simp only [Bool.not_true, Bool.false_and]
    wp_auto; iapply HΦ; ipureintro; trivial
  | false =>
  simp only [Bool.not_false, Bool.true_and]
  wp_auto
  wp_apply wp_isOriginForm
  iapply HΦ; ipureintro; trivial

/-- What `h2Request` returns: the request, or that there is none. -/
def madeRequest (p : Loc) (ok : Bool) : Option Wandler.Request → IProp GF
  | some request => iprop(⌜ok = true⌝ ∗ ownRequest p request)
  | none => iprop(⌜ok = false⌝)

/-- `whole` is the whole content, and `content` is what the request is given of it. -/
theorem wp_h2RequestOf (s : GoSlice) (fields : List Wandler.Field) (content : GoString)
    (length : w64) (whole : Bytes) (isLength : whole.length = uint.nat length) (dq : DFrac) :
    {{ (s ↦*{dq} fields.map Wandler.Field.toHpack : IProp GF) }}
      (App (App (App (Val (@! h2RequestOf)) (Val #s)) (Val #content)) (Val #length))
    {{ (p : Loc) (ok : Bool), RET (PairV #p #ok);
        madeRequest p ok ((H2.readMessage fields whole).map fun r => { r with body := content }) }} := by
  wp_start as Hs
  wp_auto
  wp_apply wp_cutPseudo $$ Hs as %ps %rs %ok Hcut
  unfold cutInto
  cases ok with
  | false =>
    rw [ite_eq_right (show ¬ false = true by decide)]
    icases Hcut with %Hcut
    obtain ⟨field, mem, irregular⟩ := Hcut
    rw [H2.readMessage_irregular mem irregular]
    wp_auto
    iapply HΦ
    dsimp only [Option.map, madeRequest]; ipureintro; rfl
  | true =>
  rw [ite_eq_left rfl]
  icases Hcut with ⟨%pseudo, %regular, Hps, Hrs, %Hcut⟩
  obtain ⟨rfl, Hpseudo, Hregular⟩ := Hcut
  rw [H2.readMessage_steps Hpseudo Hregular, show ascii ":method" = go!":method" by decide,
    show ascii ":scheme" = go!":scheme" by decide, show ascii ":path" = go!":path" by decide,
    show ascii ":authority" = go!":authority" by decide]
  wp_auto
  wp_apply wp_pseudoValue $$ Hps as Hps
  wp_apply wp_pseudoValue $$ Hps as Hps
  wp_apply wp_pseudoValue $$ Hps as Hps
  cases H2.pseudoValue go!":method" pseudo with
  | none =>
    simp only [Option.isSome_none]
    wp_auto; iapply HΦ
    dsimp only [Option.map, madeRequest]; ipureintro; rfl
  | some method =>
  cases H2.pseudoValue go!":scheme" pseudo with
  | none =>
    simp only [Option.isSome_none, Option.isSome_some]
    wp_auto; iapply HΦ
    dsimp only [Option.map, madeRequest]; ipureintro; rfl
  | some scheme =>
  cases H2.pseudoValue go!":path" pseudo with
  | none =>
    simp only [Option.isSome_none, Option.isSome_some]
    wp_auto; iapply HΦ
    dsimp only [Option.map, madeRequest]; ipureintro; rfl
  | some path =>
  simp only [Option.getD_some, Option.isSome_some]
  wp_auto
  wp_apply wp_pseudoValue $$ Hps as Hps
  ihave %Hlen := ownSlice_len $$ Hps
  simp only [List.length_map] at Hlen
  generalize H2.pseudoValue go!":authority" pseudo = authority
  generalize Hhas : authority.isSome = has
  wp_join iprop("count" ∷ count_ptr ↦ W64 (if has then 4 else 3)) with [count] as count
  subst Hhas
  by_cases Hcount : pseudo.length = if authority.isSome then 4 else 3
  case neg =>
    rw [decide_false_of (by cases authority <;> simp at Hcount ⊢ <;> word)]
    wp_auto; iapply HΦ
    rw [ite_eq_right fun h : H2.Checks pseudo regular method scheme path authority whole.length =>
      Hcount h.1]
    dsimp only [Option.map, madeRequest]; ipureintro; rfl
  rw [decide_true_of (by cases authority <;> simp at Hcount ⊢ <;> word)]
  wp_auto
  wp_apply wp_isToken
  by_cases Htoken : method ≠ [] ∧ method.all Byte.isToken = true
  case neg =>
    rw [show (!decide (method = []) && method.all Byte.isToken) = false by
      rw [Bool.eq_false_iff]; simpa using Htoken]
    wp_auto; iapply HΦ
    rw [ite_eq_right fun h : H2.Checks pseudo regular method scheme path authority whole.length =>
      Htoken h.2.1]
    dsimp only [Option.map, madeRequest]; ipureintro; rfl
  rw [show (!decide (method = []) && method.all Byte.isToken) = true by simpa using Htoken]
  wp_auto
  wp_apply wp_isHTTPScheme
  cases Hscheme : Wandler.isHttpScheme scheme with
  | false =>
    wp_auto; iapply HΦ
    rw [ite_eq_right fun h : H2.Checks pseudo regular method scheme path authority whole.length =>
      absurd (Hscheme.symm.trans h.2.2.1) (by decide)]
    dsimp only [Option.map, madeRequest]; ipureintro; rfl
  | true =>
  wp_auto
  wp_apply wp_isH2Path
  cases Hpath : H2.isPath method path with
  | false =>
    wp_auto; iapply HΦ
    rw [ite_eq_right fun h : H2.Checks pseudo regular method scheme path authority whole.length =>
      absurd (Hpath.symm.trans h.2.2.2.1) (by decide)]
    dsimp only [Option.map, madeRequest]; ipureintro; rfl
  | true =>
  wp_auto
  wp_apply wp_lookup $$ Hrs as ⟨Hrs, %Hfew⟩
  have Hlengths := values_length regular go!"content-length"
  by_cases Hsingle : (Fields.values regular (ascii "content-length")).length ≤ 1
  case neg =>
    rw [show ascii "content-length" = go!"content-length" by decide] at Hsingle
    rw [decide_true_of (by word)]
    wp_auto; iapply HΦ
    rw [ite_eq_right fun h : H2.Checks pseudo regular method scheme path authority whole.length =>
      absurd h.2.2.2.2.1.1 (by rwa [show ascii "content-length" = go!"content-length" by decide])]
    dsimp only [Option.map, madeRequest]; ipureintro; rfl
  rw [decide_false_of (by
    rw [show ascii "content-length" = go!"content-length" by decide] at Hsingle; word)]
  wp_auto
  wp_apply wp_agreesWithLength $$ Hrs as Hrs
  rw [← isLength]
  by_cases Hlength : H2.ContentLengthIs regular whole.length
  case neg =>
    rw [decide_false_of Hlength]
    wp_auto; iapply HΦ
    rw [ite_eq_right fun h : H2.Checks pseudo regular method scheme path authority whole.length =>
      Hlength h.2.2.2.2.1.2]
    dsimp only [Option.map, madeRequest]; ipureintro; rfl
  rw [decide_true_of Hlength]
  wp_auto
  by_cases Hagrees : H2.HostAgrees authority regular
  case neg =>
    cases authority with
    | none => exact absurd (fun _ h => by cases h) Hagrees
    | some authority =>
    simp only [Option.isSome_some, Option.getD_some]
    wp_auto
    wp_apply wp_agreesWithHost $$ Hrs as Hrs
    rw [decide_false_of Hagrees]
    wp_auto; iapply HΦ
    rw [ite_eq_right fun h : H2.Checks pseudo regular method scheme path (some authority)
      whole.length => Hagrees h.2.2.2.2.2.1]
    dsimp only [Option.map, madeRequest]; ipureintro; rfl
  generalize Hhas : authority.isSome = has
  wp_join iprop(∃ rs' : GoSlice, "regular" ∷ regular_ptr ↦ rs' ∗
      "Hrs" ∷ rs' ↦* (H2.withHost authority regular).map Wandler.Field.toGo)
    with [regular Hrs authority] as Hh
  · cases authority with
    | some authority => cases Hhas
    | none =>
    iexists rs
    iframe
  · cases authority with
    | none => cases Hhas
    | some authority =>
    simp only [Option.getD_some]
    wp_apply wp_agreesWithHost $$ Hrs as Hrs
    rw [decide_true_of Hagrees]
    wp_auto
    wp_apply wp_withHost $$ Hrs as %rs' Hrs
    rw [H2.withHost_eq Hregular]
    isplitr
    · ipureintro; rfl
    iexists rs'
    iframe
  icases Hh with ⟨%rs', regular, Hrs⟩
  wp_auto
  wp_apply wp_lookup $$ Hrs as ⟨Hrs, %Hfew⟩
  have Hhost : H2.hostSupported (H2.withHost authority regular) = true ↔
      (Fields.values (H2.withHost authority regular) go!"host").length = 1 ∧
        Wandler.hasHost ((Fields.values (H2.withHost authority regular) go!"host").headD []) =
          true := by
    rw [H2.hostSupported, show ascii "host" = go!"host" by decide]
    rcases Fields.values (H2.withHost authority regular) go!"host" with
      _ | ⟨value, _ | ⟨_, _⟩⟩ <;> simp
  have Hhosts := values_length (H2.withHost authority regular) go!"host"
  generalize Fields.values (H2.withHost authority regular) go!"host" = hosts at *
  by_cases Hone : hosts.length = 1
  case neg =>
    rw [decide_false_of (by word)]
    wp_auto; iapply HΦ
    rw [ite_eq_right fun h : H2.Checks pseudo regular method scheme path authority whole.length =>
      Hone (Hhost.1 h.2.2.2.2.2.2).1]
    dsimp only [Option.map, madeRequest]; ipureintro; rfl
  rw [decide_true_of (by word)]
  wp_auto
  wp_apply wp_hasHost
  cases Hport : Wandler.hasHost (hosts.headD []) with
  | false =>
    wp_auto; iapply HΦ
    rw [ite_eq_right fun h : H2.Checks pseudo regular method scheme path authority whole.length =>
      absurd (Hport.symm.trans (Hhost.1 h.2.2.2.2.2.2).2) (by decide)]
    dsimp only [Option.map, madeRequest]; ipureintro; rfl
  | true =>
  wp_auto
  wp_apply wp_joinCookies $$ Hrs as %out Hout
  rw [← H2.joinCookies_eq (H2.lower_withHost Hregular)]
  have Hchecks : H2.Checks pseudo regular method scheme path authority whole.length :=
    ⟨Hcount, Htoken, Hscheme, Hpath, ⟨Hsingle, Hlength⟩, Hagrees, Hhost.2 ⟨Hone, Hport⟩⟩
  iapply HΦ
  rw [ite_eq_left Hchecks, show ascii "HTTP/2.0" = go!"HTTP/2.0" by decide]
  dsimp only [Option.map, madeRequest]
  unfold ownRequest
  isplitr
  · ipureintro; rfl
  iexists out, []
  iframe

theorem readMessage_body {fields : List Wandler.Field} {content : Bytes} {r : Wandler.Request}
    (made : H2.readMessage fields content = some r) : r.body = content := by
  unfold H2.readMessage at made
  grind

theorem wp_h2Request (s : GoSlice) (fields : List Wandler.Field) (content : GoString) (dq : DFrac) :
    {{ (s ↦*{dq} fields.map Wandler.Field.toHpack : IProp GF) }}
      (App (App (Val (@! h2Request)) (Val #s)) (Val #content))
    {{ (p : Loc) (ok : Bool), RET (PairV #p #ok);
        madeRequest p ok (H2.readMessage fields content) }} := by
  wp_start as Hs
  wp_auto
  wp_apply wp_string_len as %Hcontent
  wp_apply wp_h2RequestOf s fields content _ content (by word) $$ Hs as %p %ok Hmade
  have same : (H2.readMessage fields content).map (fun r => { r with body := content }) =
      H2.readMessage fields content := by
    cases made : H2.readMessage fields content with
    | none => rfl
    | some r => rw [Option.map_some, ← readMessage_body made]
  rw [same]
  iapply HΦ $$ Hmade

/-- What `readH2Request` returns: the verdict, and the request if there is one. -/
def arrived (verdict : w64) (p : Loc) : Except Refusal Wandler.Request → IProp GF
  | .ok request => iprop(⌜verdict = W64 2⌝ ∗ ownRequest p request)
  | .error why => iprop(⌜verdict = refusedWith why⌝)

/-- `readH2Request` computes `readRequest`, which is what arrives at a server with the limits
`limits`. The conditions are what `hpack.Decoder.Decode` says of the fields that it returns
(`wp_Decoder_Decode`). -/
theorem wp_readH2Request (limits : Limits) (s : GoSlice) (fields : List Wandler.Field) (long : Bool)
    (content : GoString) (maxBody : w64) (dq : DFrac)
    (isLong : long = decide (limits.head < Hpack.listSize fields))
    (isBody : uint.nat maxBody = limits.body) :
    {{ (s ↦*{dq} (if long then [] else fields).map Wandler.Field.toHpack : IProp GF) }}
      (App (App (App (App (Val (@! readH2Request)) (Val #s)) (Val #long)) (Val #content))
        (Val #maxBody))
    {{ (verdict : w64) (p : Loc), RET (PairV #verdict #p);
        arrived verdict p (H2.readRequest limits fields content) }} := by
  wp_start as Hs
  unfold H2.readRequest headTooLong bodyTooLong malformed complete
  wp_auto
  cases long with
  | true =>
    rw [ite_eq_left (of_decide_eq_true isLong.symm)]
    wp_auto
    iapply HΦ
    unfold arrived; ipureintro; rfl
  | false =>
  rw [ite_eq_right (of_decide_eq_false isLong.symm), ite_eq_right (show ¬ false = true by decide)]
  wp_auto
  wp_apply wp_string_len as %Hcontent
  by_cases Hbody : limits.body < content.length
  · rw [decide_true_of (by word), ite_eq_left Hbody]
    wp_auto
    iapply HΦ
    unfold arrived; ipureintro; rfl
  rw [decide_false_of (by word), ite_eq_right Hbody]
  wp_auto
  wp_apply wp_h2Request $$ Hs as %p %ok Hmade
  cases H2.readMessage fields content with
  | none =>
    unfold madeRequest
    icases Hmade with %Hok
    subst Hok
    wp_auto
    iapply HΦ
    unfold arrived; ipureintro; rfl
  | some request =>
    unfold madeRequest
    icases Hmade with ⟨%Hok, Hrequest⟩
    subst Hok
    wp_auto
    iapply HΦ
    unfold arrived
    dsimp only
    iframe
    ipureintro; rfl

end github_com.iasakura.wandler

end proof

end Perennial
