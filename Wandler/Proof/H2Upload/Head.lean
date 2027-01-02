/-
The header section of a request over HTTP/2 whose content has not arrived (`h2Head` in `h2message.go`).
-/
module

public import Wandler.Http.H2.UploadsLength
public import Wandler.Proof.H2Message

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

/-- `h2Length` finds what the client has said of the length of the content. -/
theorem wp_h2Length (s : GoSlice) (fields : List Wandler.Field) (limit : w64) (dq : DFrac) :
    {{ (s ↦*{dq} fields.map Wandler.Field.toHpack : IProp GF) }}
      (App (App (Val (@! h2Length)) (Val #s)) (Val #limit))
    {{ (sized : Bool) (length : w64) (ok : Bool), RET (PairV (PairV #sized #length) #ok);
        s ↦*{dq} fields.map Wandler.Field.toHpack ∗
        ⌜ok = true → H2.Sized fields sized (uint.nat length) ∧ uint.nat length ≤ uint.nat limit⌝ }} := by
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : fields.length = sint.nat s.len ∧ fields.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  ihave HI : (∃ (before after : List Wandler.Field) (f : hpack.Field),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "f" ∷ f_ptr ↦ f ∗
      "%Hsplit" ∷ ⌜fields = before ++ after⌝ ∗
      "%Hbefore" ∷ ⌜∀ field ∈ before, Bytes.toLower field.name ≠ ascii "content-length"⌝ : IProp GF)
      $$ [i f]
  · iexists [], fields, _
    iframe
    ipureintro; exact ⟨rfl, by simp⟩
  wp_for HI
  cases after with
  | nil =>
    rw [List.append_nil] at Hsplit
    rw [loop_off (by rw [← Hsplit]; word)]
    wp_auto
    iapply HΦ $$ %false %(W64 0) %true
    iframe Hs
    ipureintro
    intro _
    exact ⟨.inl ⟨rfl, by rw [Hsplit]; exact Hbefore⟩, by word⟩
  | cons field after =>
    have Hlt : before.length + after.length + 1 = fields.length := by simp [Hsplit]; omega
    rw [loop_on (by word)]
    wp_auto
    have Hi : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by word
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index s _ _ _ field.toHpack (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hi, Hsplit]; simp
    wp_apply wp_equalLower
    have mem : field ∈ fields := by rw [Hsplit]; simp
    by_cases Hname : Bytes.toLower field.name = go!"content-length"
    · erw [decide_true_of Hname]
      wp_auto
      wp_apply wp_isDigits
      have isName : Bytes.toLower field.name = ascii "content-length" := by
        rw [Hname]; decide
      cases digits : field.value.all Byte.isDigit with
      | false =>
        wp_auto
        wp_for_post
        iapply HΦ $$ %true %(W64 0) %true
        iframe Hs
        ipureintro
        intro _
        refine ⟨.inr ⟨rfl, field, mem, isName, fun n is => ?_⟩, by word⟩
        unfold Bytes.toNat? at is
        split at is
        · next h => simp [digits] at h
        · cases is
      | true =>
        wp_auto
        wp_apply wp_parseLength field.value limit digits as %n %ok %is
        wp_for_post
        iapply HΦ $$ %true %n %ok
        iframe Hs
        ipureintro
        rintro rfl
        simp only [↓reduceIte] at is
        refine ⟨.inr ⟨rfl, field, mem, isName, fun m isNat => ?_⟩, by word⟩
        unfold Bytes.toNat? at isNat
        split at isNat
        · cases isNat; exact is.1.symm
        · cases isNat
    · erw [decide_false_of Hname]
      wp_auto
      wp_for_post
      iframe
      iexists before ++ [field], after, field.toHpack
      rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
        simp only [List.length_append, List.length_singleton]; word]
      iframe
      ipureintro
      refine ⟨by simp [Hsplit], fun other isOther => ?_⟩
      rcases List.mem_append.1 isOther with old | now
      · exact Hbefore other old
      · rw [List.mem_singleton.1 now]
        intro is; exact Hname (by rw [is]; decide)

/-- `h2Head` returns the request that a header section begins, and how long its content may be. -/
theorem wp_h2Head (limits : Limits) (s : GoSlice) (fields : List Wandler.Field) (maxBody : w64)
    (dq : DFrac) (head : Hpack.listSize fields ≤ limits.head)
    (isBody : uint.nat maxBody = limits.body) :
    {{ (s ↦*{dq} fields.map Wandler.Field.toHpack : IProp GF) }}
      (App (App (Val (@! h2Head)) (Val #s)) (Val #maxBody))
    {{ (verdict : w64) (p : Loc) (sized : Bool) (length : w64),
        RET (PairV (PairV (PairV #verdict #p) #sized) #length);
        (⌜verdict = W64 2⌝ ∗ ∃ request, ownRequest p request ∗
            ⌜H2.Opens limits fields request sized (uint.nat length) ∧ request.body = []⌝) ∨
          ⌜verdict ≠ W64 2⌝ }} := by
  wp_start as Hs
  wp_auto
  wp_apply wp_h2Length s fields maxBody dq $$ Hs as %sized %length %ok ⟨Hs, %is⟩
  cases ok with
  | false =>
    wp_auto
    unfold bodyTooLong
    wp_auto
    iapply HΦ
    iright; ipureintro; decide
  | true =>
  obtain ⟨isSized, small⟩ := is rfl
  wp_auto
  wp_apply wp_h2RequestOf s fields [] length (List.replicate (uint.nat length) 0) (by simp) dq
    $$ Hs as %p %ok Hmade
  cases made : H2.readMessage fields (List.replicate (uint.nat length) 0) with
  | none =>
    dsimp only [Option.map, madeRequest]
    icases Hmade with %isFalse
    subst isFalse
    wp_auto
    unfold malformed
    wp_auto
    iapply HΦ
    iright; ipureintro; decide
  | some request =>
    dsimp only [Option.map, madeRequest]
    icases Hmade with ⟨%isTrue, Hr⟩
    subst isTrue
    wp_auto
    unfold complete
    wp_auto
    iapply HΦ
    ileft
    isplitr
    · ipureintro; rfl
    iexists { request with body := [] }
    iframe Hr
    ipureintro
    refine ⟨?_, rfl⟩
    have opens := isSized.opens (limits := limits) (fun _ => by omega) head (fun _ => by simp) made
    exact ⟨opens.reads, opens.small, opens.head⟩

end github_com.iasakura.wandler

end proof

end Perennial
