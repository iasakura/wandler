/-
The framework's invariant for a server whose connections speak HTTP/1.1 or HTTP/2.

It is `streamInv` (`Wandler/Framework/Contract.lean`) with two differences. The history is
`streamAllOf`, which reads each connection in the version that its client speaks. And the
application picks a `PartsContract`, or a `Contract` if its handlers give the whole response when
they return. Neither relies on the order of HTTP/1.1: on a connection of HTTP/2 the responses leave
in any order, and the parts of several may be mixed.

What the invariant keeps of a connection is the list of the network events in which octets were
received or sent on it (`octetsOn`). The octets received and sent, the version, and the state of
a connection of HTTP/2 are functions of this list.
-/
module

public import Wandler.Framework.PartsContract
public import Wandler.Framework.Wire
public import Wandler.Http.H2.Hpack
public import Wandler.Http.VersionsSteps

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section contract
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]

/-! ## The contract on the wire -/

/-- The contract `C`, which is about what handlers answer, as a contract about the history on the
wire: `OrderedContract.onWire`, for a contract that does not rely on the order of HTTP/1.1. -/
def Contract.onWire (C : Contract GF) : Contract GF where
  inv H := iprop(∃ H', C.inv H' ∗ ⌜wire H' = H⌝)
  pre := C.pre
  post i r v := iprop(∃ v', C.post i r v' ∗ ⌜v'.onWire r.method = v⌝)
  on_req H i r wf := by
    iintro ⟨%H', HC, %e⟩
    subst e
    have snoc : wire (H' ++ [.req i r]) = wire H' ++ [.req i r] := wire_snoc _ _
    rw [← snoc] at wf ⊢
    imod C.on_req H' i r ((wf_wire _).1 wf) $$ HC with ⟨HC, Hpre⟩
    imodintro
    iframe Hpre
    iexists H' ++ [.req i r]
    iframe HC
    ipureintro; rfl
  on_resp H i r v wf hm := by
    iintro ⟨%H', HC, %e⟩ ⟨%v', Hpost, %ev⟩
    subst e ev
    have hm' : .req i r ∈ H' := mem_wire_req.1 hm
    have snoc := wire_resp ((wf_wire _).1 ((wf_snoc _ _).1 wf).1) hm' v'
    rw [← snoc] at wf ⊢
    imod C.on_resp H' i r v' ((wf_wire _).1 wf) hm' $$ HC Hpost with HC
    imodintro
    iexists H' ++ [.resp i v']
    iframe HC
    ipureintro; rfl
  on_bad H i why wf := by
    iintro ⟨%H', HC, %e⟩
    subst e
    have snoc : wire (H' ++ [.bad i why]) = wire H' ++ [.bad i why] := wire_snoc _ _
    rw [← snoc] at wf ⊢
    imod C.on_bad H' i why ((wf_wire _).1 wf) $$ HC with HC
    imodintro
    iexists H' ++ [.bad i why]
    iframe HC
    ipureintro; rfl
  on_refuse H i why wf hm := by
    iintro ⟨%H', HC, %e⟩
    subst e
    have hm' : .bad i why ∈ H' := mem_wire_bad.1 hm
    have snoc := wire_refuse ((wf_wire _).1 ((wf_snoc _ _).1 wf).1) hm'
    rw [← snoc] at wf ⊢
    imod C.on_refuse H' i why ((wf_wire _).1 wf) hm' $$ HC with HC
    imodintro
    iexists H' ++ [.resp i (.refusal why)]
    iframe HC
    ipureintro; rfl

omit [HasExt tcpExt] in
/-- On the wire, a contract for every version of HTTP is the same contract for HTTP/1.1. -/
theorem Contract.onWire_toOrdered (C : Contract GF) : C.onWire.toOrdered = C.toOrdered.onWire := rfl

omit [HasExt tcpExt] in
/-- What `httpInvAll C.onWire` holds of the history on the wire: it is `wire H` for a history `H`
of what handlers answered that `C` accepts. -/
theorem Contract.onWire_inv (C : Contract GF) (H : List Event) :
    C.onWire.inv H = iprop(∃ H', C.inv H' ∗ ⌜wire H' = H⌝) := rfl

omit [HasExt tcpExt] in
/-- A server starts from the empty history. -/
theorem Contract.onWire_start (C : Contract GF) : C.inv [] ⊢ C.onWire.inv [] := by
  rw [Contract.onWire_inv]
  iintro HC
  iexists []
  iframe HC
  ipureintro; rfl

/-! ## The invariant -/

/-- `M` has, for every connection of `h`, the events of `h` in which octets were received or sent
on it. -/
def TracksAll (M : GMap Conn (List NetEvent)) (h : List NetEvent) : Prop :=
  ∀ c, (Fresh h c ∧ M.lookup c = none) ∨ (¬ Fresh h c ∧ M.lookup c = some (octetsOn c h))

/-- The events in which octets were received or sent on `c` are `own`, and only the owner of this
can add one. The goroutine that serves `c` owns it. -/
def ownOctets (γ : GName) (c : Conn) (own : List NetEvent) : IProp GF := c ↪[γ] own

/-- What the invariant holds: the history is well-formed, the application accepts it with the parts
of responses, and every connection has an owner. The history is that of a server with the limits
`limits` whose connections speak HTTP/1.1 or HTTP/2 with the header compression `hpack`. -/
def httpStateAll (limits : Limits) (hpack : H2.Compression) (γ : GName) (C : PartsContract GF) :
    IProp GF :=
  iprop(∃ (h : List NetEvent) (M : GMap Conn (List NetEvent)),
    tcpHist h ∗ ghostMapAuth γ 1 M ∗ ⌜TracksAll M h⌝ ∗ ⌜Wf (historyOf limits hpack h)⌝ ∗
      C.inv (streamAllOf limits hpack h))

def httpInvAllAt (limits : Limits) (hpack : H2.Compression) (γ : GName) (C : PartsContract GF) :
    IProp GF :=
  inv httpN (httpStateAll limits hpack γ C)

/-- The framework's invariant, for a server with the limits `limits` whose connections speak
HTTP/1.1 or HTTP/2 with HPACK, and whose handlers may send responses in parts. -/
def streamInvAll (limits : Limits) (C : PartsContract GF) : IProp GF :=
  iprop(∃ γ, httpInvAllAt limits H2.hpack γ C)

/-- The framework's invariant, for handlers that give the whole response when they return. -/
def httpInvAll (limits : Limits) (C : Contract GF) : IProp GF := streamInvAll limits C.toParts

instance httpInvAllAt_persistent (limits : Limits) (hpack : H2.Compression) (γ : GName)
    (C : PartsContract GF) : Persistent (httpInvAllAt limits hpack γ C) := by
  unfold httpInvAllAt; infer_instance

instance streamInvAll_persistent (limits : Limits) (C : PartsContract GF) :
    Persistent (streamInvAll limits C) := by
  unfold streamInvAll; infer_instance

instance httpInvAll_persistent (limits : Limits) (C : Contract GF) :
    Persistent (httpInvAll limits C) := by
  unfold httpInvAll; infer_instance

/-- A server starts from the empty history. -/
theorem streamInvAll_alloc (limits : Limits) (C : PartsContract GF) :
    ⊢ tcpHist (GF := GF) [] -∗ C.inv [] ={⊤}=∗ streamInvAll limits C := by
  iintro Hh HC
  imod ghost_map_alloc_empty (GF := GF) (K := Conn) (V := List NetEvent) with ⟨%γ, HM⟩
  unfold streamInvAll
  iexists γ
  unfold httpInvAllAt httpStateAll
  iapply inv_alloc
  inext
  iexists [], ∅
  iframe Hh HM
  isplitr
  · ipureintro
    exact fun c => .inl ⟨by simp [Fresh], rfl⟩
  isplitr
  · ipureintro; exact trivial
  · rw [show streamAllOf limits H2.hpack [] = [] from rfl]
    iexact HC

/-- `streamInvAll_alloc`, for handlers that give the whole response when they return. -/
theorem httpInvAll_alloc (limits : Limits) (C : Contract GF) :
    ⊢ tcpHist (GF := GF) [] -∗ C.inv [] ={⊤}=∗ httpInvAll limits C := by
  unfold httpInvAll
  iintro Hh HC
  iapply streamInvAll_alloc limits C.toParts $$ Hh
  rw [Contract.toParts_inv, show wholeOf [] = [] from rfl]
  iframe HC
  ipureintro; exact partsFit_nil

/-- What the invariant is for: `streamInv_good`, for a server of both versions. At any moment of any
run, the history `h` of the network is well-formed as `historyOf` reads it, and the history with
parts has every property `Good` that can be had from the application's `inv`. -/
theorem streamInvAll_good (limits : Limits) (C : PartsContract GF)
    (Good : List StreamEvent → Prop) (E : CoPset) (h : List NetEvent) :
    ⊢ streamInvAll limits C -∗
      (▷ C.inv (streamAllOf limits H2.hpack h) ={⊤ ∖ ↑httpN, E}=∗
        ⌜Good (streamAllOf limits H2.hpack h)⌝) -∗
      tcpHalf (extGlobalGS tcpExt) h ={⊤, E}=∗
        ⌜Wf (historyOf limits H2.hpack h) ∧ Good (streamAllOf limits H2.hpack h)⌝ := by
  unfold streamInvAll httpInvAllAt httpStateAll
  iintro ⟨%γ, #Hinv⟩ Hgood Hnet
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h', %M, >Hh, -, -, >%Hwf, HC⟩, -⟩
  icases tcpHalf_agree _ _ _ $$ Hnet Hh with %Heq
  subst Heq
  imod Hgood $$ HC with %Hgood
  imodintro
  ipureintro
  exact ⟨Hwf, Hgood⟩

/-- `httpInv_good_parts`, for a server of both versions. The history `h` of the network is
well-formed as `historyOf` reads it, and has every property `Good` that can be had from the
application's `inv`. And the parts of responses are right (`PartsFit`): each belongs to a response
with which the history had every property that can be had from `C.inv`. -/
theorem httpInvAll_good_parts (limits : Limits) (C : Contract GF) (Good : List Event → Prop)
    (E : CoPset) (h : List NetEvent) :
    ⊢ httpInvAll limits C -∗
      (▷ C.inv (historyOf limits H2.hpack h) ={⊤ ∖ ↑httpN, E}=∗
        ⌜Good (historyOf limits H2.hpack h)⌝) -∗
      tcpHalf (extGlobalGS tcpExt) h ={⊤, E}=∗
        ⌜(Wf (historyOf limits H2.hpack h) ∧ Good (historyOf limits H2.hpack h)) ∧
          PartsFit C.Possible (streamAllOf limits H2.hpack h)⌝ := by
  unfold httpInvAll
  iintro #Hinv Hgood Hnet
  imod streamInvAll_good limits C.toParts
    (fun stream => Good (wholeOf stream) ∧ PartsFit C.Possible stream) E h
    $$ Hinv [Hgood] Hnet with %both
  · rw [Contract.toParts_inv, wholeOf_streamAllOf]
    iintro ⟨HC, >%fits⟩
    imod Hgood $$ HC with %Hgood
    imodintro
    ipureintro; exact ⟨Hgood, fits⟩
  imodintro
  ipureintro
  rw [wholeOf_streamAllOf] at both
  exact ⟨⟨both.1, both.2.1⟩, both.2.2⟩

/-- `httpInvAll_good_parts`, for the history of whole messages. -/
theorem httpInvAll_good (limits : Limits) (C : Contract GF) (Good : List Event → Prop)
    (E : CoPset) (h : List NetEvent) :
    ⊢ httpInvAll limits C -∗
      (▷ C.inv (historyOf limits H2.hpack h) ={⊤ ∖ ↑httpN, E}=∗
        ⌜Good (historyOf limits H2.hpack h)⌝) -∗
      tcpHalf (extGlobalGS tcpExt) h ={⊤, E}=∗
        ⌜Wf (historyOf limits H2.hpack h) ∧ Good (historyOf limits H2.hpack h)⌝ := by
  iintro #Hinv Hgood Hnet
  imod httpInvAll_good_parts limits C Good E h $$ Hinv Hgood Hnet with %both
  imodintro
  ipureintro; exact both.1

end contract

end Wandler
