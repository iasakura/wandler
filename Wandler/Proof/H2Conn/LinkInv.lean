/-
What the goroutines of a connection of HTTP/2 share, under the lock `mu` of their `h2Link`
(`h2conn.go`).

* `linkInv`: what `mu` protects. While the connection is not dead, that is `ownAlive`.
* `isLink`: the link, as all the goroutines know it.
* `ownReading`: the goroutine that reads the connection has it until it ends.
-/
module

public import Wandler.Proof.H2Conn.Advance

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]
variable [names : LinkNames]
variable (config : Config) (C : PartsContract GF)

namespace github_com.iasakura.wandler

variable (W : Http2Conn config.words H2.hpack C) (c : w64)

/-! ## What the lock protects -/

/-- The goroutine that reads the connection has not ended. -/
def ownReading : IProp GF := ghostVar names.reading 1 ()

theorem ownReading_exclusive : ⊢ ownReading (GF := GF) -∗ ownReading -∗ False := by
  unfold ownReading
  iintro H H'
  icases ghostVar_valid_2 $$ H H' with %Hq
  have : (1 + 1 : Rat) ≤ 1 := Hq.1
  grind

/-- What the program keeps of a connection on which it may still send: the connection, and the
reader of its frames at `reader`, which has the octets that the program has not read yet. This is for
the goroutine that reads the connection, between two frames. -/
def ownFrames (p reader : Loc) (maxBlock : Nat) : IProp GF :=
  iprop(∃ (receiving : Option H2.Unfinished) (octets : Bytes),
    ownKeeping config C W c receiving p octets ∗ h2.ownReader reader maxBlock receiving octets)

/-- `ownFrames` when the program has read all whole frames that have arrived. -/
def ownAlive (p reader : Loc) (maxBlock : Nat) : IProp GF :=
  iprop(∃ (receiving : Option H2.Unfinished) (octets : Bytes),
    ownKeeping config C W c receiving p octets ∗ h2.ownReader reader maxBlock receiving octets ∗
    ⌜(H2.rawFrames octets).1 = []⌝)

theorem ownAlive_intro {p reader : Loc} {maxBlock : Nat} {octets : Bytes}
    (calm : (H2.rawFrames octets).1 = []) (receiving : Option H2.Unfinished) :
    ownKeeping config C W c receiving p octets ∗ h2.ownReader reader maxBlock receiving octets ⊢
      ownAlive config C W c p reader maxBlock := by
  unfold ownAlive
  iintro ⟨Hkeeping, Hreader⟩
  iexists receiving, octets
  iframe
  ipureintro; exact calm

variable (R : Qp → IProp GF) (total : Qp)

/-- What the handlers in `Flush` need beside the connection: whether the server still reads, and the
count of the time. The proofs do not need their values: they are about what `Flush` does when it
returns, and not about when it does. `held` is what the lock protects beside that (`Http2Conn.held`). -/
def ownWaits (held : IProp GF) (l : Loc) : IProp GF :=
  iprop(∃ (deaf ticking : Bool) (waiting ticks : w64),
    "Hdeaf" ∷ structFieldRef h2Link go!"deaf" l ↦ deaf ∗
    "Hwaiting" ∷ structFieldRef h2Link go!"waiting" l ↦ waiting ∗
    "Hticking" ∷ structFieldRef h2Link go!"ticking" l ↦ ticking ∗
    "Hticks" ∷ structFieldRef h2Link go!"ticks" l ↦ ticks ∗
    "Hheld" ∷ held)

/-- What `mu` protects: whether the connection is dead, the jobs, and the connection if it is not
dead. When the goroutine that reads has ended, it has left `ownReading`, and no job. -/
def linkInv (l p reader jobs : Loc) (maxBlock : Nat) : IProp GF :=
  iprop(∃ dead : Bool,
    "Hdead" ∷ structFieldRef h2Link go!"dead" l ↦ dead ∗
    "Hwaits" ∷ ownWaits W.held l ∗
    "Hstate" ∷ ((ownJobs W.body R total jobs ∗
        if dead then True else ownAlive config C W c p reader maxBlock) ∨
      (⌜dead = true⌝ ∗ jobs ↦$ (∅ : GMap Loc Bool) ∗ ownReading)))

/-- `l` is the link of the connection `c`, which the server at `s` knows as `conn`. -/
def isLink (mu : internal.sync.LockNames) (l s conn p reader jobs ended : Loc) (maxBlock : Nat) :
    IProp GF :=
  iprop("#server" ∷ structFieldRef h2Link go!"server" l ↦□ s ∗
    "#c" ∷ structFieldRef h2Link go!"c" l ↦□ conn ∗
    "#number" ∷ structFieldRef h2Link go!"number" l ↦□ c ∗
    "#conn" ∷ structFieldRef h2Link go!"conn" l ↦□ p ∗
    "#Hrecord" ∷ (∃ log : Loc, structFieldRef h2Link go!"log" l ↦□ log ∗ isH2Log log) ∗
    "#jobs" ∷ structFieldRef h2Link go!"jobs" l ↦□ jobs ∗
    "#ended" ∷ structFieldRef h2Link go!"ended" l ↦□ ended ∗
    "#Hmu" ∷ sync.isMutex mu (structFieldRef h2Link go!"mu" l)
      (linkInv config C W c R total l p reader jobs maxBlock) ∗
    "#Hended" ∷ sync.isCond ended
      (interface.mk (go.GoType.PointerType sync.Mutex.ty) #(structFieldRef h2Link go!"mu" l)) ∗
    "#HisMoved" ∷ ∃ moved : Loc, structFieldRef h2Link go!"moved" l ↦□ moved ∗ sync.isCond moved
      (interface.mk (go.GoType.PointerType sync.Mutex.ty) #(structFieldRef h2Link go!"mu" l)))

instance isLink_persistent (mu : internal.sync.LockNames) (l s conn p reader jobs ended : Loc)
    (maxBlock : Nat) :
    Persistent (isLink config C W c R total mu l s conn p reader jobs ended maxBlock) := by
  unfold isLink named; infer_instance

end github_com.iasakura.wandler

end proof

end Perennial
