/-
How far a handler on a connection of HTTP/2 is with its response.

A handler that sends its response in parts shares the response with the connection. `Flush` gives a
part to the connection, which sends it as the windows of the client allow, and `Flush` waits until all
of it has left. So at any time, one of the two sides may use what permits the server to send the
response (`PartsContract.progress`): the handler while it runs, and the connection while the handler
waits. `Turn` says which it is. It is a ghost variable of the job of the handler (`ownTurn`), of which
the handler has one half and the stream the other, so that both know the same.
-/
module

public import Wandler.Proof.Base
public import Wandler.Framework.Countable

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- The names of the ghost state that the goroutines of a connection of HTTP/2 share: the one that
reads it, and those of its handlers (`Wandler/Proof/H2Conn/Link.lean`). -/
class LinkNames where
  /-- For each `h2Job`, the request that its handler has got, the share of what the handlers use that
  it has while it runs, and the name of its `Turn`. An entry never changes. -/
  jobs : GName
  /-- The goroutine that reads the connection has not ended. -/
  reading : GName

/-- How far the handler of a job is with its response. -/
inductive Turn where
  /-- It has not given any part. -/
  | whole
  /-- It runs. `response` is what it has given to `Flush` so far, and all of it has left. -/
  | runs (response : Response)
  /-- It waits in `Flush` until all of `response` has left, which is what it has given so far. It
  might be the whole response, if `ended`. -/
  | waits (response : Response) (ended : Bool)

/-- The same in types that are known to be countable. -/
def Turn.code : Turn → Option (Response × Option Bool)
  | .whole => none
  | .runs response => some (response, none)
  | .waits response ended => some (response, some ended)

instance turn_countable : Pos.Countable Turn :=
  .ofInjective (fun turn => Pos.Countable.encode turn.code) fun turn turn' h => by
    have h := Pos.encode_inj h
    cases turn <;> cases turn' <;> simp_all [Turn.code]

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [names : LinkNames]

namespace github_com.iasakura.wandler

/-- The handler of `job` has got the request `request`, and has the part `share` of what the handlers
use while it runs. -/
def isHanded (job : Loc) (share : Qp) (request : Wandler.Request) : IProp GF :=
  iprop(∃ turns : GName, job ↪[names.jobs]□ (share, request, turns))

instance isHanded_persistent (job : Loc) (share : Qp) (request : Wandler.Request) :
    Persistent (isHanded (GF := GF) job share request) := by
  unfold isHanded; infer_instance

/-- A job is the job of one request. -/
theorem isHanded_agree (job : Loc) (share share' : Qp) (request request' : Wandler.Request) :
    ⊢ isHanded (GF := GF) job share request -∗ isHanded job share' request' -∗
      ⌜share = share' ∧ request = request'⌝ := by
  unfold isHanded
  iintro ⟨%turns, H⟩ ⟨%turns', H'⟩
  icases ghostMapElem_agree $$ H H' with %same
  ipureintro
  cases same
  exact ⟨rfl, rfl⟩

/-- One of the two halves that say how far the handler of `job` is. -/
def ownTurn (job : Loc) (turn : Turn) : IProp GF :=
  iprop(∃ (share : Qp) (request : Wandler.Request) (turns : GName),
    job ↪[names.jobs]□ (share, request, turns) ∗ ghostVar turns (1 : Qp).half turn)

/-- The handler and the stream know the same. -/
theorem ownTurn_agree (job : Loc) (turn turn' : Turn) :
    ⊢ ownTurn (GF := GF) job turn -∗ ownTurn job turn' -∗ ⌜turn = turn'⌝ := by
  unfold ownTurn
  iintro ⟨%share, %request, %turns, Hjob, H⟩ ⟨%share', %request', %turns', Hjob', H'⟩
  icases ghostMapElem_agree $$ Hjob Hjob' with %same
  cases same
  iapply ghostVar_agree $$ H H'

/-- With both halves, it goes on. -/
theorem ownTurn_update (job : Loc) (turn turn' next : Turn) :
    ⊢ ownTurn (GF := GF) job turn -∗ ownTurn job turn' ==∗ ownTurn job next ∗ ownTurn job next := by
  unfold ownTurn
  iintro ⟨%share, %request, %turns, #Hjob, H⟩ ⟨%share', %request', %turns', #Hjob', H'⟩
  icases ghostMapElem_agree $$ Hjob Hjob' with %same
  cases same
  imod ghostVar_update_halves next turns turn turn' $$ H H' with ⟨H, H'⟩
  imodintro
  isplitl [H]
  · iexists share, request, turns
    iframe H Hjob
  · iexists share, request, turns
    iframe H' Hjob

end github_com.iasakura.wandler

end ghost

end Perennial
