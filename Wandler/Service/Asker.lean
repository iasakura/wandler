/-
Jobs may call other servers (`mayAsk`, `Wandler/Dial/Asker.lean`), by the rules of
`Wandler/Service/Jobs.lean`. So a Go function that makes a call and is proved for whoever may ask
can be used in a job as in a handler.
-/
module

public import Wandler.Dial.Asker
public import Wandler.Service.JobsDatabase

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section jobs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt dialExt]
variable [go_gctx : GoGlobalContext] [go.IntoValInj GoString] [go.IntoValInj w64]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable {State Action Job Result : Type} [Pos.Countable State] [Pos.Countable Result]
  [Pos.Countable Job]
variable {initial : State} {step : State → Action → Result → State → Prop}
  {procedure : Request → Procedure (CallAction Action) (CallResult Result)}
  {work : Job → Procedure (CallAction Action) (CallResult Result)}
variable (names : JobNames)

/-- A job may ask. -/
theorem App.mayAsk_job (Keeps : State → IProp GF) [∀ value, Timeless (Keeps value)]
    (number : Nat) :
    ⊢ callsInv (GF := GF) (WithJobs State Job (CallResult Result)) names.calls -∗
      (App.withJobs initial step procedure work).isApp names.calls.app -∗
      jobsInv Job Result names Keeps -∗
      mayAsk (WithJobs State Job (CallResult Result)) names.calls
        (jobLeft work names number) := by
  iintro #Hcalls #Happ #Hjobs
  unfold mayAsk
  iframe Hcalls
  isplit
  · iintro !> %call %next %Φ Hleft HΦ
    unfold Procedure.ask
    iapply App.wp_tryJobCall names Keeps number call _ Φ $$ Hcalls Happ Hjobs Hleft
    isplit
    · icases HΦ with ⟨HΦ, -⟩
      iexact HΦ
    · icases HΦ with ⟨-, HΦ⟩
      iexact HΦ
  isplit
  · iintro !> %call %next Hleft
    unfold Procedure.ask
    iapply App.noJobCall names Keeps number call _ $$ Hcalls Happ Hjobs Hleft
  isplit
  · iintro !> %call %next %c %callNumber %received Hcall Hleft
    iapply App.answerJobCall names Keeps number c call callNumber received next
      $$ Hcalls Happ Hjobs Hcall Hleft
  · iintro !> %call %next %c %callNumber %sent %received Hcall Hleft
    iapply App.failJobCall names Keeps number c call callNumber sent received next
      $$ Hcalls Happ Hjobs Hcall Hleft

/-- Whoever takes the actions, a request or a job, may ask. -/
theorem App.mayAsk_actor [HasExt kvExt] (Stores : KvStore → State → Prop) (actor : Actor) :
    ⊢ jobsInDatabase (GF := GF) initial step procedure work names Stores -∗
      callsInv (WithJobs State Job (CallResult Result)) names.calls -∗
      (App.withJobs initial step procedure work).isApp names.calls.app -∗
      mayAsk (WithJobs State Job (CallResult Result)) names.calls
        (actorLeft initial step procedure work names actor) := by
  iintro #Hdb #Hcalls #Happ
  cases actor with
  | request requestId =>
    rw [show actorLeft (GF := GF) initial step procedure work names (.request requestId) =
      (App.withJobs initial step procedure work).remaining names.calls.app requestId from rfl]
    iapply App.mayAsk_request names.calls requestId $$ Hcalls Happ
  | job number =>
    rw [show actorLeft (GF := GF) initial step procedure work names (.job number) =
      jobLeft work names number from rfl]
    unfold jobsInDatabase
    iapply App.mayAsk_job names _ number $$ Hcalls Happ Hdb

end jobs

end Wandler
