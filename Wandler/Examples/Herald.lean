/-
The application of `cmd/herald`: it says hello to every request, and when the server starts, it
tells another server that it is up.

The second is a job (`Wandler/App/Jobs.lean`): no request asks for it. The model says what the job
does, so what the server sends to other servers is known: nothing but this one line
(`sends_only_up`).
-/
module

public import Wandler.App.Jobs

@[expose] public section

namespace Wandler.Herald

/-- The answer to every request. -/
def hello : Response := { status := 200, body := ascii "hello\n" }

/-- What the server tells the server at `peer`. -/
def up (peer : Bytes) : Call := ⟨peer, ascii "up\n"⟩

/-- What the server does for a request. -/
def procedure (_ : Request) : Procedure (CallAction Empty) (CallResult Empty) :=
  .respond hello

/-- What the one job does: it tells the server at `peer` that this one is up. The answer, if there
is one, is not used. -/
def work (peer : Bytes) (_ : Unit) : Procedure (CallAction Empty) (CallResult Empty) :=
  .ask (up peer) fun _ => .done

/-- The application that says hello, and tells the server at `peer` when it starts. It has no
state of its own. -/
abbrev heraldApp (peer : Bytes) : App :=
  App.withJobs () (fun _ _ _ _ => False) procedure (work peer)

/-- Every call tells the server at `peer` that this one is up. -/
theorem sends_only_up {peer : Bytes} {trace : List (TraceItem (heraldApp peer))}
    {state : WithCalls (WithJobs Unit Unit (CallResult Empty))}
    {pending : (heraldApp peer).Pending} (run : (heraldApp peer).Run trace state pending)
    {called : Called} (made : called ∈ state.calls) : called.call = up peer :=
  App.Run.calls_allowed (procedure := procedure) (work := work peer) (allowed := (· = up peer))
    (fun _ => trivial) (fun _ => Procedure.ask_allowed rfl fun _ => trivial) run made

end Wandler.Herald
