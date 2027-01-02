/-
Models whose routes say how long a body they take.

An `UploadMux` (`uploadmux.go`) gives a request to a function that was added with `Handle` only if its
body is not too long, and otherwise answers 413 itself. `takesUpTo` says this in a model with a procedure for
each route (`routedProcedure`). `App.uploadMux_isUploadHandler` (`Wandler/App/UploadMux.lean`) is the
rule to prove a server against such a model.
-/
module

public import Wandler.App.Routes

@[expose] public section

namespace Wandler

/-- The answer of an `UploadMux` to a request whose body is longer than its `maxBody`, if the function of the route
was added with `Handle`. -/
def tooLongForMux : Response := { status := 413, body := ascii "Content Too Large\n" }

/-- Do `procedure` for a request whose body has at most `maxBody` bytes, and answer 413 to any other. -/
def takesUpTo {Action Result : Type} (maxBody : Nat) (procedure : RouteProcedure Action Result) :
    RouteProcedure Action Result :=
  fun request values =>
    if request.body.length ≤ maxBody then procedure request values else .respond tooLongForMux

end Wandler
