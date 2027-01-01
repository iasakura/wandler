/-
The HTTP history of a server whose connections speak HTTP/1.1 or HTTP/2, as a program.

`historyOf limits hpack` (`Wandler/Http/Versions.lean`) is no program where `h2Of limits hpack` is
none.
`historyRun limits` is the same function with `h2Run` in its place, for HPACK. `historyRun_eq` says
that it is `historyOf limits H2.hpack`. So the history can be run on octets.
-/
module

public import Wandler.Http.VersionsFacts
public import Wandler.Http.H2.Run

@[expose] public section

namespace Wandler

open H2 (h2Run h2Of)

/-- `versionEventsAt limits H2.hpack`, as a program. What a network event adds to the history of a
connection of HTTP/2 is what `h2Run` gives for the events of the connection with it, and not
without it. -/
def versionEventsRun (limits : Limits) (own : List NetEvent) (e : NetEvent) : List Event :=
  match versionOf (received e.conn own), versionOf (received e.conn (own ++ [e])) with
  | .http1, _ => eventsAt limits own e
  | .http2, _ => (h2Run limits (own ++ [e])).drop (h2Run limits own).length
  | .undecided, .http1 => httpOf limits (own ++ [e])
  | .undecided, .http2 => h2Run limits (own ++ [e])
  | .undecided, .undecided =>
    match e with
    | .send c _ => [.junk ⟨c, 0⟩]
    | _ => []

def historyRunFrom (limits : Limits) (past : List NetEvent) : List NetEvent → List Event
  | [] => []
  | e :: h =>
    versionEventsRun limits (octetsOn e.conn past) e ++ historyRunFrom limits (past ++ [e]) h

/-- The HTTP history of a history of octets, for a server with the limits `limits` whose
connections speak HTTP/1.1 or HTTP/2 with HPACK: `historyOf limits H2.hpack`, as a program. -/
def historyRun (limits : Limits) (h : List NetEvent) : List Event := historyRunFrom limits [] h

theorem versionEventsRun_eq (limits : Limits) (own : List NetEvent) (e : NetEvent) :
    versionEventsRun limits own e = versionEventsAt limits H2.hpack own e := by
  unfold versionEventsRun versionEventsAt
  cases versionOf (received e.conn own) <;> cases versionOf (received e.conn (own ++ [e])) <;>
    dsimp only
  case undecided.undecided => cases e <;> rfl
  case undecided.http2 => exact H2.h2Run_eq _ _
  all_goals first | rfl | simp only [H2.h2Run_eq, H2.h2Of_snoc, List.drop_left]

theorem historyRunFrom_eq (limits : Limits) (h : List NetEvent) :
    ∀ past, historyRunFrom limits past h = historyFrom limits H2.hpack past h := by
  induction h with
  | nil => exact fun _ => rfl
  | cons e h ih =>
    intro past
    simp only [historyRunFrom, historyFrom, versionEventsRun_eq, ih]

/-- The program computes the HTTP history of a server that speaks HTTP/1.1 and HTTP/2 with
HPACK. -/
theorem historyRun_eq (limits : Limits) (h : List NetEvent) :
    historyRun limits h = historyOf limits H2.hpack h :=
  historyRunFrom_eq limits h []

end Wandler
