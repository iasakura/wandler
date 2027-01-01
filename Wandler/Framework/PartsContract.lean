/-
The contract of an application whose responses may leave in parts, for every version of HTTP.

`StreamContract` (`Wandler/Framework/Contract.lean`) is about a server of HTTP/1.1: it may rely on
the order of a connection. `PartsContract` says the same without the order, as `Contract` does for
`OrderedContract`. On a connection of HTTP/2 the parts of several responses may be mixed.

* `PartsContract.toStream`: the same contract, for a server of HTTP/1.1.
* `Contract.toParts`: a contract for handlers that give the whole response when they return.
* `inv_leave`: the ghost step of parts that leave, for both versions.
-/
module

public import Wandler.Framework.Steps
public import Wandler.Http.MayLeave

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section contract
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]

/-- What the application gives the framework, if its handlers may send responses in parts: the
fields of `StreamContract`, without the order of HTTP/1.1. -/
structure PartsContract (GF : BundledGFunctors) [hG : HeapGS .hasLC GF] where
  /-- What the application keeps true of the history with parts. -/
  inv : List StreamEvent → IProp GF
  /-- What the handler of a request gets. -/
  pre : ReqId → Request → IProp GF
  /-- What the handler must have to send `response`, the response to `i` as far as the handler has
  given it. If `ended`, this is the whole response. -/
  progress : ReqId → Request → (response : Response) → (ended : Bool) → IProp GF
  /-- A request arrives. -/
  on_req : ∀ stream i r, Wf (wholeOf stream ++ [.req i r]) →
    ⊢ inv stream ={⊤ ∖ ↑httpN}=∗ inv (stream ++ [.whole (.req i r)]) ∗ pre i r
  /-- A part leaves of the response that the handler has given so far. The response is not complete,
  but it could be. -/
  on_part : ∀ stream i r response ended part, Wf (wholeOf stream ++ [.resp i response]) →
    .req i r ∈ wholeOf stream → NextPart stream i response part →
    ⊢ inv stream -∗ progress i r response ended ={⊤ ∖ ↑httpN}=∗
      inv (stream ++ [part]) ∗ progress i r response ended
  /-- All parts have left, and the response is complete. -/
  on_resp : ∀ stream i r response, Wf (wholeOf stream ++ [.resp i response]) →
    .req i r ∈ wholeOf stream → AllLeft stream i response →
    ⊢ inv stream -∗ progress i r response true ={⊤ ∖ ↑httpN}=∗
      inv (stream ++ [.whole (.resp i response)])
  /-- Octets that the framework refuses arrive. The handler does not see them. -/
  on_bad : ∀ stream i why, Wf (wholeOf stream ++ [.bad i why]) →
    ⊢ inv stream ={⊤ ∖ ↑httpN}=∗ inv (stream ++ [.whole (.bad i why)])
  /-- A part leaves of the framework's own answer to them. -/
  on_refuse_part : ∀ stream i why part, Wf (wholeOf stream ++ [.resp i (.refusal why)]) →
    .bad i why ∈ wholeOf stream → NextPart stream i (.refusal why) part →
    ⊢ inv stream ={⊤ ∖ ↑httpN}=∗ inv (stream ++ [part])
  /-- This answer is complete. -/
  on_refuse : ∀ stream i why, Wf (wholeOf stream ++ [.resp i (.refusal why)]) →
    .bad i why ∈ wholeOf stream → AllLeft stream i (.refusal why) →
    ⊢ inv stream ={⊤ ∖ ↑httpN}=∗ inv (stream ++ [.whole (.resp i (.refusal why))])

/-- The same contract for a server of HTTP/1.1. What the handler gets is there when the request
arrives, and not only when its turn comes. -/
def PartsContract.toStream (C : PartsContract GF) : StreamContract GF where
  inv := C.inv
  queued := C.pre
  pre := C.pre
  progress := C.progress
  on_req stream i r wf _ := C.on_req stream i r wf
  on_turn stream i r _ _ _ _ := by
    iintro HC Hpre
    imodintro
    iframe HC Hpre
  on_part stream i r response ended part wf _ arrived next :=
    C.on_part stream i r response ended part wf arrived next
  on_resp stream i r response wf _ arrived left := C.on_resp stream i r response wf arrived left
  on_bad stream i why wf _ := C.on_bad stream i why wf
  on_refuse_part stream i why part wf _ arrived next :=
    C.on_refuse_part stream i why part wf arrived next
  on_refuse stream i why wf _ arrived left := C.on_refuse stream i why wf arrived left

/-- `C.inv H` can hold: `OrderedContract.Possible`, for a contract for every version of HTTP. -/
def Contract.Possible (C : Contract GF) : List Event → Prop := C.toOrdered.Possible

theorem Contract.possible_of_update (C : Contract GF) {H : List Event} {P : IProp GF}
    (update : ⊢ P ={⊤ ∖ ↑httpN}=∗ C.inv H) : ⊢ P ={⊤ ∖ ↑httpN}=∗ P ∗ ⌜C.Possible H⌝ :=
  C.toOrdered.possible_of_update update

/-- A contract for handlers that give the whole response when they return:
`OrderedContract.toStream`, for a contract for every version of HTTP. Whatever has left of a
response is the beginning of one that the application would have accepted at that moment. -/
def Contract.toParts (C : Contract GF) : PartsContract GF where
  inv stream := iprop(C.inv (wholeOf stream) ∗ ⌜PartsFit C.Possible stream⌝)
  pre := C.pre
  progress i r response ended := iprop(⌜ended = true⌝ ∗ C.post i r response)
  on_req stream i r wf := by
    iintro ⟨HC, %fits⟩
    imod C.on_req _ i r wf $$ HC with ⟨HC, Hpre⟩
    imodintro
    rw [wholeOf_snoc_whole]
    iframe HC Hpre
    ipureintro; exact (partsFit_snoc _ _).2 ⟨fits, trivial⟩
  on_part stream i r response ended part wf arrived next := by
    iintro ⟨HC, %fits⟩ ⟨%whole, Hpost⟩
    have update : ⊢ iprop(C.inv (wholeOf stream) ∗ C.post i r response) ={⊤ ∖ ↑httpN}=∗
        C.inv (wholeOf stream ++ [.resp i response]) := by
      iintro ⟨HC, Hpost⟩
      iapply C.on_resp _ i r response wf arrived $$ HC Hpost
    imod C.possible_of_update update $$ [HC Hpost] with ⟨⟨HC, Hpost⟩, %possible⟩
    · iframe HC Hpost
    imodintro
    rw [next.wholeOf_snoc]
    iframe HC Hpost
    ipureintro; exact ⟨(partsFit_snoc _ _).2 ⟨fits, next.fits possible⟩, whole⟩
  on_resp stream i r response wf arrived _ := by
    iintro ⟨HC, %fits⟩ ⟨-, Hpost⟩
    imod C.on_resp _ i r response wf arrived $$ HC Hpost with HC
    imodintro
    rw [wholeOf_snoc_whole]
    iframe HC
    ipureintro; exact (partsFit_snoc _ _).2 ⟨fits, trivial⟩
  on_bad stream i why wf := by
    iintro ⟨HC, %fits⟩
    imod C.on_bad _ i why wf $$ HC with HC
    imodintro
    rw [wholeOf_snoc_whole]
    iframe HC
    ipureintro; exact (partsFit_snoc _ _).2 ⟨fits, trivial⟩
  on_refuse_part stream i why part wf arrived next := by
    iintro ⟨HC, %fits⟩
    imod C.possible_of_update (C.on_refuse _ i why wf arrived) $$ HC with ⟨HC, %possible⟩
    imodintro
    rw [next.wholeOf_snoc]
    iframe HC
    ipureintro; exact (partsFit_snoc _ _).2 ⟨fits, next.fits possible⟩
  on_refuse stream i why wf arrived _ := by
    iintro ⟨HC, %fits⟩
    imod C.on_refuse _ i why wf arrived $$ HC with HC
    imodintro
    rw [wholeOf_snoc_whole]
    iframe HC
    ipureintro; exact (partsFit_snoc _ _).2 ⟨fits, trivial⟩

theorem Contract.toParts_inv (C : Contract GF) (stream : List StreamEvent) :
    C.toParts.inv stream = iprop(C.inv (wholeOf stream) ∗ ⌜PartsFit C.Possible stream⌝) := rfl

/-- For HTTP/1.1, both ways to the contract of a server whose responses leave in parts are the
same. -/
theorem Contract.toParts_toStream (C : Contract GF) : C.toParts.toStream = C.toOrdered.toStream :=
  rfl

/-! ## Parts that leave -/

omit [HasExt tcpExt] in
/-- The events `new` leave, which are the next of the response to `m`. If the response is then
complete, this takes what is owed for it. Before that, it is kept. -/
theorem inv_leave (C : PartsContract GF) {stream new : List StreamEvent} {i : ReqId}
    {response : Response} {ended : Bool} (m : Except Refusal Request)
    (wf : Wf (wholeOf stream ++ [.resp i response]))
    (arrived : inEvent i.conn i.seq m ∈ wholeOf stream) (leave : MayLeave stream i response new)
    (last : .whole (.resp i response) ∈ new → ended = true) :
    ⊢ C.inv stream -∗ C.toStream.owed i response ended m ={⊤ ∖ ↑httpN}=∗
      C.inv (stream ++ new) ∗
        (⌜.whole (.resp i response) ∈ new⌝ ∨ C.toStream.owed i response ended m) := by
  have part : ∀ (stream : List StreamEvent) (part : StreamEvent),
      Wf (wholeOf stream ++ [.resp i response]) → inEvent i.conn i.seq m ∈ wholeOf stream →
      NextPart stream i response part →
      ⊢ C.inv stream -∗ C.toStream.owed i response ended m ={⊤ ∖ ↑httpN}=∗
        C.inv (stream ++ [part]) ∗ C.toStream.owed i response ended m := by
    intro stream part wf arrived next
    cases m with
    | ok r => exact C.on_part stream i r response ended part wf arrived next
    | error why =>
      iintro HC Howed
      unfold StreamContract.owed
      icases Howed with %refused
      subst refused
      imod C.on_refuse_part stream i why part wf arrived next $$ HC with HC
      imodintro
      iframe HC
      ipureintro; rfl
  induction new generalizing stream with
  | nil =>
    iintro HC Howed
    imodintro
    rw [List.append_nil]
    iframe HC
    iright; iexact Howed
  | cons event new ih =>
    have one : ∀ next : NextPart stream i response event,
        MayLeave (stream ++ [event]) i response new →
        (.whole (.resp i response) ∈ new ↔ .whole (.resp i response) ∈ event :: new) →
        ⊢ C.inv stream -∗ C.toStream.owed i response ended m ={⊤ ∖ ↑httpN}=∗
          C.inv (stream ++ event :: new) ∗
            (⌜.whole (.resp i response) ∈ event :: new⌝ ∨
              C.toStream.owed i response ended m) := by
      intro next leave same
      have ih := ih (stream := stream ++ [event]) (by rw [next.wholeOf_snoc]; exact wf)
        (by rw [next.wholeOf_snoc]; exact arrived) leave fun mem => last (same.1 mem)
      rw [List.append_assoc, List.singleton_append, same] at ih
      iintro HC Howed
      imod part stream event wf arrived next $$ HC Howed with ⟨HC, Howed⟩
      iapply ih $$ HC Howed
    cases event with
    | head j head => exact one leave.1 leave.2 (by simp)
    | data j content => exact one leave.1 leave.2 (by simp)
    | whole event =>
      obtain ⟨rfl, left, rfl⟩ := leave
      have isEnded := last (by simp)
      subst isEnded
      iintro HC Howed
      ihave HC : iprop(|={⊤ ∖ ↑httpN}=> C.inv (stream ++ [.whole (.resp i response)]))
        $$ [HC Howed]
      · cases m with
        | ok r =>
          iapply (show ⊢ C.inv stream -∗ C.toStream.owed i response true (.ok r) ={⊤ ∖ ↑httpN}=∗
            C.inv (stream ++ [.whole (.resp i response)]) from
              C.on_resp stream i r response wf arrived left) $$ HC Howed
        | error why =>
          unfold StreamContract.owed
          icases Howed with %refused
          subst refused
          iapply C.on_refuse stream i why wf arrived left $$ HC
      imod HC with HC
      imodintro
      iframe HC
      ileft; ipureintro; simp

end contract

end Wandler
