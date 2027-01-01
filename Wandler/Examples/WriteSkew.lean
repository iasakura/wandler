/-
Write skew: what snapshot isolation allows, and what `Snapshot.produces_atomic` needs.

Two doctors, `a` and `b`, are on call. A request takes one of them off call if both are on call, so
that one always stays. The transaction reads both keys and writes one.

* `skew_under_snapshot`: with the database of `Wandler/App/Snapshot.lean`, two requests at the same
  time both succeed, and nobody is on call. Both transactions read the same snapshot, and they do
  not write the same key.
* `skew_not_atomic`: no server whose transactions are single actions has this history. So the
  condition of `Snapshot.produces_atomic` cannot be left out, and `goOff` does not have it
  (`goOff_reads_more`).
* `goOffSafely` also writes back the key that it only read. It has the condition, and with it no
  server with snapshot isolation has the history either, however often it retries
  (`no_skew_under_snapshot`). The second commit is now refused.
-/
module

public import Wandler.App.Snapshot

@[expose] public section

noncomputable section

namespace Wandler.WriteSkew

open Perennial

inductive Doctor where
  | a
  | b
deriving DecidableEq

def Doctor.other : Doctor → Doctor
  | .a => .b
  | .b => .a

/-- Both are on call in `store`, where the value of a doctor says whether the doctor is on call. -/
def BothOnCall (store : GMap Doctor Bool) : Prop :=
  store !! Doctor.a = some true ∧ store !! Doctor.b = some true

instance (store : GMap Doctor Bool) : Decidable (BothOnCall store) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Take `doctor` off call if both are on call. It returns whether it did. -/
def goOff (doctor : Doctor) : Transaction Doctor Bool Bool := fun snapshot =>
  if BothOnCall snapshot then .write {[doctor := false]} true else .done false

/-- The same, and it writes back that the other doctor is on call. -/
def goOffSafely (doctor : Doctor) : Transaction Doctor Bool Bool := fun snapshot =>
  if BothOnCall snapshot then .write (<[doctor := false]> {[doctor.other := true]}) true
  else .done false

/-! ## The server -/

def ok : Response := { status := 200, body := ascii "off call\n" }
def refused : Response := { status := 409, body := ascii "the other doctor is off call\n" }
def busy : Response := { status := 503, body := ascii "try again\n" }
def notFound : Response := { status := 404, body := [] }

def offProcedure (body : Transaction Doctor Bool Bool) :
    Procedure (Atomic.Action Doctor Bool Bool) (Atomic.Result Bool Unit) :=
  .perform (.transaction body) fun
    | .returned true => .respond ok
    | .returned false => .respond refused
    | _ => .respond busy

/-- What a request does, given the transaction that takes a doctor off call. -/
def procedure (off : Doctor → Transaction Doctor Bool Bool) (request : Request) :
    Procedure (Atomic.Action Doctor Bool Bool) (Atomic.Result Bool Unit) :=
  if request.target = ascii "/off/a" then offProcedure (off .a)
  else if request.target = ascii "/off/b" then offProcedure (off .b)
  else .respond notFound

/-- At the start both are on call. -/
def both : GMap Doctor Bool := <[Doctor.a := true]> {[Doctor.b := true]}

def offA : Request := { method := ascii "POST", target := ascii "/off/a", fields := [], body := [] }
def offB : Request := { method := ascii "POST", target := ascii "/off/b", fields := [], body := [] }

/-- In this file a number is the run of that number of the first node. -/
local instance (n : Nat) : OfNat Run n := ⟨⟨0, n⟩⟩

/-- Two requests arrive on two connections, and both are told that their doctor is off call. -/
def skew : List Event :=
  [.req ⟨⟨0, 1⟩, 0⟩ offA, .req ⟨⟨0, 2⟩, 0⟩ offB, .resp ⟨⟨0, 1⟩, 0⟩ ok, .resp ⟨⟨0, 2⟩, 0⟩ ok]

/-! ## With snapshot isolation, the history happens -/

theorem procedure_offA (off : Doctor → Transaction Doctor Bool Bool) :
    procedure off offA = offProcedure (off .a) := by
  have target : offA.target = ascii "/off/a" := rfl
  rw [procedure, ite_eq_left target]

theorem procedure_offB (off : Doctor → Transaction Doctor Bool Bool) :
    procedure off offB = offProcedure (off .b) := by
  have target : offB.target = ascii "/off/b" := rfl
  rw [procedure, ite_eq_right (by rw [target]; decide), ite_eq_left target]

theorem both_onCall : BothOnCall both := by
  simp [BothOnCall, both]

/-- What a request does with the database, when a transaction is tried once: it starts a
transaction, decides from the snapshot, and commits what it has decided to write. It answers `busy`
also when the database does not say whether it committed. -/
theorem lower_offProcedure (body : Transaction Doctor Bool Bool) :
    Snapshot.lower (Choice := Unit) 0 (offProcedure body) =
      Snapshot.attempt body
        (fun
          | some true => .respond ok
          | some false => .respond refused
          | none => .respond busy)
        (.respond busy) (.respond busy) := by
  rw [offProcedure, Snapshot.lower_transaction, Snapshot.tries, Snapshot.transact]
  congr 1
  · funext outcome
    rcases outcome with _ | _ | _ <;> exact Snapshot.lower_respond (Outcome := Bool) 0 _

theorem skew_under_snapshot :
    (Snapshot.app (Choice := Unit) both fun request =>
      Snapshot.lower 0 (procedure goOff request)).Produces skew := by
  let server := Snapshot.app (Choice := Unit) both fun request =>
    Snapshot.lower 0 (procedure goOff request)
  have r0 : server.Run [] { store := both, commits := [] } (fun _ => none) := .start
  have r1 := App.Run.requestArrives ⟨⟨0, 1⟩, 0⟩ offA r0
  have r2 := App.Run.requestArrives ⟨⟨0, 2⟩, 0⟩ offB r1
  have lowerA : server.procedure offA = _ :=
    (congrArg _ (procedure_offA goOff)).trans (lower_offProcedure (goOff .a))
  have lowerB : server.procedure offB = _ :=
    (congrArg _ (procedure_offB goOff)).trans (lower_offProcedure (goOff .b))
  rw [lowerA, lowerB] at r2
  -- both transactions start, and read that both doctors are on call
  have r3 := App.Run.actionHappens (A := server) (requestId := ⟨⟨0, 1⟩, 0⟩) (action := .begin) r2
    (by simp [App.Pending.set]; rfl) Snapshot.Step.begin
  have r4 := App.Run.actionHappens (A := server) (requestId := ⟨⟨0, 2⟩, 0⟩) (action := .begin) r3
    (by simp [App.Pending.set]; rfl) Snapshot.Step.begin
  -- the first commits a write to `a`, the second a write to `b`: no conflict
  have r5 := App.Run.actionHappens (A := server) (requestId := ⟨⟨0, 1⟩, 0⟩)
    (action := .commit 0 {[Doctor.a := false]}) (result := .committed) r4
    (by simp [App.Pending.set, Snapshot.attemptAfter, goOff, both_onCall]; rfl)
    (Snapshot.Step.commit (by simp [Snapshot.NoConflict]))
  have r6 := App.Run.actionHappens (A := server) (requestId := ⟨⟨0, 2⟩, 0⟩)
    (action := .commit 0 {[Doctor.b := false]}) (result := .committed) r5
    (by simp [App.Pending.set, Snapshot.attemptAfter, goOff, both_onCall]; rfl)
    (Snapshot.Step.commit (by
      intro other isLater key written
      simp only [Snapshot.State.commit, List.drop_zero, List.nil_append, List.mem_singleton]
        at isLater
      subst isLater
      simp only [GMap.mem_iff, GMap.lookup_singleton_iff] at written ⊢
      cases key <;> simp at written ⊢))
  have r7 := App.Run.responseLeaves (requestId := ⟨⟨0, 1⟩, 0⟩) (response := ok) r6
    (by simp [App.Pending.set])
  have r8 := App.Run.responseLeaves (requestId := ⟨⟨0, 2⟩, 0⟩) (response := ok) r7
    (by simp [App.Pending.set])
  exact ⟨_, _, _, r8, rfl⟩

/-! ## With transactions as single actions, it does not -/

/-- What `goOff` and `goOffSafely` do as one action: they write only when both doctors are on call,
and then their doctor is off call. -/
structure TakesOff (off : Doctor → Transaction Doctor Bool Bool) : Prop where
  done : ∀ (doctor : Doctor) (store : GMap Doctor Bool) (outcome : Bool),
    off doctor store = .done outcome → outcome = false
  write : ∀ (doctor : Doctor) (store writes : GMap Doctor Bool) (outcome : Bool),
    off doctor store = .write writes outcome →
    BothOnCall store ∧ (writes ∪ store) !! doctor = some false

theorem goOff_takesOff : TakesOff goOff where
  done doctor store outcome decided := by
    unfold goOff at decided
    split at decided <;> cases decided
    rfl
  write doctor store writes outcome decided := by
    unfold goOff at decided
    split at decided <;> cases decided
    exact ⟨‹_›, by simp⟩

theorem goOffSafely_takesOff : TakesOff goOffSafely where
  done doctor store outcome decided := by
    unfold goOffSafely at decided
    split at decided <;> cases decided
    rfl
  write doctor store writes outcome decided := by
    unfold goOffSafely at decided
    split at decided <;> cases decided
    exact ⟨‹_›, by simp⟩

section atomic
variable {off : Doctor → Transaction Doctor Bool Bool}

/-- Every action of the server is one of the two transactions. -/
theorem procedure_actions (request : Request) :
    (procedure off request).AllActions fun action => ∃ doctor, action = .transaction (off doctor) := by
  have one (doctor : Doctor) : (offProcedure (off doctor)).AllActions fun action =>
      ∃ doctor, action = .transaction (off doctor) :=
    ⟨⟨doctor, rfl⟩, fun result => by
      cases result with
      | returned outcome => cases outcome <;> trivial
      | _ => trivial⟩
  unfold procedure
  split
  · exact one .a
  · split
    · exact one .b
    · trivial

/-- A doctor who is off call stays off call. -/
theorem offCall_stays (takesOff : TakesOff off) (doctor : Doctor)
    {trace later : List (TraceItem (Atomic.app (Choice := Unit) both (procedure off)))}
    (here : ∀ store pending, (Atomic.app both (procedure off)).Run trace store pending →
      store !! doctor = some false)
    {store : GMap Doctor Bool} {pending : (Atomic.app (Choice := Unit) both (procedure off)).Pending}
    (run : (Atomic.app both (procedure off)).Run (trace ++ later) store pending) :
    store !! doctor = some false := by
  induction later using snocInduction generalizing store pending with
  | nil => rw [List.append_nil] at run; exact here _ _ run
  | snoc later item ih =>
    rw [← List.append_assoc] at run
    obtain ⟨before, _, runBefore, moves⟩ := run.snoc
    have isOff := ih runBefore
    cases item with
    | http _ => cases moves; exact isOff
    | action requestId action result _ =>
      obtain ⟨rfl, step⟩ := moves
      obtain ⟨_, -, other, rfl⟩ := run.action_allowed (fun request => procedure_actions request)
        (List.mem_append_right _ (List.mem_singleton.2 rfl))
      cases step with
      | done _ => exact isOff
      | fails => exact isOff
      | unknownFailed => exact isOff
      | write decided =>
        obtain ⟨⟨onCallA, onCallB⟩, -⟩ := takesOff.write _ _ _ _ decided
        cases doctor
        · rw [isOff] at onCallA; cases onCallA
        · rw [isOff] at onCallB; cases onCallB
      | unknownWritten decided =>
        obtain ⟨⟨onCallA, onCallB⟩, -⟩ := takesOff.write _ _ _ _ decided
        cases doctor
        · rw [isOff] at onCallA; cases onCallA
        · rw [isOff] at onCallB; cases onCallB
    | environment _ _ => exact moves.2.2.elim

/-- A request that was told `ok` ran its transaction, which took its doctor off call. -/
theorem ok_explained
    {trace : List (TraceItem (Atomic.app (Choice := Unit) both (procedure off)))}
    {store : GMap Doctor Bool} {pending : (Atomic.app (Choice := Unit) both (procedure off)).Pending}
    (run : (Atomic.app both (procedure off)).Run trace store pending)
    {requestId : ReqId} {request : Request} {doctor : Doctor}
    (arrived : ∀ other : Request, .req requestId other ∈ httpEvents trace → other = request)
    (does : procedure off request = offProcedure (off doctor))
    (sent : .resp requestId ok ∈ httpEvents trace) :
    ∃ storeBefore : GMap Doctor Bool,
      .action requestId (.transaction (off doctor)) (.returned true) storeBefore ∈ trace := by
  rcases run.response_explained requestId ok sent with ⟨why, -, isBad⟩ | ⟨other, isRequest, reaches⟩
  · cases why <;> cases isBad
  · have reaches : (offProcedure (off doctor)).Reaches (Performed trace requestId) ok := by
      rw [← does, ← arrived other isRequest]
      exact reaches
    rcases Procedure.Follows.head reaches with eq | ⟨result, performed, rest⟩
    · cases eq
    · cases result with
      | returned outcome =>
        cases outcome with
        | true => exact performed
        | false => cases Procedure.Follows.of_respond rest
      | _ => cases Procedure.Follows.of_respond rest

/-- After a transaction that returned `true`, its doctor is off call, and before it both were on
call. -/
theorem after_off (takesOff : TakesOff off) {doctor : Doctor} {requestId : ReqId}
    {storeBefore : GMap Doctor Bool}
    {before later : List (TraceItem (Atomic.app (Choice := Unit) both (procedure off)))}
    {store : GMap Doctor Bool} {pending : (Atomic.app (Choice := Unit) both (procedure off)).Pending}
    (run : (Atomic.app both (procedure off)).Run
      (before ++ .action requestId (.transaction (off doctor)) (.returned true) storeBefore :: later)
      store pending) :
    BothOnCall storeBefore ∧ store !! doctor = some false := by
  obtain ⟨_, _, _, -, -, step⟩ := run.at_action
  have decided : ∃ writes, off doctor storeBefore = .write writes true := by
    cases step with
    | done decided => cases takesOff.done _ _ _ decided
    | write decided => exact ⟨_, decided⟩
  obtain ⟨writes, decided⟩ := decided
  refine ⟨(takesOff.write _ _ _ _ decided).1, ?_⟩
  rw [List.append_cons] at run
  refine offCall_stays takesOff doctor (fun _ _ runHere => ?_) run
  obtain ⟨_, _, -, rfl, stepHere⟩ := runHere.snoc
  cases stepHere with
  | done decidedHere => rw [decided] at decidedHere; cases decidedHere
  | write decidedHere =>
    rw [decided] at decidedHere
    cases decidedHere
    exact (takesOff.write _ _ _ _ decided).2

/-- If each transaction is one action, the two requests are not both told `ok`: the one that acts
second finds a doctor off call. -/
theorem skew_not_atomic (takesOff : TakesOff off) :
    ¬ (Atomic.app (Choice := Unit) both (procedure off)).Produces skew := by
  rintro ⟨trace, store, pending, run, events⟩
  have arrivedA (other : Request) (h : .req ⟨⟨0, 1⟩, 0⟩ other ∈ httpEvents trace) :
      other = offA := by
    rw [events] at h; simpa [skew] using h
  have arrivedB (other : Request) (h : .req ⟨⟨0, 2⟩, 0⟩ other ∈ httpEvents trace) :
      other = offB := by
    rw [events] at h; simpa [skew] using h
  obtain ⟨storeA, ranA⟩ := ok_explained run arrivedA (procedure_offA off)
    (by rw [events]; simp [skew])
  obtain ⟨storeB, ranB⟩ := ok_explained run arrivedB (procedure_offB off)
    (by rw [events]; simp [skew])
  obtain ⟨beforeA, afterA, rfl⟩ := List.append_of_mem ranA
  rcases List.mem_append.1 ranB with isBefore | isAfter
  · -- the transaction of `b` is first: when that of `a` starts, `b` is off call
    obtain ⟨first, between, rfl⟩ := List.append_of_mem isBefore
    obtain ⟨_, _, _, runBefore, -, -⟩ := run.at_action
    have offCallB := (after_off takesOff runBefore).2
    have onCallB := (after_off (doctor := .a) takesOff run).1.2
    rw [offCallB] at onCallB
    cases onCallB
  · rcases List.mem_cons.1 isAfter with same | isAfter
    · cases same
    · -- the transaction of `a` is first: when that of `b` starts, `a` is off call
      obtain ⟨between, last, rfl⟩ := List.append_of_mem isAfter
      rw [show beforeA ++ .action ⟨⟨0, 1⟩, 0⟩ (.transaction (off .a)) (.returned true) storeA ::
          (between ++ .action ⟨⟨0, 2⟩, 0⟩ (.transaction (off .b)) (.returned true) storeB :: last) =
          (beforeA ++ .action ⟨⟨0, 1⟩, 0⟩ (.transaction (off .a)) (.returned true) storeA ::
            between) ++
            .action ⟨⟨0, 2⟩, 0⟩ (.transaction (off .b)) (.returned true) storeB :: last by simp] at run
      obtain ⟨_, _, _, runBefore, -, -⟩ := run.at_action
      have offCallA := (after_off takesOff runBefore).2
      have onCallA := (after_off (doctor := .b) takesOff run).1.1
      rw [offCallA] at onCallA
      cases onCallA

end atomic

/-! ## The condition of `Snapshot.produces_atomic` -/

/-- `goOff` decides to write `a` from what it reads of `b`, which it does not write. -/
theorem goOff_reads_more : ¬ (goOff .a).WritesWhatItReads := by
  intro writesWhatItReads
  have decided := writesWhatItReads both (<[Doctor.b := false]> both) {[Doctor.a := false]} true
    (by simp [goOff, both_onCall])
    (fun key written => by
      simp only [GMap.mem_iff, GMap.lookup_singleton_iff] at written
      cases key <;> simp [both] at written ⊢)
  simp [goOff, BothOnCall, both] at decided

theorem goOffSafely_writesWhatItReads (doctor : Doctor) :
    (goOffSafely doctor).WritesWhatItReads :=
  Transaction.writesWhatItReads_of_keys [.a, .b]
    (fun snapshot current same => by
      have onCall : BothOnCall current ↔ BothOnCall snapshot := by
        rw [BothOnCall, BothOnCall, same .a (by simp), same .b (by simp)]
      simp only [goOffSafely, onCall])
    (fun snapshot writes outcome decided key isRead => by
      unfold goOffSafely at decided
      split at decided <;> cases decided
      cases doctor <;> cases key <;> simp [GMap.mem_iff, Doctor.other])

/-- With `goOffSafely`, snapshot isolation does not let both requests succeed, however often a
transaction is tried again. -/
theorem no_skew_under_snapshot (retries : Nat) :
    ¬ (Snapshot.app (Choice := Unit) both fun request =>
      Snapshot.lower retries (procedure goOffSafely request)).Produces skew :=
  fun produced => skew_not_atomic goOffSafely_takesOff
    (Snapshot.produces_atomic both retries (procedure goOffSafely)
      (fun request => (procedure_actions request).mono fun _ ⟨doctor, eq⟩ =>
        eq ▸ goOffSafely_writesWhatItReads doctor)
      produced)

end Wandler.WriteSkew
