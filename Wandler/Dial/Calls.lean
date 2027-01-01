/-
The calls of a model and the record of the connections that the program opened, step by step.

`CallsAgree calls dialed open` is what `callsInv` (`Wandler/Dial/App.lean`) keeps true: each call is
what the network carried on the connection with its number, and `open` has for each call that is not
finished what was sent and received so far. There is one lemma for each step of the network, and one
for the end of a call, which is a step of the model only.
-/
module

public import Perennial.Std.GMap
public import Wandler.App.Calls

@[expose] public section

namespace Wandler

open Perennial

/-! ## The connections of a record -/

/-- The connections that the program opened, with their addresses, the first one first. -/
def opened (h : List DialEvent) : List (Conn × Bytes) :=
  h.filterMap fun
    | .dial c address => some (c, address)
    | _ => none

theorem exchanges_eq (h : List DialEvent) :
    exchanges h = (opened h).map fun c => ⟨c.2, Dial.sent c.1 h, Dial.received c.1 h⟩ := by
  unfold exchanges opened
  generalize h = whole
  suffices ∀ h : List DialEvent, (h.filterMap fun
      | .dial c address => some ⟨address, Dial.sent c whole, Dial.received c whole⟩
      | _ => none) = (h.filterMap fun
        | .dial c address => some (c, address)
        | _ => none).map fun c =>
      (⟨c.2, Dial.sent c.1 whole, Dial.received c.1 whole⟩ : Exchange) from this whole
  intro h
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp [ih]

theorem opened_append (h h' : List DialEvent) : opened (h ++ h') = opened h ++ opened h' :=
  List.filterMap_append

theorem Dial.sent_append (c : Conn) (h h' : List DialEvent) :
    Dial.sent c (h ++ h') = Dial.sent c h ++ Dial.sent c h' := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    cases e <;> simp only [List.cons_append, Dial.sent, ih]
    split <;> simp

theorem Dial.received_append (c : Conn) (h h' : List DialEvent) :
    Dial.received c (h ++ h') = Dial.received c h ++ Dial.received c h' := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    cases e <;> simp only [List.cons_append, Dial.received, ih]
    split <;> simp

theorem Dial.Fresh.sent {h : List DialEvent} {c : Conn} (fresh : Dial.Fresh h c) :
    Dial.sent c h = [] := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    have := fresh e (by simp)
    have ih := ih fun e he => fresh e (by simp [he])
    cases e <;> simp_all [Dial.sent, DialEvent.conn]

theorem Dial.Fresh.received {h : List DialEvent} {c : Conn} (fresh : Dial.Fresh h c) :
    Dial.received c h = [] := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    have := fresh e (by simp)
    have ih := ih fun e he => fresh e (by simp [he])
    cases e <;> simp_all [Dial.received, DialEvent.conn]

theorem Dial.Fresh.not_opened {h : List DialEvent} {c : Conn} (fresh : Dial.Fresh h c)
    {address : Bytes} : (c, address) ∉ opened h := by
  intro mem
  obtain ⟨e, he, h⟩ := List.mem_filterMap.1 mem
  cases e <;> cases h
  exact fresh _ he rfl

/-! ## Agreement -/

/-- How far the call `number` is. -/
structure CallProgress where
  number : Nat
  call : Call
  sent : Bytes
  received : Bytes

structure CallsAgree (calls : List Called) (dialed : List DialEvent)
    (unfinished : GMap Conn CallProgress) : Prop where
  carried : List.Forall₂ Exchange.Carries (exchanges dialed) calls
  once : ((opened dialed).map (·.1)).Nodup
  progress : ∀ c (p : CallProgress), unfinished.lookup c = some p →
    (opened dialed)[p.number]? = some (c, p.call.address) ∧
    calls[p.number]? = some ⟨p.call, .waiting⟩ ∧
    Dial.sent c dialed = p.sent ∧ Dial.received c dialed = p.received

theorem forall₂_iff {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} :
    List.Forall₂ R as bs ↔ as.length = bs.length ∧
      ∀ (n : Nat) (a : α) (b : β), as[n]? = some a → bs[n]? = some b → R a b := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => simp
    | cons b bs => exact ⟨fun h => (nomatch h), fun h => by simp at h⟩
  | cons a as ih =>
    cases bs with
    | nil => exact ⟨fun h => (nomatch h), fun h => by simp at h⟩
    | cons b bs =>
      rw [List.forall₂_cons, ih]
      constructor
      · rintro ⟨first, same, rest⟩
        refine ⟨by simp [same], fun n => ?_⟩
        cases n with
        | zero => simpa using first
        | succ n => simpa using rest n
      · rintro ⟨same, all⟩
        exact ⟨all 0 a b rfl rfl, by simpa using same, fun n a b ha hb =>
          all (n + 1) a b (by simpa using ha) (by simpa using hb)⟩

theorem forall₂_left {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) {a : α} (ha : a ∈ as) : ∃ b ∈ bs, R a b := by
  induction h with
  | nil => cases ha
  | cons here _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, here⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem forall₂_nth {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) {n : Nat} {b : β} (hb : bs[n]? = some b) :
    ∃ a, as[n]? = some a ∧ R a b := by
  obtain ⟨same, all⟩ := forall₂_iff.1 h
  have inside : n < as.length := by rw [same]; exact (List.getElem?_eq_some_iff.1 hb).1
  exact ⟨as[n], List.getElem?_eq_getElem inside, all n _ b (List.getElem?_eq_getElem inside) hb⟩

theorem nodup_index {α : Type} {l : List α} (nodup : l.Nodup) {i j : Nat} {a : α}
    (hi : l[i]? = some a) (hj : l[j]? = some a) : i = j := by
  exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 hi).1 nodup).1 (hi.trans hj.symm)

namespace CallsAgree
variable {calls : List Called} {dialed : List DialEvent} {unfinished : GMap Conn CallProgress}

theorem start : CallsAgree [] [] ∅ where
  carried := .nil
  once := .nil
  progress _ _ h := nomatch h

/-- The `n`-th connection carries the `n`-th call. -/
theorem nth (agree : CallsAgree calls dialed unfinished) {n : Nat} {c : Conn × Bytes}
    {called : Called} (hc : (opened dialed)[n]? = some c) (hcalled : calls[n]? = some called) :
    Exchange.Carries ⟨c.2, Dial.sent c.1 dialed, Dial.received c.1 dialed⟩ called :=
  (forall₂_iff.1 agree.carried).2 n _ _ (by rw [exchanges_eq, List.getElem?_map, hc]; rfl) hcalled

theorem length (agree : CallsAgree calls dialed unfinished) :
    (opened dialed).length = calls.length := by
  have := (forall₂_iff.1 agree.carried).1
  rwa [exchanges_eq, List.length_map] at this

/-- The program opens the connection `c` for `call`. -/
theorem dial (agree : CallsAgree calls dialed unfinished) {c : Conn} (fresh : Dial.Fresh dialed c)
    (call : Call) :
    unfinished.lookup c = none ∧
    CallsAgree (calls ++ [⟨call, .waiting⟩]) (dialed ++ [.dial c call.address])
      (unfinished.insert c ⟨calls.length, call, [], []⟩) := by
  have unknown : unfinished.lookup c = none := by
    cases h : unfinished.lookup c with
    | none => rfl
    | some p => exact absurd (List.mem_of_getElem? (agree.progress c p h).1) fresh.not_opened
  have hopened : opened (dialed ++ [.dial c call.address]) = opened dialed ++ [(c, call.address)] :=
    opened_append _ _
  have hsent : ∀ c', Dial.sent c' (dialed ++ [.dial c call.address]) = Dial.sent c' dialed :=
    fun c' => by rw [Dial.sent_append]; simp [Dial.sent]
  have hreceived : ∀ c', Dial.received c' (dialed ++ [.dial c call.address]) =
      Dial.received c' dialed := fun c' => by rw [Dial.received_append]; simp [Dial.received]
  refine ⟨unknown, ?_, ?_, ?_⟩
  · rw [exchanges_eq, hopened, forall₂_iff]
    simp only [hsent, hreceived]
    refine ⟨by simp [agree.length], fun n a b ha hb => ?_⟩
    rw [List.getElem?_map] at ha
    by_cases early : n < calls.length
    · rw [List.getElem?_append_left (by rw [agree.length]; exact early)] at ha
      rw [List.getElem?_append_left early] at hb
      obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.1 ha
      exact agree.nth hc' hb
    · rw [List.getElem?_append_right (by rw [agree.length]; omega)] at ha
      rw [List.getElem?_append_right (by omega)] at hb
      have last : n = calls.length := by
        have := (List.getElem?_eq_some_iff.1 hb).1
        simp at this; omega
      subst last
      simp only [agree.length, Nat.sub_self, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq] at ha hb
      subst ha hb
      exact ⟨rfl, by rw [fresh.sent]; exact List.nil_prefix, fun _ h => nomatch h⟩
  · rw [hopened, List.map_append, List.nodup_append]
    refine ⟨agree.once, by simp, ?_⟩
    intro a ha b hb
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    rintro rfl
    exact fresh.not_opened hc'
  · intro c' p hp
    have hins : (unfinished.insert c ⟨calls.length, call, [], []⟩).lookup c' =
        if c = c' then some ⟨calls.length, call, [], []⟩ else unfinished.lookup c' :=
      GMap.lookup_insert_eq_iff unfinished c c' _
    rw [hins] at hp
    rw [hopened, hsent, hreceived]
    split at hp
    · next same =>
      subst same
      cases hp
      refine ⟨?_, ?_, fresh.sent, fresh.received⟩
      · rw [← agree.length]; simp
      · simp
    · obtain ⟨h1, h2, h3⟩ := agree.progress c' p hp
      exact ⟨by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1]; exact h1,
        by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1]; exact h2, h3⟩

/-- Something is sent or received on `c`, for the call that `c` is for. -/
theorem change (agree : CallsAgree calls dialed unfinished) {c : Conn} {p : CallProgress}
    (here : unfinished.lookup c = some p) (e : DialEvent) (isHere : e.conn = c)
    (notDial : opened [e] = []) (sent received : Bytes)
    (hsent : Dial.sent c (dialed ++ [e]) = sent)
    (hreceived : Dial.received c (dialed ++ [e]) = received)
    (message : sent <+: p.call.message) :
    CallsAgree calls (dialed ++ [e])
      (unfinished.insert c ⟨p.number, p.call, sent, received⟩) := by
  obtain ⟨h1, h2, -, -⟩ := agree.progress c p here
  have hopened : opened (dialed ++ [e]) = opened dialed := by
    rw [opened_append, notDial, List.append_nil]
  have others : ∀ c', c ≠ c' → Dial.sent c' (dialed ++ [e]) = Dial.sent c' dialed ∧
      Dial.received c' (dialed ++ [e]) = Dial.received c' dialed := fun c' other => by
    rw [Dial.sent_append, Dial.received_append]
    subst isHere
    cases e <;> simp_all [Dial.sent, Dial.received, DialEvent.conn]
  have number : ∀ {n : Nat} {address : Bytes}, (opened dialed)[n]? = some (c, address) →
      n = p.number := fun {n address} h =>
    nodup_index agree.once (a := c) (by rw [List.getElem?_map, h]; rfl)
      (by rw [List.getElem?_map, h1]; rfl)
  refine ⟨?_, by rw [hopened]; exact agree.once, ?_⟩
  · rw [exchanges_eq, hopened, forall₂_iff]
    refine ⟨by simp [agree.length], fun n a b ha hb => ?_⟩
    rw [List.getElem?_map] at ha
    obtain ⟨⟨c', address⟩, hc', rfl⟩ := Option.map_eq_some_iff.1 ha
    by_cases same : c = c'
    · subst same
      obtain rfl := number hc'
      rw [h1] at hc'
      rw [h2] at hb
      cases hc'; cases hb
      exact ⟨rfl, by rw [hsent]; exact message, fun _ h => nomatch h⟩
    · simp only [(others c' same).1, (others c' same).2]
      exact agree.nth hc' hb
  · intro c' p' hp
    have hins : (unfinished.insert c ⟨p.number, p.call, sent, received⟩).lookup c' =
        if c = c' then some ⟨p.number, p.call, sent, received⟩ else unfinished.lookup c' :=
      GMap.lookup_insert_eq_iff unfinished c c' _
    rw [hins] at hp
    rw [hopened]
    split at hp
    · next same =>
      subst same
      cases hp
      exact ⟨h1, h2, hsent, hreceived⟩
    · next other =>
      rw [(others c' other).1, (others c' other).2]
      exact agree.progress c' p' hp

theorem send (agree : CallsAgree calls dialed unfinished) {c : Conn} {p : CallProgress}
    (here : unfinished.lookup c = some p) (data : Bytes)
    (message : p.sent ++ data <+: p.call.message) :
    CallsAgree calls (dialed ++ [.send c data])
      (unfinished.insert c ⟨p.number, p.call, p.sent ++ data, p.received⟩) := by
  obtain ⟨-, -, h3, h4⟩ := agree.progress c p here
  exact agree.change here _ rfl rfl _ _ (by rw [Dial.sent_append, h3]; simp [Dial.sent])
    (by rw [Dial.received_append, h4]; simp [Dial.received]) message

theorem recv (agree : CallsAgree calls dialed unfinished) {c : Conn} {p : CallProgress}
    (here : unfinished.lookup c = some p) (data : Bytes) (message : p.sent <+: p.call.message) :
    CallsAgree calls (dialed ++ [.recv c data])
      (unfinished.insert c ⟨p.number, p.call, p.sent, p.received ++ data⟩) := by
  obtain ⟨-, -, h3, h4⟩ := agree.progress c p here
  exact agree.change here _ rfl rfl _ _ (by rw [Dial.sent_append, h3]; simp [Dial.sent])
    (by rw [Dial.received_append, h4]; simp [Dial.received]) message

theorem close (agree : CallsAgree calls dialed unfinished) (c : Conn) :
    CallsAgree calls (dialed ++ [.close c]) unfinished := by
  have hopened : opened (dialed ++ [.close c]) = opened dialed := by
    rw [opened_append]; exact List.append_nil _
  have hsent : ∀ c', Dial.sent c' (dialed ++ [.close c]) = Dial.sent c' dialed :=
    fun c' => by rw [Dial.sent_append]; simp [Dial.sent]
  have hreceived : ∀ c', Dial.received c' (dialed ++ [.close c]) = Dial.received c' dialed :=
    fun c' => by rw [Dial.received_append]; simp [Dial.received]
  refine ⟨?_, by rw [hopened]; exact agree.once, fun c' p hp => ?_⟩
  · have := agree.carried
    rw [exchanges_eq] at this ⊢
    simp only [hopened, hsent, hreceived]
    exact this
  · rw [hopened, hsent, hreceived]
    exact agree.progress c' p hp

/-- What was sent for a call is a part of its message. -/
theorem sent_prefix (agree : CallsAgree calls dialed unfinished) {c : Conn} {p : CallProgress}
    (here : unfinished.lookup c = some p) : p.sent <+: p.call.message := by
  obtain ⟨h1, h2, h3, -⟩ := agree.progress c p here
  rw [← h3]
  exact (agree.nth h1 h2).message

/-- The call on `c` ends. If it has an answer, that is what was received, after the whole message was
sent. -/
theorem finish (agree : CallsAgree calls dialed unfinished) {c : Conn} {p : CallProgress}
    (here : unfinished.lookup c = some p) (status : CallStatus)
    (answer : ∀ answer : Bytes, status = .answered answer →
      p.sent = p.call.message ∧ p.received = answer) :
    CallsAgree (calls.set p.number ⟨p.call, status⟩) dialed (unfinished.delete c) := by
  obtain ⟨h1, h2, h3, h4⟩ := agree.progress c p here
  refine ⟨?_, agree.once, fun c' p' hp => ?_⟩
  · rw [exchanges_eq, forall₂_iff]
    refine ⟨by simp [agree.length], fun n a b ha hb => ?_⟩
    rw [List.getElem?_map] at ha
    obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.1 ha
    by_cases same : p.number = n
    · subst same
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 h2).1] at hb
      rw [h1] at hc'
      cases hc'; cases hb
      have carries := agree.nth h1 h2
      exact ⟨carries.address, carries.message, fun a ha => by
        rw [h3, h4]; exact answer a ha⟩
    · rw [List.getElem?_set_ne same] at hb
      exact agree.nth hc' hb
  · have hdel : (unfinished.delete c).lookup c' =
        if c = c' then none else unfinished.lookup c' := GMap.lookup_delete_iff unfinished c c'
    rw [hdel] at hp
    split at hp
    · cases hp
    · next other =>
      obtain ⟨g1, g2, g3⟩ := agree.progress c' p' hp
      refine ⟨g1, ?_, g3⟩
      rw [List.getElem?_set_ne fun same => ?_]
      · exact g2
      · rw [← same, h1] at g1
        exact other (Prod.mk.inj (Option.some.inj g1)).1

end CallsAgree

end Wandler
