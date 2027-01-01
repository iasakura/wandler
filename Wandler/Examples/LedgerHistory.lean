/-
What clients of the ledger can rely on, for the model (`Wandler/Examples/Ledger.lean`).

The first section has the words in which the theorems speak of requests and answers. The theorems are
about every history that the model produces (`Serves`). That the histories of the program are among them
is in `Wandler/Examples/LedgerNodes.lean`, and `Wandler/Examples/LedgerGuarantees.lean` puts the two
together and says what each theorem means.

The proofs go from an answer to the state in which its request acted (`Wandler/App/Moments.lean`), and use
the facts about states of `Wandler/Examples/LedgerFacts.lean`. The states of one run are beginnings of each
other, because a transfer that was done stays in the list.
-/
module

public import Wandler.App.Moments
public import Wandler.Examples.LedgerFacts

@[expose] public section

noncomputable section

namespace Wandler.Ledger

/-! ## Words for what clients see -/

/-- Clients see `history` in one run of the ledger, in which no transfer was done at first. -/
def Serves (accounts : Accounts) (history : List Event) : Prop :=
  Wf history ∧ (app accounts).ProducesOnWire history

/-- `PUT /transfers/ID` with a body that describes the transfer: see `transferOf?`. -/
def IsTransfer (request : Request) (transfer : Transfer) : Prop :=
  request.method = ascii "PUT" ∧
    request.pathSegments = some [ascii "transfers", transfer.id] ∧
    transferOf? transfer.id request = some transfer

/-- `GET /accounts/NAME` -/
def IsBalance (request : Request) (name : AccountName) : Prop :=
  request.method = ascii "GET" ∧ request.pathSegments = some [ascii "accounts", name] ∧ name ≠ []

/-- `GET /accounts/NAME/entries?after=N&limit=M`. What it asks for is `pageOf request`. -/
def IsEntries (request : Request) (name : AccountName) : Prop :=
  request.method = ascii "GET" ∧
    request.pathSegments = some [ascii "accounts", name, ascii "entries"] ∧ name ≠ []

/-- `GET /total` -/
def IsTotal (request : Request) : Prop :=
  request.method = ascii "GET" ∧ request.pathSegments = some [ascii "total"]

/-- The answer to the request `requestId`, which is `request`, has the status 200. -/
structure Succeeded (history : List Event) (requestId : ReqId) (request : Request)
    (response : Response) : Prop where
  arrived : .req requestId request ∈ history
  answered : .resp requestId response ∈ history
  ok : response.status = 200

/-- The body of the response is a JSON text, by RFC 8259, and `json` is what it says. -/
def Says (response : Response) (json : Json) : Prop :=
  Json.IsText Json.maxDepth response.body json

/-- A client was told that `transfer` is done: the answer to the `PUT` with the number `putId` is
200. -/
def ToldDone (history : List Event) (putId : ReqId) (transfer : Transfer) : Prop :=
  ∃ (put : Request) (response : Response),
    Succeeded history putId put response ∧ IsTransfer put transfer

/-- A client got a page of the entries of the account `name`, as the answer to the request `requestId`:
the entries `listed`, and `has` as the balance. -/
def GotPage (history : List Event) (name : AccountName) (requestId : ReqId) (page : Page)
    (has : Int) (listed : List Entry) : Prop :=
  ∃ (request : Request) (response : Response),
    Succeeded history requestId request response ∧ IsEntries request name ∧
      pageOf request = some page ∧ Says response (entriesJson has listed)

/-- A client got all entries of the account `name` after the entry `after`, page by page. The first page
is the answer to the request `firstId`. Each other page begins after the last entry of the page before,
and the client asked for it when it had that page. The last page has fewer entries than it may have, and
says that the balance is `has`. `listed` are the entries of all these pages together. -/
inductive GotAll (history : List Event) (name : AccountName) :
    (firstId : ReqId) → (after : Nat) → (has : Int) → (listed : List Entry) → Prop
  | last {firstId : ReqId} {after limit : Nat} {has : Int} {listed : List Entry} :
      GotPage history name firstId ⟨after, limit⟩ has listed → listed.length < limit →
      GotAll history name firstId after has listed
  | next {firstId nextId : ReqId} {after limit : Nat} {before has : Int} {listed rest : List Entry}
      {last : Entry} :
      GotPage history name firstId ⟨after, limit⟩ before (listed ++ [last]) →
      ArrivesAfter history nextId firstId →
      GotAll history name nextId last.number has rest →
      GotAll history name firstId after has (listed ++ [last] ++ rest)

/-- All the money: the sum of what the accounts have at first. -/
def allMoney (accounts : Accounts) : Int := (accounts.map fun account => (account.2 : Int)).sum

/-! ## JSON -/

theorem IsName.utf8 {name : Bytes} (isName : IsName name) : Rfc3629.IsUtf8 name := by
  refine Rfc3629.isUtf8_of_ascii (List.all_eq_true.2 fun byte mem => ?_)
  have small : ∀ byte : Byte, Byte.isAlpha byte ∨ Byte.isDigit byte ∨ byte ∈ ascii "-_" →
      byte.toNat < 0x80 := by decide +kernel
  exact decide_eq_true (small byte (isName.2.2 byte mem))

theorem Transfer.toJson_wellFormed {transfer : Transfer} (valid : transfer.Valid) (depth : Nat) :
    transfer.toJson.WellFormed (depth + 1) := by
  refine .object ?_ ?_ (show [ascii "id", ascii "from", ascii "to", ascii "amount"].Nodup by decide)
  · intro member mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact .string valid.id.utf8
    · exact .string valid.source.utf8
    · exact .string valid.target.utf8
    · exact Json.int_wellFormed _ _
  · intro member mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> exact Rfc3629.isUtf8_of_ascii (by dsimp only; decide)

theorem balanceJson_wellFormed (has : Int) (depth : Nat) :
    (balanceJson has).WellFormed (depth + 1) := by
  refine .object ?_ ?_ (show [ascii "balance"].Nodup by decide) <;>
    intro member mem <;> cases List.mem_singleton.1 mem
  · exact Json.int_wellFormed _ _
  · exact Rfc3629.isUtf8_of_ascii (by dsimp only; decide)

theorem totalJson_wellFormed (sum : Int) (depth : Nat) : (totalJson sum).WellFormed (depth + 1) := by
  refine .object ?_ ?_ (show [ascii "total"].Nodup by decide) <;>
    intro member mem <;> cases List.mem_singleton.1 mem
  · exact Json.int_wellFormed _ _
  · exact Rfc3629.isUtf8_of_ascii (by dsimp only; decide)

theorem entriesJson_wellFormed (has : Int) {listed : List Entry}
    (valid : ∀ entry ∈ listed, entry.transfer.Valid) (depth : Nat) :
    (entriesJson has listed).WellFormed (depth + 4) := by
  refine .object ?_ ?_ (show [ascii "balance", ascii "entries"].Nodup by decide)
  · intro member mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact Json.int_wellFormed _ _
    refine .array fun element isElement => ?_
    obtain ⟨entry, isListed, rfl⟩ := List.mem_map.1 isElement
    refine .object ?_ ?_ (show [ascii "number", ascii "transfer"].Nodup by decide)
    · intro member mem'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem'
      rcases mem' with rfl | rfl
      · exact Json.int_wellFormed _ _
      · exact Transfer.toJson_wellFormed (valid entry isListed) _
    · intro member mem'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem'
      rcases mem' with rfl | rfl <;> exact Rfc3629.isUtf8_of_ascii (by dsimp only; decide)
  · intro member mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact Rfc3629.isUtf8_of_ascii (by dsimp only; decide)

theorem int_injective {n m : Int} (same : Json.int n = Json.int m) : n = m :=
  Option.some.inj ((Json.int?_int n).symm.trans ((congrArg Json.int? same).trans (Json.int?_int m)))

theorem Transfer.toJson_injective {transfer other : Transfer}
    (same : transfer.toJson = other.toJson) : transfer = other := by
  simp only [Transfer.toJson, Json.object.injEq, List.cons.injEq, Prod.mk.injEq, Json.string.injEq,
    true_and, and_true] at same
  obtain ⟨id, source, target, amount⟩ := same
  cases transfer; cases other
  cases id; cases source; cases target; cases Int.ofNat.inj (int_injective amount); rfl

theorem entriesJson_injective {has has' : Int} {listed listed' : List Entry}
    (same : entriesJson has listed = entriesJson has' listed') : has = has' ∧ listed = listed' := by
  simp only [entriesJson, Json.object.injEq, List.cons.injEq, Prod.mk.injEq, Json.array.injEq,
    true_and, and_true] at same
  refine ⟨int_injective same.1, (List.map_inj_right fun entry other same => ?_).1 same.2⟩
  simp only [Entry.toJson, Json.object.injEq, List.cons.injEq, Prod.mk.injEq, true_and,
    and_true] at same
  cases entry; cases other
  cases Int.ofNat.inj (int_injective same.1); cases Transfer.toJson_injective same.2; rfl

/-- What a client reads in an answer with a JSON value is this value. -/
theorem says_json {status : Nat} {value : Json} {response : Response} {depth : Nat}
    (body : response.body = (Response.json status value).body) (wellFormed : value.WellFormed depth)
    (fits : depth = Json.maxDepth) : Says response value := by
  subst fits; unfold Says; rw [body]; exact Response.json_read wellFormed

/-! ## What a request does -/

section requests
variable {request : Request} {name : AccountName} {transfer : Transfer}

theorem routes_unambiguous : Unambiguous routes := by
  simp only [Unambiguous, routes, List.pairwise_cons]
  simp [ascii]; decide

/-- A transfer that a request describes is as it has to be. -/
theorem valid_of_transferOf {id : TransferId} (h : transferOf? id request = some transfer) :
    transfer.Valid ∧ transfer.id = id ∧ transfer.amount < 2 ^ 63 := by
  unfold transferOf? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, source, -, target, -, amount, isAmount, h⟩ := h
  split at h
  · next valid =>
    cases h
    obtain ⟨isId, isSource, isTarget, two, positive⟩ := valid
    have small := (Option.filter_eq_some_iff.1 isAmount).2
    refine ⟨⟨isId, isSource, isTarget, two, show 1 ≤ amount.toNat by omega⟩, rfl, ?_⟩
    simp only [decide_eq_true_eq] at small
    show amount.toNat < 2 ^ 63
    omega
  · cases h

theorem procedure_transfer (isTransfer : IsTransfer request transfer) :
    routedProcedure routes request = act (.transfer transfer) := by
  obtain ⟨method, path, described⟩ := isTransfer
  have nonempty : transfer.id ≠ [] := fun empty => by
    have := (valid_of_transferOf described).1.id.1
    rw [empty] at this; cases this
  refine (routedProcedure_only (route := routes[0]'(by simp [routes])) routes_unambiguous path
    (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, nonempty]
  · simp [routes, Route.matches, method, ascii]
  · have value : segmentOf (Pattern.values [.constant (ascii "transfers"), .named (ascii "id")]
        [ascii "transfers", transfer.id]) (ascii "id") = transfer.id := by
      simp [Pattern.values, segmentOf, Param.values]
    show (match transferOf? (segmentOf (Pattern.values [.constant (ascii "transfers"),
        .named (ascii "id")] [ascii "transfers", transfer.id]) (ascii "id")) request with
      | some transfer => act (.transfer transfer)
      | none => .respond badTransfer) = _
    rw [value, described]

theorem procedure_balance (isBalance : IsBalance request name) :
    routedProcedure routes request = act (.balance name) := by
  obtain ⟨method, path, nonempty⟩ := isBalance
  refine (routedProcedure_only (route := routes[1]'(by simp [routes])) routes_unambiguous path
    (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, nonempty]
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, ascii]
  · simp [routes, Pattern.values, segmentOf, Param.values]

theorem procedure_entries (isEntries : IsEntries request name) :
    routedProcedure routes request = match pageOf request with
      | some page => act (.entries name page)
      | none => .respond badPage := by
  obtain ⟨method, path, nonempty⟩ := isEntries
  refine (routedProcedure_only (route := routes[2]'(by simp [routes])) routes_unambiguous path
    (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, nonempty]
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, ascii]
  · simp only [routes, List.getElem_cons_succ, List.getElem_cons_zero, Pattern.values, segmentOf,
      Param.values]
    cases pageOf request <;> simp

theorem procedure_total (isTotal : IsTotal request) :
    routedProcedure routes request = act .total := by
  obtain ⟨method, path⟩ := isTotal
  refine (routedProcedure_only (route := routes[3]'(by simp [routes])) routes_unambiguous path
    (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method]
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, ascii]
  · rfl

/-- Only a `PUT` of a transfer does it. -/
def Allowed (request : Request) : Action → Prop
  | .transfer transfer => IsTransfer request transfer
  | _ => True

theorem procedure_allowed (request : Request) :
    (routedProcedure routes request).AllActions (Allowed request) := by
  have once {action : Action} (allowed : Allowed request action) :
      (act action).AllActions (Allowed request) := ⟨allowed, fun _ => trivial⟩
  rcases routedProcedure_cases routes request with
    ⟨route, mem, values, ⟨method, segments, path, isMatch, rfl⟩, does⟩ | ⟨response, -, does⟩
  · rw [does]
    simp only [routes, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨id, rfl, -, value⟩ := Pattern.matches_constant_named isMatch
      dsimp only; rw [value]
      split
      · next described =>
        cases (valid_of_transferOf described).2.1
        exact once ⟨method, path, described⟩
      · trivial
    · exact once trivial
    · dsimp only
      split
      · exact once trivial
      · trivial
    · exact once trivial
    · exact once trivial
  · rw [does]; trivial

end requests

/-! ## Runs -/

section runs
variable {accounts : Accounts} {trace : List (TraceItem (app accounts))} {history : List Event}

theorem step_prefix {done after : Done} {action : Action} {result : Result}
    (step : Step accounts done action result after) : done <+: after := by
  cases step with
  | transfer => exact List.prefix_append _ _
  | _ => exact List.prefix_rfl

/-- What holds of the state of a run: it is sound, and clients have asked for the transfers in it. -/
theorem of_run (apart : accounts.Apart) {done : Done} {pending : (app accounts).Pending}
    (run : (app accounts).Run trace done pending) :
    Sound accounts done ∧ ∀ transfer ∈ done, ∃ (putId : ReqId) (put : Request),
      .req putId put ∈ httpEvents trace ∧ IsTransfer put transfer := by
  induction trace using snocInduction generalizing done pending with
  | nil =>
    generalize hU : ([] : List (TraceItem (app accounts))) = U at run
    cases run with
    | start => exact ⟨.start apart, nofun⟩
    | _ => simp at hU
  | snoc trace last ih =>
    obtain ⟨before, _, runBefore, moves⟩ := run.snoc
    obtain ⟨sound, asked⟩ := ih runBefore
    have asked : ∀ transfer ∈ before, ∃ (putId : ReqId) (put : Request),
        .req putId put ∈ httpEvents (trace ++ [last]) ∧ IsTransfer put transfer := by
      intro transfer mem
      obtain ⟨putId, put, arrived, isTransfer⟩ := asked transfer mem
      exact ⟨putId, put, by rw [httpEvents_append]; exact List.mem_append_left _ arrived, isTransfer⟩
    cases last with
    | http _ => cases moves; exact ⟨sound, asked⟩
    | environment _ _ => exact moves.2.2.elim
    | action requestId action result _ =>
      obtain ⟨rfl, step⟩ := moves
      have allowed := App.Run.action_allowed procedure_allowed run (requestId := requestId)
        (List.mem_append_right _ (List.mem_singleton.2 rfl))
      cases step with
      | transfer new source target enough =>
        obtain ⟨put, arrived, isTransfer⟩ := allowed
        refine ⟨sound.transfer apart (valid_of_transferOf isTransfer.2.2).1 new source target enough,
          fun transfer mem => ?_⟩
        rcases List.mem_append.1 mem with mem | mem
        · exact asked transfer mem
        · cases List.mem_singleton.1 mem; exact ⟨requestId, put, arrived, isTransfer⟩
      | _ => exact ⟨sound, asked⟩

theorem not_head {method : Bytes} {request : Request} (same : request.method = method)
    (other : method ≠ ascii "HEAD") : request.method ≠ ascii "HEAD" := same ▸ other

/-- What a request with the answer 200 has done: its action, with this result, after the transfers
`done`. -/
theorem acted (apart : accounts.Apart) (explains : (app accounts).Explains trace history)
    {requestId : ReqId} {request : Request} {response : Response} {action : Action}
    (does : routedProcedure routes request = act action)
    (notHead : request.method ≠ ascii "HEAD")
    (succeeded : Succeeded history requestId request response) :
    ∃ (result : Result) (done after : Done),
      .action requestId action result done ∈ trace ∧ Step accounts done action result after ∧
      Sound accounts done ∧
      (∀ transfer ∈ done, ∃ (putId : ReqId) (put : Request),
        .req putId put ∈ history ∧ IsTransfer put transfer) ∧
      result.response.status = 200 ∧ response.body = result.response.body := by
  obtain ⟨result, done, here, status, body⟩ :=
    explains.acted (respond := Result.response) does succeeded.arrived notHead succeeded.answered
  obtain ⟨past, pending, after, run, step, inHistory⟩ := explains.at_action here
  obtain ⟨sound, asked⟩ := of_run apart run
  refine ⟨result, done, after, here, step, sound, fun transfer mem => ?_,
    status.symm.trans succeeded.ok, body⟩
  obtain ⟨putId, put, arrived, isTransfer⟩ := asked transfer mem
  exact ⟨putId, put, inHistory _ _ arrived, isTransfer⟩

/-- A request that arrives after the answer to another sees at least the transfers that the other has
left. -/
theorem in_order (explains : (app accounts).Explains trace history) {laterId firstId : ReqId}
    (after : ArrivesAfter history laterId firstId) {firstAction laterAction : Action}
    {firstResult laterResult : Result} {firstDone laterDone : Done}
    (first : .action firstId firstAction firstResult firstDone ∈ trace)
    (later : .action laterId laterAction laterResult laterDone ∈ trace) :
    ∃ left : Done, Step accounts firstDone firstAction firstResult left ∧ left <+: laterDone :=
  explains.in_order (A := app accounts) (follows := fun done later : Done => done <+: later)
    (fun _ => List.prefix_rfl) (fun _ _ _ => List.IsPrefix.trans) (fun _ _ _ _ => step_prefix) after
    first later

/-- All states of a run are beginnings of the last one. -/
theorem before_last (explains : (app accounts).Explains trace history) (apart : accounts.Apart) :
    ∃ last : Done, Sound accounts last ∧
      ∀ {requestId : ReqId} {action : Action} {result : Result} {done : Done},
        .action requestId action result done ∈ trace →
        ∃ left : Done, Step accounts done action result left ∧ left <+: last := by
  obtain ⟨last, pending, run⟩ := explains.run
  exact ⟨last, (of_run apart run).1, fun here =>
    run.action_follows (A := app accounts) (follows := fun done later : Done => done <+: later)
      (fun _ => List.prefix_rfl) (fun _ _ _ => List.IsPrefix.trans) (fun _ _ _ _ => step_prefix)
      (fun _ _ change => change.elim) here⟩

/-- After a transfer with the result `done`, it is in the list. -/
theorem mem_of_done {transfer told : Transfer} {done left : Done}
    (step : Step accounts done (.transfer transfer) (.done told) left) : transfer ∈ left := by
  cases step with
  | transfer => exact List.mem_append_right _ (List.mem_singleton.2 rfl)
  | transferAgain mem => exact mem

/-- Behind a transfer that a client was told is done. -/
theorem acted_transfer (apart : accounts.Apart) (explains : (app accounts).Explains trace history)
    {putId : ReqId} {transfer : Transfer} (told : ToldDone history putId transfer) :
    ∃ done : Done, .action putId (.transfer transfer) (.done transfer) done ∈ trace := by
  obtain ⟨put, response, succeeded, isTransfer⟩ := told
  obtain ⟨result, done, after, here, step, -, -, status, -⟩ := acted apart explains
    (procedure_transfer isTransfer) (not_head isTransfer.1 (by decide)) succeeded
  cases step with
  | transfer => exact ⟨done, here⟩
  | transferAgain => exact ⟨done, here⟩
  | _ => cases status

/-- Behind a page: the balance and the entries after the transfers `done`. -/
theorem acted_page (apart : accounts.Apart) (explains : (app accounts).Explains trace history)
    {name : AccountName} {requestId : ReqId} {page : Page} {has : Int} {listed : List Entry}
    (got : GotPage history name requestId page has listed) :
    ∃ done : Done, .action requestId (.entries name page) (.entries has listed) done ∈ trace ∧
      Sound accounts done ∧ balance accounts done name = some has ∧
      listed = ((entries done name).drop page.after).take page.limit ∧
      ∀ transfer ∈ done, ∃ (putId : ReqId) (put : Request),
        .req putId put ∈ history ∧ IsTransfer put transfer := by
  obtain ⟨request, response, succeeded, isEntries, isPage, says⟩ := got
  have does := procedure_entries isEntries
  rw [isPage] at does
  obtain ⟨result, done, after, here, step, sound, asked, status, body⟩ := acted apart explains does
    (not_head isEntries.1 (by decide)) succeeded
  cases step with
  | entries found =>
    have valid : ∀ entry ∈ page.of (entries done name), entry.transfer.Valid := fun entry mem =>
      sound.valid _ (mem_entries (List.mem_filter.1 (List.mem_of_mem_take mem)).1).1
    have same := says.unique (says_json body (entriesJson_wellFormed _ valid 124) rfl)
    obtain ⟨rfl, rfl⟩ := entriesJson_injective same
    exact ⟨done, here, sound, found, page_of_entries page done name, asked⟩
  | _ => cases status

/-- Who got all entries got those of one moment, the one of the last page, which is not before that of the
first one. -/
theorem acted_all (apart : accounts.Apart) (explains : (app accounts).Explains trace history)
    {name : AccountName} {firstId : ReqId} {after : Nat} {has : Int} {listed : List Entry}
    (got : GotAll history name firstId after has listed) :
    ∃ (page : Page) (hadThen : Int) (shown : List Entry) (done last : Done),
      .action firstId (.entries name page) (.entries hadThen shown) done ∈ trace ∧ done <+: last ∧
      Sound accounts last ∧ balance accounts last name = some has ∧
      listed = (entries last name).drop after ∧
      ∀ transfer ∈ last, ∃ (putId : ReqId) (put : Request),
        .req putId put ∈ history ∧ IsTransfer put transfer := by
  induction got with
  | @last firstId after limit has listed got short =>
    obtain ⟨done, here, sound, found, rfl, asked⟩ := acted_page apart explains got
    refine ⟨_, _, _, done, done, here, List.prefix_rfl, sound, found, ?_, asked⟩
    refine List.take_of_length_le ?_
    rw [List.length_take] at short
    dsimp only at short ⊢
    omega
  | @next firstId nextId after limit before has listed rest lastEntry got isNext _ ih =>
    obtain ⟨done, here, -, -, page, -⟩ := acted_page apart explains got
    obtain ⟨_, _, _, nextDone, last, nextHere, sofar, sound, found, rfl, asked⟩ := ih
    obtain ⟨left, step, sofar'⟩ := in_order explains isNext here nextHere
    have sofar := (step_prefix step).trans (sofar'.trans sofar)
    refine ⟨_, _, _, done, last, here, sofar, sound, found, ?_, asked⟩
    obtain ⟨more, same⟩ := entries_prefix sofar name
    dsimp only at page
    -- the page has the entries `after + 1` to `after + (listed.length + 1)`
    have lengths := congrArg List.length page
    rw [List.length_take, List.length_append, List.length_singleton, List.length_drop] at lengths
    have exact : listed ++ [lastEntry] =
        ((entries done name).drop after).take (listed.length + 1) := by
      rw [page]
      refine List.take_eq_take_iff.2 ?_
      rw [List.length_drop]; omega
    have number : lastEntry.number = after + listed.length + 1 := by
      have at_last : (listed ++ [lastEntry])[listed.length]? = some lastEntry := by simp
      rw [exact, List.getElem?_take_of_lt (by omega), List.getElem?_drop, getElem?_entries] at at_last
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 at_last
      rfl
    rw [number, exact, ← same, List.drop_append_of_le_length (i := after) (by omega),
      show after + listed.length + 1 = after + (listed.length + 1) by omega, ← List.drop_drop,
      List.drop_append_of_le_length (i := after) (by omega),
      List.drop_append_of_le_length (i := listed.length + 1) (by rw [List.length_drop]; omega),
      ← List.append_assoc, List.take_append_drop]

end runs

/-! ## Histories -/

section histories
variable {accounts : Accounts} {history : List Event} {requestId putId firstId otherId : ReqId}
  {request : Request} {response : Response} {name : AccountName} {transfer other : Transfer}
  {after : Nat} {has : Int} {listed : List Entry}

theorem total_stays (apart : accounts.Apart) (serves : Serves accounts history)
    (succeeded : Succeeded history requestId request response) (isTotal : IsTotal request) :
    Says response (totalJson (allMoney accounts)) := by
  obtain ⟨trace, explains⟩ := serves.2.explained serves.1
  obtain ⟨result, done, left, -, step, sound, -, status, body⟩ := acted apart explains
    (procedure_total isTotal) (not_head isTotal.1 (by decide)) succeeded
  cases step with
  | total =>
    rw [sound.total] at body
    exact says_json body (totalJson_wellFormed _ 127) rfl
  | _ => cases status

theorem balance_not_negative (apart : accounts.Apart) (serves : Serves accounts history)
    (succeeded : Succeeded history requestId request response) (isBalance : IsBalance request name) :
    ∃ has : Int, Says response (balanceJson has) ∧ 0 ≤ has ∧ has ≤ allMoney accounts := by
  obtain ⟨trace, explains⟩ := serves.2.explained serves.1
  obtain ⟨result, done, left, -, step, sound, -, status, body⟩ := acted apart explains
    (procedure_balance isBalance) (not_head isBalance.1 (by decide)) succeeded
  cases step with
  | balance found =>
    exact ⟨_, says_json body (balanceJson_wellFormed _ 127) rfl, sound.nonneg _ _ found,
      sound.le_total found⟩
  | _ => cases status

theorem entries_are_page (apart : accounts.Apart) (serves : Serves accounts history)
    (succeeded : Succeeded history requestId request response) (isEntries : IsEntries request name) :
    ∃ (page : Page) (has : Int) (listed : List Entry),
      GotPage history name requestId page has listed ∧ 0 ≤ has ∧ has ≤ allMoney accounts := by
  obtain ⟨trace, explains⟩ := serves.2.explained serves.1
  have does := procedure_entries isEntries
  have notHead := not_head isEntries.1 (by decide)
  cases isPage : pageOf request with
  | none =>
    rw [isPage] at does
    have := (explains.responded does succeeded.arrived notHead succeeded.answered).1
    rw [succeeded.ok] at this; cases this
  | some page =>
    rw [isPage] at does
    obtain ⟨result, done, left, here, step, sound, asked, status, body⟩ :=
      acted apart explains does notHead succeeded
    cases step with
    | entries found =>
      refine ⟨page, _, _, ⟨request, response, succeeded, isEntries, isPage,
        says_json body (entriesJson_wellFormed _ (fun entry mem => ?_) 124) rfl⟩,
        sound.nonneg _ _ found, sound.le_total found⟩
      exact sound.valid _ (mem_entries (List.mem_filter.1 (List.mem_of_mem_take mem)).1).1
    | _ => cases status

theorem done_is_listed (apart : accounts.Apart) (serves : Serves accounts history)
    (told : ToldDone history putId transfer) (isLater : ArrivesAfter history firstId putId)
    (involved : name = transfer.source ∨ name = transfer.target)
    (got : GotAll history name firstId 0 has listed) :
    ∃ entry ∈ listed, entry.transfer = transfer := by
  obtain ⟨trace, explains⟩ := serves.2.explained serves.1
  obtain ⟨before, putHere⟩ := acted_transfer apart explains told
  obtain ⟨_, _, _, done, last, here, sofar, -, -, rfl, -⟩ := acted_all apart explains got
  obtain ⟨left, step, sofar'⟩ := in_order explains isLater putHere here
  exact exists_entry ((sofar'.trans sofar).subset (mem_of_done step)) involved

theorem listed_was_asked (apart : accounts.Apart) (serves : Serves accounts history)
    (got : GotAll history name firstId after has listed) {entry : Entry} (mem : entry ∈ listed) :
    (name = entry.transfer.source ∨ name = entry.transfer.target) ∧
      ∃ (putId : ReqId) (put : Request),
        .req putId put ∈ history ∧ IsTransfer put entry.transfer := by
  obtain ⟨trace, explains⟩ := serves.2.explained serves.1
  obtain ⟨_, _, _, done, last, -, -, -, -, rfl, asked⟩ := acted_all apart explains got
  obtain ⟨inLast, involved⟩ := mem_entries (List.mem_of_mem_drop mem)
  exact ⟨involved, asked _ inLast⟩

theorem listed_once (apart : accounts.Apart) (serves : Serves accounts history)
    (got : GotAll history name firstId after has listed) :
    listed.map Entry.number = List.range' (after + 1) listed.length ∧
      listed.Pairwise fun entry later => entry.transfer.id ≠ later.transfer.id := by
  obtain ⟨trace, explains⟩ := serves.2.explained serves.1
  obtain ⟨_, _, _, done, last, -, -, sound, -, rfl, -⟩ := acted_all apart explains got
  constructor
  · refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map, List.getElem?_drop, getElem?_entries, Option.map_map, List.length_drop,
      length_entries]
    by_cases inside : i < (involving last name).length - after
    · rw [List.getElem?_range' inside, List.getElem?_eq_getElem (by omega)]
      show some (after + i + 1) = some (after + 1 + 1 * i)
      congr 1; omega
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simpa using inside)]; rfl
  · have all : (entries last name).Pairwise fun entry later => entry.transfer.id ≠ later.transfer.id := by
      have once : (involving last name).Pairwise fun transfer later => transfer.id ≠ later.id :=
        sound.once.sublist List.filter_sublist
      rw [← List.pairwise_map (f := Entry.transfer) (R := fun transfer later => transfer.id ≠ later.id),
        entries_eq, List.map_map]
      rw [← List.zipIdx_map_fst 1 (involving last name)] at once
      exact once
    exact all.sublist (List.drop_sublist _ _)

theorem entries_add_up (apart : accounts.Apart) (serves : Serves accounts history)
    (got : GotAll history name firstId 0 has listed) :
    ∃ first : Nat, (name, first) ∈ accounts ∧
      has = first + (listed.map fun entry => entry.transfer.change name).sum := by
  obtain ⟨trace, explains⟩ := serves.2.explained serves.1
  obtain ⟨_, _, _, done, last, -, -, -, found, rfl, -⟩ := acted_all apart explains got
  have isAccount : (accounts.lookup name).isSome := by rw [← isSome_balance accounts last, found]; rfl
  obtain ⟨first, isAccount⟩ := Option.isSome_iff_exists.1 isAccount
  rw [balance_eq_entries isAccount] at found
  exact ⟨first, mem_of_lookup isAccount, (Option.some.inj found).symm⟩

theorem one_transfer (apart : accounts.Apart) (serves : Serves accounts history)
    (told : ToldDone history putId transfer) (told' : ToldDone history otherId other)
    (same : transfer.id = other.id) : transfer = other := by
  obtain ⟨trace, explains⟩ := serves.2.explained serves.1
  obtain ⟨last, sound, beforeLast⟩ := before_last explains apart
  obtain ⟨_, here⟩ := acted_transfer apart explains told
  obtain ⟨_, here'⟩ := acted_transfer apart explains told'
  obtain ⟨_, step, sofar⟩ := beforeLast here
  obtain ⟨_, step', sofar'⟩ := beforeLast here'
  have mem := sofar.subset (mem_of_done step)
  have mem' := sofar'.subset (mem_of_done step')
  exact Classical.byContradiction fun differ =>
    List.Pairwise.forall_of_forall_of_flip (R := fun a b : Transfer => a.id = b.id → a = b)
      (fun _ _ _ => rfl) (sound.once.imp fun ne same => absurd same ne)
      (sound.once.imp fun ne same => absurd same.symm ne) mem mem' same |> differ

end histories

end Wandler.Ledger
