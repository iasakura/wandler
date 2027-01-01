/-
The program `cmd/tickets/main.go`, which serves the tickets application with tickets that are good
for one minute. The last section has theorems about its executions, which the operational semantics
of Go defines (`ClockExecution`, Wandler/App/ClockAdequacy.lean). They do not mention Iris:

* `program_correct`: the HTTP history is well-formed and in order, and the model produces it
  (`Wandler/Examples/Tickets.lean`).
* `program_safe`: no thread panics or gets stuck.
* `refused_ticket_stays_refused`: once a ticket that the server gave out has been refused, it never
  lets anyone in again.

They hold whatever the clocks of the computer do, within Perennial's model of them. So they do not
say that a ticket is refused when a minute has passed in the world outside: that model lets the
clock stand still.

`go.Semantics` and `Assumptions`, which they take as hypotheses, are Perennial's model of Go and the
translation of the program.
-/
module

public import Wandler.App.ClockAdequacy
public import Wandler.Examples.TicketsHistory
public import Wandler.Examples.TicketsProof
public import Wandler.Proof.Init
public import Wandler.Proof.Serve
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.tickets

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.tickets

/-- What the program implements: the application, with tickets that are good for one minute, which
is 60,000,000,000 nanoseconds. -/
abbrev ticketsApp : Wandler.App := Tickets.ticketApp 60000000000

/-- What a client gets with a ticket, in answer to `POST /ticket`. -/
def issuedOnWire (ticket : Tickets.Ticket) : Response :=
  (Tickets.issuedResponse ticket).onWire (ascii "POST")

/-- `GET /show` with `ticket` in a cookie. -/
def Shows (request : Wandler.Request) (ticket : Tickets.Ticket) : Prop :=
  request.method = ascii "GET" ∧ request.target = ascii "/show" ∧
    request.cookie (ascii "ticket") = ticket

theorem Shows.entry {request : Wandler.Request} {ticket : Tickets.Ticket}
    (shows : Shows request ticket) :
    Tickets.IsEntry request ∧ Tickets.ticketOf request = ticket := by
  obtain ⟨get, target, cookie⟩ := shows
  refine ⟨?_, cookie⟩
  rw [Tickets.IsEntry, Wandler.Request.match?, target, ite_eq_left ⟨get, List.prefix_refl _⟩]
  rfl

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.tickets.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.tickets :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.tickets :=
  build_get_is_pkg_init_wf

/-! ## New tickets -/

theorem wp_random :
    {{ (True : IProp GF) }} (App (Val (@! random)) (Val #()))
    {{ (n : w64), RET #n; True }} := by
  wp_start
  wp_apply wp_ArbitraryInt as %n
  iapply HΦ

/-- The slice `digits[k : k+1]` of `hex`. -/
theorem digit_slice {k : w64} {e : Expr} (h : uint.nat k < 16) :
    ∃ digit : GoString, digit.all Byte.isToken ∧
      (if 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z (k + W64 1) ∧
          sint.Z (k + W64 1) ≤ ((go!"0123456789abcdef" : GoString).length : Int) then
        Val #(((go!"0123456789abcdef" : GoString).drop (sint.nat k)).take
          (sint.nat (k + W64 1) - sint.nat k))
        else e) = Val #digit := by
  have hl : ((go!"0123456789abcdef" : GoString).length : Int) = 16 := rfl
  refine ⟨_, ?_, ite_eq_left (by rw [hl]; word)⟩
  have all : (go!"0123456789abcdef" : GoString).all Byte.isToken := rfl
  exact List.all_eq_true.2 fun b hb =>
    List.all_eq_true.1 all b (List.mem_of_mem_drop (List.mem_of_mem_take hb))

theorem wp_hex (n : w64) :
    {{ (True : IProp GF) }} (App (Val (@! hex)) (Val #n))
    {{ (s : GoString), RET #s; ⌜s.all Byte.isToken⌝ }} := by
  wp_start
  wp_auto
  ihave HI : (∃ (i n : w64) (s : GoString), "i" ∷ i_ptr ↦ i ∗ "n" ∷ n_ptr ↦ n ∗ "s" ∷ s_ptr ↦ s ∗
      "%Hs" ∷ ⌜s.all Byte.isToken⌝ : IProp GF) $$ [i n s]
  · iexists _, _, _
    iframe
    ipureintro; rfl
  wp_for HI
  wp_if_destruct
  · obtain ⟨digit, Hdigit, Hslice⟩ := digit_slice (k := n % W64 16)
      (e := Panic "slice bounds out of range") (by word)
    rw [Hslice]
    wp_auto
    wp_for_post
    iframe
    iexists _, _, _
    iframe
    ipureintro
    rw [List.all_append, Hdigit, Hs]
  · iapply HΦ
    ipureintro; exact Hs

theorem newTicket_isTicketSource :
    ⊢ examples.tickets.isTicketSource (GF := GF) (functions newTicket []) := by
  unfold examples.tickets.isTicketSource
  iintro !> %Φ !> - HΦ
  wp_func_call
  wp_call
  wp_auto
  wp_apply wp_random as %high _
  wp_apply wp_hex as %s %Hs
  wp_apply wp_random as %low _
  wp_apply wp_hex as %s' %Hs'
  iapply HΦ
  ipureintro
  rw [List.all_append, Hs, Hs']

theorem wp_fail (message : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! fail)) (Val #message)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

/-- The application of `tickets.New(newTicket, time.Minute)`. It is `ticketsApp`, by computation. -/
abbrev app : Wandler.App := examples.tickets.app (W64 60000000000)

theorem wp_main (names : AppNames) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.tickets ∗
        httpInv Limits.default (Contract.ofApp app names).toOrdered.onWire ∗ app.isApp names ∗
        app.modelState names app.initial }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hhttp, #Happ, Hstate⟩
  wp_apply wandler.wp_Listen as %l %ok _
  cases ok
  · wp_auto
    wp_apply wp_fail
    iapply HΦ; itrivial
  wp_auto
  wp_apply examples.tickets.wp_New (W64 60000000000) names (functions newTicket [])
    $$ [Hstate] as %o #Hoffice
  · iframe # ∗
    iapply newTicket_isTicketSource
  wp_apply wandler.wp_Serve (Contract.ofApp app names).toOrdered l
    (interface.mk (go.PointerType examples.tickets.Office.ty) #o) _ $$ []
  · rw [limitsOf_zero]
    ihave #Hlog := isLog_nil
    iframe #
    rw [Contract.toOrdered_pre, Contract.toOrdered_post]
    iapply examples.tickets.isOffice_isHandler (W64 60000000000) names o $$ [] Hoffice
    iPkgInit
  iapply HΦ; itrivial

/-! ## The whole program: the packages, then `main` -/

theorem examples_tickets_initialize' (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.examples.tickets table) :
    {{ ownInitializing table }}
      (App (Val examples.tickets.initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.tickets }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply clock.wp_initialize' _ Hinit.2.2.2.2.1 $$ Hown as ⟨Hown, #Hclock⟩
  wp_apply wandler.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Hwandler⟩
  wp_apply time.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Htime⟩
  wp_apply sync.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hsync⟩
  iframe Hown
  is_pkg_init_finish

theorem wp_initialize' (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.tickets table) :
    {{ ownInitializing table }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.tickets }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wandler.tcp.wp_initialize' _ Hinit.2.2.2.2.1 $$ Hown as ⟨Hown, #Htcp⟩
  wp_apply examples_tickets_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Htickets⟩
  wp_apply wandler.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hwandler⟩
  wp_apply time.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Htime⟩
  iframe Hown
  is_pkg_init_finish

/-- What each package has after its initialization. -/
def table (package : GoString) : IProp GF :=
  if package = pkg_id.github_com.iasakura.wandler.cmd.tickets then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.tickets
  else if package = pkg_id.github_com.iasakura.wandler.examples.tickets then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.tickets
  else if package = pkg_id.github_com.iasakura.wandler.clock then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.clock
  else if package = pkg_id.github_com.iasakura.wandler then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler
  else if package = pkg_id.github_com.iasakura.wandler.tcp then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.tcp
  else if package = pkg_id.github_com.iasakura.wandler.hpack then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.hpack
  else if package = pkg_id.github_com.iasakura.wandler.h2 then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.h2
  else if package = pkg_id.time then isPkgInit (PROP := IProp GF) pkg_id.time
  else if package = pkg_id.errors then isPkgInit (PROP := IProp GF) pkg_id.errors
  else if package = pkg_id.internal.reflectlite then
    isPkgInit (PROP := IProp GF) pkg_id.internal.reflectlite
  else if package = pkg_id.internal.reflectcore then
    isPkgInit (PROP := IProp GF) pkg_id.internal.reflectcore
  else if package = pkg_id.internal.abi then isPkgInit (PROP := IProp GF) pkg_id.internal.abi
  else if package = pkg_id.sync then isPkgInit (PROP := IProp GF) pkg_id.sync
  else if package = pkg_id.sync.atomic then isPkgInit (PROP := IProp GF) pkg_id.sync.atomic
  else if package = pkg_id.internal.gomodel then
    isPkgInit (PROP := IProp GF) pkg_id.internal.gomodel
  else if package = pkg_id.internal.race then isPkgInit (PROP := IProp GF) pkg_id.internal.race
  else if package = pkg_id.internal.sync then isPkgInit (PROP := IProp GF) pkg_id.internal.sync
  else if package = pkg_id.internal.synctest then
    isPkgInit (PROP := IProp GF) pkg_id.internal.synctest
  else if package = pkg_id.unsafe then isPkgInit (PROP := IProp GF) pkg_id.unsafe
  else iprop(True)

theorem table_ok :
    GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.tickets (table (GF := GF)) := by
  have h1 : table (GF := GF) pkg_id.github_com.iasakura.wandler.cmd.tickets = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler.examples.tickets = isPkgInit _ :=
    rfl
  have h3 : table (GF := GF) pkg_id.github_com.iasakura.wandler.clock = isPkgInit _ := rfl
  have h4 : table (GF := GF) pkg_id.github_com.iasakura.wandler = isPkgInit _ := rfl
  have h5 : table (GF := GF) pkg_id.github_com.iasakura.wandler.tcp = isPkgInit _ := rfl
  have hpack : table (GF := GF) pkg_id.github_com.iasakura.wandler.hpack = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler.h2 = isPkgInit _ := rfl
  have h6 : table (GF := GF) pkg_id.time = isPkgInit _ := rfl
  have h7 : table (GF := GF) pkg_id.errors = isPkgInit _ := rfl
  have h8 : table (GF := GF) pkg_id.internal.reflectlite = isPkgInit _ := rfl
  have h9 : table (GF := GF) pkg_id.internal.reflectcore = isPkgInit _ := rfl
  have h10 : table (GF := GF) pkg_id.internal.abi = isPkgInit _ := rfl
  have h11 : table (GF := GF) pkg_id.sync = isPkgInit _ := rfl
  have h12 : table (GF := GF) pkg_id.sync.atomic = isPkgInit _ := rfl
  have h13 : table (GF := GF) pkg_id.internal.gomodel = isPkgInit _ := rfl
  have h14 : table (GF := GF) pkg_id.internal.race = isPkgInit _ := rfl
  have h15 : table (GF := GF) pkg_id.internal.sync = isPkgInit _ := rfl
  have h16 : table (GF := GF) pkg_id.internal.synctest = isPkgInit _ := rfl
  have h17 : table (GF := GF) pkg_id.unsafe = isPkgInit _ := rfl
  repeat' first | exact trivial | assumption | refine ⟨?_, ?_⟩

/-- What Go runs. -/
def program : Expr :=
  Seq (App (Val initialize') (Val #()))
    (App (App (Val (GoInstruction (FuncResolve main []))) (Val #())) (Val #()))

theorem wp_program (names : AppNames) :
    ⊢@{IProp GF} httpInv Limits.default (Contract.ofApp app names).toOrdered.onWire -∗
      app.isApp names -∗
      app.modelState names app.initial -∗ ownGoState ∅ -∗
      WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro #Hhttp #Happ Hstate Hgs
  unfold program
  wp_apply wp_initialize' table table_ok $$ [Hgs] as ⟨_, #Hpkg⟩
  · rw [ownInitializing_unseal]
    unfold ownInitializingDef
    iexists ∅
    iframe Hgs
    iintro !>
    iapply BigSepM.bigSepM_empty.2
    iempintro
  wp_pures
  wp_apply wp_main names $$ [Hstate]
  · iframe # ∗
  ipureintro; rfl

end proof

/-! ## Every execution of the program -/

section executions
attribute [local instance] clockExts clockExtsSemantics clockExtsInterp clockExts_hasTcp
  clockExts_hasClock clockExts_hasReflect

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [Assumptions]
  {history : List NetEvent} {threads : List Expr} {machine : CfgState}

theorem program_adequate (execution : ClockExecution program history threads machine) :
    (Wf (httpOf Limits.default history) ∧
      ticketsApp.ProducesOnWire (httpOf Limits.default history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread := by
  refine ticketsApp.adequacy_clock Limits.default program (fun {hG} names sameContext => ?_)
    execution
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  exact wp_program names

/-- What clients see is what the framework promises to every application (`Wf`), the order of
HTTP/1.1 (`InOrder`) and what the model allows (`App.ProducesOnWire`). -/
theorem program_correct (execution : ClockExecution program history threads machine) :
    Wf (httpOf Limits.default history) ∧ InOrder (httpOf Limits.default history) ∧
      ticketsApp.ProducesOnWire (httpOf Limits.default history) :=
  ⟨(program_adequate execution).1.1, inOrder_httpOf Limits.default history,
    (program_adequate execution).1.2⟩

theorem program_safe (execution : ClockExecution program history threads machine) :
    ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  (program_adequate execution).2

/-- Tickets expire, and for good. The server gave out `ticket` in a response. Later a request showed
it and was refused. Then every request that arrives after this refusal and shows the same ticket is
refused, whatever the clocks of the computer do. -/
theorem refused_ticket_stays_refused (execution : ClockExecution program history threads machine)
    {beforeTicket beforeFirst duringFirst beforeSecond duringSecond later : List Event}
    {issueId firstId secondId : ReqId} {ticket : Tickets.Ticket} {first second : Wandler.Request}
    {firstResponse secondResponse : Response}
    (order : httpOf Limits.default history =
      beforeTicket ++ .resp issueId (issuedOnWire ticket) :: (beforeFirst ++
        .req firstId first :: (duringFirst ++ .resp firstId firstResponse :: (beforeSecond ++
        .req secondId second :: (duringSecond ++ .resp secondId secondResponse :: later)))))
    (firstShows : Shows first ticket) (firstRefused : firstResponse.status = 403)
    (secondShows : Shows second ticket) :
    secondResponse.status = 403 := by
  obtain ⟨⟨wf, answers, produces, onWire⟩, -⟩ := program_adequate execution
  have wf' : Wf answers := (wf_wire answers).1 (by rw [onWire]; exact wf)
  -- the same events, in the history of what the model answered
  rw [order] at onWire
  obtain ⟨beforeTicket', issued, rest, rfl, rfl, sentAs, onWire⟩ := wire_split onWire
  obtain rfl : issued = Tickets.issuedResponse ticket :=
    Tickets.issued_of_onWire produces (List.mem_append_right _ List.mem_cons_self) sentAs
  obtain ⟨beforeFirst', rest, rfl, -, onWire⟩ := wireFrom_eq_append onWire
  obtain ⟨firstArrival, rest, rfl, isFirst, onWire⟩ := wireFrom_eq_cons onWire
  obtain rfl := wireEvent_eq_req isFirst
  obtain ⟨duringFirst', rest, rfl, -, onWire⟩ := wireFrom_eq_append onWire
  obtain ⟨firstAnswer, rest, rfl, isFirstAnswer, onWire⟩ := wireFrom_eq_cons onWire
  obtain ⟨first', rfl, firstAs⟩ := wireEvent_eq_resp isFirstAnswer
  obtain ⟨beforeSecond', rest, rfl, -, onWire⟩ := wireFrom_eq_append onWire
  obtain ⟨secondArrival, rest, rfl, isSecond, onWire⟩ := wireFrom_eq_cons onWire
  obtain rfl := wireEvent_eq_req isSecond
  obtain ⟨duringSecond', rest, rfl, -, onWire⟩ := wireFrom_eq_append onWire
  obtain ⟨secondAnswer, later', rfl, isSecondAnswer, -⟩ := wireFrom_eq_cons onWire
  obtain ⟨second', rfl, secondAs⟩ := wireEvent_eq_resp isSecondAnswer
  rw [← firstAs, Response.onWire_status] at firstRefused
  rw [← secondAs, Response.onWire_status]
  rw [Tickets.refused_for_ever produces wf' rfl firstShows.entry firstRefused secondShows.entry]
  rfl

end executions

end github_com.iasakura.wandler.cmd.tickets

end Perennial
