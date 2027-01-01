/-
A check that the rules for the database and the rules for calls fit together.

`App.adequacy_service` gives the proof of a program three invariants besides that of the framework:
`isApp`, `callsInv` and `ownInDatabase`. Below, a handler has these three and what is left of a
request whose procedure takes an action of the application itself and then asks another server. It
commits a transaction for the action (`kv.wp_CommitOwn`, `Wandler/Service/Kv.lean`), and then opens
the connection for the call (`tcp.wp_Dial`, `Wandler/Proof/Dial.lean`). Nothing else is needed
between the two.
-/
module

public import Wandler.Proof.Dial
public import Wandler.Service.Kv

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.iasakura.wandler

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [kv_sem : kv.Assumptions] [tcp_sem : tcp.Assumptions]
variable {State Action Result : Type} [Pos.Countable State] [Pos.Countable Result]
variable {initial : State} {step : State → Action → Result → State → Prop}
  {procedure : Wandler.Request → Procedure (CallAction Action) (CallResult Result)}

/-- One transaction, and then the start of one call. The procedure left for the request is the
action `action` of the application itself and then the call `call`. `Commit` takes the action: it
returns `outcome`. Unless the database does not know whether it committed the transaction, `Dial`
then starts the call: it returns a connection for the call, with the answer left to wait for, or
there is no connection, and what is left is what the procedure does without an answer. -/
example (names : CallNames) (Stores : KvStore → State → Prop) (requestId : ReqId)
    (action : Action) (call : Call)
    (next : Option Bytes → Procedure (CallAction Action) (CallResult Result))
    (t : w64) (txn : KvTxn) (result refused : Result)
    (commits : CommitsOwn step Stores txn action result)
    (refuses : ∀ value : State, step value action refused value) :
    ⊢ ownInDatabase (GF := GF) initial step procedure names Stores -∗ callsInv State names -∗
      (App.withCalls initial step procedure).isApp names.app -∗ kvTxn t txn -∗
      (App.withCalls initial step procedure).remaining names.app requestId
        (.perform (.own action) fun _ => .ask call next) -∗
      WP (App (Val (@! kv.Commit)) (Val #t)) {{ committed, ∃ outcome : w64,
        ⌜committed = #outcome⌝ ∗
        (⌜outcome = kvUnknown⌝ ∨
          WP (App (Val (@! tcp.Dial)) (Val #(call.address : GoString))) {{ dialed,
            ∃ (c : w64) (ok : Bool), ⌜dialed = PairV #c #ok⌝ ∗
              if ok then ∃ number : Nat, onCall names c call number [] [] ∗
                (App.withCalls initial step procedure).remaining names.app requestId
                  (.await number next)
              else (App.withCalls initial step procedure).remaining names.app requestId
                (next none) }}) }} := by
  -- the call, from what is left after the action
  have dial : ⊢ callsInv (GF := GF) State names -∗
      (App.withCalls initial step procedure).isApp names.app -∗
      (App.withCalls initial step procedure).remaining names.app requestId (.ask call next) -∗
      WP (App (Val (@! tcp.Dial)) (Val #(call.address : GoString))) {{ dialed,
        ∃ (c : w64) (ok : Bool), ⌜dialed = PairV #c #ok⌝ ∗
          if ok then ∃ number : Nat, onCall names c call number [] [] ∗
            (App.withCalls initial step procedure).remaining names.app requestId
              (.await number next)
          else (App.withCalls initial step procedure).remaining names.app requestId
            (next none) }} := by
    iintro #Hcalls #Happ Hleft
    wp_apply tcp.wp_Dial names requestId call next $$ [$Hcalls $Happ $Hleft] as %c %ok Hleft
    iexists c, ok
    iframe Hleft
    ipureintro; rfl
  iintro #Hdb #Hcalls #Happ Ht Hleft
  wp_apply kv.wp_CommitOwn names Stores requestId action _ t txn result refused commits refuses
    $$ [$Hdb $Hcalls $Happ $Ht $Hleft] as %outcome Hout
  iexists outcome
  isplitr
  · ipureintro; rfl
  icases Hout with (⟨-, Hleft⟩ | ⟨-, Hleft⟩ | %unknown)
  · iright
    iapply dial $$ Hcalls Happ Hleft
  · iright
    iapply dial $$ Hcalls Happ Hleft
  · ileft
    ipureintro; exact unknown

end proof

end Perennial
