/-
The functions of `log.go`, which tell `Config.Log` of each response. They change nothing that the
server relies on, whatever they say: the clock may show any number.
-/
module

public import Perennial.Proof.sync.Results
public import Wandler.Proof.Render
public import Wandler.Spec.Serve

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

namespace github_com.iasakura.wandler

theorem wp_ticks :
    {{ (True : IProp GF) }} (App (Val (@! ticks)) (Val #()))
    {{ (now : w64), RET #now; (True : IProp GF) }} := by
  wp_start
  wp_apply wp_ArbitraryInt as %now
  iapply HΦ

theorem wp_pathOf (target : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! pathOf)) (Val #target))
    {{ (path : GoString), RET #path; (True : IProp GF) }} := by
  wp_start as -
  wp_auto
  wp_apply wp_cutByte as %path %after %found -
  cases found with
  | false => wp_auto; iapply HΦ; itrivial
  | true => wp_auto; iapply HΦ; itrivial

theorem wp_startEntry (log : GoFunc) (method target proto : GoString) :
    {{ (True : IProp GF) }}
      (App (App (App (App (Val (@! startEntry)) (Val #log)) (Val #method)) (Val #target))
        (Val #proto))
    {{ (e : LogEntry), RET #e; (True : IProp GF) }} := by
  wp_start as -
  wp_auto
  by_cases isNil : log = func.nil
  · rw [decide_true_of isNil]
    wp_auto
    iapply HΦ; itrivial
  rw [decide_false_of isNil]
  wp_auto
  wp_apply wp_pathOf as %path -
  wp_apply wp_ticks as %now -
  iapply HΦ; itrivial

theorem wp_refusedEntry (log : GoFunc) (proto : GoString) :
    {{ (True : IProp GF) }} (App (App (Val (@! refusedEntry)) (Val #log)) (Val #proto))
    {{ (e : LogEntry), RET #e; (True : IProp GF) }} := by
  wp_start as -
  wp_auto
  by_cases isNil : log = func.nil
  · rw [decide_true_of isNil]
    wp_auto
    iapply HΦ; itrivial
  rw [decide_false_of isNil]
  wp_auto
  wp_apply wp_ticks as %now -
  iapply HΦ; itrivial

theorem wp_conclude (log : GoFunc) (e : LogEntry) (status sent : w64) (cut : Bool) :
    {{ (isLog log : IProp GF) }}
      (App (App (App (App (App (Val (@! conclude)) (Val #log)) (Val #e)) (Val #status)) (Val #sent))
        (Val #cut))
    {{ RET #(); (True : IProp GF) }} := by
  wp_start as #Hlog
  wp_auto
  by_cases isNil : log = func.nil
  · rw [decide_true_of isNil]
    wp_auto
    iapply HΦ; itrivial
  rw [decide_false_of isNil]
  wp_auto
  wp_apply wp_ticks as %now -
  unfold isLog
  icases Hlog with (%h | #Hlog)
  · exact absurd h isNil
  wp_apply Hlog
  iapply HΦ; itrivial

theorem wp_sentBytes (sent : Bool) (status size : w64) (headOnly : Bool) :
    {{ (True : IProp GF) }}
      (App (App (App (App (Val (@! sentBytes)) (Val #sent)) (Val #status)) (Val #size))
        (Val #headOnly))
    {{ (n : w64), RET #n; (True : IProp GF) }} := by
  wp_start as -
  wp_auto
  cases sent with
  | false => wp_auto; iapply HΦ; itrivial
  | true =>
  wp_auto
  cases headOnly with
  | true => wp_auto; iapply HΦ; itrivial
  | false =>
  wp_auto
  wp_apply wp_noBody
  cases Bool.or (decide (status = W64 204)) (decide (status = W64 304)) with
  | true => wp_auto; iapply HΦ; itrivial
  | false => wp_auto; iapply HΦ; itrivial

/-! ## The responses on their way over HTTP/2 -/

/-- What the lock of the `h2Log` `g` protects: some responses, and a number of calls. -/
def h2LogInv (g : Loc) : IProp GF :=
  iprop(∃ (onWay : Loc) (responses : GMap w64 LogEntry) (over : GoSlice) (entries : List LogEntry)
      (calls : w64),
    "Hopen" ∷ structFieldRef h2Log go!"open" g ↦ onWay ∗ "Hresponses" ∷ onWay ↦$ responses ∗
    "Hover" ∷ structFieldRef h2Log go!"over" g ↦ over ∗ "Hentries" ∷ over ↦* entries ∗
    "Hcap" ∷ ownSliceCap LogEntry over (DFrac.own 1) ∗
    "Hcalls" ∷ structFieldRef h2Log go!"calls" g ↦ calls)

/-- `g` is an `h2Log` with a function that satisfies `isLog`. Nothing is said of the responses that `g`
has, so this is all that the connection needs to know. -/
def isH2Log (g : Loc) : IProp GF :=
  iprop(∃ (log : GoFunc) (lock : internal.sync.LockNames),
    "#Hinit" ∷ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
    "#Hlog" ∷ isLog log ∗
    "#Hfunction" ∷ structFieldRef h2Log go!"log" g ↦□ log ∗
    "#Hlock" ∷ sync.isMutex lock (structFieldRef h2Log go!"mu" g) (h2LogInv g))

instance isH2Log_persistent (g : Loc) : Persistent (isH2Log (GF := GF) g) := by
  unfold isH2Log; infer_instance

theorem wp_newH2Log (log : GoFunc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗ isLog log }}
      (App (Val (@! newH2Log)) (Val #log))
    {{ (g : Loc), RET #g; isH2Log g }} := by
  wp_start as #Hlog
  iapply wp_fupd
  wp_auto
  wp_apply (wp_map_make1 (K := w64) (V := LogEntry)) with %onWay Hresponses
  irename «$r0» => Hg
  generalize «$r0_ptr» = g at *
  iStructNamed Hg
  imod sync.init_Mutex (h2LogInv g) ⊤ (structFieldRef h2Log go!"mu" g) $$ mu [«open'» over calls Hresponses]
    with ⟨%lock, #Hlock⟩
  · inext
    unfold h2LogInv
    iexists _, _, slice.nil, [], _
    iframe
    isplitl
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  ipersist log
  imodintro
  iapply HΦ
  unfold isH2Log
  iexists _, lock
  iframe #

theorem wp_h2Log_begin (g : Loc) (stream : w64) (e : LogEntry) (status : w64) :
    {{ (isH2Log g : IProp GF) }}
      (App (App (App (Val (g @!! go.GoType.PointerType h2Log.ty @!! go!"begin")) (Val #stream))
        (Val #e)) (Val #status))
    {{ RET #(); True }} := by
  wp_start as #Hg
  unfold isH2Log
  iNamed Hg
  wp_auto
  by_cases isNil : log = func.nil
  · rw [decide_true_of isNil]
    wp_auto
    iapply HΦ; itrivial
  rw [decide_false_of isNil]
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hlock] as ⟨Hlocked, Hinv⟩
  iunfold h2LogInv at Hinv
  iNamed Hinv
  wp_auto
  wp_apply wp_mapInsert $$ Hresponses with Hresponses
  wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked Hopen Hresponses Hover Hentries Hcap Hcalls]
  · inext
    unfold h2LogInv
    iexists _, _, _, _, _
    iframe
  iapply HΦ; itrivial

theorem wp_h2Log_sent (g : Loc) (stream size : w64) :
    {{ (isH2Log g : IProp GF) }}
      (App (App (Val (g @!! go.GoType.PointerType h2Log.ty @!! go!"sent")) (Val #stream))
        (Val #size))
    {{ RET #(); True }} := by
  wp_start as #Hg
  unfold isH2Log
  iNamed Hg
  wp_auto
  by_cases isNil : log = func.nil
  · rw [decide_true_of isNil]
    wp_auto
    iapply HΦ; itrivial
  rw [decide_false_of isNil]
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hlock] as ⟨Hlocked, Hinv⟩
  iunfold h2LogInv at Hinv
  iNamed Hinv
  wp_auto
  wp_apply wp_map_lookup2 $$ Hresponses with Hresponses
  cases decide ((responses !! stream).isSome) with
  | false =>
    wp_auto
    wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked Hopen Hresponses Hover Hentries Hcap Hcalls]
    · inext
      unfold h2LogInv
      iexists _, _, _, _, _
      iframe
    iapply HΦ; itrivial
  | true =>
  wp_auto
  wp_apply wp_mapInsert $$ Hresponses with Hresponses
  wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked Hopen Hresponses Hover Hentries Hcap Hcalls]
  · inext
    unfold h2LogInv
    iexists _, _, _, _, _
    iframe
  iapply HΦ; itrivial

theorem wp_h2Log_end (g : Loc) (stream : w64) (cut : Bool) :
    {{ (isH2Log g : IProp GF) }}
      (App (App (Val (g @!! go.GoType.PointerType h2Log.ty @!! go!"end")) (Val #stream))
        (Val #cut))
    {{ RET #(); True }} := by
  wp_start as #Hg
  unfold isH2Log
  iNamed Hg
  wp_auto
  by_cases isNil : log = func.nil
  · rw [decide_true_of isNil]
    wp_auto
    iapply HΦ; itrivial
  rw [decide_false_of isNil]
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hlock] as ⟨Hlocked, Hinv⟩
  iunfold h2LogInv at Hinv
  iNamed Hinv
  wp_auto
  wp_apply wp_map_lookup2 $$ Hresponses with Hresponses
  wp_apply wp_mapDelete $$ Hresponses with Hresponses
  cases decide ((responses !! stream).isSome) with
  | false =>
    wp_auto
    wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked Hopen Hresponses Hover Hentries Hcap Hcalls]
    · inext
      unfold h2LogInv
      iexists _, _, _, _, _
      iframe
    iapply HΦ; itrivial
  | true =>
    wp_auto
    wp_apply wp_ticks as %now -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %one ⟨Hone, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hentries $Hcap $Hone] as %more ⟨Hentries, Hcap, -⟩
    wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked Hopen Hresponses Hover Hentries Hcap Hcalls]
    · inext
      unfold h2LogInv
      iexists _, _, _, _, _
      iframe
    iapply HΦ; itrivial

/-- `over` has the responses of which `g` has its function hear. If there is no function, there are
none. -/
def isOver (g : Loc) (over : GoSlice) : IProp GF :=
  iprop(∃ (log : GoFunc) (entries : List LogEntry), structFieldRef h2Log go!"log" g ↦□ log ∗
    ⌜log = func.nil → entries = []⌝ ∗ over ↦* entries)

theorem wp_h2Log_take (g : Loc) :
    {{ (isH2Log g : IProp GF) }}
      (App (Val (g @!! go.GoType.PointerType h2Log.ty @!! go!"take")) (Val #()))
    {{ (over : GoSlice), RET #over; isOver g over }} := by
  wp_start as #Hg
  unfold isH2Log
  iNamed Hg
  wp_auto
  by_cases isNil : log = func.nil
  · rw [decide_true_of isNil]
    wp_auto
    iapply HΦ
    unfold isOver
    iexists log, []
    iframe Hfunction
    isplitr
    · ipureintro; exact fun _ => rfl
    · iapply ownSlice_nil
  rw [decide_false_of isNil]
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hlock] as ⟨Hlocked, Hinv⟩
  iunfold h2LogInv at Hinv
  iNamed Hinv
  wp_auto
  wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked Hopen Hresponses Hover Hcalls]
  · inext
    unfold h2LogInv
    iexists _, _, slice.nil, [], _
    iframe
    isplitl
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  iapply HΦ
  unfold isOver
  iexists log, entries
  iframe Hfunction Hentries
  ipureintro; exact fun h => absurd h isNil

theorem wp_h2Log_tell (g : Loc) (over : GoSlice) :
    {{ isH2Log (GF := GF) g ∗ isOver g over }}
      (App (Val (g @!! go.GoType.PointerType h2Log.ty @!! go!"tell")) (Val #over))
    {{ RET #(); (True : IProp GF) }} := by
  wp_start as ⟨#Hg, Hover⟩
  unfold isH2Log
  iNamed Hg
  iunfold isOver at Hover
  icases Hover with ⟨%log', %entries, #Hfunction', %none, Hentries⟩
  icombine Hfunction Hfunction' gives %same
  subst same
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hentries
  ihave HI : (∃ (i : w64) (e : LogEntry), "i" ∷ i_ptr ↦ i ∗ "e" ∷ e_ptr ↦ e ∗
      "%small" ∷ ⌜0 ≤ sint.Z i⌝ : IProp GF) $$ [i e]
  · iexists _, _
    iframe
    ipureintro; decide
  wp_for HI
  by_cases more : sint.Z i < sint.Z over.len
  case neg =>
    rw [decide_false_of more, ite_eq_right (by simp), ite_eq_right (by simp)]
    wp_auto
    iapply HΦ; itrivial
  rw [decide_true_of more, ite_eq_left rfl]
  wp_auto
  rw [ite_eq_left (by word)]
  have isSome : (sint.Z i).toNat < entries.length := by word
  wp_apply wp_load_slice_index over _ _ _ entries[(sint.Z i).toNat] (by word) $$ [Hentries]
    as Hentries
  · iframe Hentries
    ipureintro
    exact List.getElem?_eq_getElem isSome
  unfold isLog
  icases Hlog with (%h | #Hlog)
  · rw [none h] at isSome; cases isSome
  wp_apply Hlog
  wp_for_post
  iframe HΦ Hentries
  iframe g
  iexists _, _
  iframe
  ipureintro
  word

/-- The connection does not depend on the answer. -/
theorem wp_h2Log_enter (g : Loc) :
    {{ (isH2Log g : IProp GF) }}
      (App (Val (g @!! go.GoType.PointerType h2Log.ty @!! go!"enter")) (Val #()))
    {{ (ok : Bool), RET #ok; (True : IProp GF) }} := by
  wp_start as #Hg
  unfold isH2Log maxCalls
  iNamed Hg
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hlock] as ⟨Hlocked, Hinv⟩
  iunfold h2LogInv at Hinv
  iNamed Hinv
  wp_auto
  generalize isSmall : decide (uint.Z calls < uint.Z (W64 100)) = small
  wp_join iprop("g" ∷ g_ptr ↦ g ∗ "ok" ∷ ok_ptr ↦ small ∗
      "Hcalls" ∷ ∃ calls : w64, structFieldRef h2Log go!"calls" g ↦ calls)
    with [g ok Hcalls] as Hnext
  · iframe g ok
    iexists _
    iframe
  · iframe g ok
    iexists _
    iframe
  iNamed Hnext
  icases Hcalls with ⟨%now, Hcalls⟩
  wp_auto
  wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked Hopen Hresponses Hover Hentries Hcap Hcalls]
  · inext
    unfold h2LogInv
    iexists _, _, _, _, _
    iframe
  iapply HΦ; itrivial

theorem wp_h2Log_leave (g : Loc) :
    {{ (isH2Log g : IProp GF) }}
      (App (Val (g @!! go.GoType.PointerType h2Log.ty @!! go!"leave")) (Val #()))
    {{ RET #(); (True : IProp GF) }} := by
  wp_start as #Hg
  unfold isH2Log
  iNamed Hg
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hlock] as ⟨Hlocked, Hinv⟩
  iunfold h2LogInv at Hinv
  iNamed Hinv
  wp_auto
  wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked Hopen Hresponses Hover Hentries Hcap Hcalls]
  · inext
    unfold h2LogInv
    iexists _, _, _, _, _
    iframe
  iapply HΦ; itrivial

/-- The connection does not depend on the number: it may refuse any request. -/
theorem wp_h2Log_inside (g : Loc) :
    {{ (isH2Log g : IProp GF) }}
      (App (Val (g @!! go.GoType.PointerType h2Log.ty @!! go!"inside")) (Val #()))
    {{ (calls : w64), RET #calls; (True : IProp GF) }} := by
  wp_start as #Hg
  unfold isH2Log
  iNamed Hg
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hlock] as ⟨Hlocked, Hinv⟩
  iunfold h2LogInv at Hinv
  iNamed Hinv
  wp_auto
  wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked Hopen Hresponses Hover Hentries Hcap Hcalls]
  · inext
    unfold h2LogInv
    iexists _, _, _, _, _
    iframe
  iapply HΦ; itrivial

/-- It has the function of `g` hear of all responses that `g` has. -/
theorem wp_h2Log_endAll (g : Loc) :
    {{ (isH2Log g : IProp GF) }}
      (App (Val (g @!! go.GoType.PointerType h2Log.ty @!! go!"endAll")) (Val #()))
    {{ RET #(); True }} := by
  wp_start as #Hg
  ihave #Hfields : (isH2Log g : IProp GF) $$ []
  · iexact Hg
  iunfold isH2Log at Hfields
  iNamed Hfields
  wp_auto
  wp_apply wp_h2Log_take $$ Hg as %over Hover
  wp_apply wp_h2Log_tell $$ [$Hg $Hover]
  by_cases isNil : log = func.nil
  · rw [decide_true_of isNil]
    wp_auto
    iapply HΦ; itrivial
  rw [decide_false_of isNil]
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hlock] as ⟨Hlocked, Hinv⟩
  iunfold h2LogInv at Hinv
  iNamed Hinv
  wp_auto
  wp_apply (wp_map_make1 (K := w64) (V := LogEntry)) with %fresh Hfresh
  wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked Hopen Hfresh Hover Hentries Hcap Hcalls]
  · inext
    unfold h2LogInv
    iexists _, _, _, _, _
    iframe
  wp_apply (wp_map_for_range (fun _ _ => iprop("g" ∷ g_ptr ↦ g ∗
      "e" ∷ (∃ e : LogEntry, e_ptr ↦ e)))) $$ Hresponses
  iintro %keys -
  isplitl [g e]
  · iframe
    iexists _; iframe
  isplitr
  · iintro !> %i %key %e - ⟨g, ⟨%e', e⟩⟩
    wp_auto
    wp_apply wp_conclude $$ Hlog
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    iframe
    iexists _; iframe
  iintro - -
  wp_auto
  iapply HΦ; itrivial

end github_com.iasakura.wandler

end proof

end Perennial
