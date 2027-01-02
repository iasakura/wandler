/-
The program `cmd/upload/main.go`, which says how many lines and bytes it got. It calls
`ServeUploads`, so it reads the body of a request while it arrives, and keeps none of it.

The last section has theorems about the executions of the program, which the operational semantics
of Go defines (`Execution`, Wandler/App/Adequacy.lean). They do not mention Iris. `uploadsOf limits
history` is the HTTP history with the requests that are arriving (Wandler/Http/Uploads.lean):

* `program_correct`: the history of the complete requests is well-formed and in the order of
  HTTP/1.1, and all answers follow the rules (Wandler/Examples/Upload.lean).
* `program_safe`: no thread panics or gets stuck.
* `counted`: each response with the status 200 answers a complete request, and has the right numbers
  for the whole body of this request.
* `early_refused`: a request that is not complete gets no such response. It gets a refusal, and not
  if the server counts what it brings.
-/
module

public import Wandler.Examples.Upload
public import Wandler.Proof.Init
public import Wandler.Proof.Number
public import Wandler.Proof.Uploads
public import Wandler.Proof.Writer
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.upload

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.upload

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.upload.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.upload :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.upload :=
  build_get_is_pkg_init_wf

/-! ## The handler -/

theorem wp_newlines (s : GoString) (fits : s.length < 2 ^ 64) :
    {{ (True : IProp GF) }} (App (Val (@! newlines)) (Val #s))
    {{ RET #(W64 (s.count 0x0a : Int)); (True : IProp GF) }} := by
  wp_start
  wp_auto
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "n" ∷ n_ptr ↦ W64 (pre.count 0x0a : Int) ∗ "%Hs" ∷ ⌜s = pre ++ post⌝ : IProp GF) $$ [i n]
  · iexists [], s
    iframe
    ipureintro; rfl
  wp_for HI
  subst Hs
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
  cases post with
  | nil =>
    rw [loop_end]
    wp_auto
    rw [List.append_nil]
    iapply HΦ; itrivial
  | cons b post =>
    rw [loop_body Hl]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_join iprop("n" ∷ n_ptr ↦ W64 ((pre ++ [b]).count 0x0a : Int) ∗
        "s" ∷ s_ptr ↦ (pre ++ b :: post) ∗ "i" ∷ i_ptr ↦ W64 (pre.length : Int))
      with [n s i] as ⟨n, s, i⟩
    · rw [show W64 (pre.count 0x0a : Int) + W64 1 = W64 ((pre ++ [W8 10]).count 0x0a : Int) by
        rw [List.count_append, show [W8 10].count 0x0a = 1 from rfl]; word]
      iframe
    · have other : ¬ b = 10#8 := ‹¬ b = W8 10›
      rw [show (pre ++ [b]).count 0x0a = pre.count 0x0a by
        rw [List.count_append, List.count_singleton]; simp [other]]
      iframe
    wp_for_post
    iframe
    iexists pre ++ [b], post
    rw [next_index]
    iframe
    ipureintro; simp

def isCounter (c : Loc) : IProp GF :=
  iprop(c.[counter, go!"path"] ↦□ (go!"/count" : GoString))

instance isCounter_persistent (c : Loc) : Persistent (isCounter (GF := GF) c) := by
  unfold isCounter; infer_instance

/-- What `ServeUpload` counts is what it has read. -/
theorem counter_isUploadHandler (c : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.upload -∗
      isCounter c -∗
      isUploadHandler (fun _ => iprop(True)) (.ofRules Upload.rules)
        (interface.mk (go.PointerType counter.ty) #c) := by
  iintro #Hpkg #Hcounter
  unfold isUploadHandler isCounter
  iintro !> %w %p %body %i %r %q %reading %taken %lost
  wp_start as ⟨Hr, %noBody, Hw, Hreading, #Hread, -⟩
  have target : go!"/count" = ascii "/count" := by decide
  have put : go!"PUT" = ascii "PUT" := by decide
  have post : go!"POST" = ascii "POST" := by decide
  have is (answer v : Response) (same : v = answer) :
      (ownWriter w v : IProp GF) ⊢ ownWriter w answer := by rw [same]
  unfold ownRequest
  icases Hr with ⟨%fields, %addr, Hr, Hfields⟩
  wp_auto
  by_cases here : r.target = go!"/count"
  case neg =>
    -- another path
    rw [decide_false_of here]
    wp_auto
    wp_apply wp_ResponseWriter_WriteHeader w _ 404 (by decide) $$ Hw as Hw
    wp_apply wp_ResponseWriter_Write $$ Hw as Hw
    iapply HΦ
    isplitl
    · iright; ileft
      iexists [], Upload.notFound
      iframe Hreading
      isplitl
      · iapply is Upload.notFound _ (by decide) $$ Hw
      isplitr
      · ipureintro; decide
      iapply UploadRules.mayGiveEarly (rules := Upload.rules) (seen := { r with body := [] })
        ⟨fun counts => here (counts.1.trans target.symm), .inl rfl⟩
    · itrivial
  rw [decide_true_of here]
  wp_auto
  wp_join (v := #(decide (¬ (r.method = go!"PUT" ∨ r.method = go!"POST")))) at
    (if: _ then _ else #false) with [Hr r]
  · by_cases isPut : r.method = go!"PUT"
    · rw [decide_true_of isPut]
      wp_auto
      iframe
      ipureintro; simp [isPut]
    · rw [decide_false_of isPut]
      wp_auto
      iframe
      ipureintro; simp [isPut]
  by_cases counts : r.method = go!"PUT" ∨ r.method = go!"POST"
  case neg =>
    -- another method
    rw [decide_false_of counts]
    wp_auto
    wp_apply wp_ResponseWriter_WriteHeader w _ 405 (by decide) $$ Hw as Hw
    wp_apply wp_ResponseWriter_AddHeader w _ ⟨go!"Allow", go!"POST, PUT"⟩ (by decide) $$ Hw as Hw
    wp_apply wp_ResponseWriter_Write $$ Hw as Hw
    iapply HΦ
    isplitl
    · iright; ileft
      iexists [], Upload.notAllowed
      iframe Hreading
      isplitl
      · iapply is Upload.notAllowed _ (by decide) $$ Hw
      isplitr
      · ipureintro; decide
      iapply UploadRules.mayGiveEarly (rules := Upload.rules) (seen := { r with body := [] })
        ⟨fun right => counts (by rw [put, post]; exact right.2), .inr rfl⟩
    · itrivial
  rw [decide_true_of counts]
  wp_auto
  have counts : Upload.Counts r := ⟨here.trans target, by rw [← put, ← post]; exact counts⟩
  ihave HI : (∃ got : Bytes, "lines" ∷ lines_ptr ↦ W64 (got.count 0x0a : Int) ∗
      "size" ∷ size_ptr ↦ W64 (got.length : Int) ∗ "Hreading" ∷ reading got ∗
      "%Hgot" ∷ ⌜got.length < 2 ^ 64⌝ : IProp GF) $$ [lines size Hreading]
  · iexists []
    iframe
    ipureintro; decide
  wp_for HI
  iunfold canRead at Hread
  ihave #Hread' := Hread $$ %got
  wp_apply Hread' $$ Hreading as %part %ok Hpart
  icases Hpart with (⟨⟨%Hok, %more, %fits⟩, Hreading⟩ | ⟨⟨%Hok, %whole⟩, -, Htaken, -⟩ |
    ⟨%Hok, Hlost⟩)
  · -- a part of the body
    subst Hok
    wp_auto
    rw [decide_false_of more]
    wp_auto
    wp_apply wp_newlines part (by rw [List.length_append] at fits; omega)
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as -
    wp_for_post
    iframe
    iexists got ++ part
    rw [show W64 (got.count 0x0a : Int) + W64 (part.count 0x0a : Int) =
        W64 ((got ++ part).count 0x0a : Int) by rw [List.count_append]; word,
      show W64 (got.length : Int) + W64 (part.length : Int) = W64 ((got ++ part).length : Int) by
        rw [List.length_append]; word]
    iframe
    ipureintro; exact fits
  · -- the end of the body
    subst Hok whole
    wp_auto
    wp_for_post
    wp_apply wp_FormatUint
    wp_apply wp_FormatUint
    wp_apply wp_ResponseWriter_Write $$ Hw as Hw
    have lines : got.count 0x0a < 2 ^ 64 := Nat.lt_of_le_of_lt List.count_le_length Hgot
    iapply HΦ
    isplitl
    · ileft
      iexists got, { status := 200, body := Upload.report got }, false
      isplitl
      · iapply (ownStreamWriter_false _ _ _).2
        iframe Htaken
        iapply is _ _ (congrArg (Response.mk 200 []) ?_) $$ Hw
        rw [Upload.report, show uint.nat (W64 (got.count 0x0a : Int)) = got.count 0x0a by word,
          show uint.nat (W64 (got.length : Int)) = got.length by word,
          show ascii " lines, " = go!" lines, " by decide,
          show ascii " bytes\n" = go!" bytes\n" by decide]
        simp only [List.nil_append, List.append_assoc]
      isplitr
      · ipureintro
        exact ⟨⟨(by decide : 200 ≤ 200), (by decide : 200 ≤ 599), fun h => by cases h⟩, by simp⟩
      iapply UploadRules.mayGive (rules := Upload.rules) (r := { r with body := got })
        (.inl ⟨counts, rfl⟩)
    · itrivial
  · -- the rest does not come
    subst Hok
    wp_auto
    wp_for_post
    iapply HΦ
    isplitl
    · iright; iright; iexact Hlost
    · itrivial

/-! ## The program -/

omit [HasExt tcpExt] in
theorem wp_fail (message : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! fail)) (Val #message)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

/-- The limits of the server: the default ones, but a body may have 2^40 bytes (1 TiB). -/
def limits : Limits := { Limits.default with body := 2 ^ 40 }

theorem wp_main :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.upload ∗
        uploadInv limits (.ofRules Upload.rules) }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as #Hhttp
  wp_apply wandler.wp_Listen as %l %ok _
  cases ok
  · wp_auto
    wp_apply wp_fail
    iapply HΦ; itrivial
  wp_auto
  wp_alloc c as Hfields
  iStructNamed Hfields
  ipersist path
  ihave #Hhandler := counter_isUploadHandler c $$ [] [path]
  · iPkgInit
  · unfold isCounter; iexact path
  ihave #Hlog := isLog_nil
  wp_apply wandler.wp_ServeUploads (fun _ => iprop(True)) (.ofRules Upload.rules) l
    (interface.mk (go.PointerType counter.ty) #c) _ $$ []
  · rw [show limitsOf _ = limits from rfl]
    iframe #
  iapply HΦ; itrivial

/-! ## The whole program: the packages, then `main` -/

theorem wp_initialize' (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.upload table) :
    {{ ownInitializing table }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.upload }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wandler.tcp.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Htcp⟩
  wp_apply wandler.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hwandler⟩
  iframe Hown
  is_pkg_init_finish

/-- What each package has after its initialization. -/
def table (package : GoString) : IProp GF :=
  if package = pkg_id.github_com.iasakura.wandler.cmd.upload then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.upload
  else if package = pkg_id.github_com.iasakura.wandler then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler
  else if package = pkg_id.github_com.iasakura.wandler.tcp then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.tcp
  else if package = pkg_id.github_com.iasakura.wandler.hpack then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.hpack
  else if package = pkg_id.github_com.iasakura.wandler.h2 then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.h2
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

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx hG sem package_sem in
theorem table_ok :
    GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.upload (table (GF := GF)) := by
  have h1 : table (GF := GF) pkg_id.github_com.iasakura.wandler.cmd.upload = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler = isPkgInit _ := rfl
  have h3 : table (GF := GF) pkg_id.github_com.iasakura.wandler.tcp = isPkgInit _ := rfl
  have hpack : table (GF := GF) pkg_id.github_com.iasakura.wandler.hpack = isPkgInit _ := rfl
  have h2' : table (GF := GF) pkg_id.github_com.iasakura.wandler.h2 = isPkgInit _ := rfl
  have h4 : table (GF := GF) pkg_id.sync = isPkgInit _ := rfl
  have h5 : table (GF := GF) pkg_id.sync.atomic = isPkgInit _ := rfl
  have h6 : table (GF := GF) pkg_id.internal.gomodel = isPkgInit _ := rfl
  have h7 : table (GF := GF) pkg_id.internal.race = isPkgInit _ := rfl
  have h8 : table (GF := GF) pkg_id.internal.sync = isPkgInit _ := rfl
  have h9 : table (GF := GF) pkg_id.internal.synctest = isPkgInit _ := rfl
  have h10 : table (GF := GF) pkg_id.unsafe = isPkgInit _ := rfl
  repeat' first | exact trivial | assumption | refine ⟨?_, ?_⟩

/-- What Go runs. -/
def program : Expr :=
  Seq (App (Val initialize') (Val #()))
    (App (App (Val (GoInstruction (FuncResolve main []))) (Val #())) (Val #()))

theorem wp_program :
    ⊢@{IProp GF} uploadInv limits (.ofRules Upload.rules) -∗ ownGoState ∅ -∗
      WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro #Hhttp Hgs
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
  wp_apply wp_main
  · iframe #
  ipureintro; rfl

end proof

/-! ## Every execution of the program -/

section executions
attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasTcp

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [Assumptions]
  {history : List NetEvent} {threads : List Expr} {machine : CfgState}

theorem program_adequate (execution : Execution program history threads machine) :
    (Wf (wholeOf (streamIn (uploadsOf limits history))) ∧
      InOrder (wholeOf (streamIn (uploadsOf limits history))) ∧
      Upload.rules.Follows (uploadsOf limits history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread := by
  refine uploads_adequacy Upload.rules limits program (fun {hG} sameContext => ?_) execution
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  exact wp_program

/-- What clients see of the complete requests is what the framework promises to every application
(`Wf`, `InOrder`), and all answers follow the rules of this one. -/
theorem program_correct (execution : Execution program history threads machine) :
    Wf (wholeOf (streamIn (uploadsOf limits history))) ∧
      InOrder (wholeOf (streamIn (uploadsOf limits history))) ∧
      Upload.rules.Follows (uploadsOf limits history) :=
  (program_adequate execution).1

theorem program_safe (execution : Execution program history threads machine) :
    ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  (program_adequate execution).2

/-- A response with the status 200 to the request `i` is sent only if all of the request has
arrived, and it has the right numbers of lines and bytes for the whole body, however long the body
is and in whatever pieces it arrived. -/
theorem counted (execution : Execution program history threads machine) {i : ReqId}
    {response : Response} (sent : .resp i response ∈ wholeOf (streamIn (uploadsOf limits history)))
    (ok : response.status = 200) :
    ∃ r : Wandler.Request, .req i r ∈ wholeOf (streamIn (uploadsOf limits history)) ∧
      Upload.Counts r ∧ response.body = Upload.report r.body :=
  Upload.counted (program_correct execution).2.2 sent ok

/-- What the server sends of a response to a request that is not complete belongs to a refusal, and
the request is not one that the server counts. So a client whose upload is cut gets no numbers. -/
theorem early_refused (execution : Execution program history threads machine) {i : ReqId}
    {left : Seen} (sent : .early i left ∈ uploadsOf limits history) :
    (left.head.status = 404 ∨ left.head.status = 405) ∧
      ∃ r : Wandler.Request, arrivedIn (uploadsOf limits history) i = some r ∧
        ¬ Upload.Counts r :=
  Upload.early_refused (program_correct execution).2.2 sent

end executions

end github_com.iasakura.wandler.cmd.upload

end Perennial
