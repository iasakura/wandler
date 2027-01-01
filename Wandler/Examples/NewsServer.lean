/-
The program `cmd/news/main.go`: a board of messages, whose clients read along while messages come.

Its handlers send their response in parts (`ResponseWriter.Flush`). The last section has theorems
about the executions of the program, which the operational semantics of Go defines (`Execution`,
Wandler/App/Adequacy.lean). They do not mention Iris, and speak of the history with the parts of
responses, in the version of HTTP that each client speaks (`streamAllOf`,
Wandler/Http/VersionsStream.lean):

* `program_correct`: the HTTP history is well-formed, and one run of the model `newsApp` explains all
  that clients have.
* `program_safe`: no thread panics or gets stuck.
* `one_board`: at every moment there is one list of messages, each posted by a client, and who reads
  along has a beginning of its events (`Explains`, Wandler/Examples/News.lean).
-/
module

public import Perennial.Proof.sync.Link
public import Wandler.App.ServerStreams
public import Wandler.Examples.News
public import Wandler.Proof.Init
public import Wandler.Proof.Render
public import Wandler.Proof.ServeAll
public import Wandler.Proof.StreamApp
public import Wandler.Proof.Url
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.news

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Wandler.News

open Perennial

instance (page : Bytes) : Pos.Countable (newsApp page).State :=
  inferInstanceAs (Pos.Countable (List Bytes))
instance (page : Bytes) : Pos.Countable (newsApp page).Result :=
  inferInstanceAs (Pos.Countable (List Bytes))

end Wandler.News

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.news

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

/-- The page that the program serves. -/
def thePage : GoString :=
  go!"<!DOCTYPE html>\n<title>News</title>\n<form><input name=\"message\" autofocus><button>Post</button></form>\n<ul></ul>\n<script>\nnew EventSource(\"/events\").onmessage = event => {\n  const item = document.createElement(\"li\")\n  item.textContent = event.data\n  document.querySelector(\"ul\").append(item)\n}\ndocument.querySelector(\"form\").onsubmit = event => {\n  event.preventDefault()\n  fetch(\"/messages\", {method: \"POST\", body: event.target.message.value})\n  event.target.reset()\n}\n</script>\n"

/-- What the program implements. -/
abbrev boardApp : Wandler.App := News.newsApp thePage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.news.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.news :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.news :=
  build_get_is_pkg_init_wf

/-! ## Lines and numbers -/

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx hG sem package_sem in
theorem numberOf_eq (id : Bytes) :
    News.numberOf id = if id.length ≤ 18 ∧ id.all Byte.isDigit = true then digitsFrom 0 id else 0 := by
  unfold News.numberOf Bytes.toNat? digitsFrom
  by_cases short : id.length ≤ 18
  · by_cases digits : id.all Byte.isDigit = true
    · by_cases empty : id = []
      · subst empty; rfl
      · rw [ite_eq_left short, ite_eq_left ⟨empty, digits⟩, ite_eq_left ⟨short, digits⟩]; rfl
    · rw [ite_eq_left short, ite_eq_right fun h => digits h.2, ite_eq_right fun h => digits h.2]; rfl
  · rw [ite_eq_right short, ite_eq_right fun h => short h.1]

omit [HasExt tcpExt] in
theorem wp_isLine (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isLine)) (Val #s))
    {{ RET #(decide (News.IsLine s)); True }} := by
  wp_start
  wp_auto
  ihave HI : (∃ pre post : GoString, "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hsplit" ∷ ⌜s = pre ++ post⌝ ∗ "%Hpre" ∷ ⌜News.IsLine pre⌝ : IProp GF) $$ [i]
  · iexists [], s
    iframe
    ipureintro; exact ⟨rfl, by simp [News.IsLine]⟩
  wp_for HI
  subst Hsplit
  wp_apply wp_string_len as %Hl
  cases post with
  | nil =>
    rw [loop_end]
    wp_auto
    rw [List.append_nil, decide_eq_true Hpre]
    iapply HΦ
    itrivial
  | cons b post =>
    rw [loop_body Hl]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    have Hnot (h : b = 10 ∨ b = 13) : ¬ News.IsLine (pre ++ b :: post) := by
      rcases h with rfl | rfl <;> simp [News.IsLine]
    by_cases Hfeed : b = W8 10
    · rw [decide_eq_true Hfeed]
      wp_auto
      wp_for_post
      rw [decide_eq_false (Hnot (.inl Hfeed))]
      iapply HΦ
      itrivial
    rw [decide_eq_false Hfeed]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    by_cases Hreturn : b = W8 13
    · rw [decide_eq_true Hreturn]
      wp_auto
      wp_for_post
      rw [decide_eq_false (Hnot (.inr Hreturn))]
      iapply HΦ
      itrivial
    rw [decide_eq_false Hreturn]
    wp_auto
    wp_for_post
    iframe
    iexists pre ++ [b], post
    rw [next_index]
    iframe
    ipureintro
    refine ⟨by simp, ?_, ?_⟩ <;> simp only [List.mem_append, List.mem_singleton, not_or]
    · exact ⟨Hpre.1, fun h => Hfeed h.symm⟩
    · exact ⟨Hpre.2, fun h => Hreturn h.symm⟩

omit [HasExt tcpExt] in
theorem wp_decimal (n : w64) :
    {{ (True : IProp GF) }} (App (Val (@! decimal)) (Val #n))
    {{ RET #(Bytes.ofNat (uint.nat n)); (True : IProp GF) }} := by
  generalize hm : uint.nat n = m
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
  wp_start
  wp_auto
  by_cases hn : m < 10
  · rw [decide_true_of (by word)]
    wp_auto
    rw [digit_slice (by omega), hm]
    wp_auto
    iapply HΦ
    ipureintro; trivial
  · rw [decide_false_of (by word)]
    wp_auto
    wp_apply ih (m / 10) (by omega) (n / W64 10) (by word)
    rw [digit_slice (by word), show uint.nat (n % W64 10) = m % 10 by word]
    wp_auto
    rw [← ofNat_step m (by omega)]
    iapply HΦ
    ipureintro; trivial

omit [HasExt tcpExt] in
theorem wp_number (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! number)) (Val #s))
    {{ (n : w64), RET #n; ⌜uint.nat n = News.numberOf s⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_string_len as %Hl
  by_cases Hlong : 18 < s.length
  · rw [decide_true_of (by word)]
    wp_auto
    iapply HΦ
    ipureintro
    rw [News.numberOf, ite_eq_right (by omega)]; rfl
  rw [decide_false_of (by word)]
  wp_auto
  ihave HI : (∃ (pre post : GoString) (n : w64), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "n" ∷ n_ptr ↦ n ∗ "%Hsplit" ∷ ⌜s = pre ++ post⌝ ∗
      "%Hdigits" ∷ ⌜pre.all Byte.isDigit = true⌝ ∗
      "%Hn" ∷ ⌜uint.nat n = digitsFrom 0 pre⌝ ∗
      "%Hsmall" ∷ ⌜digitsFrom 0 pre < 10 ^ pre.length⌝ : IProp GF) $$ [i n]
  · iexists [], s, W64 0
    iframe
    ipureintro; simp [digitsFrom]
  wp_for HI
  subst Hsplit
  wp_apply wp_string_len as -
  cases post with
  | nil =>
    rw [loop_end]
    wp_auto
    iapply HΦ
    ipureintro
    rw [Hn, List.append_nil]
    rw [List.append_nil] at Hlong
    rw [numberOf_eq, ite_eq_left ⟨by omega, Hdigits⟩]
  | cons b post =>
    rw [loop_body Hl]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    have Hnone (h : Byte.isDigit b = false) : News.numberOf (pre ++ b :: post) = 0 := by
      rw [numberOf_eq, ite_eq_right (by simp [h])]
    by_cases Hless : b.toNat < 48
    · rw [decide_true_of (by word)]
      wp_auto
      wp_for_post
      iapply HΦ
      ipureintro
      rw [Hnone (by simp [Byte.isDigit]; omega)]; rfl
    rw [decide_false_of (by word)]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    by_cases Hmore : 57 < b.toNat
    · rw [decide_true_of (by word)]
      wp_auto
      wp_for_post
      iapply HΦ
      ipureintro
      rw [Hnone (by simp [Byte.isDigit]; omega)]; rfl
    rw [decide_false_of (by word)]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_for_post
    iframe
    have Hnext : digitsFrom 0 (pre ++ [b]) = 10 * digitsFrom 0 pre + (b.toNat - 48) := by
      simp [digitsFrom]
    have Hpower : 10 ^ (pre.length + 1) ≤ 10 ^ 18 :=
      Nat.pow_le_pow_right (by decide) (by simp at Hlong; omega)
    rw [Nat.pow_succ] at Hpower
    iexists pre ++ [b], post, _
    rw [next_index]
    iframe
    ipureintro
    refine ⟨by simp, ?_, ?_, ?_⟩
    · rw [List.all_append, Hdigits]
      simp [Byte.isDigit]; omega
    · rw [Hnext, ← Hn]; word
    · rw [Hnext, List.length_append, List.length_singleton, Nat.pow_succ]; omega

/-! ## The board -/

variable (names : AppNames)

/-- What `mu` protects: the messages, which are the state of the model, and the field `ticks`. -/
def boardInv (b : Loc) : IProp GF :=
  iprop(∃ (messages : List GoString) (s : GoSlice) (ticks : w64),
    "Hmessages" ∷ b.[board, go!"messages"] ↦ s ∗ "Hs" ∷ s ↦* messages ∗
    "Hcap" ∷ ownSliceCap GoString s (DFrac.own 1) ∗
    "Hticks" ∷ b.[board, go!"ticks"] ↦ ticks ∗
    "Hstate" ∷ boardApp.modelState names messages)

def isBoard (b : Loc) : IProp GF :=
  iprop(∃ (mu changed : Loc) (γ : internal.sync.LockNames),
    "#HmuField" ∷ b.[board, go!"mu"] ↦□ mu ∗
    "#HchangedField" ∷ b.[board, go!"changed"] ↦□ changed ∗
    "#Hmu" ∷ sync.isMutex γ mu (boardInv names b) ∗
    "#Hchanged" ∷ sync.isCond changed (interface.mk (go.GoType.PointerType sync.Mutex.ty) #mu) ∗
    "#Happ" ∷ boardApp.isApp names)

instance isBoard_persistent (b : Loc) : Persistent (isBoard (GF := GF) names b) := by
  unfold isBoard named; infer_instance

theorem wp_tick (b : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.news ∗ isBoard names b }}
      (App (Val (b @!! go.GoType.PointerType board.ty @!! go!"tick")) (Val #()))
    {{ RET #(); True }} := by
  wp_start as #Hboard
  unfold isBoard
  iNamed Hboard
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  unfold boardInv
  iNamed Hinv
  wp_auto
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hmessages Hs Hcap Hticks Hstate]
  · inext
    iexists messages, s, _
    iframe
  wp_apply sync.Cond.wp_Broadcast $$ Hchanged
  iapply HΦ; itrivial

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx hG sem package_sem in
theorem created_valid (number : Nat) : (News.created number).Valid :=
  ⟨⟨show 200 ≤ 201 by decide, show 201 ≤ 599 by decide, fun h => by cases h⟩,
    fun _ h => by cases h⟩

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx hG sem package_sem in
theorem eventStream_valid (events : Bytes) : (News.eventStream events).Valid :=
  ⟨⟨show 200 ≤ 200 by decide, show 200 ≤ 599 by decide, fun h => by cases h⟩,
    (by decide : ∀ field ∈ (News.eventStream []).fields,
      field.Addable ∧ Bytes.toLower field.name = field.name)⟩

section request
variable (requestId : ReqId) (request : Wandler.Request) (taken : Option Response → IProp GF)

/-- `POST /messages`, for a request whose model is at its beginning. -/
theorem wp_post (b w : Loc) (isPost : News.IsPost request) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.news ∗
        isBoard names b ∗ ownStreamWriter taken false w .initial ∗
        boardApp.remaining names requestId (News.newsProcedure thePage request) }}
      (App (App (Val (b @!! go.GoType.PointerType board.ty @!! go!"post")) (Val #w))
        (Val #request.body))
    {{ (response : Response), RET #(); ownStreamWriter taken false w response ∗ ⌜response.Valid⌝ ∗
        boardApp.remaining names requestId (.respond response) }} := by
  wp_start as ⟨#Hboard, Hw, Hleft⟩
  unfold isBoard News.newsProcedure
  rw [ite_eq_left isPost]
  iNamed Hboard
  wp_auto
  wp_apply wp_isLine
  by_cases Hline : News.IsLine request.body
  rotate_left
  · rw [decide_eq_false Hline, ite_eq_right Hline]
    wp_auto
    wp_apply wandler.wp_stream_WriteHeader taken w _ 400 (by omega) $$ [$Hw] as Hw
    wp_apply wandler.wp_stream_Write taken false w _ $$ [$Hw] as Hw
    iapply HΦ $$ %News.notALine
    iframe
    ipureintro; decide
  rw [decide_eq_true Hline, ite_eq_left Hline]
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  unfold boardInv
  iNamed Hinv
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %new ⟨Hnew, -⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hs $Hcap $Hnew] as %s' ⟨Hs, Hcap, -⟩
  ihave %Hlen := ownSlice_len $$ Hs
  imod boardApp.commit names (fun _ _ => CoPset.mem_full) requestId (.post request.body) _
    messages (messages ++ [request.body]) (messages ++ [request.body]) ⟨rfl, rfl⟩
    $$ Happ Hstate Hleft with ⟨Hstate, Hleft⟩
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hmessages Hs Hcap Hticks Hstate]
  · inext
    iexists messages ++ [request.body], s', ticks
    iframe
  wp_apply sync.Cond.wp_Broadcast $$ Hchanged
  wp_apply wandler.wp_stream_WriteHeader taken w _ 201 (by omega) $$ [$Hw] as Hw
  wp_apply wp_decimal
  wp_apply wandler.wp_stream_Write taken false w _ $$ [$Hw] as Hw
  iapply HΦ $$ %(News.created (messages ++ [request.body]).length)
  rw [show uint.nat s'.len = (messages ++ [request.body]).length by word]
  iframe
  ipureintro; exact created_valid _

/-- The events of the messages after the first `seen` ones are written, as soon as there is one. -/
theorem wp_read (b w : Loc) (flushed : Bool) (rounds : Nat) (seen : w64) (sent : Bytes) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.news ∗
        isBoard names b ∗ ownStreamWriter taken flushed w (News.eventStream sent) ∗
        boardApp.remaining names requestId (News.follow (rounds + 1) (uint.nat seen) sent) }}
      (App (App (Val (b @!! go.GoType.PointerType board.ty @!! go!"read")) (Val #w)) (Val #seen))
    {{ (count : w64) (sent' : Bytes), RET #count;
        ownStreamWriter taken flushed w (News.eventStream sent') ∗
        boardApp.remaining names requestId
          (if count = seen then .respond (News.eventStream sent')
            else News.follow rounds (uint.nat count) sent') }} := by
  wp_start as ⟨#Hboard, Hw, Hleft⟩
  unfold isBoard
  iNamed Hboard
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  iunfold boardInv at Hinv
  iNamed Hinv
  wp_auto
  ihave HI : ("Hlocked" ∷ sync.ownMutex γ mu ∗ "Hinv" ∷ boardInv names b : IProp GF)
    $$ [Hlocked Hmessages Hs Hcap Hticks Hstate]
  · iframe Hlocked
    unfold boardInv
    iexists messages, s, ticks
    iframe
  wp_for HI
  iunfold boardInv at Hinv
  icases Hinv with ⟨%now, %s', %ticks', Hinv⟩
  iNamedSuffix Hinv "'"
  wp_auto
  -- whether to wait: if not, it does not matter why
  iapply wp_wand (Φ := fun v => iprop(∃ more : Bool, ⌜v = #more⌝ ∗
      "b" ∷ b_ptr ↦ b ∗ "began" ∷ began_ptr ↦ ticks ∗
      "Hticks'" ∷ b.[board, go!"ticks"] ↦ ticks')) $$ [b began «Hticks'»]
  · by_cases Hsame : s'.len = seen
    · rw [decide_eq_true Hsame]
      wp_auto
      iexists _
      iframe
      ipureintro; rfl
    · rw [decide_eq_false Hsame]
      wp_auto
      iexists _
      iframe
      ipureintro; rfl
  iintro %v ⟨%more, %Hmore, Hcond⟩
  subst Hmore
  iNamed Hcond
  cases more with
  | true =>
    rw [ite_eq_left (by simp)]
    wp_auto
    ihave #Hlocker := sync.Mutex_is_Locker γ mu (boardInv names b) $$ [] Hmu
    · iPkgInit
    wp_apply sync.Cond.wp_Wait changed _ iprop(sync.ownMutex γ mu ∗ boardInv names b)
      $$ [$Hchanged $Hlocker $Hlocked «Hmessages'» «Hs'» «Hcap'» «Hticks'» «Hstate'»]
      as ⟨Hlocked, Hinv⟩
    · unfold boardInv
      iexists now, s', ticks'
      iframe
    wp_for_post
    iframe
    isplitl [Hlocked]
    · iexact Hlocked
    · iexact Hinv
  | false =>
  rw [ite_eq_right (by simpa using fun h => by cases go.intoVal_inj h), ite_eq_left (by simp)]
  wp_auto
  ihave %Hlen := ownSlice_len $$ «Hs'»
  -- the handler looks at the board
  rw [show News.follow (rounds + 1) (uint.nat seen) sent = .perform .read fun messages =>
    if messages.length = uint.nat seen then .respond (News.eventStream sent)
    else News.follow rounds messages.length (sent ++ News.eventsAfter
      (if messages.length < uint.nat seen then 0 else uint.nat seen) messages) from rfl]
  imod boardApp.commit names (fun _ _ => CoPset.mem_full) requestId .read _ now now now ⟨rfl, rfl⟩
    $$ Happ «Hstate'» Hleft with ⟨Hstate, Hleft⟩
  -- the first message to send
  wp_join iprop(∃ start : w64, "seen" ∷ seen_ptr ↦ start ∗
    "%Hstart" ∷ ⌜uint.nat start = if now.length < uint.nat seen then 0 else uint.nat seen⌝)
    with [seen] as Hseen
  · iexists W64 0
    iframe
    ipureintro
    rw [ite_eq_left (by word)]; rfl
  · iexists seen
    iframe
    ipureintro
    rw [ite_eq_right (by word)]
  icases Hseen with ⟨%start, seen, %Hstart⟩
  rw [← Hstart]
  have Hthere : uint.nat start ≤ now.length := by rw [Hstart]; split <;> omega
  wp_auto
  ihave HI : (∃ (written left : List GoString) (i : w64),
      "i" ∷ i_ptr ↦ i ∗ "%Hi" ∷ ⌜uint.nat i = uint.nat start + written.length⌝ ∗
      "%Hsplit" ∷ ⌜now.drop (uint.nat start) = written ++ left⌝ ∗
      "Hw" ∷ ownStreamWriter taken flushed w
        (News.eventStream (sent ++ News.eventsFrom (uint.nat start + 1) written)) ∗
      "Hs'" ∷ s' ↦* now : IProp GF) $$ [i Hw «Hs'»]
  · iexists [], now.drop (uint.nat start), start
    rw [show sent ++ News.eventsFrom (uint.nat start + 1) [] = sent from List.append_nil _]
    iframe
    ipureintro; simp
  wp_for HI
  have Hsum : uint.nat start + written.length + left.length = now.length := by
    have := congrArg List.length Hsplit
    simp at this; omega
  cases left with
  | nil =>
    simp only [List.length_nil] at Hsum
    rw [List.append_nil] at Hsplit
    rw [decide_eq_false (show ¬ uint.Z i < uint.Z s'.len by word)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked «Hmessages'» «Hs'» «Hcap'» «Hticks'» Hstate]
    · inext
      unfold boardInv
      iexists now, s', ticks'
      iframe
    iapply HΦ $$ %_ %(sent ++ News.eventsAfter (uint.nat start) now)
    rw [show News.eventsFrom (uint.nat start + 1) written = News.eventsAfter (uint.nat start) now by
      rw [← Hsplit]; rfl]
    iframe Hw
    by_cases Hsame : now.length = uint.nat seen
    · rw [ite_eq_left Hsame, ite_eq_left (show s'.len = seen by word)]
      rw [ite_eq_right (by omega)] at Hstart
      rw [show News.eventsAfter (uint.nat start) now = [] by
        rw [News.eventsAfter, List.drop_eq_nil_of_le (by omega)]; rfl, List.append_nil]
      iexact Hleft
    · rw [ite_eq_right Hsame, ite_eq_right (show s'.len ≠ seen by rintro rfl; exact Hsame (by word)),
        show uint.nat s'.len = now.length by word]
      iexact Hleft
  | cons message left =>
    simp only [List.length_cons] at Hsum
    rw [decide_eq_true (show uint.Z i < uint.Z s'.len by word), ite_eq_left rfl]
    wp_auto
    wp_apply wp_decimal
    rw [ite_eq_left (show 0 ≤ sint.Z i ∧ sint.Z i < sint.Z s'.len by word)]
    have Hthis : now[uint.nat start + written.length]? = some message := by
      rw [← List.getElem?_drop, Hsplit]; simp
    wp_apply wp_load_slice_index s' _ _ _ message (by word) $$ [«Hs'»] as Hs
    · iframe «Hs'»
      ipureintro
      rw [show (sint.Z i).toNat = uint.nat start + written.length by word, Hthis]
    wp_apply wandler.wp_stream_Write taken flushed w _ $$ [$Hw] as Hw
    wp_for_post
    iframe
    iexists written ++ [message], left, _
    iframe
    rw [show uint.nat (i + W64 1) = uint.nat start + 1 + written.length by word]
    isplitr
    · ipureintro; simp; word
    isplitr
    · ipureintro; rw [Hsplit]; simp
    rw [News.eventsFrom_append, show News.eventsFrom (uint.nat start + 1 + written.length) [message] =
      ascii "id: " ++ Bytes.ofNat (uint.nat start + 1 + written.length) ++ ascii "\ndata: " ++
        message ++ ascii "\n\n" from List.append_nil _, show ascii "id: " = go!"id: " by decide,
      show ascii "\ndata: " = go!"\ndata: " by decide, show ascii "\n\n" = go!"\n\n" by decide]
    unfold News.eventStream
    simp only [List.append_assoc]
    iexact Hw

/-- `GET /events`: the response goes on while messages come. -/
theorem wp_follow (lost : IProp GF) (b w : Loc) (seen : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.news ∗
        isBoard names b ∗
        canFlush (StreamContract.ofApp boardApp names).mayGive requestId request taken lost w ∗
        ownStreamWriter taken false w (News.eventStream []) ∗
        boardApp.remaining names requestId (News.follow 1000 (uint.nat seen) []) }}
      (App (App (Val (b @!! go.GoType.PointerType board.ty @!! go!"follow")) (Val #w)) (Val #seen))
    {{ RET #();
        (∃ (sent : Bytes) (flushed : Bool), ownStreamWriter taken flushed w (News.eventStream sent) ∗
          boardApp.remaining names requestId (.respond (News.eventStream sent))) ∨ lost }} := by
  wp_start as ⟨#Hboard, #Hflush, Hw, Hleft⟩
  wp_auto
  ihave HI : (∃ (parts rounds : Nat) (now : w64) (flushed : Bool) (sent : Bytes),
      "parts" ∷ parts_ptr ↦ W64 (parts : Int) ∗ "seen" ∷ seen_ptr ↦ now ∗
      "%Hparts" ∷ ⌜parts + rounds = 1000⌝ ∗
      "Hw" ∷ ownStreamWriter taken flushed w (News.eventStream sent) ∗
      "Hleft" ∷ boardApp.remaining names requestId
        (News.follow rounds (uint.nat now) sent) : IProp GF) $$ [parts seen Hw Hleft]
  · iexists 0, 1000, seen, false, []
    iframe
    ipureintro; rfl
  wp_for HI
  cases rounds with
  | zero =>
    rw [loop_off (by word)]
    wp_auto
    iapply HΦ
    ileft
    iexists sent, flushed
    iframe
  | succ rounds =>
    rw [loop_on (by word)]
    wp_auto
    wp_apply wandler.wp_Flush_ofApp boardApp names requestId request taken lost w flushed
      (News.eventStream sent) _ (eventStream_valid sent) (News.mayShow_follow _ _ sent)
      $$ [$Hflush $Hw $Hleft] as %ok Hdone
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      wp_for_post
      iapply HΦ
      iright
      iexact Hdone
    | true =>
    simp only [↓reduceIte]
    icases Hdone with ⟨Hw, Hleft⟩
    wp_auto
    wp_apply wp_read names requestId taken b w true rounds now sent $$ [$Hpkg $Hboard $Hw $Hleft]
      as %count %sent' ⟨Hw, Hleft⟩
    by_cases Hsame : count = now
    · rw [decide_eq_true Hsame, ite_eq_left Hsame]
      wp_auto
      wp_for_post
      iapply HΦ
      ileft
      iexists sent', true
      iframe
    · rw [decide_eq_false Hsame, ite_eq_right Hsame]
      wp_auto
      wp_for_post
      iframe
      iexists parts + 1, rounds, count, true, sent'
      rw [show W64 (parts : Int) + W64 1 = W64 ((parts + 1 : Nat) : Int) by word]
      iframe
      ipureintro; omega

theorem ownStreamWriter_eq (flushed : Bool) (w : Loc) {response response' : Response}
    (same : response = response') :
    ownStreamWriter (GF := GF) taken flushed w response ⊢
      ownStreamWriter taken flushed w response' := by
  rw [same]

theorem wp_ServeHTTP (lost : IProp GF) (b w r : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.news ∗
        isBoard names b ∗ ownRequest r request ∗
        canFlush (StreamContract.ofApp boardApp names).mayGive requestId request taken lost w ∗
        ownStreamWriter taken false w .initial ∗
        boardApp.remaining names requestId (News.newsProcedure thePage request) }}
      (App (App (Val (b @!! go.GoType.PointerType board.ty @!! go!"ServeHTTP")) (Val #w)) (Val #r))
    {{ RET #();
        (∃ (response : Response) (flushed : Bool), ownStreamWriter taken flushed w response ∗
          ⌜response.Valid⌝ ∗ boardApp.remaining names requestId (.respond response)) ∨ lost }} := by
  wp_start as ⟨#Hboard, Hr, #Hflush, Hw, Hleft⟩
  unfold ownRequest
  icases Hr with ⟨%fields, %addr, Hr, Hfields⟩
  wp_auto
  wp_join (v := #(decide (News.IsPost request))) at (if: _ then _ else #false) with [r Hr]
  · by_cases Htarget : request.target = go!"/messages"
    · rw [decide_eq_true Htarget, show decide (News.IsPost request) =
        decide (request.method = go!"POST") from
          decide_eq_decide.2 ⟨fun h => h.1, fun h => ⟨h, Htarget⟩⟩]
      wp_auto
      iframe
      ipureintro; rfl
    · rw [decide_eq_false Htarget, show decide (News.IsPost request) = false from
        decide_eq_false fun h => Htarget h.2]
      wp_auto
      iframe
      ipureintro; rfl
  by_cases Hpost : News.IsPost request
  · rw [decide_eq_true Hpost]
    wp_auto
    wp_apply wp_post names requestId request taken b w Hpost $$ [$Hpkg $Hboard $Hw $Hleft]
      as %response Hdone
    iapply HΦ
    ileft
    iexists response, false
    iframe
  rw [decide_eq_false Hpost]
  wp_auto
  -- `/events`
  wp_join (v := #(decide (request.target = go!"/events" ∧
      (request.method = go!"GET" ∨ request.method = go!"HEAD")))) at (if: _ then _ else #false)
    with [r Hr]
  · by_cases Htarget : request.target = go!"/events"
    · rw [decide_eq_true Htarget]
      wp_auto
      by_cases Hget : request.method = go!"GET"
      · rw [decide_eq_true Hget]
        wp_auto
        iframe
        ipureintro; rw [decide_eq_true ⟨Htarget, .inl Hget⟩]
      · rw [decide_eq_false Hget]
        wp_auto
        iframe
        ipureintro
        rw [show decide (request.method = go!"HEAD") = decide (request.target = go!"/events" ∧
          (request.method = go!"GET" ∨ request.method = go!"HEAD")) from
            decide_eq_decide.2 ⟨fun h => ⟨Htarget, .inr h⟩, fun h => h.2.resolve_left Hget⟩]
    · rw [decide_eq_false Htarget, decide_eq_false fun h => Htarget h.1]
      wp_auto
      iframe
      ipureintro; rfl
  by_cases Hevents : request.target = go!"/events" ∧
      (request.method = go!"GET" ∨ request.method = go!"HEAD")
  · rw [decide_eq_true Hevents]
    wp_auto
    wp_apply wandler.wp_stream_AddHeader taken w _
      (⟨go!"Content-Type", go!"text/event-stream"⟩ : Wandler.Field) (by decide) $$ [$Hw] as Hw
    wp_apply wandler.wp_stream_AddHeader taken w _
      (⟨go!"Cache-Control", go!"no-store"⟩ : Wandler.Field) (by decide) $$ [$Hw] as Hw
    ihave Hw := ownStreamWriter_eq taken false w (response' := News.eventStream []) (by decide) $$ Hw
    unfold News.newsProcedure
    rw [ite_eq_right Hpost]
    by_cases Hget : request.method = go!"GET"
    · have Hfollow : News.IsFollow request := ⟨Hget, Hevents.1⟩
      have Hlast : News.numberOf ((request.header go!"Last-Event-ID").headD []) =
        News.lastSeen request := rfl
      rw [decide_eq_true Hget, ite_eq_left Hfollow]
      wp_auto
      wp_apply wandler.wp_Request_Header r request go!"Last-Event-ID" $$ [Hr Hfields] as ⟨-, -⟩
      · unfold ownRequest
        iexists fields, addr
        iframe
      wp_apply wp_number as %seen %Hseen
      wp_apply wp_follow names requestId request taken lost b w seen
        $$ [$Hpkg $Hboard $Hflush $Hw Hleft] as Hdone
      · rw [Hseen, Hlast]
        iexact Hleft
      iapply HΦ
      icases Hdone with (⟨%sent, %flushed, Hw, Hleft⟩ | Hlost)
      · ileft
        iexists News.eventStream sent, flushed
        iframe
        ipureintro; exact eventStream_valid sent
      · iright; iexact Hlost
    · rw [decide_eq_false Hget, ite_eq_right fun h : News.IsFollow request => Hget h.1,
        ite_eq_left (show request.method = ascii "HEAD" ∧ request.target = ascii "/events" from
          ⟨Hevents.2.resolve_left Hget, Hevents.1⟩)]
      wp_auto
      iapply HΦ
      ileft
      iexists News.eventStream [], false
      iframe
      ipureintro; exact eventStream_valid []
  rw [decide_eq_false Hevents]
  wp_auto
  -- what is left of the model
  rw [show News.newsProcedure thePage request = .respond
      (if (request.method = ascii "GET" ∨ request.method = ascii "HEAD") ∧
        request.target = ascii "/" then News.pageResponse thePage else News.notFound) by
    unfold News.newsProcedure
    rw [ite_eq_right Hpost, ite_eq_right fun h : News.IsFollow request => Hevents ⟨h.2, .inl h.1⟩,
      ite_eq_right fun h : request.method = ascii "HEAD" ∧ request.target = ascii "/events" =>
        Hevents ⟨h.2, .inr h.1⟩]
    split <;> rfl]
  wp_join (v := #(decide (request.target = go!"/" ∧
      (request.method = go!"GET" ∨ request.method = go!"HEAD")))) at (if: _ then _ else #false)
    with [r Hr]
  · by_cases Htarget : request.target = go!"/"
    · rw [decide_eq_true Htarget]
      wp_auto
      by_cases Hget : request.method = go!"GET"
      · rw [decide_eq_true Hget]
        wp_auto
        iframe
        ipureintro; rw [decide_eq_true ⟨Htarget, .inl Hget⟩]
      · rw [decide_eq_false Hget]
        wp_auto
        iframe
        ipureintro
        rw [show decide (request.method = go!"HEAD") = decide (request.target = go!"/" ∧
          (request.method = go!"GET" ∨ request.method = go!"HEAD")) from
            decide_eq_decide.2 ⟨fun h => ⟨Htarget, .inr h⟩, fun h => h.2.resolve_left Hget⟩]
    · rw [decide_eq_false Htarget, decide_eq_false fun h => Htarget h.1]
      wp_auto
      iframe
      ipureintro; rfl
  by_cases Hpage : request.target = go!"/" ∧
      (request.method = go!"GET" ∨ request.method = go!"HEAD")
  · rw [decide_eq_true Hpage, ite_eq_left ⟨Hpage.2, Hpage.1⟩]
    wp_auto
    wp_apply wandler.wp_stream_AddHeader taken w _
      (⟨go!"Content-Type", go!"text/html; charset=utf-8"⟩ : Wandler.Field) (by decide)
      $$ [$Hw] as Hw
    wp_apply wandler.wp_stream_Write taken false w _ $$ [$Hw] as Hw
    ihave Hw := ownStreamWriter_eq taken false w (response' := News.pageResponse thePage)
      (by rfl) $$ Hw
    iapply HΦ
    ileft
    iexists News.pageResponse thePage, false
    iframe
    ipureintro
    exact ⟨⟨show 200 ≤ 200 by decide, show 200 ≤ 599 by decide, fun h => by cases h⟩,
      (by decide : ∀ field ∈ (News.pageResponse []).fields,
        field.Addable ∧ Bytes.toLower field.name = field.name)⟩
  · rw [decide_eq_false Hpage, ite_eq_right fun h => Hpage ⟨h.2, h.1⟩]
    wp_auto
    wp_apply wandler.wp_stream_WriteHeader taken w _ 404 (by omega) $$ [$Hw] as Hw
    wp_apply wandler.wp_stream_Write taken false w _ $$ [$Hw] as Hw
    iapply HΦ
    ileft
    iexists News.notFound, false
    iframe
    ipureintro; decide

end request

theorem isBoard_isStreamHandler (b : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.news -∗
      isBoard names b -∗
      isStreamHandler (fun _ => iprop(True)) (StreamContract.ofApp boardApp names).pre
        (StreamContract.ofApp boardApp names).mayGive
        (interface.mk (go.PointerType board.ty) #b) := by
  iintro #Hpkg #Hboard
  unfold isStreamHandler
  rw [show (StreamContract.ofApp boardApp names : StreamContract GF).pre = fun requestId request =>
    boardApp.remaining names requestId (News.newsProcedure thePage request) from rfl]
  iintro !> %w %r %requestId %request %q %taken %lost %Φ !> ⟨Hr, Hw, #Hflush, Hleft, -⟩ HΦ
  wp_apply wp_ServeHTTP names requestId request taken lost b w r
    $$ [$Hpkg $Hboard $Hr $Hflush $Hw $Hleft] as Hdone
  iapply HΦ
  isplitl [Hdone]
  · icases Hdone with (⟨%response, %flushed, Hw, Hvalid, Hleft⟩ | Hlost)
    · ileft
      iexists response, flushed
      iframe Hw Hvalid
      iapply wandler.ofApp_mayGive boardApp names requestId request response $$ Hleft
    · iright; iexact Hlost
  · itrivial

/-! ## The program -/

omit [HasExt tcpExt] in
theorem wp_fail (message : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! fail)) (Val #message)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] in
theorem wp_waitAWhile :
    {{ (True : IProp GF) }} (App (Val (@! waitAWhile)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

theorem wp_newBoard :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.news ∗
        boardApp.isApp names ∗ boardApp.modelState names [] }}
      (App (Val (@! newBoard)) (Val #()))
    {{ (b : Loc), RET #b; isBoard names b }} := by
  wp_start as ⟨#Happ, Hstate⟩
  wp_auto
  irename «$r0» => Hmu
  generalize «$r0_ptr» = mu at *
  iapply wp_fupd
  wp_apply sync.wp_NewCond as %changed #Hchanged
  irename «$r0» => Hfields
  generalize «$r0_ptr» = b at *
  iStructNamed Hfields
  ipersist mu
  ipersist changed
  imod sync.init_Mutex (boardInv names b) ⊤ mu $$ Hmu [messages ticks Hstate] with ⟨%γ, #Hmu⟩
  · inext
    unfold boardInv
    iexists [], slice.nil, W64 0
    iframe
    isplitl
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  imodintro
  iapply HΦ
  unfold isBoard
  iexists mu, changed, γ
  iframe #

theorem wp_main :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.news ∗
        streamInvAll Limits.default (PartsContract.ofApp boardApp names) ∗
        boardApp.isApp names ∗ boardApp.modelState names [] }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hhttp, #Happ, Hstate⟩
  wp_apply wandler.wp_Listen as %l %ok _
  cases ok
  · wp_auto
    wp_apply wp_fail
    iapply HΦ; itrivial
  wp_auto
  wp_apply wp_newBoard names $$ [$Hpkg $Happ $Hstate] as %b #Hboard
  ipersist b
  wp_apply wp_fork $$ []
  · wp_auto
    ihave HI : (True : IProp GF) $$ []
    · itrivial
    wp_for HI
    wp_apply wp_waitAWhile
    wp_apply wp_tick names b $$ [$Hpkg $Hboard]
    wp_for_post
    iframe
  wp_apply wandler.wp_ServeAll_stream (fun _ => iprop(True)) (PartsContract.ofApp boardApp names) l
    (interface.mk (go.PointerType board.ty) #b) _ $$ []
  · rw [limitsOf_zero]
    ihave #Hlog := isLog_nil
    iframe #
    rw [show (PartsContract.ofApp boardApp names : PartsContract GF).pre =
        (StreamContract.ofApp boardApp names).pre from rfl,
      show (PartsContract.ofApp boardApp names : PartsContract GF).toStream =
        StreamContract.ofApp boardApp names from rfl]
    iapply isBoard_isStreamHandler names b $$ [] Hboard
    iPkgInit
  iapply HΦ; itrivial

/-! ## The whole program: the packages, then `main` -/

theorem wp_initialize' (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.news table) :
    {{ ownInitializing table }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.news }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wandler.tcp.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Htcp⟩
  wp_apply wandler.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hwandler⟩
  wp_apply sync.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hsync⟩
  iframe Hown
  is_pkg_init_finish

/-- What each package has after its initialization. -/
def table (package : GoString) : IProp GF :=
  if package = pkg_id.github_com.iasakura.wandler.cmd.news then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.news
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
    GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.news (table (GF := GF)) := by
  have h1 : table (GF := GF) pkg_id.github_com.iasakura.wandler.cmd.news = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler = isPkgInit _ := rfl
  have h3 : table (GF := GF) pkg_id.github_com.iasakura.wandler.tcp = isPkgInit _ := rfl
  have hpack : table (GF := GF) pkg_id.github_com.iasakura.wandler.hpack = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler.h2 = isPkgInit _ := rfl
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
    ⊢@{IProp GF} streamInvAll Limits.default (PartsContract.ofApp boardApp names) -∗
      boardApp.isApp names -∗ boardApp.modelState names [] -∗ ownGoState ∅ -∗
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
attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasTcp

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [Assumptions]
  {history : List NetEvent} {threads : List Expr} {machine : CfgState}

theorem program_adequate (execution : Execution program history threads machine) :
    (Wf (historyOf Limits.default H2.hpack history) ∧
      boardApp.ProducesStream (streamAllOf Limits.default H2.hpack history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread := by
  refine boardApp.adequacy_stream_all Limits.default program
    (fun {hG} names sameContext => ?_) execution
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  exact wp_program names

/-- What clients see is what the framework promises to every application (`Wf`) and what the model
allows (`App.ProducesStream`), also of the responses that are not complete. The responses need not
be in the order of the requests, as they are in HTTP/1.1 (`InOrder`): in HTTP/2 they may leave in
any order. -/
theorem program_correct (execution : Execution program history threads machine) :
    Wf (historyOf Limits.default H2.hpack history) ∧
      boardApp.ProducesStream (streamAllOf Limits.default H2.hpack history) :=
  (program_adequate execution).1

theorem program_safe (execution : Execution program history threads machine) :
    ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  (program_adequate execution).2

/-- At every moment there is one list of messages that explains what all clients have: each was
posted by a request of its own, and whoever reads along has a beginning of the events of these
messages, after those that it said it has. -/
theorem one_board (execution : Execution program history threads machine) :
    ∃ board, News.Explains board (streamAllOf Limits.default H2.hpack history) := by
  obtain ⟨⟨wf, produces⟩, -⟩ := program_adequate execution
  exact News.explained (by rw [wholeOf_streamAllOf]; exact wf) produces

end executions

end github_com.iasakura.wandler.cmd.news

end Perennial
