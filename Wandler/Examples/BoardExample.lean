/-
# An example of what clients of examples/board see

`exampleNetwork` is what one client sent to `cmd/board`, and what it got back: Ann registers, logs in and writes a post, and
then somebody without a session asks for the list. The hypotheses of the theorems in `Wandler/Examples/BoardGuarantees.lean`
about lists and posts hold of this history, but the first one: that it is the history of an execution of the program is no
theorem. In its place, `example_serves` says that the model allows it.

The text of the post is `<b>hi</b>`. `example_shows` says that a browser shows these nine characters.
-/
module

public import Wandler.App.Example
public import Wandler.Examples.BoardGuarantees

@[expose] public section

noncomputable section

namespace Wandler.Board

open Perennial
open Perennial.github_com.iasakura.wandler.cmd.board (app)

/-- The fields of each answer that is a page. -/
def pageFields : List String :=
  ["content-type: text/html; charset=utf-8",
    "content-security-policy: default-src 'none'; style-src 'self'; img-src 'self'; form-action 'self'; " ++
      "frame-ancestors 'none'; base-uri 'none'",
    "x-content-type-options: nosniff", "cache-control: no-store"]

/-- How each page starts, with the title `title`. -/
def pageStart (title : String) : String :=
  r#"<!DOCTYPE html><html lang="en"><head><meta charset="utf-8"><title>"# ++ title ++
    r#"</title><meta name="viewport" content="width=device-width"><link rel="stylesheet" href="/style.css">"# ++
    r#"</head><body><header><a href="/">Board</a>"#

/-- The fields of a form with a name and a password. -/
def nameAndPassword : String :=
  r#"<label>Name<input name="name" type="text" required=""></label>"# ++
    r#"<label>Password<input name="password" type="password" required=""></label>"#

def exampleNetwork : List NetEvent :=
  [ .accept exampleConn,
    .recv exampleConn (message
      ["POST /register HTTP/1.1", "Host: board.test", "Content-Type: application/x-www-form-urlencoded",
        "Content-Length: 29"]
      "name=ann&password=long-enough"),
    .send exampleConn (message
      (["HTTP/1.1 201 ", "Content-Length: 857", "Date: Sat, 02 Jan 2027 09:10:52 GMT"] ++ pageFields)
      (pageStart "Log in" ++ r#"</header><main><p class="message">You are registered, and can log in now.</p>"# ++
        r#"<h2>Log in</h2><form method="post" action="/login">"# ++ nameAndPassword ++
        r#"<button>Log in</button></form><h2>New here?</h2><p class="hint">A name has up to 64 letters, digits, - "# ++
        r#"and _. A password has at least 8 characters.</p><form method="post" action="/register">"# ++
        nameAndPassword ++ "<button>Register</button></form></main></body></html>")),
    .recv exampleConn (message
      ["POST /login HTTP/1.1", "Host: board.test", "Content-Type: application/x-www-form-urlencoded",
        "Content-Length: 29"]
      "name=ann&password=long-enough"),
    .send exampleConn (message
      ["HTTP/1.1 303 ", "Content-Length: 0", "Date: Sat, 02 Jan 2027 09:10:52 GMT", "location: /",
        "set-cookie: token=K76VXGUPFPCFZEFH4ARG6BTMXZ; Path=/; HttpOnly; SameSite=Strict",
        "content-type: text/plain; charset=utf-8"]),
    .recv exampleConn (message
      ["POST /posts HTTP/1.1", "Host: board.test", "Cookie: token=K76VXGUPFPCFZEFH4ARG6BTMXZ",
        "Content-Type: application/x-www-form-urlencoded", "Content-Length: 24"]
      "text=%3Cb%3Ehi%3C%2Fb%3E"),
    .send exampleConn (message
      ["HTTP/1.1 303 ", "Content-Length: 0", "Date: Sat, 02 Jan 2027 09:10:52 GMT", "location: /",
        "content-type: text/plain; charset=utf-8"]),
    .recv exampleConn (message ["GET / HTTP/1.1", "Host: board.test"]),
    .send exampleConn (message
      (["HTTP/1.1 200 ", "Content-Length: 453", "Date: Sat, 02 Jan 2027 09:10:52 GMT"] ++ pageFields)
      (pageStart "Board" ++ r#"<a href="/login">Log in</a></header><main><article id="post-1"><h2>ann</h2>"# ++
        r#"<p class="time">Sat, 02 Jan 2027 09:10:52 GMT</p><p class="text">&lt;b&gt;hi&lt;/b&gt;</p></article>"# ++
        r#"<p class="end">There are no older posts.</p></main></body></html>"#)) ]

/-- A request with a form as its body, which has `length` bytes. -/
def sendForm (target length body : String) (cookies : List Field := []) : Request where
  method := ascii "POST"
  target := ascii target
  fields := [⟨ascii "Host", ascii "board.test"⟩] ++ cookies ++
    [⟨ascii "Content-Type", ascii "application/x-www-form-urlencoded"⟩, ⟨ascii "Content-Length", ascii length⟩]
  body := ascii body

def exampleToken : Account.Token := ascii "K76VXGUPFPCFZEFH4ARG6BTMXZ"

def annRegisters : Request := sendForm "/register" "29" "name=ann&password=long-enough"
def annLogsIn : Request := sendForm "/login" "29" "name=ann&password=long-enough"
def annPosts : Request := sendForm "/posts" "24" "text=%3Cb%3Ehi%3C%2Fb%3E" [⟨ascii "Cookie", ascii "token=" ++ exampleToken⟩]
def getsList : Request := getFrom "board.test" "/"

/-- The time `Sat, 02 Jan 2027 09:10:52 GMT`. -/
def exampleTime : Nat := 1798881052

def annsPost : Post := ⟨1, ascii "ann", exampleTime, ascii "<b>hi</b>"⟩

theorem isToken : Secret.IsToken exampleToken := ⟨by decide +kernel, by decide +kernel⟩

def saysRegistered : Response := response false (.account (.register (ascii "ann") (ascii "long-enough"))) (.account .registered)
def saysLoggedIn : Response := response false (.account (.login (ascii "ann") (ascii "long-enough")))
  (.account (.issued exampleToken isToken exampleTime))
def saysPosted : Response := response false (.post exampleToken (ascii "<b>hi</b>")) .posted
def showsList : Response := response false (.list (Account.tokenOf getsList) numbers) (.listed none [annsPost])

/-- The requests, and the answers of the model. -/
def exchanges : List (Request × Response) :=
  [(annRegisters, saysRegistered), (annLogsIn, saysLoggedIn), (annPosts, saysPosted), (getsList, showsList)]

/-! ## The bytes -/

theorem repeat_add (days more : Nat) (first : Day) :
    Nat.repeat Day.next (more + days) first = Nat.repeat Day.next more (Nat.repeat Day.next days first) := by
  induction more with
  | zero => rw [Nat.zero_add]; rfl
  | succ more ih => rw [Nat.succ_add]; exact congrArg Day.next ih

/-- Four years have 1461 days, 14 times until 2026. So Lean can compute the day in small steps. -/
theorem example_day : dayAfter 20820 = ⟨2027, 1, 2⟩ := by
  have fourYears : ∀ k < 14, Nat.repeat Day.next 1461 ⟨1970 + 4 * k, 1, 1⟩ = ⟨1970 + 4 * (k + 1), 1, 1⟩ := by decide +kernel
  have years : ∀ k ≤ 14, dayAfter (1461 * k) = ⟨1970 + 4 * k, 1, 1⟩ := fun k few => by
    induction k with
    | zero => rfl
    | succ k ih =>
      show Nat.repeat Day.next (1461 * k + 1461) _ = _
      rw [Nat.add_comm, repeat_add, show Nat.repeat Day.next (1461 * k) _ = _ from ih (by omega)]
      exact fourYears k (by omega)
  show Nat.repeat Day.next (366 + 1461 * 14) _ = _
  rw [repeat_add, show Nat.repeat Day.next (1461 * 14) _ = _ from years 14 (by omega)]
  decide +kernel

theorem example_date : dateText exampleTime = ascii "Sat, 02 Jan 2027 09:10:52 GMT" := by
  unfold dateText httpDate
  rw [show exampleTime / 86400 = 20820 from rfl]
  dsimp only
  rw [example_day]
  simp only [twoDigits, exampleTime, Nat.reduceDiv, Nat.reduceMod, ofNat_literal]
  decide +kernel

theorem example_article : article none annsPost =
    Html.element (ascii "article") [Html.attr (ascii "id") (ascii "post-1")]
      (Html.element (ascii "h2") [] (Html.text (ascii "ann")) ++
        paragraph (ascii "time") (ascii "Sat, 02 Jan 2027 09:10:52 GMT") ++
        paragraph (ascii "text") (ascii "<b>hi</b>")) := by
  rw [← example_date]
  unfold article
  rw [show Html.attr (ascii "id") (ascii "post-" ++ Bytes.ofNat annsPost.number) =
    Html.attr (ascii "id") (ascii "post-1") by simp only [annsPost, ofNat_literal]; decide +kernel]
  rfl

/-- The same as requests and responses. -/
theorem example_seen : seen exampleNetwork = wire (inTurn 0 exchanges) := by
  unfold exchanges showsList
  rw [show response false (.list (Account.tokenOf getsList) numbers) (.listed none [annsPost]) =
    .html 200 (listPage none [annsPost]) from rfl]
  unfold listPage
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, example_article]
  decide +kernel

theorem example_events : wire (inTurn 0 exchanges) =
    [ .req (nthRequest 0) annRegisters, .resp (nthRequest 0) (saysRegistered.onWire annRegisters.method),
      .req (nthRequest 1) annLogsIn, .resp (nthRequest 1) (saysLoggedIn.onWire annLogsIn.method),
      .req (nthRequest 2) annPosts, .resp (nthRequest 2) (saysPosted.onWire annPosts.method),
      .req (nthRequest 3) getsList, .resp (nthRequest 3) (showsList.onWire getsList.method) ] := rfl

/-! ## The model allows it -/

theorem annPosts_isPosting : IsPosting annPosts (ascii "<b>hi</b>") := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel

theorem getsList_isList : IsList getsList numbers := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel

theorem annRegisters_asks (sheet : StaticFile) : routedProcedure (routes false sheet) annRegisters =
    act false (.account (.register (ascii "ann") (ascii "long-enough"))) := by
  have name : formValue annRegisters (ascii "name") = ascii "ann" := by decide +kernel
  have password : formValue annRegisters (ascii "password") = ascii "long-enough" := by decide +kernel
  refine (routedProcedure_only (route := (routes false sheet)[3]'(by simp [routes])) (segments := [ascii "register"])
    routes_unambiguous (by decide +kernel) (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, annRegisters, sendForm]
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, annRegisters, sendForm, ascii]
  · show guarded _ annRegisters _ = _
    unfold guarded
    rw [show annRegisters.isFromOtherSite = false by decide +kernel]
    show (if Account.IsAccount (formValue annRegisters (ascii "name")) (formValue annRegisters (ascii "password")) then
      act false (.account (.register (formValue annRegisters (ascii "name")) (formValue annRegisters (ascii "password"))))
      else .respond badAccount) = _
    rw [name, password]
    exact ite_eq_left (by decide +kernel)

theorem annLogsIn_isLogin : IsLogin annLogsIn (ascii "ann") (ascii "long-enough") := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> decide +kernel

theorem annPosts_asks (sheet : StaticFile) : routedProcedure (routes false sheet) annPosts =
    act false (.post exampleToken (ascii "<b>hi</b>")) := by
  rw [procedure_posting annPosts_isPosting, show annPosts.isFromOtherSite = false by decide +kernel,
    show Account.tokenOf annPosts = exampleToken by decide +kernel]
  have isText : IsPostText (ascii "<b>hi</b>") := by decide +kernel
  exact (ite_eq_right (by decide)).trans (ite_eq_left isText)

/-- The accounts when Ann has logged in. -/
def annsSession (text : Account.Text) : Account.State where
  texts := <[ascii "ann" := text]> ∅
  sessions := <[Secret.digest exampleToken := .of (ascii "ann") (exampleTime + 12 * 60 * 60) 0]> ∅

theorem isAnn (text : Account.Text) : (annsSession text).userAt exampleToken exampleTime = some (ascii "ann") := by
  have notOver : exampleTime < exampleTime + 12 * 60 * 60 := Nat.lt_add_of_pos_right (by omega)
  exact Account.State.userAt_iff.2 ⟨_, notOver, GMap.lookup_insert_eq ..⟩

/-- The style sheet of the program. -/
def programSheet : StaticFile := Perennial.github_com.iasakura.wandler.cmd.board.sheet

/-- The model allows this history. -/
theorem example_serves : Serves (isSecure := false) (lifetime := 12 * 60 * 60)
    (sheet := programSheet) (seen exampleNetwork) := by
  obtain ⟨text, fits⟩ := Secret.exists_fits (ascii "long-enough")
  have registers : Step (12 * 60 * 60) {} (.account (.register (ascii "ann") (ascii "long-enough")))
      (.account .registered) { accounts := { texts := <[ascii "ann" := text]> ∅ } } :=
    .account (.register (GMap.lookup_empty _) fits)
  have logsIn : Step (12 * 60 * 60) { accounts := { texts := <[ascii "ann" := text]> ∅ } }
      (.account (.login (ascii "ann") (ascii "long-enough"))) (.account (.issued exampleToken isToken exampleTime))
      { accounts := annsSession text } :=
    .account (.login (GMap.lookup_insert_eq ..) fits (GMap.lookup_empty _))
  have posts : Step (12 * 60 * 60) { accounts := annsSession text } (.post exampleToken (ascii "<b>hi</b>")) .posted
      { accounts := annsSession text, posts := [annsPost], written := 1 } := .post (isAnn text) (show 0 + 1 < numbers by decide)
  -- Nothing says that the digests of two tokens are different. So the proof takes a time at which the session is over.
  have isOver : (annsSession text).userAt (Account.tokenOf getsList) (exampleTime + 12 * 60 * 60) = none := by
    cases isUser : (annsSession text).userAt (Account.tokenOf getsList) (exampleTime + 12 * 60 * 60) with
    | none => rfl
    | some user =>
      obtain ⟨ends, notOver, session⟩ := Account.State.userAt_iff.1 isUser
      unfold annsSession at session
      dsimp only at session
      by_cases same : Secret.digest exampleToken = Secret.digest (Account.tokenOf getsList)
      · rw [same, GMap.lookup_insert_eq] at session
        cases session
        exact absurd notOver (Nat.lt_irrefl _)
      · rw [GMap.lookup_insert_ne _ _ same, GMap.lookup_empty] at session
        cases session
  have lists : Step (12 * 60 * 60) { accounts := annsSession text, posts := [annsPost], written := 1 }
      (.list (Account.tokenOf getsList) numbers) (.listed none [annsPost])
      { accounts := annsSession text, posts := [annsPost], written := 1 } := by
    have step := Step.list (lifetime := 12 * 60 * 60) (token := Account.tokenOf getsList) (before := numbers)
      (now := exampleTime + 12 * 60 * 60) (state := { accounts := annsSession text, posts := [annsPost], written := 1 })
    rw [isOver] at step
    exact step
  have answers : (Board.app false (12 * 60 * 60) programSheet).Answers {}
      exchanges { accounts := annsSession text, posts := [annsPost], written := 1 } :=
    .next (annRegisters_asks programSheet) registers
      (.next (procedure_login (sheet := programSheet) annLogsIn_isLogin (by decide +kernel)) logsIn
        (.next (annPosts_asks programSheet) posts
          (.next (procedure_list (sheet := programSheet) getsList_isList) lists .none)))
  refine ⟨?_, by rw [example_seen]; exact answers.producesOnWire⟩
  decide +kernel

/-! ## The other hypotheses of the theorems -/

/-- What a browser shows of Ann's post: the text has `<` and `>`, and is no element. -/
theorem example_shows : annsPost.article =
    ⟨1, ascii "ann", ascii "Sat, 02 Jan 2027 09:10:52 GMT", ascii "<b>hi</b>"⟩ := by
  unfold Post.article
  rw [show dateText annsPost.time = _ from example_date]
  simp only [Article.mk.injEq]
  decide +kernel

/-- The hypotheses of `posted_posts_stay`: Ann was told that her post is written, and later a client got the whole list.
The post is in it. -/
theorem example_stays :
    ToldPosted (seen exampleNetwork) (nthRequest 2) exampleToken (ascii "<b>hi</b>") ∧
      ArrivesAfter (seen exampleNetwork) (nthRequest 3) (nthRequest 2) ∧
      GotAll (seen exampleNetwork) (nthRequest 3) [annsPost.article] := by
  rw [example_seen, example_events]
  refine ⟨⟨annPosts, saysPosted.onWire annPosts.method, ?_, ?_, annPosts_isPosting, by decide +kernel, rfl⟩,
    ⟨[_, _, _, _, _], [], _, _, _, rfl⟩,
    .last ⟨rfl, getsList, showsList.onWire getsList.method, ?_, ?_, getsList_isList, rfl, none, [annsPost],
      listPage_reads none _, rfl⟩ (by decide)⟩
  all_goals simp only [List.mem_cons, true_or, or_true]

end Wandler.Board
