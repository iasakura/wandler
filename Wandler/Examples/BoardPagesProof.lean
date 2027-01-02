/-
The functions of examples/board/pages.go make the pages of `Wandler/Examples/BoardPages.lean`.
-/
module

public import Wandler.Examples.BoardPages
public import Wandler.Proof.AppSteps
public import Wandler.Proof.Browser
public import Wandler.Proof.Date
public import Wandler.Proof.HtmlSteps
public import Wandler.Proof.Json.Init
public import Wandler.GeneratedProof.github_com.iasakura.wandler.examples.board

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.iasakura.wandler.html (goContent goAttribute goDocument)

namespace github_com.iasakura.wandler.examples.board

theorem number_word {n : Nat} (fits : n < 2 ^ 64) : uint.nat (W64 (n : Int)) = n := by word

/-- The numbers of a post are less than 2^64. -/
def Fits (is : Board.Post) : Prop := is.number < 2 ^ 64 ∧ is.time < 2 ^ 64

/-- A post as Go has it. -/
def goPost [GooseExts] (is : Board.Post) : post := ⟨W64 (is.number : Int), is.author, W64 (is.time : Int), is.text⟩

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.board.Assumptions]

/-! ## Parts of pages -/

theorem wp_link (path label : GoString) :
    {{ (True : IProp GF) }} (App (App (Val (@! link)) (Val #path)) (Val #label))
    {{ RET #(goContent (Board.link path label)); True }} := by
  wp_start
  wp_auto
  wp_html
  html_done [Board.link]

theorem wp_paragraph (className words : GoString) :
    {{ (True : IProp GF) }} (App (App (Val (@! paragraph)) (Val #className)) (Val #words))
    {{ RET #(goContent (Board.paragraph className words)); True }} := by
  wp_start
  wp_auto
  wp_html
  html_done [Board.paragraph]

theorem wp_form (path : GoString) (fields : Html.Content) (button : GoString) :
    {{ (True : IProp GF) }} (App (App (App (Val (@! form)) (Val #path)) (Val #(goContent fields))) (Val #button))
    {{ RET #(goContent (Board.form path fields button)); True }} := by
  wp_start
  wp_auto
  wp_html
  html_done [Board.form]

theorem wp_field (label name kind : GoString) :
    {{ (True : IProp GF) }} (App (App (App (Val (@! field)) (Val #label)) (Val #name)) (Val #kind))
    {{ RET #(goContent (Board.field label name kind)); True }} := by
  wp_start
  wp_auto
  wp_html
  html_done [Board.field]

theorem wp_page (title : GoString) (top content : Html.Content) :
    {{ (True : IProp GF) }}
      (App (App (App (Val (@! page)) (Val #title)) (Val #(goContent top))) (Val #(goContent content)))
    {{ RET #(goDocument (Board.page title top content)); True }} := by
  wp_start
  wp_auto
  wp_html [wp_link]
  html_done [Board.page]

theorem wp_messagePage (message : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! messagePage)) (Val #message))
    {{ RET #(goDocument (Board.messagePage message)); True }} := by
  wp_start
  wp_auto
  wp_html [wp_paragraph, wp_page]
  html_done [Board.messagePage]

theorem wp_entrancePage (message : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! entrancePage)) (Val #message))
    {{ RET #(goDocument (Board.entrancePage message)); True }} := by
  wp_start
  wp_auto
  wp_html [wp_field, wp_paragraph, wp_form, wp_page]
  html_done [Board.entrancePage]

/-! ## The list -/

theorem wp_article (viewer : Option Bytes) (is : Board.Post) (fits : Fits is) :
    {{ (True : IProp GF) }}
      (App (App (App (Val (@! article)) (Val #(viewer.getD []))) (Val #viewer.isSome)) (Val #(goPost is)))
    {{ RET #(goContent (Board.article viewer is)); True }} := by
  have number : uint.nat (W64 (is.number : Int)) = is.number := number_word fits.1
  have time : uint.nat (W64 (is.time : Int)) = is.time := number_word fits.2
  wp_start
  wp_auto
  by_cases isOwn : viewer = some is.author
  · subst isOwn
    simp only [Option.isSome_some, Option.getD_some, goPost]
    wp_auto
    wp_html [wandler.wp_FormatUint, wp_form, wandler.wp_FormatDate, wp_paragraph]
    html_done [Board.article, number, time]
  · have shown : Board.article viewer is = Html.element (ascii "article")
        [Html.attr (ascii "id") (ascii "post-" ++ Bytes.ofNat is.number)]
        (Html.element (ascii "h2") [] (Html.text is.author) ++ Board.paragraph (ascii "time") (dateText is.time) ++
          Board.paragraph (ascii "text") is.text ++ []) := by
      rw [Board.article, ite_eq_right isOwn]
    have noForm : (zero_val html.Content) = goContent [] := rfl
    cases viewer with
    | none =>
      simp only [Option.isSome_none, goPost, noForm]
      wp_auto
      wp_html [wandler.wp_FormatUint, wp_form, wandler.wp_FormatDate, wp_paragraph]
      html_done [shown, number, time]
    | some user =>
      simp only [Option.isSome_some, Option.getD_some, goPost, noForm]
      wp_auto
      wp_if_destruct
      · simp_all
      wp_html [wandler.wp_FormatUint, wp_form, wandler.wp_FormatDate, wp_paragraph]
      html_done [shown, number, time]

/-- `posts[i].number` -/
theorem wp_posts_number (sl : GoSlice) (i : Int) (posts : List Board.Post) (dq : DFrac) (one : Board.Post)
    (natural : 0 ≤ i) :
    {{ (sl ↦*{dq} posts.map goPost ∗ ⌜posts[i.toNat]? = some one⌝ : IProp GF) }}
      (App (Val (GoInstruction (GoLoad go.uint64))) (Val #(structFieldRef post go!"number" (sliceIndexRef post i sl))))
    {{ RET #(W64 (one.number : Int)); sl ↦*{dq} posts.map goPost }} := by
  iintro %Φ ⟨Hsl, %here⟩ HΦ
  have here' : (posts.map goPost)[i.toNat]? = some (goPost one) := by rw [List.getElem?_map, here]; rfl
  icases ownSlice_elem_acc i (goPost one) sl dq (posts.map goPost) natural here' $$ Hsl with ⟨Hone, Hsl⟩
  have load := (post.post_access_load_number (GF := GF) (sliceIndexRef post i sl) (goPost one) dq).access_strict
  icases load $$ Hone with ⟨Hfield, Hone⟩
  wp_apply IntoValTyped.wp_load (t := go.uint64) _ _ _ $$ Hfield as Hfield
  rw [show (goPost one).number' = W64 (one.number : Int) from rfl]
  ihave Hsl := Hsl $$ [Hone Hfield]
  · iapply Hone $$ Hfield
  rw [list_set_lookup_self _ i.toNat (goPost one) here']
  iapply HΦ $$ Hsl

/-- `after` makes the end of a list. -/
theorem wp_after (sl : GoSlice) (posts : List Board.Post) (dq : DFrac) (fits : ∀ is ∈ posts, Fits is) :
    {{ (sl ↦*{dq} posts.map goPost : IProp GF) }} (App (Val (@! after)) (Val #sl))
    {{ RET #(goContent (Board.after posts)); sl ↦*{dq} posts.map goPost }} := by
  wp_start as Hposts
  wp_auto
  icases ownSlice_len $$ Hposts with %lengths
  rw [List.length_map] at lengths
  have length := lengths.1
  have natural := lengths.2
  have whole : (posts.length : Int) = uint.Z sl.len := by word
  have twenty : uint.Z (W64 20) = 20 := by decide
  by_cases isEmpty : posts = []
  · subst isEmpty
    rw [List.length_nil] at length
    wp_if (show sl.len = W64 0 by word)
    wp_html [wp_paragraph]
    rw [show Board.after [] = Board.paragraph go!"end" go!"There are no posts here." from rfl]
    iapply HΦ $$ Hposts
  have some' : 0 < posts.length := List.length_pos_iff.2 isEmpty
  have last : posts.getLast? = some (posts.getLast isEmpty) := List.getLast?_eq_some_getLast isEmpty
  have last' : posts[posts.length - 1]? = some (posts.getLast isEmpty) := by rw [← last, List.getLast?_eq_getElem?]
  have same : uint.nat (W64 ((posts.getLast isEmpty).number : Int)) = (posts.getLast isEmpty).number :=
    number_word (fits _ (List.getLast_mem isEmpty)).1
  wp_if (show ¬ sl.len = W64 0 by word)
  wp_if_destruct
  · have isShort : posts.length < Board.pageSize := by
      rw [twenty] at Hif; change posts.length < 20; omega
    wp_html [wp_paragraph]
    rw [show Board.after posts = Board.paragraph go!"end" go!"There are no older posts." by
      rw [Board.after, last]; exact ite_eq_left isShort]
    iapply HΦ $$ Hposts
  · have isFull : ¬ posts.length < Board.pageSize := by
      rw [twenty] at Hif; change ¬ posts.length < 20; omega
    rw [ite_eq_left (by word)]
    wp_apply wp_posts_number sl _ posts dq _ (by word) $$ [$Hposts] as Hposts
    · ipureintro
      rw [show (sint.Z (sl.len - W64 1)).toNat = posts.length - 1 by word]
      exact last'
    wp_html [wandler.wp_FormatUint, wp_link]
    rw [same]
    rw [show Board.after posts = Board.link (go!"/?before=" ++ Bytes.ofNat (posts.getLast isEmpty).number)
        go!"Older posts" by rw [Board.after, last]; exact ite_eq_right isFull]
    iapply HΦ $$ Hposts

/-- `listPage` makes the page with posts. -/
theorem wp_listPage (viewer : Option Bytes) (sl : GoSlice) (posts : List Board.Post) (dq : DFrac)
    (fits : ∀ is ∈ posts, Fits is) :
    {{ (sl ↦*{dq} posts.map goPost : IProp GF) }}
      (App (App (App (Val (@! listPage)) (Val #(viewer.getD []))) (Val #viewer.isSome)) (Val #sl))
    {{ RET #(goDocument (Board.listPage viewer posts)); True }} := by
  wp_start as Hposts
  wp_auto
  icases ownSlice_len $$ Hposts with %lengths
  rw [List.length_map] at lengths
  ipersist viewer
  ipersist isUser
  ipersist posts
  wp_apply html.wp_Each _ _ (posts.map (Board.article viewer)) (sl ↦*{dq} posts.map goPost)
      (by rw [List.length_map]; have := lengths.1; word) $$ [$Hposts] as Hposts
  · iintro !> %i %content %here %Ψ !> Hposts HΨ
    rw [List.getElem?_map] at here
    obtain ⟨one, isOne, rfl⟩ := Option.map_eq_some_iff.1 here
    have inside := (List.getElem?_eq_some_iff.1 isOne).1
    rw [← recv_eq_func_mk BAnon (BNamed "i")]
    wp_call
    wp_auto
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index sl _ _ _ (goPost one) (by word) $$ [Hposts] as Hposts
    · iframe
      ipureintro
      rw [show (sint.Z i).toNat = uint.nat i by word, List.getElem?_map, isOne]; rfl
    wp_apply wp_article viewer one (fits _ (List.mem_of_getElem? isOne))
    iapply HΨ $$ Hposts
  cases viewer with
  | none =>
    simp only [Option.isSome_none, Bool.not_false]
    wp_auto
    wp_html [wp_link]
    wp_apply wp_after sl posts dq fits $$ [$Hposts] as Hposts
    wp_html [wp_page]
    html_done [Board.listPage]
  | some user =>
    simp only [Option.isSome_some, Bool.not_true, Option.getD_some]
    wp_auto
    wp_html [wp_form, wp_paragraph]
    wp_apply wp_after sl posts dq fits $$ [$Hposts] as Hposts
    wp_html [wp_page]
    html_done [Board.listPage]

end proof

end github_com.iasakura.wandler.examples.board

end Perennial
