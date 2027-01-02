/-
Pages as responses, for the model of an application. The Go function `html.Respond` does the same
(`Wandler/Proof/Html.lean`).
-/
module

public import Wandler.Html.Encode
public import Wandler.Html.Url

@[expose] public section

namespace Wandler

/-- What the page may load, and where its forms may go: only to its own site, and no script at all. No other page may show
it in a frame. The policy is for browsers, and the theorems do not need it. -/
def Html.policy : Bytes := ascii ("default-src 'none'; style-src 'self'; img-src 'self'; form-action 'self'; " ++
  "frame-ancestors 'none'; base-uri 'none'")

/-- A response whose body is a page. -/
def Response.html (status : Nat) (page : Html.Document) : Response where
  status := status
  fields := [⟨ascii "content-type", ascii "text/html; charset=utf-8"⟩, ⟨ascii "content-security-policy", Html.policy⟩,
    ⟨ascii "x-content-type-options", ascii "nosniff"⟩, ⟨ascii "cache-control", ascii "no-store"⟩]
  body := page.encode

theorem Response.html_valid {status : Nat} {page : Html.Document} (isStatus : 200 ≤ status ∧ status ≤ 599)
    (hasBody : status ≠ 204 ∧ status ≠ 304) : (Response.html status page).Valid := by
  refine ⟨⟨isStatus.1, isStatus.2, fun none => ?_⟩, ?_⟩
  · simp [Response.noBody, Response.html, hasBody.1, hasBody.2] at none
  · have all : ∀ field ∈ (Response.html 200 ⟨[], [], [], []⟩).fields, field.Addable ∧ Bytes.toLower field.name = field.name := by
      decide +kernel
    exact all

/-- Who reads the body of the response finds the page. -/
theorem Response.html_reads {status : Nat} {page : Html.Document} (head : Html.valid page.head = true)
    (body : Html.valid page.body = true) : Html.IsDocument (Response.html status page).body page.root :=
  Html.Document.reads (Html.Document.valid_root head body)

end Wandler
