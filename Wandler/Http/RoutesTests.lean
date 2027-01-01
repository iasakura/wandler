/-
Checked examples: what `Wandler/Http/Routes.lean` says about concrete patterns and routes. The tests of
the Go code (`mux_test.go`) use the same cases.
-/
import Wandler.Http.RoutesFacts

namespace Wandler.Tests.Routes

/-! ## Patterns -/

def pattern (text : String) : Pattern := (Pattern.parse (ascii text)).getD []

#guard Pattern.parse (ascii "/") = some [.constant []]
#guard Pattern.parse (ascii "/docs/{doc}/") =
  some [.constant (ascii "docs"), .named (ascii "doc"), .constant []]
#guard Pattern.parse (ascii "/a b%2F") = some [.constant (ascii "a b%2F")]
#guard Pattern.parse (ascii "") = none
#guard Pattern.parse (ascii "docs") = none
#guard Pattern.parse (ascii "/{}") = none
#guard Pattern.parse (ascii "/{a") = none
#guard Pattern.parse (ascii "/a}") = none
#guard Pattern.parse (ascii "/x{a}") = none
#guard Pattern.parse (ascii "/{a}x") = none
#guard Pattern.parse (ascii "/{{a}}") = none
#guard Pattern.parse (ascii "/{a/b}") = none

def matchesText (text : String) (segments : List String) : Bool :=
  (pattern text).matches (segments.map ascii)

#guard matchesText "/docs/{doc}" ["docs", "a/b"]
#guard !matchesText "/docs/{doc}" ["docs"]
#guard !matchesText "/docs/{doc}" ["docs", "a", ""]
-- a name stands for a segment that is not empty
#guard !matchesText "/docs/{doc}" ["docs", ""]
#guard matchesText "/docs/" ["docs", ""]
#guard !matchesText "/docs/" ["docs"]

#guard (pattern "/docs/new").Within (pattern "/docs/{doc}")
#guard ¬ (pattern "/docs/{doc}").Within (pattern "/docs/new")
#guard (pattern "/{a}").Within (pattern "/{b}")
#guard ¬ (pattern "/").Within (pattern "/{a}")
#guard ¬ (pattern "/docs/{doc}").Overlaps (pattern "/{x}")

-- neither is more specific for `/a/b`
#guard (pattern "/a/{y}").Conflicts (pattern "/{x}/b")
#guard (pattern "/{x}").Conflicts (pattern "/{y}")
#guard (pattern "/a").Conflicts (pattern "/a")
#guard ¬ (pattern "/a/b").Conflicts (pattern "/{x}/b")
#guard ¬ (pattern "/a/{y}").Conflicts (pattern "/b/{y}")

/-! ## Routes -/

def route (method text : String) : Route String := ⟨ascii method, pattern text, method ++ " " ++ text⟩

def routes : List (Route String) :=
  [route "GET" "/docs/{doc}", route "GET" "/docs/new", route "POST" "/docs/{doc}",
    route "GET" "/{kind}/{id}", route "DELETE" "/docs/{doc}", route "GET" "/"]

#guard Unambiguous routes
#guard MethodsAreTokens routes
#guard ¬ Unambiguous (route "GET" "/{a}/new" :: routes)
#guard Unambiguous (route "PUT" "/{a}/new" :: routes)

/-- The route and the values, or the status and the header fields. -/
def ask (routes : List (Route String)) (method target : String) : String ⊕ Nat × List Field :=
  let request : Request :=
    { method := ascii method, target := ascii target, fields := [], body := [] }
  match routing routes request with
  | .found handler values => .inl (handler ++ String.join (values.map fun p =>
      " " ++ toText p.name ++ "=" ++ toText p.value))
  | .refused response => .inr (response.status, response.fields)
where
  toText (bs : Bytes) : String := String.ofList (bs.map fun b => Char.ofNat b.toNat)

def allow (methods : String) : List Field := [⟨ascii "allow", ascii methods⟩]

#guard ask routes "GET" "/docs/plan?x=1" = .inl "GET /docs/{doc} doc=plan"
#guard ask routes "GET" "/docs/a%2Fb" = .inl "GET /docs/{doc} doc=a/b"
#guard ask routes "GET" "/docs/new" = .inl "GET /docs/new"
#guard ask routes "GET" "/docs/%6Eew" = .inl "GET /docs/new"
#guard ask routes "POST" "/docs/new" = .inl "POST /docs/{doc} doc=new"
#guard ask routes "GET" "/users/7" = .inl "GET /{kind}/{id} kind=users id=7"
#guard ask routes "GET" "/" = .inl "GET /"
#guard ask routes "PUT" "/docs/plan" = .inr (405, allow "DELETE, GET, POST")
#guard ask routes "DELETE" "/" = .inr (405, allow "GET")
#guard ask routes "get" "/" = .inr (405, allow "GET")
#guard ask routes "GET" "/docs/" = .inr (404, [])
#guard ask routes "GET" "/docs/a/b" = .inr (404, [])
#guard ask routes "GET" "/docs/%" = .inr (400, [])
#guard ask routes.reverse "PUT" "/docs/plan" = ask routes "PUT" "/docs/plan"
#guard ask [] "GET" "/" = .inr (404, [])

end Wandler.Tests.Routes
