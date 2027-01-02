/-
What `IsSafeUrl` is for: a browser finds no scheme in such a URL, or `http`, `https` or `mailto` (`schemeOf_safe`). So it
never runs the URL as a program, as it does with `javascript:alert(1)`.

`schemeOf` is the beginning of the "basic URL parser" of the URL Standard (https://url.spec.whatwg.org), section 4.4.
-/
module

public import Wandler.Html.Whatwg

@[expose] public section

namespace Wandler.Html

/-- The scheme that a browser finds in `url`, in lower case, or `none` if it takes `url` as a part of the address of the
page. Before it looks, it removes spaces and control characters at the start, and tabs and newlines everywhere.

"Scheme start state: If c is an ASCII alpha, append c, lowercased, to buffer, and set state to scheme state. [...] Scheme
state: If c is an ASCII alphanumeric, U+002B (+), U+002D (-), or U+002E (.), append c, lowercased, to buffer. Otherwise, if c
is U+003A (:), then: [...] Set url's scheme to buffer. [...] Otherwise, [...] set state to no scheme state". -/
def schemeOf (url : Bytes) : Option Bytes :=
  let cleaned := (url.dropWhile fun byte => byte.toNat ≤ 0x20).filter fun byte => byte ∉ ascii "\t\n\r"
  let scheme := cleaned.takeWhile fun byte => byte.isAlpha || byte.isDigit || byte ∈ ascii "+-."
  if scheme.head?.any Byte.isAlpha ∧ cleaned[scheme.length]? = some 0x3A then some (Bytes.toLower scheme) else none

theorem schemeOf_safe {url : Bytes} (isSafe : IsSafeUrl url) :
    schemeOf url ∈ [none, some (ascii "http"), some (ascii "https"), some (ascii "mailto")] := by
  obtain ⟨start, isStart, rest, rfl⟩ := isSafe
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at isStart
  rcases isStart with rfl | rfl | rfl | rfl | rfl | rfl
  · refine .head _
  · refine .head _
  · refine .head _
  · refine .tail _ (.head _)
  · refine .tail _ (.tail _ (.head _))
  · refine .tail _ (.tail _ (.tail _ (.head _)))

/-- It is not enough to look for `javascript:` at the start of a URL: a browser finds it in these too. -/
example : schemeOf (ascii "JavaScript:alert(1)") = some (ascii "javascript") ∧
    schemeOf (ascii " \n java\tscript:alert(1)") = some (ascii "javascript") ∧
    schemeOf (ascii "a.html?b:c") = none := by decide +kernel

end Wandler.Html
