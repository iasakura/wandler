/-
Trusted Go model of the function `declare` of `kv/rows/declare.go`.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.iasakura.wandler.kv.rows
section rows
variable [GooseExts] [GoGlobalContext]

/-- In Go it tells package kv/store the columns of a table, so that a database that can do so keeps the table with
these columns. In the model it does nothing: the database of the model has a value for a key of a table, and where that
value is kept is not in the model. So the database behind package kv must return the same values for a table that was
declared as for one that was not. Type: func(*Table) -/
def declare.impl : val := λ: "table", #()

end rows
end github_com.iasakura.wandler.kv.rows

end Perennial
