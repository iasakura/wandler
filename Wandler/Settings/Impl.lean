/-
The settings of a process: a GooseLang extension [Trusted definitions!].

A program is started with settings, such as the address of another server that it asks: arguments
on its command line, and variables of its environment. Here the settings of a node are a table from
names to strings (`Settings`), which is the state of the node in this extension. There is no state
that the nodes share.

This is a specification of what package `settings` may do:

* `Get(name)` returns the value of `name` in the table, and changes nothing.
* The table never changes while the process runs.
* A crash keeps the table: the node starts again with the settings that it had. A process that is
  started again with other settings is another node.

The model does not say where the table comes from. Two nodes may have different tables. A theorem
about a program says which tables it is about.
-/
module

public import Perennial.GooseLang.Lang

@[expose] public section

namespace Wandler
open Perennial

/-- The settings of a node: the value of each name. A name that is not set has the empty value. -/
abbrev Settings : Type := GoString → GoString

@[reducible] def settingsExt : GooseExt where
  name := "github.com/iasakura/wandler/settings"
  Val := Empty
  LocalState := Settings
  GlobalState := Unit
  localState_inhabited := ⟨fun _ => []⟩

section settings
variable [GooseExts] [GoGlobalContext]

/-- The step of the operation `op` with argument `v`, on a node with the settings `settings`. -/
def SettingsStep (op : String) (v : val) (settings : Settings) (e' : Expr) : Prop :=
  match op with
  | "Get" => ∃ name : GoString, v = #name ∧ e' = Val #(settings name)
  | _ => False

end settings

/-- The extension's semantics. It does not touch the heap, and nothing changes the settings. -/
instance settings_semantics : ExtSemantics settingsExt where
  step := fun _ op v σ settings g e' σ' settings' g' =>
    σ' = σ ∧ settings' = settings ∧ g' = g ∧ SettingsStep op v settings e'
  crash settings settings' := settings' = settings

end Wandler
