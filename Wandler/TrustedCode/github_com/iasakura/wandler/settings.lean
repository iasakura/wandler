/-
Trusted Go model of `github.com/iasakura/wandler/settings`: `Get` is the operation of the settings
extension (`Wandler/Settings/Impl.lean`). `settings/` must do nothing that this model does not
allow; its header says what that leaves it.
-/
module

public import Perennial.Golang.Defn
public import Wandler.Settings.Impl

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial
open Wandler (settingsExt)

namespace github_com.iasakura.wandler.settings
section settings
variable [GooseExts] [GoGlobalContext]

/-- Type: func(string) string -/
def Get.impl : val := λ: "name", ExternalOp settingsExt.name "Get" "name"

end settings
end github_com.iasakura.wandler.settings

end Perennial
