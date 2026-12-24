import Lake
open Lake DSL

package «proofNet-lean4» {
  -- add any package configuration options here
}

require "leanprover-community" / mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

@[default_target]
lean_lib «ProofNetLean4» {
  -- add any library configuration options here
}
