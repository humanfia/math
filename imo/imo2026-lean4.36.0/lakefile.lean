import Lake
open Lake DSL

package IMO2026Humanize where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩
  ]

require "leanprover-community" / mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

@[default_target]
lean_lib MathFlowBench

lean_lib Solutions where
  globs := #[.submodules `Solutions]
