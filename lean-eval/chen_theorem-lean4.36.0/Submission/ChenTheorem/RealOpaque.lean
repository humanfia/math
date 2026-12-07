import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Real.Basic

/-!
# Opaque real arithmetic

Mathlib now hides the bodies of the real-number operations (and of `Complex.exp`)
with `@[no_expose]`, which only takes effect for `module` files. This development
consists of non-module files, so definitional unfolding would otherwise reach the
underlying Cauchy sequences and make failed defeq checks extremely expensive.
We restore the previous behaviour by marking these definitions irreducible.
-/

open Lean in
run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  for n in [`Real.zero, `Real.one, `Real.add, `Real.neg, `Real.mul, `Real.inv', `Real.lt,
      `Real.le, `Real.sup, `Real.inf] do
    let p := (Name.mkNum (`_private ++ `Mathlib.Basic.Real.Basic) 0) ++ n
    if env.contains p then
      setReducibilityStatus p .irreducible
    else
      throwError m!"missing {p}"
  setReducibilityStatus ``Complex.exp .irreducible
