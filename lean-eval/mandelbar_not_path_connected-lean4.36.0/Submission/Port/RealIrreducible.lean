import Mathlib

/-!
# Lean v4.36 port: keep the real-number operations opaque

Mathlib defines the arithmetic of `ℝ` through `@[no_expose] private def`s, whose bodies are
hidden from importing `module`s.  The files of this submission are not modules, so the
elaborator may unfold these definitions down to Cauchy sequences while checking definitional
equalities, which makes some unification problems run out of heartbeats.  Marking them
irreducible restores the behaviour seen from module files.  This only affects elaboration
heuristics: it adds no axioms and does not change any statement.
-/

open Lean Elab Command in
run_cmd do
  let pre : Name := Name.mkNum (`_private ++ `Mathlib.Basic.Real.Basic) 0
  for n in [`Real.zero, `Real.one, `Real.add, `Real.neg, `Real.mul, `Real.inv', `Real.lt,
      `Real.le, `Real.sup, `Real.inf] do
    let p := pre ++ n
    if (← getEnv).contains p then
      setReducibilityStatus p .irreducible
    else
      throwError "missing private real definition {p}"
