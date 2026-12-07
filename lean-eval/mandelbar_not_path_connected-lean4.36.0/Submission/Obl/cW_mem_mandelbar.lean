import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Seed.Mandelbar.CW
set_option linter.unusedVariables false

/-!
# `Submission.cW_mem_mandelbar`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.cW_mem_mandelbar`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/cW_mem_mandelbar/`
belong to this obligation.
-/

theorem Submission.cW_mem_mandelbar : Complex.mk (-5883 / 5000) (447 / 2500) ∈ LeanEval.ComplexAnalysis.Mandelbar :=
  Submission.Seed.Mandelbar.cW_mk_mem_mandelbar
