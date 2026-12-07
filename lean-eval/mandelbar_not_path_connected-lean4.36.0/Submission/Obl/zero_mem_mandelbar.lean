import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.zero_mem_mandelbar`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.zero_mem_mandelbar`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/zero_mem_mandelbar/`
belong to this obligation.

Proof: `0` is a fixed point of `T̄₀(z) = z̄² + 0`, so the critical orbit of `c = 0` is
constantly `0` and is bounded by `0`.
-/

namespace Submission.Obl.zero_mem_mandelbar

/-- `0` is a fixed point of the mandelbar iterator with parameter `0`. -/
theorem tantibar_zero_zero : LeanEval.ComplexAnalysis.Tantibar 0 0 = 0 := by
  simp [LeanEval.ComplexAnalysis.Tantibar]

/-- The critical orbit of the parameter `0` stays at `0`. -/
theorem iterate_tantibar_zero_zero (n : ℕ) :
    (LeanEval.ComplexAnalysis.Tantibar 0)^[n] 0 = 0 :=
  Function.iterate_fixed tantibar_zero_zero n

end Submission.Obl.zero_mem_mandelbar

theorem Submission.zero_mem_mandelbar : (0 : ℂ) ∈ LeanEval.ComplexAnalysis.Mandelbar :=
  ⟨0, fun n => by
    rw [Submission.Obl.zero_mem_mandelbar.iterate_tantibar_zero_zero n, norm_zero]⟩
