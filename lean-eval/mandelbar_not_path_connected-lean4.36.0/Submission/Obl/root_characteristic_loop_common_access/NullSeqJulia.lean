import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.root_characteristic_loop_common_access.NullSeq
import Submission.Obl.root_characteristic_loop_common_access.Escaping
import Submission.Obl.parabolic_basin_jordan_boundary.JuliaAssembly

open Set Filter Topology Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.root_characteristic_loop_common_access

open parabolic_basin_jordan_boundary

/-- **Null sequence of Fatou components** (from the strip-crossing lemma `MiddleSep`):
for every `d > 0` only finitely many components of the interior of the filled Julia set have
diameter at least `d`. -/
theorem null_of_middle_separates (hms : MiddleSep) {c z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    ∀ d : ℝ, 0 < d → {U : Set ℂ | (∃ w₀ ∈ interior (filledSet c),
      U = connectedComponentIn (interior (filledSet c)) w₀) ∧ d ≤ Metric.diam U}.Finite := by
  intro d hdpos
  have hK : filledSet c = filledJulia c := rfl
  rw [hK]
  exact null_of_middle_separates_general hms (isClosed_filledJulia c)
    (fun w hw => norm_le_of_mem_filledJulia hw)
    (julia_frontier_ulc hinj hfix hper hd hd2 ht).2 d hdpos

end Submission.Obl.root_characteristic_loop_common_access
