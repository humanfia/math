import Submission.Obl.k4_scalar_candidate_original_return.Core.QuadBounds
import Submission.Lib.K4PolynomialRemezThree.PolynomialNorm

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_candidate_original_return

open MeasureTheory Set MvPolynomial

/-- Large sublevel area bounds every coefficient of a quadratic, with a
universal fourth-power area cost. The coefficient comparison is imported
from the accepted generic polynomial norm library. -/
theorem quadratic_sublevel_coefficient_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : MvPolynomial (Fin 2) ℝ), P.totalDegree ≤ 2 →
      ∀ (S : Set (Fin 2 → ℝ)) (η E : ℝ), 0 < η → η ≤ 1 → 0 ≤ E →
      S ⊆ Icc (0 : Fin 2 → ℝ) 1 → ENNReal.ofReal η ≤ volume S →
      (∀ z ∈ S, |eval z P| ≤ E) →
      ∀ d, |P.coeff d| ≤ C * (η ^ 4)⁻¹ * E := by
  obtain ⟨C, hC, hbound⟩ :=
    Submission.Lib.K4PolynomialRemezThree.exists_coefficient_bound_on_unit_cube 2 2
  refine ⟨C * 48 ^ 4, by positivity, ?_⟩
  intro P hP S η E hη hη1 hE hS hmass hsmall d
  have hb := QuadBounds.quad_remez P hP S hη hη1 hE hS hmass hsmall
  apply (hbound P hP ((48 / η) ^ 4 * E) (by positivity) hb d).trans_eq
  field_simp

end Submission.Obl.k4_scalar_candidate_original_return
