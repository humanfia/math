import Submission.Obl.k4_scalar_candidate_original_return.SplitInterfaces
import Submission.Obl.k4_scalar_candidate_original_return.OldGraphControl

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_candidate_original_return

open MvPolynomial

lemma normalizedResidual_eq_rectangle (a : TangentData) (k : ℕ) (q : Layer (a.W k))
    (s : ℝ) (i : Fin q.n) (P : Poly) :
    a.normalizedResidual k q s i P =
      rectanglePolynomial (C (a.N k ^ s) * (P - q.poly i))
        (((q.time i : ℕ) : ℝ) * ((2 : ℝ) ^ q.T)⁻¹) (((2 : ℝ) ^ q.T)⁻¹)
        (q.u i) (q.v i) (a.K k * ((2 : ℝ) ^ q.T)⁻¹) := by
  simp [TangentData.normalizedResidual, rectanglePolynomial, aeval_eq_bind₁]

lemma residual_polynomial_degree {P F : Poly} (hP : P.totalDegree ≤ 2)
    (hF : F.totalDegree ≤ 2) (H : ℝ) : (C H * (P - F)).totalDegree ≤ 2 := by
  apply (totalDegree_mul _ _).trans
  simpa only [totalDegree_C, zero_add] using (totalDegree_sub P F).trans (max_le hP hF)

lemma normalizedResidual_degree (a : TangentData) (k : ℕ) (q : Layer (a.W k))
    (s : ℝ) (i : Fin q.n) (P : Poly) (hP : P.totalDegree ≤ 2)
    (hF : (q.poly i).totalDegree ≤ 2) : (a.normalizedResidual k q s i P).totalDegree ≤ 2 := by
  rw [normalizedResidual_eq_rectangle]
  exact (rectanglePolynomial_degree _ _ _ _ _ _).trans (residual_polynomial_degree hP hF _)

end Submission.Obl.k4_scalar_candidate_original_return
