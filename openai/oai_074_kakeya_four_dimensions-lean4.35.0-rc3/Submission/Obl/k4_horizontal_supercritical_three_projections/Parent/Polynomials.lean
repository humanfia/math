/-
Adapted from this LOT tree o203, session x0699, commit 4341160d,
Submission/Obl/k4_horizontal_supercritical_rate_candidates/Polynomials.lean (namespace
Submission.Obl.k4_horizontal_supercritical_rate_candidates renamed to
Submission.Obl.k4_horizontal_supercritical_three_projections.Parent).
-/
import Submission.Lib.K4ChartLifting.PolyAlgebra
import Submission.Obl.k4_horizontal_supercritical_three_projections.Parent.Geometry

namespace Submission.Obl.k4_horizontal_supercritical_three_projections.Parent

open MvPolynomial
open Submission.Lib.K4ChartLifting

noncomputable section

/-- Return `(t,R)` to the original base after fixing the first intercept. -/
def physicalSubstitution (pc qc pa D : ℝ) : Fin 2 → MvPolynomial (Fin 4) ℝ :=
  ![X 0, C D⁻¹ * (X 2 - C qc + C (2 * pc - pa) * X 0)]

def returnedPredictor (pc qc pa D : ℝ) (G : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 4) ℝ := X 3 - bind₁ (physicalSubstitution pc qc pa D) G

theorem physicalSubstitution_degree (pc qc pa D : ℝ) (i : Fin 2) :
    (physicalSubstitution pc qc pa D i).totalDegree ≤ 1 := by
  fin_cases i
  · simp [physicalSubstitution]
  · change (C D⁻¹ * (X (2 : Fin 4) - C qc + C (2 * pc - pa) * X 0)).totalDegree ≤ 1
    apply (totalDegree_mul _ _).trans
    simp only [totalDegree_C, zero_add]
    apply (totalDegree_add _ _).trans
    refine max_le ?_ ?_
    · exact (totalDegree_sub _ _).trans (by simp)
    · simpa only [totalDegree_C, totalDegree_X, zero_add] using
        totalDegree_mul (C (2 * pc - pa)) (X (0 : Fin 4))

theorem returnedPredictor_degree (pc qc pa D : ℝ) (G : MvPolynomial (Fin 2) ℝ)
    (hG : G.totalDegree ≤ 2) : (returnedPredictor pc qc pa D G).totalDegree ≤ 2 := by
  apply (totalDegree_sub _ _).trans
  refine max_le (by simp) ?_
  exact (totalDegree_bind₁_le_of_le_one _ (physicalSubstitution_degree pc qc pa D) G).trans hG

theorem eval_returnedPredictor (pc qc pa D : ℝ) (G : MvPolynomial (Fin 2) ℝ)
    (x : Fin 4 → ℝ) :
    eval x (returnedPredictor pc qc pa D G) =
      x 3 - eval ![x 0, (x 2 - qc + (2 * pc - pa) * x 0) / D] G := by
  have hsub : eval x (bind₁ (physicalSubstitution pc qc pa D) G) =
      eval (fun i => eval x (physicalSubstitution pc qc pa D i)) G :=
    eval₂Hom_bind₁ _ _ _ _
  have hargs : (fun i => eval x (physicalSubstitution pc qc pa D i)) =
      ![x 0, (x 2 - qc + (2 * pc - pa) * x 0) / D] := by
    funext i
    fin_cases i <;> simp [physicalSubstitution, div_eq_mul_inv, mul_comm]
  simp only [returnedPredictor, map_sub, eval_X, hsub, hargs]

theorem returnedPredictor_hidden_derivative (pc qc pa D : ℝ)
    (G : MvPolynomial (Fin 2) ℝ) : pderiv (3 : Fin 4) (returnedPredictor pc qc pa D G) = 1 := by
  simp [returnedPredictor, pderiv_bind₁, physicalSubstitution, Fin.sum_univ_two, pderiv_X]

theorem returnedPredictor_second_hidden_derivative (pc qc pa D : ℝ)
    (G : MvPolynomial (Fin 2) ℝ) :
    pderiv (3 : Fin 4) (pderiv (3 : Fin 4) (returnedPredictor pc qc pa D G)) = 0 := by
  rw [returnedPredictor_hidden_derivative]
  simp

/-- The return substitution has a coefficient budget polynomial in the chart. -/
theorem physicalSubstitution_coeffL1 (pc qc pa D : ℝ) (i : Fin 2) :
    coeffL1 (physicalSubstitution pc qc pa D i) ≤
      1 + |D⁻¹| * (1 + |qc| + |2 * pc - pa|) := by
  fin_cases i
  · change coeffL1 (X (0 : Fin 4)) ≤ _
    rw [coeffL1_X]
    exact le_add_of_nonneg_right (by positivity)
  · change coeffL1 (C D⁻¹ * (X (2 : Fin 4) - C qc + C (2 * pc - pa) * X 0)) ≤ _
    apply (coeffL1_C_mul_le _ _).trans
    have hb : coeffL1 (X (2 : Fin 4) - C qc + C (2 * pc - pa) * X 0) ≤
        1 + |qc| + |2 * pc - pa| := by
      apply (coeffL1_add_le _ _).trans
      have h₁ := coeffL1_sub_le (X (2 : Fin 4)) (C qc)
      have h₂ := coeffL1_C_mul_le (2 * pc - pa) (X (0 : Fin 4))
      simpa only [coeffL1_X, coeffL1_C, mul_one] using add_le_add h₁ h₂
    calc
      _ ≤ |D⁻¹| * (1 + |qc| + |2 * pc - pa|) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ ≤ _ := le_add_of_nonneg_left zero_le_one

theorem returnedPredictor_coeffL1 (pc qc pa D : ℝ) (G : MvPolynomial (Fin 2) ℝ)
    (hG : G.totalDegree ≤ 2) :
    coeffL1 (returnedPredictor pc qc pa D G) ≤
      1 + coeffL1 G * (1 + |D⁻¹| * (1 + |qc| + |2 * pc - pa|)) ^ 2 := by
  have hS : 1 ≤ 1 + |D⁻¹| * (1 + |qc| + |2 * pc - pa|) :=
    le_add_of_nonneg_right (by positivity)
  apply (coeffL1_sub_le _ _).trans
  simp only [coeffL1_X]
  apply add_le_add le_rfl
  exact (coeffL1_bind₁_le _ _ hS (physicalSubstitution_coeffL1 pc qc pa D) G).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS hG) (coeffL1_nonneg _))

theorem returnedPredictor_coeff_bound (pc qc pa D : ℝ) (G : MvPolynomial (Fin 2) ℝ)
    (hG : G.totalDegree ≤ 2) (m : Fin 4 →₀ ℕ) :
    |(returnedPredictor pc qc pa D G).coeff m| ≤
      1 + coeffL1 G * (1 + |D⁻¹| * (1 + |qc| + |2 * pc - pa|)) ^ 2 :=
  (abs_coeff_le_coeffL1 _ _).trans (returnedPredictor_coeffL1 pc qc pa D G hG)

end

end Submission.Obl.k4_horizontal_supercritical_three_projections.Parent
