/-
Adapted from this LOT tree o203, session x0699, commit 4341160d,
Submission/Obl/k4_horizontal_supercritical_rate_candidates/StripNorm.lean (namespace
Submission.Obl.k4_horizontal_supercritical_rate_candidates renamed to
Submission.Obl.k4_horizontal_supercritical_three_projections.Parent).
-/
import Submission.Obl.k4_horizontal_supercritical_three_projections.Parent.Polynomials
import Submission.Lib.K4PolynomialRemezThree.PolynomialNorm

namespace Submission.Obl.k4_horizontal_supercritical_three_projections.Parent

open MvPolynomial Set
open Submission.Lib.K4ChartLifting

noncomputable section

def stripSubstitution (u v β : ℝ) : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![X 0, C u + C v * X 0 + C β * X 1]

def inverseStripSubstitution (u v β : ℝ) : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![X 0, C β⁻¹ * (X 1 - C u - C v * X 0)]

theorem stripSubstitution_degree (u v β : ℝ) (i : Fin 2) :
    (stripSubstitution u v β i).totalDegree ≤ 1 := by
  fin_cases i
  · simp [stripSubstitution]
  · change (C u + C v * X (0 : Fin 2) + C β * X 1).totalDegree ≤ 1
    apply (totalDegree_add _ _).trans
    refine max_le ?_ ?_
    · apply (totalDegree_add _ _).trans
      refine max_le (by simp) ?_
      simpa only [totalDegree_C, totalDegree_X, zero_add] using
        totalDegree_mul (C v) (X (0 : Fin 2))
    · simpa only [totalDegree_C, totalDegree_X, zero_add] using
        totalDegree_mul (C β) (X (1 : Fin 2))

theorem inverse_strip_bind (u v β : ℝ) (hβ : β ≠ 0) (G : MvPolynomial (Fin 2) ℝ) :
    bind₁ (inverseStripSubstitution u v β) (bind₁ (stripSubstitution u v β) G) = G := by
  rw [bind₁_bind₁]
  have hvars : (fun i => bind₁ (inverseStripSubstitution u v β) (stripSubstitution u v β i)) =
      (X : Fin 2 → MvPolynomial (Fin 2) ℝ) := by
    funext i
    fin_cases i
    · simp [stripSubstitution, inverseStripSubstitution]
    · simp [stripSubstitution, inverseStripSubstitution, ← mul_assoc, ← C_mul, hβ]
  rw [hvars, bind₁_X_left]
  rfl

theorem inverseStripSubstitution_coeffL1 (u v β : ℝ) (i : Fin 2) :
    coeffL1 (inverseStripSubstitution u v β i) ≤
      1 + |β⁻¹| * (1 + |u| + |v|) := by
  fin_cases i
  · change coeffL1 (X (0 : Fin 2)) ≤ _
    rw [coeffL1_X]
    exact le_add_of_nonneg_right (by positivity)
  · change coeffL1 (C β⁻¹ * (X (1 : Fin 2) - C u - C v * X 0)) ≤ _
    apply (coeffL1_C_mul_le _ _).trans
    have h := (coeffL1_sub_le (X (1 : Fin 2) - C u) (C v * X 0)).trans
      (add_le_add (coeffL1_sub_le _ _) (coeffL1_C_mul_le _ _))
    simp only [coeffL1_X, coeffL1_C, mul_one] at h
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans
      (le_add_of_nonneg_left zero_le_one)

/-- A scalar strip norm gives a fixed coefficient budget. Only inverse strip
width is paid; there is no dependence on the later intercept slicing mesh. -/
theorem exists_quadratic_strip_coeffL1 :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : MvPolynomial (Fin 2) ℝ), G.totalDegree ≤ 2 →
      ∀ u v β E : ℝ, β ≠ 0 → 0 ≤ E →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (-1 : ℝ) 1,
        |eval ![t, u + t * v + β * w] G| ≤ E) →
      coeffL1 G ≤ C * E * (1 + |β⁻¹| * (1 + |u| + |v|)) ^ 2 := by
  obtain ⟨C, hC, hcoeff⟩ :=
    Submission.Lib.K4PolynomialRemezThree.exists_coefficient_bound_on_unit_cube 2 2
  refine ⟨9 * C, by positivity, ?_⟩
  intro G hG u v β E hβ hE hbound
  let H := bind₁ (stripSubstitution u v β) G
  have hH : H.totalDegree ≤ 2 :=
    (totalDegree_bind₁_le_of_le_one _ (stripSubstitution_degree u v β) G).trans hG
  have hHb : ∀ x ∈ Icc (0 : Fin 2 → ℝ) 1, |eval x H| ≤ E := by
    intro x hx
    have heval : eval x H = eval (fun i => eval x (stripSubstitution u v β i)) G :=
      eval₂Hom_bind₁ _ _ _ _
    have hargs : (fun i => eval x (stripSubstitution u v β i)) =
        ![x 0, u + x 0 * v + β * x 1] := by
      funext i
      fin_cases i <;> simp [stripSubstitution, mul_comm]
    rw [heval, hargs]
    exact hbound (x 0) ⟨hx.1 0, hx.2 0⟩ (x 1)
      ⟨(by exact (by norm_num : (-1 : ℝ) ≤ 0).trans (hx.1 1)), hx.2 1⟩
  have hL : coeffL1 H ≤ 9 * C * E := by
    have h := coeffL1_le_of_coeff_le H hH (C * E) (hcoeff H hH E hE hHb)
    norm_num only [Nat.reduceAdd, Nat.reducePow, Nat.cast_ofNat] at h
    simpa only [mul_assoc] using h
  let S := 1 + |β⁻¹| * (1 + |u| + |v|)
  have hS : 1 ≤ S := le_add_of_nonneg_right (by positivity)
  calc
    coeffL1 G = coeffL1 (bind₁ (inverseStripSubstitution u v β) H) := by
      rw [inverse_strip_bind u v β hβ G]
    _ ≤ coeffL1 H * S ^ H.totalDegree :=
      coeffL1_bind₁_le _ _ hS (inverseStripSubstitution_coeffL1 u v β) H
    _ ≤ coeffL1 H * S ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS hH) (coeffL1_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right hL (sq_nonneg _)

end

end Submission.Obl.k4_horizontal_supercritical_three_projections.Parent
