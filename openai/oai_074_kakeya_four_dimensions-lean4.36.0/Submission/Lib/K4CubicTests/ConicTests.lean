/-
Adapted from: here:root
Original proofs by session x0001.
-/
import Mathlib

/-!
The five-point conic calculation in the proof of paper Lemma 6.6(1),
written in a projective frame in which the first three points are the axes.
-/

namespace Submission.Lib.K4CubicTests

private theorem two_linear_relations_zero {a b c d x y : ℝ}
    (hdet : a * d - b * c ≠ 0) (h1 : a * x + b * y = 0) (h2 : c * x + d * y = 0) :
    x = 0 ∧ y = 0 := by
  have hx : (a * d - b * c) * x = 0 := by linear_combination d * h1 - b * h2
  have hy : (a * d - b * c) * y = 0 := by linear_combination a * h2 - c * h1
  exact ⟨(mul_eq_zero.mp hx).resolve_left hdet, (mul_eq_zero.mp hy).resolve_left hdet⟩

/-- A homogeneous quadratic vanishing at the three coordinate points. -/
def offDiagonalConic (a b c : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  a * x 0 * x 1 + b * x 0 * x 2 + c * x 1 * x 2

/-- The symmetric coefficient matrix of the quadratic in a projective frame. -/
noncomputable def conicMatrix (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, a / 2, b / 2; a / 2, 0, c / 2; b / 2, c / 2, 0]

theorem offDiagonalConic_eq_dotProduct (a b c : ℝ) (x : Fin 3 → ℝ) :
    offDiagonalConic a b c x = dotProduct x (Matrix.mulVec (conicMatrix a b c) x) := by
  simp [offDiagonalConic, conicMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem conicMatrix_det (a b c : ℝ) : Matrix.det (conicMatrix a b c) = a * b * c / 4 := by
  simp [conicMatrix, Matrix.det_fin_three] <;> ring

/-- Two additional projectively general zeroes force every off-diagonal coefficient
of a nonzero conic to be nonzero. -/
theorem offDiagonalConic_coefficients_nonzero (v w : Fin 3 → ℝ)
    (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0)
    (hminor : ∀ i j : Fin 3, i ≠ j → v i * w j - v j * w i ≠ 0)
    (a b c : ℝ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hqv : offDiagonalConic a b c v = 0) (hqw : offDiagonalConic a b c w = 0) :
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  dsimp [offDiagonalConic] at hqv hqw
  have ha : a ≠ 0 := by
    intro hz
    subst a
    have h1 : b * v 0 + c * v 1 = 0 := by
      have h : (b * v 0 + c * v 1) * v 2 = 0 := by nlinarith [hqv]
      exact (mul_eq_zero.mp h).resolve_right (hv 2)
    have h2 : b * w 0 + c * w 1 = 0 := by
      have h : (b * w 0 + c * w 1) * w 2 = 0 := by nlinarith [hqw]
      exact (mul_eq_zero.mp h).resolve_right (hw 2)
    have hbc := two_linear_relations_zero (x := b) (y := c) (hminor 0 1 (by decide))
      (by nlinarith [h1]) (by nlinarith [h2])
    rcases hne with h | h | h
    · exact h rfl
    · exact h hbc.1
    · exact h hbc.2
  have hb : b ≠ 0 := by
    intro hz
    subst b
    have h1 : a * v 0 + c * v 2 = 0 := by
      have h : (a * v 0 + c * v 2) * v 1 = 0 := by nlinarith [hqv]
      exact (mul_eq_zero.mp h).resolve_right (hv 1)
    have h2 : a * w 0 + c * w 2 = 0 := by
      have h : (a * w 0 + c * w 2) * w 1 = 0 := by nlinarith [hqw]
      exact (mul_eq_zero.mp h).resolve_right (hw 1)
    have hac := two_linear_relations_zero (x := a) (y := c) (hminor 0 2 (by decide))
      (by nlinarith [h1]) (by nlinarith [h2])
    exact ha hac.1
  have hc : c ≠ 0 := by
    intro hz
    subst c
    have h1 : a * v 1 + b * v 2 = 0 := by
      have h : (a * v 1 + b * v 2) * v 0 = 0 := by nlinarith [hqv]
      exact (mul_eq_zero.mp h).resolve_right (hv 0)
    have h2 : a * w 1 + b * w 2 = 0 := by
      have h : (a * w 1 + b * w 2) * w 0 = 0 := by nlinarith [hqw]
      exact (mul_eq_zero.mp h).resolve_right (hw 0)
    have hab := two_linear_relations_zero (x := a) (y := b) (hminor 1 2 (by decide))
      (by nlinarith [h1]) (by nlinarith [h2])
    exact ha hab.1
  exact ⟨ha, hb, hc⟩

/-- A nonzero conic through five points in general position is nonsingular,
after the first three points have been made the coordinate axes. -/
theorem conicMatrix_det_ne_zero_of_five_points (v w : Fin 3 → ℝ)
    (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0)
    (hminor : ∀ i j : Fin 3, i ≠ j → v i * w j - v j * w i ≠ 0)
    (a b c : ℝ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hqv : offDiagonalConic a b c v = 0) (hqw : offDiagonalConic a b c w = 0) :
    Matrix.det (conicMatrix a b c) ≠ 0 := by
  obtain ⟨ha, hb, hc⟩ := offDiagonalConic_coefficients_nonzero v w hv hw hminor a b c hne hqv hqw
  rw [conicMatrix_det]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) (by norm_num)

/-- The two extra conic conditions have independent coefficient rows. -/
theorem offDiagonalConic_solutions_proportional (v w : Fin 3 → ℝ)
    (hv : v 2 ≠ 0) (hw : w 2 ≠ 0) (hminor : v 0 * w 1 - v 1 * w 0 ≠ 0)
    (a b c a' b' c' : ℝ)
    (hqv : offDiagonalConic a b c v = 0) (hqw : offDiagonalConic a b c w = 0)
    (hqv' : offDiagonalConic a' b' c' v = 0) (hqw' : offDiagonalConic a' b' c' w = 0) :
    a' * b = a * b' ∧ a' * c = a * c' := by
  dsimp [offDiagonalConic] at hqv hqw hqv' hqw'
  have hdet : (v 0 * v 2) * (w 1 * w 2) - (v 1 * v 2) * (w 0 * w 2) ≠ 0 := by
    have heq : (v 0 * v 2) * (w 1 * w 2) - (v 1 * v 2) * (w 0 * w 2) =
        v 2 * w 2 * (v 0 * w 1 - v 1 * w 0) := by ring
    rw [heq]
    exact mul_ne_zero (mul_ne_zero hv hw) hminor
  have h1 : (v 0 * v 2) * (a' * b - a * b') + (v 1 * v 2) * (a' * c - a * c') = 0 := by
    linear_combination a' * hqv - a * hqv'
  have h2 : (w 0 * w 2) * (a' * b - a * b') + (w 1 * w 2) * (a' * c - a * c') = 0 := by
    linear_combination a' * hqw - a * hqw'
  have h := two_linear_relations_zero hdet h1 h2
  exact ⟨sub_eq_zero.mp h.1, sub_eq_zero.mp h.2⟩

/-- Every other conic through the same five-point frame is a scalar multiple
of a conic with nonzero first coefficient. -/
theorem offDiagonalConic_unique_up_to_scalar (v w : Fin 3 → ℝ)
    (hv : v 2 ≠ 0) (hw : w 2 ≠ 0) (hminor : v 0 * w 1 - v 1 * w 0 ≠ 0)
    (a b c a' b' c' : ℝ) (ha : a ≠ 0)
    (hqv : offDiagonalConic a b c v = 0) (hqw : offDiagonalConic a b c w = 0)
    (hqv' : offDiagonalConic a' b' c' v = 0) (hqw' : offDiagonalConic a' b' c' w = 0) :
    ∃ r : ℝ, a' = r * a ∧ b' = r * b ∧ c' = r * c := by
  obtain ⟨hb, hc⟩ := offDiagonalConic_solutions_proportional v w hv hw hminor a b c a' b' c'
    hqv hqw hqv' hqw'
  refine ⟨a' / a, ?_, ?_, ?_⟩
  · field_simp [ha]
  · field_simp [ha] <;> nlinarith [hb]
  · field_simp [ha] <;> nlinarith [hc]

end Submission.Lib.K4CubicTests
