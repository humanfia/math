import Submission.Obl.br3_discrete_high_low.Decay

namespace Submission.Obl.br3_discrete_high_low

open MeasureTheory
open scoped BigOperators

/-- Expand the finite weighted square using integrability of its Gram products. -/
theorem integral_weighted_sq_sum (χ : ℝ → ℝ) (L : Finset Plane)
    (H : Plane → ℝ × ℝ → ℝ)
    (hi : ∀ l ∈ L, ∀ l' ∈ L,
      Integrable (fun y : ℝ × ℝ => χ y.1 * (H l y * H l' y))) :
    (∫ y : ℝ × ℝ, χ y.1 * (∑ l ∈ L, H l y) ^ 2) =
      ∑ l ∈ L, ∑ l' ∈ L, ∫ y : ℝ × ℝ, χ y.1 * (H l y * H l' y) := by
  have heq (y : ℝ × ℝ) :
      χ y.1 * (∑ l ∈ L, H l y) ^ 2 =
        ∑ l ∈ L, ∑ l' ∈ L, χ y.1 * (H l y * H l' y) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [heq]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro l hl
    exact integral_finsetSum _ (fun l' hl' => hi l hl l' hl')
  · intro l hl
    exact integrable_finsetSum _ (fun l' hl' => hi l hl l' hl')

/-- Separated planar parameters sum a radial cubic Gram envelope. -/
theorem weighted_energy_le {ρ K A : ℝ} (hρ : 0 < ρ) (hK : 1 ≤ K) (hA : 0 ≤ A)
    (χ : ℝ → ℝ) (L : Finset Plane)
    (hsep : ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → ρ ≤ dist l l')
    (H : Plane → ℝ × ℝ → ℝ)
    (hi : ∀ l ∈ L, ∀ l' ∈ L,
      Integrable (fun y : ℝ × ℝ => χ y.1 * (H l y * H l' y)))
    (hgram : ∀ l ∈ L, ∀ l' ∈ L,
      |∫ y : ℝ × ℝ, χ y.1 * (H l y * H l' y)| ≤
        A * (K * ρ) * (K * ρ / max (K * ρ) (dist l l')) ^ 3) :
    (∫ y : ℝ × ℝ, χ y.1 * (∑ l ∈ L, H l y) ^ 2) ≤
      800 * A * K ^ 3 * ρ * (L.card : ℝ) := by
  classical
  rw [integral_weighted_sq_sum χ L H hi]
  have hρK : ρ ≤ K * ρ := le_mul_of_one_le_left hρ.le hK
  have hrow (l : Plane) (hl : l ∈ L) :
      ∑ l' ∈ L, ∫ y : ℝ × ℝ, χ y.1 * (H l y * H l' y) ≤
        800 * A * K ^ 3 * ρ := by
    calc
      _ ≤ ∑ l' ∈ L, A * (K * ρ) * (K * ρ / max (K * ρ) (dist l l')) ^ 3 := by
        apply Finset.sum_le_sum
        intro l' hl'
        exact (le_abs_self _).trans (hgram l hl l' hl')
      _ = (A * (K * ρ)) * ∑ l' ∈ L, (K * ρ / max (K * ρ) (dist l' l)) ^ 3 := by
        simp only [dist_comm l]
        exact (Finset.mul_sum _ _ _).symm
      _ ≤ (A * (K * ρ)) * (800 * (K * ρ / ρ) ^ 2) :=
        mul_le_mul_of_nonneg_left (separated_cubic_decay_sum hρ hρK L hsep l)
          (by positivity)
      _ = 800 * A * K ^ 3 * ρ := by field_simp
  calc
    _ ≤ ∑ _l ∈ L, 800 * A * K ^ 3 * ρ := Finset.sum_le_sum hrow
    _ = _ := by simp; ring

end Submission.Obl.br3_discrete_high_low
