import Mathlib

/-! Adapted from: here:o009
Original proofs developed for Theorem 2.17 of the supplied Kakeya paper. -/

/-! Polynomial complexity of the finite separated slope family in DK4. -/

namespace Submission.Lib.K4ModelReduction

open MeasureTheory Metric Set
open scoped ENNReal

/-- Disjoint smoothing balls give a polynomial upper bound on the number
of bounded, separated slopes. -/
theorem separated_slopes_cardinality {n : ℕ}
    (s : Fin n → EuclideanSpace ℝ (Fin 3)) {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R) (hs : ∀ i, ‖s i‖ ≤ R)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (s i) (s j)) :
    (n : ℝ) * δ ^ 3 ≤ 64 * (R + δ / 4) ^ 3 := by
  have hdisj : Pairwise (fun i j => Disjoint (ball (s i) (δ / 4)) (ball (s j) (δ / 4))) := by
    intro i j hij
    exact ball_disjoint_ball ((by linarith : δ / 4 + δ / 4 ≤ δ).trans (hsep i j hij))
  have hsub : (⋃ i, ball (s i) (δ / 4)) ⊆ ball 0 (R + δ / 4) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    have htri := dist_triangle x (s i) 0
    rw [mem_ball] at hi
    rw [mem_ball, dist_zero_right]
    simp only [dist_zero_right] at htri
    linarith [hs i]
  have hvol : (∑ i, volume (ball (s i) (δ / 4))) ≤
      volume (ball (0 : EuclideanSpace ℝ (Fin 3)) (R + δ / 4)) := by
    have heq : volume (⋃ i, ball (s i) (δ / 4)) = ∑ i, volume (ball (s i) (δ / 4)) := by
      simpa only [tsum_fintype] using
        (measure_iUnion (μ := volume) hdisj (fun _ => measurableSet_ball))
    rw [← heq]
    exact measure_mono hsub
  simp only [EuclideanSpace.volume_ball_fin_three, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hvol
  rw [← mul_assoc] at hvol
  have hπ0 : ENNReal.ofReal (Real.pi * 4 / 3) ≠ 0 := by positivity
  have hcancel := (ENNReal.mul_le_mul_iff_left hπ0 ENNReal.ofReal_ne_top).1 hvol
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg n), ← ENNReal.ofReal_pow (by positivity)] at hcancel
  have hreal : (n : ℝ) * (δ / 4) ^ 3 ≤ (R + δ / 4) ^ 3 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcancel
  calc
    (n : ℝ) * δ ^ 3 = 64 * ((n : ℝ) * (δ / 4) ^ 3) := by ring
    _ ≤ 64 * (R + δ / 4) ^ 3 := mul_le_mul_of_nonneg_left hreal (by norm_num)

/-- The bounded direction chart in DK4 has at most a fixed multiple of
`δ⁻³` indices; hence the internal index is tempered data. -/
theorem unit_chart_slope_cardinality {n : ℕ}
    (s : Fin n → EuclideanSpace ℝ (Fin 3)) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : ∀ i, ‖s i‖ ≤ 2)
    (hsep : ∀ i j, i ≠ j → δ ≤ dist (s i) (s j)) :
    (n : ℝ) * δ ^ 3 ≤ 729 := by
  have h := separated_slopes_cardinality s hδ (by norm_num) hs hsep
  have hpow : (2 + δ / 4) ^ 3 ≤ (9 / 4 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  nlinarith

end Submission.Lib.K4ModelReduction
