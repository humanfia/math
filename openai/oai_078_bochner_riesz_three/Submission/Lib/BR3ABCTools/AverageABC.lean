/- Adapted from: here:o088
 Original finite weighted ABC helpers by x0331. -/
import Submission.Lib.BR3ABCTools.MostSlopes

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

theorem ABCModel.relation_mass_le {δ a b g h : ℝ} (M : ABCModel δ a b g h)
    (H : Finset (ℝ × ℕ)) (hH : H ⊆ M.A.product M.B) :
    (∑ p ∈ H, M.ν p.2) ≤ M.A.card := by
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hH
    (fun p hp _ => (M.column_unit p.2 (Finset.mem_product.mp hp).2).1)
  simpa only [Finset.product_eq_sprod, Finset.sum_product, M.column_prob, Finset.sum_const, nsmul_eq_mul,
    mul_one] using hsum

/-- When all selected relations have small projections, their average mass is
bounded by the dense-relation threshold and the original exceptional slope mass. -/
theorem ABCModel.average_small_relations_le {δ a b g h e : ℝ}
    (M : ABCModel δ a b g h) (hδ : 0 < δ)
    (H : ℕ → Finset (ℝ × ℕ))
    (hH : ∀ k ∈ M.C, H k ⊆ M.A.product M.B)
    (hsmall : ∀ k ∈ M.C, 0 < M.ω k →
      (((H k).image (fun p => ⌊(p.1 + M.w k * M.v p.2) / δ⌋)).card : ℝ) ≤
        δ ^ (-e) * M.A.card) :
    (∑ k ∈ M.C, M.ω k * (∑ p ∈ H k, M.ν p.2)) ≤
      (δ ^ e + M.badMass e) * M.A.card := by
  classical
  have hpoint (k : ℕ) (hk : k ∈ M.C) :
      M.ω k * (∑ p ∈ H k, M.ν p.2) ≤
        M.ω k * (δ ^ e * M.A.card) +
          (if M.BadSlope e k then M.ω k * M.A.card else 0) := by
    have hω : 0 ≤ M.ω k := (M.slope_unit k hk).1
    by_cases hbad : M.BadSlope e k
    · simp only [hbad, ite_true]
      have hm := mul_le_mul_of_nonneg_left (M.relation_mass_le (H k) (hH k hk)) hω
      have hp : 0 ≤ M.ω k * (δ ^ e * M.A.card) := by positivity
      linarith
    · simp only [hbad, ite_false, add_zero]
      by_cases hz : M.ω k = 0
      · simp [hz]
      · have hpos : 0 < M.ω k := lt_of_le_of_ne hω (Ne.symm hz)
        have hmass : (∑ p ∈ H k, M.ν p.2) ≤ δ ^ e * M.A.card := by
          by_contra hfail
          exact hbad ⟨H k, hH k hk, le_of_not_ge hfail, hsmall k hk hpos⟩
        exact mul_le_mul_of_nonneg_left hmass hω
  have hsum := Finset.sum_le_sum hpoint
  have hbad : (∑ k ∈ M.C, if M.BadSlope e k then M.ω k * M.A.card else 0) =
      M.badMass e * M.A.card := by
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    rfl
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, M.slope_prob, one_mul, hbad] at hsum
  simpa only [add_mul] using hsum

/-- A weighted average form of ABC, convenient when overlap extraction controls
the mean density rather than the density at every slope separately. -/
theorem WeightedABC.average_small_relations (hABC : WeightedABC)
    {a b g : ℝ} (hb : 0 < b) (hba : b ≤ a) (ha : a < 1)
    (hbg : a - b < g) (hg : g ≤ 1) :
    ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧ D ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < D → ∀ M : ABCModel δ a b g h,
      ∀ H : ℕ → Finset (ℝ × ℕ),
        (∀ k ∈ M.C, H k ⊆ M.A.product M.B) →
        (∀ k ∈ M.C, 0 < M.ω k →
          (((H k).image (fun p => ⌊(p.1 + M.w k * M.v p.2) / δ⌋)).card : ℝ) ≤
            δ ^ (-e) * M.A.card) →
        (∑ k ∈ M.C, M.ω k * (∑ p ∈ H k, M.ν p.2)) <
          (δ ^ e + δ ^ h) * M.A.card := by
  obtain ⟨e, h, D, he, hh, hD, hD1, hmost⟩ := hABC.most_slopes hb hba ha hbg hg
  refine ⟨e, h, D, he, hh, hD, hD1, ?_⟩
  intro δ hδ hδD M H hH hsmall
  have hbmass := hmost δ hδ hδD M
  exact (M.average_small_relations_le hδ H hH hsmall).trans_lt
    (mul_lt_mul_of_pos_right (by linarith only [hbmass])
      (Nat.cast_pos.mpr M.nonempty.card_pos))

end Submission.Lib.BR3ABCTools
