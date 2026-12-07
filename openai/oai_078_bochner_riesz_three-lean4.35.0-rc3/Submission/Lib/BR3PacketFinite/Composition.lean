/-
Adapted from: here:o033

Finite packet helper proofs developed by session x0111.
-/

import Mathlib

/-!
Finite score bookkeeping in Section 10. The analytic construction supplies
the five displayed comparisons; this module proves their simultaneous
deficit budget and the finite Markov selection used on that budget.
-/

namespace Submission.Lib.BR3PacketFinite

/-- The four composition deficits are nonnegative, and their total is bounded
by the endpoint deficit plus five error allowances. -/
theorem finite_composition_deficit_budget {ι : Type*} (s : Finset ι)
    (p Aall Aret K P : ι → ℝ) (hsum : ∑ i ∈ s, p i = 1)
    (K₀ β r t H b R endpoint : ℝ)
    (hbefore : H + b + (∑ i ∈ s, p i * Aall i) ≤ K₀ + β * r + 2 * R)
    (hret : ∀ i ∈ s, Aret i ≤ Aall i)
    (hroot : ∀ i ∈ s, K i ≤ Aret i + R)
    (hgrowth : ∀ i ∈ s, P i ≤ K i + β * (t - r) + R)
    (hsplit : endpoint ≤ H + b + (∑ i ∈ s, p i * P i) + R) :
    let d₀ := K₀ + β * r - (H + b + ∑ i ∈ s, p i * Aall i) + 2 * R
    let d₁ := fun i => Aall i - Aret i
    let d₂ := fun i => Aret i - K i + R
    let d₃ := fun i => K i + β * (t - r) - P i + R
    0 ≤ d₀ ∧ (∀ i ∈ s, 0 ≤ d₁ i ∧ 0 ≤ d₂ i ∧ 0 ≤ d₃ i) ∧
      d₀ + (∑ i ∈ s, p i * (d₁ i + d₂ i + d₃ i)) ≤
        K₀ + β * t - endpoint + 5 * R := by
  dsimp only
  refine ⟨by linarith, ?_, ?_⟩
  · intro i hi
    exact ⟨sub_nonneg.mpr (hret i hi), by linarith [hroot i hi],
      by linarith [hgrowth i hi]⟩
  · have hpoint (i : ι) :
        p i * (Aall i - Aret i + (Aret i - K i + R) +
          (K i + β * (t - r) - P i + R)) =
        p i * Aall i - p i * P i + p i * (β * (t - r) + 2 * R) := by ring
    have hc : (∑ i ∈ s, p i * (Aall i - Aret i + (Aret i - K i + R) +
        (K i + β * (t - r) - P i + R))) =
        (∑ i ∈ s, p i * Aall i) - (∑ i ∈ s, p i * P i) + β * (t - r) + 2 * R := by
      simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hsum]
      ring
    rw [hc]
    linarith

/-- A finite nonnegative deficit budget controls the probability of the bad
branches. This permits restriction inside any specified event as well. -/
theorem weighted_bad_mass_le {ι : Type*} (s : Finset ι) (p d : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hd : ∀ i ∈ s, 0 ≤ d i)
    {θ R : ℝ} (hθ : 0 < θ) (hbudget : ∑ i ∈ s, p i * d i ≤ R) :
    (∑ i ∈ s.filter (fun i => θ < d i), p i) ≤ R / θ := by
  apply (le_div_iff₀ hθ).mpr
  calc
    _ = ∑ i ∈ s.filter (fun i => θ < d i), p i * θ := Finset.sum_mul ..
    _ ≤ ∑ i ∈ s.filter (fun i => θ < d i), p i * d i := by
      apply Finset.sum_le_sum
      intro i hi
      have hh := Finset.mem_filter.mp hi
      exact mul_le_mul_of_nonneg_left hh.2.le (hp i hh.1)
    _ ≤ ∑ i ∈ s, p i * d i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i hi _ => mul_nonneg (hp i hi) (hd i hi))
    _ ≤ R := hbudget

end Submission.Lib.BR3PacketFinite
