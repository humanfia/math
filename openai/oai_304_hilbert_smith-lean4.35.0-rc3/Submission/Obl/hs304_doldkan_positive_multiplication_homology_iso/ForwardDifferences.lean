import Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso.PolynomialInversion
import Mathlib.Algebra.Group.ForwardDiff

open scoped BigOperators

namespace Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso

/-- Vanishing alternating differences give a finite Newton expansion. -/
lemma binomial_expansion_of_differences
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : ℕ → V) (d : ℕ)
    (h : ∀ r, d < r →
      ∑ i ∈ Finset.range (r + 1), ((-1 : ℤ) ^ (r - i) * r.choose i) • f i = 0) :
    ∃ c : Fin (d + 1) → V, ∀ k,
      f k = ∑ j : Fin (d + 1), (k.choose (j : ℕ) : ℚ) • c j := by
  classical
  let c : ℕ → V := fun r => ((fwdDiff (1 : ℕ))^[r] f) 0
  have hc : ∀ r, d < r → c r = 0 := by
    intro r hr
    simpa [c, fwdDiff_iter_eq_sum_shift] using h r hr
  refine ⟨fun j => c j, ?_⟩
  intro k
  have hk : f k = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) • c j := by
    simpa [c, Nat.cast_smul_eq_nsmul] using shift_eq_sum_fwdDiff_iter (1 : ℕ) f k 0
  change f k = ∑ j : Fin (d + 1), (k.choose (j : ℕ) : ℚ) • c (j : ℕ)
  rw [hk, Fin.sum_univ_eq_sum_range (fun j => (k.choose j : ℚ) • c j)]
  by_cases hkd : k ≤ d
  · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkd))
    intro j hj hjk
    have hkj : k < j := by simpa using hjk
    simp [Nat.choose_eq_zero_of_lt hkj]
  · apply (Finset.sum_subset
      (Finset.range_mono (Nat.succ_le_succ (Nat.le_of_lt (Nat.lt_of_not_ge hkd)))) ?_).symm
    intro j hj hjd
    have hdj : d < j := by simpa using hjd
    simp [hc j hdj]

/-- This is the abstract last step of the augmentation-ideal power-map proof. -/
theorem bijective_of_vanishing_power_differences
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (P : ℕ → Module.End ℚ V) (hone : P 1 = 1)
    (hmul : ∀ a b, P (a * b) = P a * P b)
    (d : ℕ)
    (hdiff : ∀ r, d < r →
      ∑ i ∈ Finset.range (r + 1), ((-1 : ℤ) ^ (r - i) * r.choose i) • P i = 0)
    {m : ℕ} (hm : 0 < m) : Function.Bijective (P m) := by
  obtain ⟨c, hc⟩ := binomial_expansion_of_differences P d hdiff
  apply bijective_of_binomial_orbits_interpolation P hone hmul _ hm
  intro x
  refine ⟨d, fun j => c j x, ?_⟩
  intro k
  simpa using LinearMap.congr_fun (hc k) x

end Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso
