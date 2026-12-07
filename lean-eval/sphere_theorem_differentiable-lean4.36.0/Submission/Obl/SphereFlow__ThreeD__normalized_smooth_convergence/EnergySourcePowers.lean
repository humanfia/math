import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.QuadraticEnergy

/-! The lower-order quadratic energy source retains a positive decay exponent. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

theorem lower_energy_source_power_bound
    (E B : ℕ → ℝ) (hE : ∀ j, 0 ≤ E j) (hB : ∀ j, 0 ≤ B j)
    {r β : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hβ : 0 ≤ β)
    {n k : ℕ} (hkn : k ≤ n+1)
    (hb : ∀ j, 0 < j → j ≤ n → E j ≤ B j*r^(β-2-j)) :
    r*(∑ p ∈ positiveAntidiagonal k, E p.1*E p.2) ≤
      (∑ p ∈ positiveAntidiagonal k, B p.1*B p.2)*r^(β-3-k) := by
  rw [mul_sum, sum_mul]
  apply sum_le_sum
  intro p hp
  obtain ⟨hs,hp⟩ := mem_filter.mp hp
  have hs : p.1+p.2=k := HasAntidiagonal.mem_antidiagonal.mp hs
  have hi : p.1 ≤ n := by omega
  have hj : p.2 ≤ n := by omega
  have hsR : (p.1:ℝ)+(p.2:ℝ) = k := by exact_mod_cast hs
  calc
    r*(E p.1*E p.2) ≤ r*((B p.1*r^(β-2-p.1))*(B p.2*r^(β-2-p.2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hb p.1 hp.1 hi) (hb p.2 hp.2 hj)
        (hE p.2) (mul_nonneg (hB p.1) (Real.rpow_nonneg hr.le _))) hr.le
    _ = (B p.1*B p.2)*r^(2*β-3-k) := by
      rw [show 2*β-3-(k:ℝ) = 1+((β-2-p.1)+(β-2-p.2)) by linarith,
        Real.rpow_add hr, Real.rpow_one, Real.rpow_add hr]
      ring
    _ ≤ (B p.1*B p.2)*r^(β-3-k) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith))
        (mul_nonneg (hB p.1) (hB p.2))

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
