/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Filling/PowerMean.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Filling/PowerMean.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 4316121bf6f0e665480e4dc793a0b157f9e74aeb,
-- file Submission/Obl/k4_original_potential_reference_completion/Broad/SourceGeometry/BroadCells.lean. Existing attributions are retained below.
/- Adapted from this LOT tree, obligation o204, session x0706, branch x0706, commit
   7d685445d6f7737c24b290b9e94f6556b575e750, file Submission/Obl/k4_uniform_sampled_isotropic_branches/SourceGeometry/BroadCells.lean
   (namespace renamed to Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad; Native.* read as x0945's adapted Narrowing.*).
   The attributions that file carries are kept below. -/
/- Adapted from this LOT tree oai_074_kakeya_four_dimensions, obligation o106,
   session x0352, commit b976e86c1df62f72f3fa9d42b0a0c928d33ecc7d;
   original file Submission/Obl/k4_isotropic_path_improvement/BroadCells.lean.
   Existing source comments and attributions are preserved below. -/
import Mathlib

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad.SourceGeometry

open scoped BigOperators
noncomputable section

/-- Power mean combines local lower bounds with a summed upper budget. -/
theorem finite_power_mean_budget {α : Type*} [Fintype α]
    (mass F : α → ℝ) (hmass : ∀ q, 0 ≤ mass q)
    (p c B : ℝ) (hp : 1 ≤ p) (hc : 0 ≤ c)
    (hcell : ∀ q, c * mass q ^ p ≤ F q) (hbudget : ∑ q, F q ≤ B) :
    c * (∑ q, mass q) ^ p ≤ (Fintype.card α : ℝ) ^ (p - 1) * B := by
  classical
  calc
    c * (∑ q, mass q) ^ p ≤
        c * ((Fintype.card α : ℝ) ^ (p - 1) * ∑ q, mass q ^ p) := by
      apply mul_le_mul_of_nonneg_left _ hc
      simpa using Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
        Finset.univ (f := mass) hp (fun q _ => hmass q)
    _ = (Fintype.card α : ℝ) ^ (p - 1) * (∑ q, c * mass q ^ p) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ (Fintype.card α : ℝ) ^ (p - 1) * B := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.sum_le_sum (fun q _ => hcell q)).trans hbudget

/-- A cellwise determinant lower bound forces a cardinality constraint.
For the velocity-graph argument `θ` is the successful determinant fraction
and `mass` is the cell incidence mass divided by its crossing duration. -/
theorem broad_cell_power_budget {n m : ℕ} (hn : 2 ≤ n)
    (mass F : Fin m → ℝ) (hmass : ∀ q, 0 ≤ mass q)
    (θ B : ℝ) (hθ : 0 ≤ θ)
    (hcell : ∀ q, θ * mass q ^ n ≤ F q)
    (hbudget : ∑ q, F q ^ ((1 : ℝ) / ((n : ℝ) - 1)) ≤ B) :
    θ ^ ((1 : ℝ) / ((n : ℝ) - 1)) *
      (∑ q, mass q) ^ ((n : ℝ) / ((n : ℝ) - 1)) ≤
      (m : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) * B := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) - 1 := by linarith
  have hp : 1 ≤ (n : ℝ) / ((n : ℝ) - 1) := by
    rw [le_div_iff₀ hn0]
    linarith
  have heq : (n : ℝ) / ((n : ℝ) - 1) - 1 = 1 / ((n : ℝ) - 1) := by
    field_simp
    ring
  have hlocal (q : Fin m) : θ ^ ((1 : ℝ) / ((n : ℝ) - 1)) *
      mass q ^ ((n : ℝ) / ((n : ℝ) - 1)) ≤ F q ^ ((1 : ℝ) / ((n : ℝ) - 1)) := by
    have h := Real.rpow_le_rpow (mul_nonneg hθ (pow_nonneg (hmass q) n))
      (hcell q) (by positivity : 0 ≤ (1 : ℝ) / ((n : ℝ) - 1))
    rw [Real.mul_rpow hθ (pow_nonneg (hmass q) n),
      ← Real.rpow_natCast_mul (hmass q) n] at h
    simpa only [mul_one_div] using h
  have hmean := finite_power_mean_budget mass
    (fun q => F q ^ ((1 : ℝ) / ((n : ℝ) - 1))) hmass
    ((n : ℝ) / ((n : ℝ) - 1)) (θ ^ ((1 : ℝ) / ((n : ℝ) - 1))) B
    hp (Real.rpow_nonneg hθ _) hlocal hbudget
  simpa only [Fintype.card_fin, heq] using hmean

/-- The base-filling step uses the corresponding three-dimensional moment. -/
theorem broad_cell_constraint_three {m : ℕ}
    (mass F : Fin m → ℝ) (hmass : ∀ q, 0 ≤ mass q)
    (θ B : ℝ) (hθ : 0 ≤ θ)
    (hcell : ∀ q, θ * mass q ^ 3 ≤ F q)
    (hbudget : ∑ q, F q ^ ((1 : ℝ) / 2) ≤ B) :
    θ * (∑ q, mass q) ^ 3 ≤ (m : ℝ) * B ^ 2 := by
  have h := broad_cell_power_budget (n := 3) (by decide) mass F hmass θ B hθ hcell
    (by norm_num only [Nat.cast_ofNat, show (3 : ℝ) - 1 = 2 by norm_num]; exact hbudget)
  norm_num only [Nat.cast_ofNat, show (3 : ℝ) - 1 = 2 by norm_num] at h
  have hpow := pow_le_pow_left₀
    (mul_nonneg (Real.rpow_nonneg hθ _) (Real.rpow_nonneg
      (Finset.sum_nonneg (fun q _ => hmass q)) _)) h 2
  simp only [mul_pow] at hpow
  rw [← Real.rpow_mul_natCast hθ,
    ← Real.rpow_mul_natCast (Finset.sum_nonneg (fun q _ => hmass q)),
    ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ m)] at hpow
  norm_num at hpow
  exact hpow

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad.SourceGeometry
