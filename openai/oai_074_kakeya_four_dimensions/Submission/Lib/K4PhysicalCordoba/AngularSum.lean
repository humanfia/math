/- Adapted from: here:o290
   Original proofs by session x1054, commit 756dc013,
   Submission/Obl/k4_profile_adapted_quadratic_completion/PhysicalCordoba/AngularSum.lean.
   Physical strip geometry and weighted second moments; no outside formal code. -/
import Mathlib

namespace Submission.Lib.K4PhysicalCordoba

open Finset

/-- The discrete angular kernel, including its bounded diagonal. -/
noncomputable def angularWeight {n : ℕ} (i j : Fin n) : ℝ :=
  ((Nat.dist i.val j.val + 1 : ℕ) : ℝ)⁻¹

/-- There are at most two ordered directions at each nonzero index
distance. Consequently every row of the angular kernel is harmonic. -/
theorem angularWeight_sum_le {n : ℕ} (i : Fin n) :
    (∑ j : Fin n, angularWeight i j) ≤ 2 * (harmonic n : ℝ) := by
  classical
  have hh : (harmonic n : ℝ) = ∑ k ∈ Icc 1 n, (k : ℝ)⁻¹ := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have hl : (∑ j ∈ (univ : Finset (Fin n)).filter (fun j => j.val ≤ i.val),
      angularWeight i j) ≤ (harmonic n : ℝ) := by
    rw [hh]
    apply sum_le_sum_of_injOn (fun j : Fin n => i.val - j.val + 1)
    · intro j hj k hk he
      dsimp only at he
      have hj' := (mem_filter.mp hj).2
      have hk' := (mem_filter.mp hk).2
      apply Fin.ext
      omega
    · intro k hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      have hj' := (mem_filter.mp hj).2
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj
      have hj' := (mem_filter.mp hj).2
      simp only [angularWeight, Nat.dist_eq_sub_of_le_right hj', le_refl]
    · intro k _ _
      positivity
  have hr : (∑ j ∈ (univ : Finset (Fin n)).filter (fun j => ¬ j.val ≤ i.val),
      angularWeight i j) ≤ (harmonic n : ℝ) := by
    rw [hh]
    apply sum_le_sum_of_injOn (fun j : Fin n => j.val - i.val + 1)
    · intro j hj k hk he
      dsimp only at he
      have hj' := (mem_filter.mp hj).2
      have hk' := (mem_filter.mp hk).2
      apply Fin.ext
      omega
    · intro k hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      have hj' := (mem_filter.mp hj).2
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj
      have hj' : i.val ≤ j.val := by have := (mem_filter.mp hj).2; omega
      simp only [angularWeight, Nat.dist_eq_sub_of_le hj', le_refl]
    · intro k _ _
      positivity
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Fin n))
    (fun j => j.val ≤ i.val) (angularWeight i)
  linarith

/-- The angular row bound has logarithmic loss in the number of separated
directions, independently of their intercepts and weights. -/
theorem angularWeight_sum_le_log {n : ℕ} (i : Fin n) :
    (∑ j : Fin n, angularWeight i j) ≤ 2 * (1 + Real.log n) :=
  (angularWeight_sum_le i).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (by norm_num))

end Submission.Lib.K4PhysicalCordoba
