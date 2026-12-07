import Mathlib
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsEntropy

namespace Submission.Obl.br3_regular_small_sum_tree_inverse

open Finset
open Submission.Lib.BR3Transport
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- Each distance from an integer has at most two realizations. -/
theorem natAbs_fiber_card_le_two (F : Finset ℤ) (c : ℤ) (n : ℕ) :
    (F.filter (fun z => (z - c).natAbs = n)).card ≤ 2 := by
  classical
  have hsub : F.filter (fun z => (z - c).natAbs = n) ⊆ {c + n, c - n} := by
    intro z hz
    rcases Int.natAbs_eq_iff.mp (mem_filter.mp hz).2 with h | h
    · simp only [mem_insert, mem_singleton]
      left
      omega
    · simp only [mem_insert, mem_singleton]
      right
      omega
  exact (card_le_card hsub).trans (card_insert_le _ _ |>.trans (by simp))

/-- The normalizing constant of a discrete Laplace weight is uniformly bounded. -/
theorem sum_geometric_natAbs_le (F : Finset ℤ) (c : ℤ) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) :
    ∑ z ∈ F, r ^ (z - c).natAbs ≤ 2 / (1 - r) := by
  classical
  let N := F.image (fun z => (z - c).natAbs)
  have hgeom := summable_geometric_of_abs_lt_one (show |r| < 1 by rwa [abs_of_nonneg hr])
  calc
    ∑ z ∈ F, r ^ (z - c).natAbs =
        ∑ n ∈ N, ∑ z ∈ F.filter (fun z => (z - c).natAbs = n), r ^ (z - c).natAbs :=
      (sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem _ hz) _).symm
    _ = ∑ n ∈ N, ((F.filter (fun z => (z - c).natAbs = n)).card : ℝ) * r ^ n := by
      apply sum_congr rfl
      intro n hn
      calc
        _ = ∑ _z ∈ F.filter (fun z => (z - c).natAbs = n), r ^ n := by
          apply sum_congr rfl
          intro z hz
          rw [(mem_filter.mp hz).2]
        _ = _ := by simp
    _ ≤ ∑ n ∈ N, 2 * r ^ n := by
      apply sum_le_sum
      intro n hn
      gcongr
      exact_mod_cast natAbs_fiber_card_le_two F c n
    _ = 2 * ∑ n ∈ N, r ^ n := (mul_sum ..).symm
    _ ≤ 2 * ∑' n : ℕ, r ^ n := by
      gcongr
      exact hgeom.sum_le_tsum N (fun n _ => pow_nonneg hr n)
    _ = 2 / (1 - r) := by
      rw [tsum_geometric_of_abs_lt_one (show |r| < 1 by rwa [abs_of_nonneg hr])]
      rfl

/-- The entropy of an integer variable is controlled by its first absolute moment. -/
theorem entropy_le_log_moment {Ω : Type*} [Fintype Ω]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (Z : Ω → ℤ) (c : ℤ) {M : ℝ} (hM : 0 < M) :
    Obs.ent P Z ≤ Real.log (2 * (M + 1)) +
      (∑ ω, P ω * |((Z ω - c : ℤ) : ℝ)|) / M := by
  classical
  let r := M / (M + 1)
  have hMp : 0 < M + 1 := by linarith
  have hr : 0 < r := div_pos hM hMp
  have hr1 : r < 1 := (div_lt_one hMp).mpr (by linarith)
  let g : ℤ → ℝ := fun z => r ^ (z - c).natAbs
  have hg : ∀ z, 0 ≤ g z := fun z => pow_nonneg hr.le _
  have hgpos : ∀ ω, 0 < P ω → 0 < g (Z ω) := fun ω _ => pow_pos hr _
  have hsum : ∑ z ∈ univ.image Z, (if fiberMass P Z z = 0 then 0 else g z) ≤
      2 * (M + 1) := by
    calc
      _ ≤ ∑ z ∈ univ.image Z, g z := by
        apply sum_le_sum
        intro z hz
        split_ifs <;> simp only [le_refl, hg]
      _ ≤ 2 / (1 - r) := sum_geometric_natAbs_le _ c hr.le hr1
      _ = 2 * (M + 1) := by dsimp [r]; field_simp; ring
  have hG := Obs.gibbs_fiber hP hP1 Z g hg hgpos hsum
  have hnat (z : ℤ) : ((z - c).natAbs : ℝ) = |((z - c : ℤ) : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    rfl
  have hexpand : ∑ ω, P ω * (Real.log (g (Z ω)) - Real.log (fiberMass P Z (Z ω))) =
      Obs.ent P Z + (∑ ω, P ω * |((Z ω - c : ℤ) : ℝ)|) * Real.log r := by
    simp only [g, Real.log_pow, hnat, Obs.ent, mul_sub, mul_neg,
      ← mul_assoc, ← sum_mul, sum_sub_distrib, sum_neg_distrib]
    ring
  have hlog : -Real.log r ≤ 1 / M := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [Real.log_inv] at h
    calc
      -Real.log r ≤ r⁻¹ - 1 := h
      _ = 1 / M := by dsimp [r]; field_simp; ring
  have hmoment : 0 ≤ ∑ ω, P ω * |((Z ω - c : ℤ) : ℝ)| :=
    sum_nonneg (fun ω _ => mul_nonneg (hP ω) (abs_nonneg _))
  rw [hexpand] at hG
  have hm := mul_le_mul_of_nonneg_left hlog hmoment
  simp only [mul_one_div] at hm
  nlinarith

end Submission.Obl.br3_regular_small_sum_tree_inverse
