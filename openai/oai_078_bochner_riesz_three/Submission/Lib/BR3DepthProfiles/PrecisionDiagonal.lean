/-
Adapted from: here:o080
Written by session x0291 from the supplied finite rate statement and Mathlib.
-/

import Mathlib

namespace Submission.Lib.BR3DepthProfiles

open Filter Topology

/-- Fix the block depths first. A growing finite menu of errors can then be
made small in block units along one strictly increasing precision subsequence. -/
theorem exists_finite_error_diagonal
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (L : ℕ → ℝ)
    (hL : Tendsto L atTop atTop) (err : ℕ → ℕ → ℕ → ℝ)
    (herr : ∀ n j, Tendsto (err n j) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ n : ℕ,
      (n : ℝ) ≤ h n * L (s n) ∧
        ∀ j, j ≤ n → |err n j (s n)| ≤ h n / ((n : ℝ) + 1) := by
  apply extraction_forall_of_eventually (P := fun n k =>
    (n : ℝ) ≤ h n * L k ∧ ∀ j, j ≤ n → |err n j k| ≤ h n / ((n : ℝ) + 1))
  intro n
  have hε : 0 < h n / ((n : ℝ) + 1) := div_pos (hh n) (by positivity)
  have herrors : ∀ᶠ k in atTop, ∀ j ∈ Finset.range (n + 1),
      |err n j k| ≤ h n / ((n : ℝ) + 1) := by
    apply (Filter.eventually_all_finset _).mpr
    intro j _
    have hlim : Tendsto (fun k => |err n j k|) atTop (𝓝 0) := by
      simpa using (herr n j).abs
    exact (hlim.eventually (gt_mem_nhds hε)).mono fun k hk => hk.le
  filter_upwards [herrors, (hL.const_mul_atTop (hh n)).eventually
    (eventually_ge_atTop (n : ℝ))] with k hk hlarge
  exact ⟨hlarge, fun j hj => hk j (Finset.mem_range.mpr (by omega))⟩

/-- Positive precisions tending to zero have divergent logarithmic precision. -/
theorem log_precision_tendsto {ρ : ℕ → ℝ}
    (hρ : ∀ k, 0 < ρ k) (hlim : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun k => Real.log (1 / ρ k)) atTop atTop := by
  have hlim' : Tendsto ρ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hρ⟩
  simpa only [one_div, Function.comp_def] using Real.tendsto_log_atTop.comp
    (tendsto_inv_nhdsGT_zero.comp hlim')

/-- Diagonal selection preserves every fixed outer requirement and forces
the actual block precision to tend to zero. -/
theorem exists_precision_error_diagonal
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (ρ : ℕ → ℝ)
    (hρ : ∀ k, 0 < ρ k) (hρlim : Tendsto ρ atTop (𝓝 0))
    (err : ℕ → ℕ → ℕ → ℝ) (herr : ∀ n j, Tendsto (err n j) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      (∀ n : ℕ, (n : ℝ) ≤ h n * Real.log (1 / ρ (s n)) ∧
        ∀ j, j ≤ n → |err n j (s n)| ≤ h n / ((n : ℝ) + 1)) ∧
      Tendsto (fun n => ρ (s n) ^ h n) atTop (𝓝 0) := by
  obtain ⟨s, hs, Hs⟩ := exists_finite_error_diagonal h hh
    (fun k => Real.log (1 / ρ k)) (log_precision_tendsto hρ hρlim) err herr
  refine ⟨s, hs, Hs, ?_⟩
  have hlarge : Tendsto (fun n => h n * Real.log (1 / ρ (s n))) atTop atTop :=
    tendsto_atTop_mono (fun n => (Hs n).1) tendsto_natCast_atTop_atTop
  have heq (n : ℕ) : ρ (s n) ^ h n =
      Real.exp (-(h n * Real.log (1 / ρ (s n)))) := by
    rw [Real.rpow_def_of_pos (hρ (s n)), one_div, Real.log_inv]
    congr 1
    ring
  simp_rw [heq]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlarge)

end Submission.Lib.BR3DepthProfiles
