-- Packaged from this workspace: origin/x0093-affine_lib, commit 24b3c6c64b85, Submission/Lib/BR3AffineFurstenberg/SamplingGeometry.lean.
-- Adapted from this tree, o005 branches x0093/x0114.
import Submission.Lib.BR3AffineGain.SamplingCore
import Submission.Lib.BR3AffineGain.Affine.NormalChart

attribute [local simp]
  Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_zero
  Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_one
  Submission.Lib.BR3AffineGain.Affine.NormalChart.norm_normal
  Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_zero
  Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_one

namespace Submission.Lib.BR3AffineGain.Affine.Sampling

open Submission.Lib.BR3AffineGain.SamplingCore hiding Plane

open Submission.Lib.BR3Incidence

alias plane_card_le := Submission.Lib.BR3AffineGain.SamplingCore.plane_card_le
alias line_union_card_le := Submission.Lib.BR3AffineGain.SamplingCore.line_union_card_le

/-- Normalized parameter nonconcentration controls arbitrary slope intervals
within one incident bush. -/
theorem slope_interval_count_le {ρ s C : ℝ} {T : Finset Plane} {x : Plane}
    (hρ : 0 < ρ) (hs : 0 ≤ s) (hC : 1 ≤ C)
    (hx : |x 0| ≤ 1) (hinc : ∀ l ∈ T, |residual x l| ≤ ρ)
    (hNC : Nonconcentrated ρ s C T) (u v : ℝ) :
    ((T.filter (fun l => u ≤ l 0 ∧ l 0 ≤ v)).card : ℝ) ≤
      C * (4 * max ρ |v - u|) ^ s * T.card := by
  classical
  let F := T.filter (fun l => u ≤ l 0 ∧ l 0 ≤ v)
  let q := max ρ |v - u|
  have hqρ : ρ ≤ q := le_max_left _ _
  have hqpos : 0 < q := hρ.trans_le hqρ
  by_cases hF : F.Nonempty
  · obtain ⟨l₀, hl₀⟩ := hF
    obtain ⟨hl₀T, hu₀, hv₀⟩ := Finset.mem_filter.mp hl₀
    have hsub : F ⊆ T.filter (fun l => dist l l₀ ≤ 4 * q) := by
      intro l hl
      obtain ⟨hlT, hu, hv⟩ := Finset.mem_filter.mp hl
      have ha : |l 0 - l₀ 0| ≤ q := by
        apply abs_le.mpr
        have hw : |v - u| ≤ q := le_max_right _ _
        have huv : v - u ≤ |v - u| := le_abs_self _
        constructor <;> linarith
      have hi := incident_intercept_bound hx (hinc l hlT) (hinc l₀ hl₀T)
      exact Finset.mem_filter.mpr ⟨hlT, by linarith [plane_dist_le l l₀]⟩
    exact (show (F.card : ℝ) ≤ (T.filter (fun l => dist l l₀ ≤ 4 * q)).card by
      exact_mod_cast Finset.card_le_card hsub).trans
        (hNC.count_le hC hs l₀ _ (by linarith))
  · have hzero : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    change (F.card : ℝ) ≤ _
    rw [hzero, Finset.card_empty, Nat.cast_zero]
    positivity

end Submission.Lib.BR3AffineGain.Affine.Sampling
