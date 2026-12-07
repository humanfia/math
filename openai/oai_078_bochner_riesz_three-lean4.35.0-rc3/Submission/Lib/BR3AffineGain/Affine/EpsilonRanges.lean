-- Packaged from this workspace: origin/x0093-affine_lib, commit 24b3c6c64b85, Submission/Lib/BR3AffineFurstenberg/EpsilonRanges.lean.
-- Adapted from this tree, o005 branches x0093/x0114.
import Submission.Lib.BR3AffineGain.Affine.Epsilon
import Submission.Lib.BR3Wolff

attribute [local simp]
  Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_zero
  Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_one
  Submission.Lib.BR3AffineGain.Affine.NormalChart.norm_normal
  Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_zero
  Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_one

namespace Submission.Lib.BR3AffineGain.Affine.NormalChart

open Submission.Lib.BR3Incidence

/-- A proportional-mass epsilon improvement at arbitrary point dimension. -/
def DimensionGain (s d e : ℝ) : Prop := by
  classical
  exact ∃ η ρ₀ c : ℝ, 0 < η ∧ 0 < ρ₀ ∧ 0 < c ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ (M : ℝ) (P : Finset Plane)
      (T : Plane → Finset Plane), Configuration ρ η s d M P T →
        c * ρ ^ (-s - e) * M ≤ ((P.biUnion T).card : ℝ)

/-- A point population of higher dimension also obeys lower-dimensional ball
bounds, so a gain at point dimension one holds for every `d ≥ 1`. -/
theorem AffineGain.dimension_ge_one {s d e : ℝ} (h : AffineGain s e) (hd : 1 ≤ d) :
    DimensionGain s d e := by
  classical
  obtain ⟨η, D, c, hη, hD, hc, hest⟩ := h
  refine ⟨η, min 1 D, c, hη, lt_min zero_lt_one hD, hc, ?_⟩
  intro ρ hρ hρD M P T hcfg
  have hρ1 : ρ ≤ 1 := (hρD.trans_le (min_le_left _ _)).le
  exact hest ρ hρ (hρD.trans_le (min_le_right _ _)) M P T
    (hcfg.weaken hρ hρ1 le_rfl le_rfl hd)

/-- The elementary two-lines estimate already gives a gain when `d > 2s`. -/
theorem dimension_gain_of_two_s_lt_d {s d : ℝ} (hs : 0 < s) (hds : 2 * s < d) :
    ∃ e : ℝ, 0 < e ∧ DimensionGain s d e := by
  classical
  let e := (d / 2 - s) / 2
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨η, D, c, hη, hD, hc, hest⟩ :=
    Submission.Lib.BR3Wolff.wolff_estimate s d e hs (by linarith) he
  refine ⟨e, he, η, D, c, hη, hD, hc, ?_⟩
  intro ρ hρ hρD M P T hcfg
  have hexp : -d / 2 + e = -s - e := by dsimp [e]; ring
  simpa only [hexp] using hest ρ hρ hρD P M T hcfg

/-- The bush estimate and the elementary two-lines bound together cover every
slope dimension below one at all point dimensions at least one. -/
theorem dimension_gain_ge_one_of_bush (h : SetBushInput) {s d : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hd : 1 ≤ d) :
    ∃ e : ℝ, 0 < e ∧ DimensionGain s d e := by
  by_cases hsmall : 2 * s < 1
  · exact dimension_gain_of_two_s_lt_d hs (hsmall.trans_le hd)
  · have hslo : 1 / 4 ≤ s := by linarith
    obtain ⟨e, he, hgain⟩ := affine_epsilon_improvement_of_bush h hs hslo hs1
    exact ⟨e, he, hgain.dimension_ge_one hd⟩

end Submission.Lib.BR3AffineGain.Affine.NormalChart
