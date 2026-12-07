-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/WeightConvolution.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.DirectionalWeights

/-! Smoothing a piecewise regular height with its transverse derivative
controlled throughout a compact mark. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Filter Metric Topology MeasureTheory ContinuousLinearMap LeanEval.KnotTheory
open scoped ContDiff Convolution

def smoothWeight (b : ContDiffBump (0:R3)) (h : R3 → ℝ) : R3 → ℝ :=
  b.normed volume ⋆[lsmul ℝ ℝ,volume] h

theorem smoothWeight_smooth (b : ContDiffBump (0:R3)) {h : R3 → ℝ} (continuous : Continuous h) :
    ContDiff ℝ ∞ (smoothWeight b h) :=
  b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed continuous.locallyIntegrable

private theorem averaged_increment (b : ContDiffBump (0:R3)) {h : R3 → ℝ} (ch : Continuous h)
    (a z : R3) (c : ℝ) (lower : ∀ w ∈ ball (0:R3) b.rOut, c ≤ h (z-w)-h (a-w)) :
    c ≤ smoothWeight b h z - smoothWeight b h a := by
  let k := b.normed volume
  have integr (p : R3) : Integrable (fun w => k w * h (p-w)) :=
    b.hasCompactSupport_normed.convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
      b.continuous_normed.locallyIntegrable ch p
  change c ≤ (∫ w, k w * h (z-w)) - ∫ w, k w * h (a-w)
  rw [← integral_sub (integr z) (integr a)]
  calc
    c = ∫ w, k w * c := by simp [k,integral_mul_const,b.integral_normed]
    _ ≤ _ := by
      apply integral_mono (b.integrable_normed.mul_const _) ((integr z).sub (integr a))
      intro w
      change k w * c ≤ k w * h (z-w) - k w * h (a-w)
      rw [← mul_sub]
      by_cases hz : k w = 0
      · simp [hz]
      · have inside : w ∈ ball (0:R3) b.rOut := by
          rw [← b.support_normed_eq (μ := volume)]
          exact hz
        exact mul_le_mul_of_nonneg_left (lower w inside) (b.nonneg_normed w)

theorem ScalarBranchesAt.smoothWeight_lower {h : R3 → ℝ} {x v : R3} {slope c : ℝ}
    (B : ScalarBranchesAt h x v slope) (ch : Continuous h) (hc : c < slope) :
    ∃ r > 0, ∀ b : ContDiffBump (0:R3), b.rOut < r → ∀ y ∈ ball x r, ∀ u ∈ ball v r,
      c ≤ fderiv ℝ (smoothWeight b h) y u := by
  obtain ⟨d,hd,chords⟩ := B.directional_secants ch hc
  refine ⟨d/3,by positivity,?_⟩
  intro b small y hy u hu
  have shift {p w : R3} (pNear : p ∈ ball x (d/2)) (wNear : w ∈ ball (0:R3) b.rOut) :
      p-w ∈ ball x d := by
    apply mem_ball.mpr
    apply (dist_triangle (p-w) p x).trans_lt
    rw [show dist (p-w) p = dist w 0 by simp]
    linarith [mem_ball.mp pNear,mem_ball.mp wNear]
  have mid : y ∈ ball x (d/2) := ball_subset_ball (by linarith) hy
  let l (s : ℝ) := y+s • u
  have dl : HasDerivAt l u 0 := by simpa [l] using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add y
  have near : ∀ᶠ s in 𝓝 (0:ℝ), l s ∈ ball x (d/2) :=
    dl.continuousAt (isOpen_ball.mem_nhds (by simpa [l] using mid))
  have atZero : l 0 = y := by simp [l]
  have df := (show DifferentiableAt ℝ (smoothWeight b h) (l 0) from
    (smoothWeight_smooth b ch).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 dl
  rw [← atZero]
  apply ge_of_tendsto df.tendsto_slope_zero_right
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s ns hs
  have positive : 0 < s := hs
  have inc := averaged_increment b ch y (l s) (c*s) (by
    intro w hw
    have after : y-w+s • u = l s - w := by dsimp [l]; abel
    rw [← after]
    exact chords _ (shift mid hw) _ (ball_subset_ball (by linarith) hu) s positive.le
      (after.symm ▸ shift ns hw))
  change c ≤ s⁻¹ * (smoothWeight b h (l (0+s)) - smoothWeight b h (l 0))
  rw [zero_add,atZero,← div_eq_inv_mul]
  exact (le_div_iff₀ positive).mpr inc

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
