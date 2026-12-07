import Submission.Lib.KirbyPants

namespace Submission.Obl.Piccirillo__smoothReplacementOfRegularSecants

open Function Set Metric MeasureTheory ContinuousLinearMap
open LeanEval.KnotTheory Submission.Lib.KirbyPants
open scoped Convolution ContDiff Topology

noncomputable section

/-- Smooth the parametrization with a nonnegative bump of total mass one. -/
def smoothSheet (f : RealPlane → R3) (b : ContDiffBump (0 : RealPlane)) : RealPlane → R3 :=
  b.normed volume ⋆[lsmul ℝ ℝ, volume] f

theorem smoothSheet_smooth {f : RealPlane → R3} (hf : Continuous f)
    (b : ContDiffBump (0 : RealPlane)) : ContDiff ℝ ∞ (smoothSheet f b) :=
  b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed hf.locallyIntegrable

/-- A bump average stays in any closed convex set containing all sampled values. -/
private theorem average_mem {v : RealPlane → R3} (b : ContDiffBump (0 : RealPlane))
    (hi : Integrable (fun z => b.normed volume z • v z))
    {U : Set R3} (hc : Convex ℝ U) (hl : IsClosed U)
    (hin : ∀ z ∈ ball (0 : RealPlane) b.rOut, v z ∈ U) :
    (∫ z, b.normed volume z • v z) ∈ U := by
  by_contra hn
  obtain ⟨L,a,ha,ht⟩ := geometric_hahn_banach_closed_point hc hl hn
  have le (z : RealPlane) : L (b.normed volume z • v z) ≤ b.normed volume z * a := by
    rw [map_smul, smul_eq_mul]
    by_cases h : z ∈ Function.support (b.normed volume)
    · rw [b.support_normed_eq] at h
      exact mul_le_mul_of_nonneg_left (ha _ (hin _ h)).le (b.nonneg_normed z)
    · simp [Function.notMem_support.mp h]
  have hh := integral_mono (L.integrable_comp hi) (b.integrable_normed.mul_const a) le
  rw [L.integral_comp_comm hi, integral_mul_const, b.integral_normed, one_mul] at hh
  exact ht.not_ge hh

/-- The translated chords appearing in a convolution can all be controlled by
the same closed segment of two slopes. The smoothed chord has that bound too. -/
theorem smoothSheet_secant {f : RealPlane → R3} (hf : Continuous f)
    (b : ContDiffBump (0 : RealPlane)) {x y : RealPlane} {v w : R3}
    (h : ∀ z ∈ ball (0 : RealPlane) b.rOut, f (y-z) - f (x-z) ∈ segment ℝ v w) :
    smoothSheet f b y - smoothSheet f b x ∈ segment ℝ v w := by
  have hfi (p : RealPlane) : Integrable (fun z => b.normed volume z • f (p-z)) :=
    b.hasCompactSupport_normed.convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
      b.continuous_normed.locallyIntegrable hf p
  have hc : IsClosed (segment ℝ v w) := by
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  unfold smoothSheet convolution
  simp only [lsmul_apply]
  rw [← integral_sub (hfi y) (hfi x)]
  simp only [← smul_sub]
  apply average_mem b _ (convex_segment ..) hc h
  simp only [smul_sub]
  exact (hfi y).sub (hfi x)

/-- A uniform Lipschitz bound on the input gives a uniform error bound. -/
theorem smoothSheet_close {f : RealPlane → R3} {k : NNReal} (hf : LipschitzWith k f)
    (b : ContDiffBump (0 : RealPlane)) (x : RealPlane) :
    dist (smoothSheet f b x) (f x) ≤ (k : ℝ) * b.rOut := by
  apply b.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
  intro y hy
  exact (hf.dist_le_mul y x).trans
    (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le k.2)

end
end Submission.Obl.Piccirillo__smoothReplacementOfRegularSecants
