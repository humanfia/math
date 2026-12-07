import Submission.Obl.Entropy__continuous_jacobian_of_l2_limit.ConvolutionLimit
import Submission.Obl.Entropy__continuous_jacobian_of_l2_limit.LocalL1

/-! Differentiation of mollified Lipschitz maps and limits of their Jacobians. -/

open MeasureTheory ProbabilityTheory Set Filter Metric ContinuousLinearMap
open scoped Topology Convolution

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.LipschitzMollifier

open Submission.Obl.Entropy__continuous_jacobian_of_l2_limit

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- A mollified Lipschitz map has the convolution of its a.e. derivative as its
classical derivative. -/
theorem hasFDerivAt_mollify (φ : ContDiffBump (0 : E)) {f : E → E}
    {K : NNReal} (hf : LipschitzWith K f) (x₀ : E) :
    HasFDerivAt (mollify φ f) (mollify φ (fderiv ℝ f) x₀) x₀ := by
  have h := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (F := fun x y => φ.normed volume y • f (x-y))
    (F' := fun y => φ.normed volume y • fderiv ℝ f (x₀-y))
    (bound := fun y => φ.normed volume y * (K:ℝ))
    (s := univ) (μ := volume) (𝕜 := ℝ) (x₀ := x₀) univ_mem
  apply h _ _ _ _ (φ.integrable_normed.mul_const (K:ℝ)) _ |>.2
  · intro x _
    exact (φ.continuous_normed.smul
      (hf.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · exact Submission.Obl.Entropy__mollified_convex_sequence.bump_smul_integrable φ
      (hf.continuous.comp (continuous_const.sub continuous_id))
  · exact φ.continuous_normed.aestronglyMeasurable.smul
      ((measurable_fderiv ℝ f).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro y x _
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (φ.nonneg_normed y),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed y)
    simpa only [sub_sub_sub_cancel_right] using hf.norm_sub_le (x-y) (x₀-y)
  · have hd : ∀ᵐ y ∂(volume : Measure E), DifferentiableAt ℝ f (x₀-y) :=
      (volume.measurePreserving_sub_left x₀).quasiMeasurePreserving.ae
        (hf.ae_differentiableAt (μ := volume))
    filter_upwards [hd] with y hy
    simpa only [Function.comp_def,ContinuousLinearMap.comp_id,Pi.smul_def,id_eq] using
      (hy.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const y)).const_smul (φ.normed volume y)

end Submission.Obl.Root.LipschitzMollifier
