-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/SquareDiskCoordinates.lean.
import Submission.Lib.SolidTorusSlopes
import Submission.Lib.SquareTubeGeometry.Model

/-! Norm-preserving coordinates relating the Euclidean disk model to the square
disk model. The two normal norms induce different radial parametrizations. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally

open Set Metric Topology Filter
open Submission.Lib.SquareTubeGeometry

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def rescaleLinear (e : E ≃L[ℝ] F) (x : E) : F := (‖x‖/‖e x‖) • e x

private theorem rescale_norm (e : E ≃L[ℝ] F) (x : E) : ‖rescaleLinear e x‖ = ‖x‖ := by
  by_cases h : x = 0
  · simp [rescaleLinear,h]
  have ne : ‖e x‖ ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero_iff e e.injective).mpr h)
  rw [rescaleLinear,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
    div_mul_cancel₀ _ ne]

private theorem rescale_continuous (e : E ≃L[ℝ] F) : Continuous (rescaleLinear e) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have zero : rescaleLinear e 0 = 0 := by simp [rescaleLinear]
    change Tendsto (rescaleLinear e) (𝓝 0) (𝓝 (rescaleLinear e 0))
    rw [zero,tendsto_zero_iff_norm_tendsto_zero]
    simpa [rescale_norm] using (continuous_norm.tendsto (0:E))
  · have ne : ‖e x‖ ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero_iff e e.injective).mpr hx)
    exact (continuousAt_id.norm.div e.continuous.continuousAt.norm ne).smul e.continuous.continuousAt

private theorem rescale_inverse (e : E ≃L[ℝ] F) (x : E) :
    rescaleLinear e.symm (rescaleLinear e x) = x := by
  by_cases hx : x = 0
  · simp [rescaleLinear,hx]
  have npos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have epos : 0 < ‖e x‖ := norm_pos_iff.mpr ((map_ne_zero_iff e e.injective).mpr hx)
  have back : e.symm (rescaleLinear e x) = (‖x‖/‖e x‖) • x := by
    rw [rescaleLinear,map_smul,e.symm_apply_apply]
  change (‖rescaleLinear e x‖/‖e.symm (rescaleLinear e x)‖) • e.symm (rescaleLinear e x) = _
  rw [rescale_norm,back,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos npos epos),smul_smul]
  convert one_smul ℝ x using 2
  field_simp

private def radialLinearHomeomorph (e : E ≃L[ℝ] F) : E ≃ₜ F where
  toFun := rescaleLinear e
  invFun := rescaleLinear e.symm
  left_inv := rescale_inverse e
  right_inv := rescale_inverse e.symm
  continuous_toFun := rescale_continuous e
  continuous_invFun := rescale_continuous e.symm

end

/-- The normal coordinate identifies every Euclidean disk with a square of
the same radius at once. -/
def squareDiskCoordinates : Circle × ℂ ≃ₜ Square × Plane :=
  let a := (AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero).symm.trans Lib.SolidTorusSlopes.squareParam
  a.prodCongr (radialLinearHomeomorph Complex.equivRealProdCLM)

theorem squareDiskCoordinates_disk (r : ℝ) :
    squareDiskCoordinates '' (univ ×ˢ closedBall 0 r) = productDisk r := by
  have keep (p : Circle × ℂ) : ‖(squareDiskCoordinates p).2‖ = ‖p.2‖ := rescale_norm _ _
  have iff (p : Circle × ℂ) : squareDiskCoordinates p ∈ productDisk r ↔ p ∈ univ ×ˢ closedBall 0 r := by
    simp only [productDisk,mem_prod,mem_univ,true_and,mem_closedBall_zero_iff,keep]
  exact Subset.antisymm (image_subset_iff.mpr fun p hp => (iff p).mpr hp) fun x hx =>
    ⟨squareDiskCoordinates.symm x,(iff _).mp ((squareDiskCoordinates.apply_symm_apply x).symm ▸ hx),
      squareDiskCoordinates.apply_symm_apply x⟩

end Submission.Obl.Piccirillo__matchProductTubesLocally
