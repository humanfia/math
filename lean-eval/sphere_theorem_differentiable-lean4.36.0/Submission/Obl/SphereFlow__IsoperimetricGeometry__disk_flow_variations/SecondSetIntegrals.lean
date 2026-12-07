import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.SmoothIntegrals

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ]

theorem hasDerivAt_deriv_setIntegral_of_joint_contDiff
    {f : ℝ × X → ℝ} (hf : ContDiff ℝ ∞ f)
    {K : Set X} (hK : IsCompact K) {t : ℝ} {D : X → ℝ}
    (hD : ∀ x ∈ K, HasDerivAt (deriv (fun r => f (r, x))) (D x) t) :
    HasDerivAt (deriv (fun r => ∫ x in K, f (r, x) ∂μ)) (∫ x in K, D x ∂μ) t := by
  let f₁ : ℝ × X → ℝ := fun z => fderiv ℝ f z (1, 0)
  have hf₁ : ContDiff ℝ ∞ f₁ := (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hdf (r : ℝ) (x : X) : HasDerivAt (fun s => f (s, x)) (f₁ (r, x)) r :=
    (hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r x))
  have hdf₁ (x : X) (hx : x ∈ K) : HasDerivAt (fun r => f₁ (r, x)) (D x) t := by
    convert hD x hx using 1
    funext r
    exact (hdf r x).deriv.symm
  have hd := hasDerivAt_setIntegral_of_joint_contDiff μ (hf₁.of_le (by simp)) hK t
  have heD : (∫ x in K, fderiv ℝ f₁ (t, x) (1, 0) ∂μ) = ∫ x in K, D x ∂μ := by
    apply setIntegral_congr_fun hK.measurableSet
    intro x hx
    exact ((hf₁.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).unique (hdf₁ x hx)
  have heI : deriv (fun r => ∫ x in K, f (r, x) ∂μ) =
      (fun r => ∫ x in K, f₁ (r, x) ∂μ) :=
    funext fun r => (hasDerivAt_setIntegral_of_joint_contDiff μ (hf.of_le (by simp)) hK r).deriv
  rw [heI, ← heD]
  exact hd

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
