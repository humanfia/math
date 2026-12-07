import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.SmoothIntegrals
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskNormal

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

theorem contDiff_intervalIntegral_of_joint_contDiff
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a b : ℝ} (hab : a ≤ b) :
    ContDiff ℝ ∞ (fun r : ℝ => ∫ θ in a..b, f (r, θ)) := by
  convert contDiff_setIntegral_of_joint_contDiff volume hf
    (isCompact_Icc : IsCompact (Icc a b)) using 1
  ext r
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

/-- Smoothness on a neighborhood of one compact boundary-parameter interval
suffices for smoothness of its integral with respect to the variation parameter. -/
theorem contDiffAt_intervalIntegral_of_joint_neighborhood
    {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {a b : ℝ} (hab : a ≤ b)
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hKU : ({0} : Set ℝ) ×ˢ Icc a b ⊆ U) :
    ContDiffAt ℝ ∞ (fun r : ℝ => ∫ θ in a..b, f (r, θ)) 0 := by
  obtain ⟨g, hg, hge⟩ := exists_contDiff_vector_extension_near_closed
    (isClosed_singleton.prod isClosed_Icc) hU hKU hf
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ θ ∈ Icc a b, g (r, θ) = f (r, θ) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro θ hθ
    exact hge (0, θ) ⟨rfl, hθ⟩
  apply (contDiff_intervalIntegral_of_joint_contDiff hg hab).contDiffAt.congr_of_eventuallyEq
  filter_upwards [he] with r hr
  apply intervalIntegral.integral_congr
  intro θ hθ
  exact (hr θ (by simpa only [uIcc_of_le hab] using hθ)).symm

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
