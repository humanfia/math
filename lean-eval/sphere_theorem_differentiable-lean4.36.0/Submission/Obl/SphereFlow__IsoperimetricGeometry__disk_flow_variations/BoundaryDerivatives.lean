import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.SmoothBoundaryIntegrals

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

theorem hasDerivAt_intervalIntegral_of_joint_contDiff
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) {a b t : ℝ} (hab : a ≤ b)
    {D : ℝ → ℝ} (hD : ∀ θ ∈ Icc a b, HasDerivAt (fun r => f (r, θ)) (D θ) t) :
    HasDerivAt (fun r => ∫ θ in a..b, f (r, θ)) (∫ θ in a..b, D θ) t := by
  have h := hasDerivAt_setIntegral_of_joint_contDiff volume hf
    (isCompact_Icc : IsCompact (Icc a b)) t
  have he : (∫ θ in Icc a b, fderiv ℝ f (t, θ) (1, 0)) = ∫ θ in Icc a b, D θ := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro θ hθ
    exact ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t θ))).unique (hD θ hθ)
  rw [he] at h
  simpa only [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc] using h

/-- Differentiation under a boundary integral only needs joint smoothness
near the single compact slice where its derivative is being taken. -/
theorem hasDerivAt_intervalIntegral_of_joint_neighborhood
    {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {a b : ℝ} (hab : a ≤ b)
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hKU : ({0} : Set ℝ) ×ˢ Icc a b ⊆ U)
    {D : ℝ → ℝ} (hD : ∀ θ ∈ Icc a b, HasDerivAt (fun r => f (r, θ)) (D θ) 0) :
    HasDerivAt (fun r => ∫ θ in a..b, f (r, θ)) (∫ θ in a..b, D θ) 0 := by
  obtain ⟨g, hg, hge⟩ := exists_contDiff_vector_extension_near_closed
    (isClosed_singleton.prod isClosed_Icc) hU hKU hf
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ θ ∈ Icc a b, g (r, θ) = f (r, θ) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro θ hθ
    exact hge (0, θ) ⟨rfl, hθ⟩
  have hgd (θ : ℝ) (hθ : θ ∈ Icc a b) : HasDerivAt (fun r => g (r, θ)) (D θ) 0 := by
    apply (hD θ hθ).congr_of_eventuallyEq
    exact (hge (0, θ) ⟨rfl, hθ⟩).comp_tendsto
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto)
  have hi := hasDerivAt_intervalIntegral_of_joint_contDiff (hg.of_le (by simp)) hab hgd
  apply hi.congr_of_eventuallyEq
  filter_upwards [he] with r hr
  apply intervalIntegral.integral_congr
  intro θ hθ
  exact (hr θ (by simpa only [uIcc_of_le hab] using hθ)).symm

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
