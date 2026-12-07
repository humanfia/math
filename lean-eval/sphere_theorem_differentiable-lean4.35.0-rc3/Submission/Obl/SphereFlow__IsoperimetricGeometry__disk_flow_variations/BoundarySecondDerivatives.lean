import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.BoundaryDerivatives

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

/-- Differentiating a compact boundary integral twice needs smoothness only
near that compact parameter slice. -/
theorem hasDerivAt_deriv_intervalIntegral_of_joint_neighborhood
    {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {a b : ℝ} (hab : a ≤ b)
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hKU : ({0} : Set ℝ) ×ˢ Icc a b ⊆ U)
    {D : ℝ → ℝ}
    (hD : ∀ θ ∈ Icc a b, HasDerivAt (deriv (fun r => f (r, θ))) (D θ) 0) :
    HasDerivAt (deriv (fun r => ∫ θ in a..b, f (r, θ))) (∫ θ in a..b, D θ) 0 := by
  obtain ⟨g, hg, hge⟩ := exists_contDiff_vector_extension_near_closed
    (isClosed_singleton.prod isClosed_Icc) hU hKU hf
  let g₁ : ℝ × ℝ → ℝ := fun z => fderiv ℝ g z (1, 0)
  have hg₁ : ContDiff ℝ ∞ g₁ := (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have hdg (r θ : ℝ) : HasDerivAt (fun t => g (t, θ)) (g₁ (r, θ)) r :=
    (hg.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r θ))
  have hgd (θ : ℝ) (hθ : θ ∈ Icc a b) :
      HasDerivAt (fun r => g₁ (r, θ)) (D θ) 0 := by
    have he : (fun r => g (r, θ)) =ᶠ[𝓝 (0 : ℝ)] (fun r => f (r, θ)) :=
      (hge (0, θ) ⟨rfl, hθ⟩).comp_tendsto
        ((continuous_id.prodMk continuous_const).continuousAt.tendsto)
    have h := (hD θ hθ).congr_of_eventuallyEq he.deriv
    convert h using 1
    funext r
    exact (hdg r θ).deriv.symm
  have hd := hasDerivAt_intervalIntegral_of_joint_contDiff (hg₁.of_le (by simp)) hab hgd
  have heI : deriv (fun r => ∫ θ in a..b, g (r, θ)) =
      (fun r => ∫ θ in a..b, g₁ (r, θ)) := by
    funext r
    exact (hasDerivAt_intervalIntegral_of_joint_contDiff (hg.of_le (by simp)) hab
      (fun θ _ => hdg r θ)).deriv
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ θ ∈ Icc a b, g (r, θ) = f (r, θ) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro θ hθ
    exact hge (0, θ) ⟨rfl, hθ⟩
  have heInt : (fun r => ∫ θ in a..b, g (r, θ)) =ᶠ[𝓝 (0 : ℝ)]
      (fun r => ∫ θ in a..b, f (r, θ)) := by
    filter_upwards [he] with r hr
    apply intervalIntegral.integral_congr
    intro θ hθ
    exact hr θ (by simpa only [uIcc_of_le hab] using hθ)
  rw [← heI] at hd
  exact hd.congr_of_eventuallyEq heInt.deriv.symm

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
