import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.Divergence

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace H] [BorelSpace H]

/-- Transport of a weak gradient under a continuous linear coordinate change.
Using the pushed-forward measure avoids imposing a normalization of Haar measure. -/
theorem HasWeakGradientOn.changeCoordinates
    {μ : Measure E} {U : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}
    (hgrad : HasWeakGradientOn μ U u G) (e : E ≃L[ℝ] H) :
    HasWeakGradientOn (μ.map e) (e '' U) (fun y => u (e.symm y))
      (fun y => (G (e.symm y)).comp e.symm.toContinuousLinearMap) := by
  intro ψ hψ hψc hψU v
  have htest : tsupport (ψ ∘ e) ⊆ U := by
    change tsupport (ψ ∘ e.toHomeomorph) ⊆ U
    rw [tsupport_comp_eq_preimage ψ e.toHomeomorph]
    intro x hx
    obtain ⟨z, hz, hzx⟩ := hψU hx
    exact e.injective hzx ▸ hz
  have hweak := hgrad (ψ ∘ e) (hψ.comp e.contDiff)
    (hψc.comp_homeomorph e.toHomeomorph) htest (e.symm v)
  have hder (x : E) : fderiv ℝ (ψ ∘ e) x (e.symm v) = fderiv ℝ ψ (e x) v := by
    rw [fderiv_comp x (hψ.differentiable (by simp) _) e.differentiableAt, e.fderiv]
    simp
  have he : MeasurableEmbedding (e : E → H) := e.toHomeomorph.measurableEmbedding
  rw [he.integral_map, he.integral_map]
  simpa only [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, Function.comp_apply, hder] using hweak

/-- Transport of the weak divergence equation under a linear change of variables. -/
theorem HasWeakDivergenceOn.changeCoordinates
    {μ : Measure E} {U : Set E} {J : E → E} {F : E → ℝ}
    (hdiv : HasWeakDivergenceOn μ U J F) (e : E ≃L[ℝ] H) :
    HasWeakDivergenceOn (μ.map e) (e '' U) (fun y => e (J (e.symm y)))
      (fun y => F (e.symm y)) := by
  intro ψ hψ hψc hψU
  have htest : tsupport (ψ ∘ e) ⊆ U := by
    change tsupport (ψ ∘ e.toHomeomorph) ⊆ U
    rw [tsupport_comp_eq_preimage ψ e.toHomeomorph]
    intro x hx
    obtain ⟨z, hz, hzx⟩ := hψU hx
    exact e.injective hzx ▸ hz
  have hweak := hdiv (ψ ∘ e) (hψ.comp e.contDiff)
    (hψc.comp_homeomorph e.toHomeomorph) htest
  have hder (x : E) : fderiv ℝ (ψ ∘ e) x (J x) = fderiv ℝ ψ (e x) (e (J x)) := by
    rw [fderiv_comp x (hψ.differentiable (by simp) _) e.differentiableAt, e.fderiv]
    rfl
  have he : MeasurableEmbedding (e : E → H) := e.toHomeomorph.measurableEmbedding
  rw [he.integral_map, he.integral_map]
  simpa only [ContinuousLinearEquiv.symm_apply_apply, Function.comp_apply, hder] using hweak

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
