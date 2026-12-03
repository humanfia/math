import Submission.Obl.Root.FirmFibers
import Submission.Obl.Root.LipschitzDensity

/-! Change of variables for Lipschitz maps with convex fibers. Absolute
continuity removes their critical fibers, so global injectivity is unnecessary. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace Submission.Obl.Root.MintyJacobian

open LipschitzChangeVariables

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma measure_eq_of_map_eq_on {F : E → E} (hF : Continuous F) {s : Set E}
    (hs : MeasurableSet s) (hinj : InjOn F s) {μ ν : Measure E}
    (hμ : ∀ᵐ x ∂μ, x ∈ s) (hν : ∀ᵐ x ∂ν, x ∈ s)
    (hmap : Measure.map F μ = Measure.map F ν) : μ = ν := by
  have hemb : MeasurableEmbedding (s.domRestrict F) := hF.continuousOn.measurableEmbedding hs hinj
  have hsub (ξ : Measure E) (hξ : ∀ᵐ x ∂ξ, x ∈ s) :
      Measure.map (Subtype.val : s → E) (Measure.comap Subtype.val ξ) = ξ := by
    rw [map_comap_subtype_coe hs, Measure.restrict_eq_self_of_ae_mem hξ]
  have hcomp (ξ : Measure E) (hξ : ∀ᵐ x ∂ξ, x ∈ s) :
      Measure.map (s.domRestrict F) (Measure.comap Subtype.val ξ) = Measure.map F ξ := by
    calc
      _ = Measure.map F (Measure.map (Subtype.val : s → E) (Measure.comap Subtype.val ξ)) :=
        (Measure.map_map hF.measurable measurable_subtype_coe).symm
      _ = Measure.map F ξ := congrArg (Measure.map F) (hsub ξ hξ)
  have he := hemb.map_injective ((hcomp μ hμ).trans (hmap.trans (hcomp ν hν).symm))
  rw [← hsub μ hμ, ← hsub ν hν, he]

/-- A Lipschitz map with convex fibers transports exactly its Jacobian pullback
of an absolutely continuous target density. -/
theorem measure_eq_jacobian_pullback {F : E → E} {K : NNReal} (hF : LipschitzWith K F)
    (hconv : ∀ y, Convex ℝ (F ⁻¹' {y})) (v : Measure E) [v.IsAddHaarMeasure]
    {η : Measure E} {f : E → ℝ≥0∞} (hf : Measurable f)
    (hmap : Measure.map F η = v.withDensity f) :
    η = v.withDensity (fun x => ENNReal.ofReal |(fderiv ℝ F x).det| * f (F x)) := by
  let s : Set E := {x | DifferentiableAt ℝ F x ∧ (fderiv ℝ F x).det ≠ 0}
  let j : E → ℝ≥0∞ := fun x => ENNReal.ofReal |(fderiv ℝ F x).det|
  have hmF := hF.continuous.measurable
  have hj : Measurable j := (measurable_abs_jacobian F).ennreal_ofReal
  have hs : MeasurableSet s := (measurableSet_of_differentiableAt ℝ F).inter
    (measurableSet_eq_fun
      (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ F))
      measurable_const).compl
  have hinj : InjOn F s := FirmFibers.injOn_noncritical hconv
  have hderiv : ∀ x ∈ s, HasFDerivWithinAt F (fderiv ℝ F x) s x :=
    fun x hx => hx.1.hasFDerivAt.hasFDerivWithinAt
  have hηs : ∀ᵐ x ∂η, x ∈ s := ae_differentiable_det_ne_zero_of_lipschitz_map
    hF hmap (withDensity_absolutelyContinuous v f)
  have hjs : ∀ᵐ x ∂v.withDensity j, x ∈ s := by
    apply (ae_withDensity_iff hj).mpr
    filter_upwards [hF.ae_differentiableAt (μ := v)] with x hx hjx
    refine ⟨hx, ?_⟩
    intro hz
    apply hjx
    simp only [j, hz, abs_zero, ENNReal.ofReal_zero]
  have hjrestrict : (v.restrict s).withDensity j = v.withDensity j := by
    rw [← restrict_withDensity hs, Measure.restrict_eq_self_of_ae_mem hjs]
  have hJac : Measure.map F (v.withDensity j) = v.restrict (F '' s) := by
    rw [← hjrestrict]
    exact map_withDensity_abs_det_fderiv_eq_addHaar v hs.nullMeasurableSet hderiv hinj
  have him : MeasurableSet (F '' s) := measurable_image_of_fderivWithin hs hderiv hinj
  have himae : ∀ᵐ y ∂v.withDensity f, y ∈ F '' s := by
    rw [← hmap]
    apply (ae_map_iff hmF.aemeasurable him).mpr
    exact hηs.mono fun x hx => mem_image_of_mem F hx
  let ζ : Measure E := v.withDensity (fun x => j x * f (F x))
  have hζform : ζ = (v.withDensity j).withDensity (fun x => f (F x)) := by
    exact withDensity_mul v hj (hf.comp hmF)
  have hζs : ∀ᵐ x ∂ζ, x ∈ s := by
    rw [hζform]
    exact (withDensity_absolutelyContinuous _ _).ae_le hjs
  have hζmap : Measure.map F ζ = v.withDensity f := by
    rw [hζform, Submission.Obl.Entropy__transport_covariance_completion.map_withDensity_comp hmF hf,
      hJac, ← restrict_withDensity him, Measure.restrict_eq_self_of_ae_mem himae]
  exact measure_eq_of_map_eq_on hF.continuous hs hinj hηs hζs (hmap.trans hζmap.symm)

/-- Two Lipschitz convex-fiber coordinates for the same law satisfy the weak
Monge--Ampere Jacobian ratio for positive exponential marginal densities. -/
theorem ae_log_jacobian_ratio {R S : E → E} {K L : NNReal}
    (hR : LipschitzWith K R) (hS : LipschitzWith L S)
    (hcR : ∀ y, Convex ℝ (R ⁻¹' {y})) (hcS : ∀ y, Convex ℝ (S ⁻¹' {y}))
    (v : Measure E) [v.IsAddHaarMeasure] {η : Measure E} {U V : E → ℝ}
    (hU : Measurable U) (hV : Measurable V)
    (hmapR : Measure.map R η = v.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x))))
    (hmapS : Measure.map S η = v.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x)))) :
    ∀ᵐ z ∂η, DifferentiableAt ℝ R z ∧ DifferentiableAt ℝ S z ∧
      (fderiv ℝ R z).det ≠ 0 ∧ (fderiv ℝ S z).det ≠ 0 ∧
      Real.log |(fderiv ℝ S z).det| - Real.log |(fderiv ℝ R z).det| = V (S z)-U (R z) := by
  have hf := (Real.measurable_exp.comp hU.neg).ennreal_ofReal
  have hg := (Real.measurable_exp.comp hV.neg).ennreal_ofReal
  have h1 := measure_eq_jacobian_pullback hR hcR v hf hmapR
  have h2 := measure_eq_jacobian_pullback hS hcS v hg hmapS
  have hη := absolutelyContinuous_of_lipschitz_map hR hmapR (withDensity_absolutelyContinuous _ _)
  have he := (withDensity_eq_iff_of_sigmaFinite
    (((measurable_abs_jacobian R).ennreal_ofReal).mul (hf.comp hR.continuous.measurable)).aemeasurable
    (((measurable_abs_jacobian S).ennreal_ofReal).mul (hg.comp hS.continuous.measurable)).aemeasurable).mp
    (h1.symm.trans h2)
  have hdR := ae_differentiable_det_ne_zero_of_lipschitz_map hR hmapR
    (withDensity_absolutelyContinuous v _)
  have hdS := ae_differentiable_det_ne_zero_of_lipschitz_map hS hmapS
    (withDensity_absolutelyContinuous v _)
  filter_upwards [hη.ae_le he,hdR,hdS] with z hz hzR hzS
  refine ⟨hzR.1,hzS.1,hzR.2,hzS.2,?_⟩
  change ENNReal.ofReal |(fderiv ℝ R z).det| * ENNReal.ofReal (Real.exp (-U (R z))) =
    ENNReal.ofReal |(fderiv ℝ S z).det| * ENNReal.ofReal (Real.exp (-V (S z))) at hz
  have hreal := congrArg ENNReal.toReal hz
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
  have hlog := congrArg Real.log hreal
  rw [Real.log_mul (abs_pos.mpr hzR.2).ne' (Real.exp_ne_zero _),
    Real.log_mul (abs_pos.mpr hzS.2).ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp] at hlog
  linarith

end Submission.Obl.Root.MintyJacobian
