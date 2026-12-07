import Submission.Obl.Root.WeakCaffarelli
import Submission.Obl.Root.ConvexHessianEquation
import Submission.Obl.Root.ConvexTransportGraph
import Submission.Obl.Root.DifferenceGrowth

open Set MeasureTheory InnerProductSpace

namespace Submission.Obl.Root.WeakMongeAmpere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The within-Hessian and Monge--Ampere prerequisites are automatic for a
finite convex transport potential between positive smooth densities. -/
theorem second_difference_le_of_transport_growth
    {φ U V : E → ℝ} (hcφ : ConvexOn ℝ univ φ)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    {α b : ℝ} (hα : 0 ≤ α) (hb : 0 < b)
    (hUb : ∀ x v, fderiv ℝ (fderiv ℝ U) x v v ≤ α*‖v‖^2)
    (hVb : ∀ x v, b*‖v‖^2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : μ = volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-U y))))
    (hlaw : Measure.map (gradient φ) μ =
      volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y))))
    {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hlower : ∀ x, c*‖x‖^2 ≤ φ x)
    (hgrowth : ∀ x y : E, (∀ z, φ x+inner ℝ y (z-x) ≤ φ z) → ‖y‖ ≤ K*(1+‖x‖)) :
    ∀ x h : E, φ (x+h)+φ (x-h)-2*φ x ≤ 2*Real.sqrt (α/b)*‖h‖^2 := by
  have hφc : Continuous φ := continuousOn_univ.mp (hcφ.continuousOn isOpen_univ)
  have hμabs : μ ≪ volume := hμ ▸ withDensity_absolutelyContinuous _ _
  have hvol : (volume : Measure E) ≪ μ := by
    rw [hμ]
    exact withDensity_absolutelyContinuous'
      hU.continuous.measurable.neg.exp.ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun y => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  haveI := hvol.isOpenPosMeasure
  obtain ⟨π,hπ,hfst,hsnd,hR⟩ := convex_transport_graph hcφ hμabs hlaw
  have hlaw' : Measure.map (gradient φ)
      (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-U y)))) =
      volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y))) := by
    rwa [← hμ]
  obtain ⟨D,hD,hDae,hdata⟩ := ConvexHessianEquation.exists_measurable_hessian_domain
    hcφ hφc hU.continuous.measurable hV.continuous.measurable hlaw'
  intro x h
  obtain ⟨C,hC,hdelta⟩ := second_difference_linear_growth hcφ hK hgrowth h
  exact second_difference_le_of_weak_hessian hcφ hU hV hα hb hUb hVb
    (ConvexHessianEquation.aestronglyMeasurable_hessian hcφ hφc) hD hDae hdata hc hlower
    hμ hfst hsnd hR h hC hdelta x

/-- Additive constants in the coercive envelope do not affect weak contraction. -/
theorem second_difference_le_of_transport_lower_envelope
    {φ U V : E → ℝ} (hcφ : ConvexOn ℝ univ φ)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    {α b : ℝ} (hα : 0 ≤ α) (hb : 0 < b)
    (hUb : ∀ x v, fderiv ℝ (fderiv ℝ U) x v v ≤ α*‖v‖^2)
    (hVb : ∀ x v, b*‖v‖^2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : μ = volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-U y))))
    (hlaw : Measure.map (gradient φ) μ =
      volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y))))
    {c K B : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hlower : ∀ x, c*‖x‖^2-B ≤ φ x)
    (hgrowth : ∀ x y : E, (∀ z, φ x+inner ℝ y (z-x) ≤ φ z) → ‖y‖ ≤ K*(1+‖x‖)) :
    ∀ x h : E, φ (x+h)+φ (x-h)-2*φ x ≤ 2*Real.sqrt (α/b)*‖h‖^2 := by
  let ψ : E → ℝ := fun x => φ x+B
  have hcψ : ConvexOn ℝ univ ψ := hcφ.add_const B
  have hg : gradient ψ = gradient φ := by
    ext x
    simp only [gradient,ψ,fderiv_add_const]
  have hψlaw : Measure.map (gradient ψ) μ =
      volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y))) := by rwa [hg]
  have hlow : ∀ x, c*‖x‖^2 ≤ ψ x := by intro x; dsimp [ψ]; linarith [hlower x]
  have hgrow : ∀ x y : E, (∀ z, ψ x+inner ℝ y (z-x) ≤ ψ z) → ‖y‖ ≤ K*(1+‖x‖) := by
    intro x y hxy
    apply hgrowth x y
    intro z
    have hh := hxy z
    dsimp [ψ] at hh
    linarith
  have ht := second_difference_le_of_transport_growth hcψ hU hV hα hb hUb hVb
    hμ hψlaw hc hK hlow hgrow
  intro x h
  have hh := ht x h
  dsimp [ψ] at hh
  linarith

end Submission.Obl.Root.WeakMongeAmpere
