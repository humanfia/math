import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.Conservation
import Submission.Obl.SphereFlow__PoissonSurface__riemannian_volume
import Submission.Obl.SphereFlow__PoissonSurface__green_identity

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
    [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [BorelSpace E]

/-- The local positive density of a geometric measure. -/
def HasChartDensity (μ : Measure M) : Prop := ∀ x₀ : M, ∃ ρ : E → ℝ,
  ContinuousOn ρ (extChartAt I x₀).target ∧
  (∀ z ∈ (extChartAt I x₀).target, 0 < ρ z) ∧
  Measure.map (extChartAt I x₀) (μ.restrict (extChartAt I x₀).source) =
    ((Measure.addHaar : Measure E).restrict (extChartAt I x₀).target).withDensity
      (fun z => ENNReal.ofReal (ρ z))

/-- Use the accepted geometric volume and Green identity with the same measure. -/
theorem exists_geometric_laplacian_measure [ConnectedSpace M]
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : cov.ContMDiffCovariantDerivative ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g₀) cov) :
    ∃ μ : Measure M, IsFiniteMeasure μ ∧ μ ≠ 0 ∧
      LaplacianMeasure g₀ cov μ ∧ HasChartDensity (I := I) μ := by
  obtain ⟨μ, hfin, hne, hchart⟩ :=
    Submission.SphereFlow.PoissonSurface.riemannian_volume g₀ hdim hg
  refine ⟨μ, hfin, hne, ?_, ?_⟩
  · intro f R hf hR hframe
    have hh := Submission.SphereFlow.PoissonSurface.green_identity g₀ hdim hg cov hcov htor
      hmet μ hfin hchart (fun _ => 1) f R (fun _ => 0) contMDiff_const hf hframe
      (by intros; simp [mvfderiv_const])
    simpa using hh
  · intro x
    obtain ⟨ρ, Q, hρ, hpos, hmap, -⟩ := hchart x
    exact ⟨ρ, hρ.continuousOn, hpos, hmap⟩

/-- Integrating a nonnegative function in a chart, in extended-real form. -/
theorem lintegral_chart_density {μ : Measure M} (x₀ : M) {ρ : E → ℝ}
    (hρc : ContinuousOn ρ (extChartAt I x₀).target)
    (hmap : Measure.map (extChartAt I x₀) (μ.restrict (extChartAt I x₀).source) =
      ((Measure.addHaar : Measure E).restrict (extChartAt I x₀).target).withDensity
        (fun z => ENNReal.ofReal (ρ z)))
    {f : M → ℝ} (hf : Continuous f) :
    (∫⁻ z in (extChartAt I x₀).target,
      ENNReal.ofReal (ρ z) * ENNReal.ofReal (f ((extChartAt I x₀).symm z))
        ∂(Measure.addHaar : Measure E)) =
      ∫⁻ x in (extChartAt I x₀).source, ENNReal.ofReal (f x) ∂μ := by
  have hS := (isOpen_extChartAt_source (I := I) x₀).measurableSet
  have hT := (isOpen_extChartAt_target (I := I) x₀).measurableSet
  have hφm := (continuousOn_extChartAt (I := I) x₀).aemeasurable (μ := μ) hS
  have hfc : ContinuousOn (fun z => f ((extChartAt I x₀).symm z)) (extChartAt I x₀).target :=
    hf.comp_continuousOn (continuousOn_extChartAt_symm x₀)
  have hfm := ENNReal.measurable_ofReal.comp_aemeasurable
    (hfc.aemeasurable (μ := (Measure.addHaar : Measure E)) hT)
  have hρm := ENNReal.measurable_ofReal.comp_aemeasurable
    (hρc.aemeasurable (μ := (Measure.addHaar : Measure E)) hT)
  have hdensity := lintegral_withDensity_eq_lintegral_mul₀ hρm hfm
  dsimp only [Function.comp_def, Pi.mul_apply] at hdensity
  rw [← hdensity, ← hmap]
  rw [lintegral_map' (by rw [hmap]; exact hfm.mono_ac (withDensity_absolutelyContinuous _ _)) hφm]
  apply setLIntegral_congr_fun hS
  intro x hx
  simp only [(extChartAt I x₀).left_inv hx]

/-- A positive lower density compares a chart integral with the global one. -/
theorem integral_chart_le {μ : Measure M} (x₀ : M) {ρ : E → ℝ}
    (hρc : ContinuousOn ρ (extChartAt I x₀).target)
    (hmap : Measure.map (extChartAt I x₀) (μ.restrict (extChartAt I x₀).source) =
      ((Measure.addHaar : Measure E).restrict (extChartAt I x₀).target).withDensity
        (fun z => ENNReal.ofReal (ρ z)))
    {U : Set E} (hU : MeasurableSet U) (hUT : U ⊆ (extChartAt I x₀).target)
    {a : ℝ} (ha : 0 < a) (hρa : ∀ z ∈ U, a ≤ ρ z)
    {f : M → ℝ} (hf : Continuous f) (hfpos : ∀ x, 0 ≤ f x)
    (hfi : Integrable f μ)
    (hfUi : IntegrableOn (fun z => f ((extChartAt I x₀).symm z)) U
      (Measure.addHaar : Measure E)) :
    a * (∫ z in U, f ((extChartAt I x₀).symm z) ∂(Measure.addHaar : Measure E)) ≤ ∫ x, f x ∂μ := by
  have hle : ENNReal.ofReal a *
      (∫⁻ z in U, ENNReal.ofReal (f ((extChartAt I x₀).symm z)) ∂(Measure.addHaar : Measure E)) ≤
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ := calc
    _ = ∫⁻ z in U, ENNReal.ofReal a * ENNReal.ofReal (f ((extChartAt I x₀).symm z))
          ∂(Measure.addHaar : Measure E) := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ z in U, ENNReal.ofReal (ρ z) * ENNReal.ofReal (f ((extChartAt I x₀).symm z))
          ∂(Measure.addHaar : Measure E) := by
      apply setLIntegral_mono' hU
      intro z hz
      gcongr
      exact hρa z hz
    _ ≤ ∫⁻ z in (extChartAt I x₀).target,
          ENNReal.ofReal (ρ z) * ENNReal.ofReal (f ((extChartAt I x₀).symm z))
          ∂(Measure.addHaar : Measure E) := lintegral_mono_set hUT
    _ = ∫⁻ x in (extChartAt I x₀).source, ENNReal.ofReal (f x) ∂μ :=
      lintegral_chart_density x₀ hρc hmap hf
    _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
  rw [← ofReal_integral_eq_lintegral_ofReal hfUi (ae_of_all _ fun z => hfpos _),
    ← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hfpos),
    ← ENNReal.ofReal_mul ha.le] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hfpos)).mp hle

/-- A chart density gives a quantitative lower bound for the measure of a
measurable coordinate neighbourhood. -/
theorem measure_chart_preimage_lower {μ : Measure M} [IsFiniteMeasure μ]
    (x₀ : M) {ρ : E → ℝ}
    (hmap : Measure.map (extChartAt I x₀) (μ.restrict (extChartAt I x₀).source) =
      ((Measure.addHaar : Measure E).restrict (extChartAt I x₀).target).withDensity
        (fun z => ENNReal.ofReal (ρ z)))
    {U : Set E} (hU : MeasurableSet U) (hUT : U ⊆ (extChartAt I x₀).target)
    {a : ℝ} (ha : 0 ≤ a) (hρa : ∀ z ∈ U, a ≤ ρ z) :
    a * (Measure.addHaar : Measure E).real U ≤
      μ.real ((extChartAt I x₀).source ∩ (extChartAt I x₀) ⁻¹' U) := by
  have hS := (isOpen_extChartAt_source (I := I) x₀).measurableSet
  have hφm := (continuousOn_extChartAt (I := I) x₀).aemeasurable (μ := μ) hS
  have hm : μ ((extChartAt I x₀).source ∩ (extChartAt I x₀) ⁻¹' U) =
      ∫⁻ z in U, ENNReal.ofReal (ρ z) ∂(Measure.addHaar : Measure E) := by
    have hh := congrArg (fun ν : Measure E => ν U) hmap
    rw [Measure.map_apply_of_aemeasurable hφm hU, Measure.restrict_apply' hS,
      withDensity_apply _ hU, Measure.restrict_restrict hU,
      inter_eq_left.mpr hUT] at hh
    simpa only [inter_comm] using hh
  have hle : ENNReal.ofReal a * (Measure.addHaar : Measure E) U ≤
      μ ((extChartAt I x₀).source ∩ (extChartAt I x₀) ⁻¹' U) := by
    rw [hm]
    calc
      _ = ∫⁻ z in U, ENNReal.ofReal a ∂(Measure.addHaar : Measure E) := by simp
      _ ≤ _ := setLIntegral_mono' hU (fun z hz => ENNReal.ofReal_le_ofReal (hρa z hz))
  have hh := ENNReal.toReal_mono (measure_ne_top μ _) hle
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, measureReal_def] using hh

end Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay
