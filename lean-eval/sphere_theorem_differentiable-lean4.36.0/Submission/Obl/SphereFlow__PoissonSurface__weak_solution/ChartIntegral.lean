import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.ChartTest
import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.IntegralFunctionals

open Bundle MeasureTheory Set Filter Topology
open scoped Manifold ContDiff ENNReal NNReal

namespace Submission.Obl.SphereFlow__PoissonSurface__weak_solution

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E] [BorelSpace E]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {μ : Measure M} [IsFiniteMeasure μ]
  {x₀ : M}

lemma ChartEnergyData.integral_chart (d : ChartEnergyData (I := I) μ x₀)
    {r : M → ℝ} (hr : Continuous r) (hs : Function.support r ⊆ (extChartAt I x₀).source) :
    ∫ x, r x ∂μ = ∫ y in (extChartAt I x₀).target,
      d.density y * r ((extChartAt I x₀).symm y) ∂Measure.addHaar := by
  have hS := (isOpen_extChartAt_source (I := I) x₀).measurableSet
  have hT := (isOpen_extChartAt_target (I := I) x₀).measurableSet
  have hφ := (continuousOn_extChartAt (I := I) x₀).aemeasurable (μ := μ) hS
  have hψ := (continuousOn_extChartAt_symm (I := I) x₀).aemeasurable
    (μ := Measure.addHaar) hT
  have hi := chart_map_symm (extChartAt I x₀) hS hφ hψ _ d.map_density
  have hmρ : AEMeasurable (fun y => (d.density y).toNNReal) (Measure.addHaar.restrict
      (extChartAt I x₀).target) :=
    measurable_real_toNNReal.comp_aemeasurable
      (d.density_smooth.continuousOn.aemeasurable hT)
  calc
    ∫ x, r x ∂μ = ∫ x, r x ∂μ.restrict (extChartAt I x₀).source :=
      (integral_restrict_of_support hS hs).symm
    _ = ∫ y, r ((extChartAt I x₀).symm y)
        ∂(Measure.addHaar.restrict (extChartAt I x₀).target).withDensity
          (fun y => ENNReal.ofReal (d.density y)) := by
      rw [← hi]
      exact integral_map (hψ.mono_ac (withDensity_absolutelyContinuous _ _))
        hr.aestronglyMeasurable
    _ = ∫ y in (extChartAt I x₀).target,
        d.density y * r ((extChartAt I x₀).symm y) ∂Measure.addHaar := by
      rw [show (fun y => ENNReal.ofReal (d.density y)) =
        (fun y => ((d.density y).toNNReal : ℝ≥0∞)) from rfl,
        integral_withDensity_eq_integral_smul₀ hmρ]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hT] with y hy
      simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (d.density_pos y hy).le]

/-- A zero differential makes the Dirichlet pairing vanish. -/
lemma pairing_eq_zero_of_notMem_tsupport (a b : M → ℝ) {x : M} (hx : x ∉ tsupport b) :
    pairing (I := I) a b x = 0 := by
  have heq := notMem_tsupport_iff_eventuallyEq.mp hx
  have hd : mvfderiv I b x = 0 := by
    ext v
    simp only [mvfderiv]
    rw [heq.mfderiv_eq, heq.eq_of_nhds]
    change (mfderiv I 𝓘(ℝ, ℝ) (fun _ : M => (0 : ℝ)) x) v = 0
    simp only [mfderiv_const, zero_apply]
  simp only [pairing, Submission.Obl.SphereFlow__conformal_surface_rounding.grad, hd,
    map_zero, inner_zero_right]

lemma support_flux_test_subset (ψ ρ : E → ℝ) (Q : E → (E →L[ℝ] ℝ) →L[ℝ] E)
    (D : E → E →L[ℝ] ℝ) :
    Function.support (fun y => D y (ρ y • Q y (fderiv ℝ ψ y))) ⊆ tsupport ψ := by
  intro y hy
  by_contra hys
  have hd : fderiv ℝ ψ y = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hys (tsupport_fderiv_subset ℝ h))
  exact hy (by simp only [hd, map_zero, smul_zero])

lemma ChartEnergyData.energy_chartTest (d : ChartEnergyData (I := I) μ x₀)
    {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψT : tsupport ψ ⊆ (extChartAt I x₀).target) :
    energy I μ a (chartTest (I := I) x₀ ψ) =
      ∫ y in tsupport ψ, chartDiff (I := I) x₀ a y
        (d.density y • d.inverseMetric y (fderiv ℝ ψ y)) ∂Measure.addHaar := by
  have ht := chartTest_smooth hψ hψc hψT
  have hs : Function.support (pairing (I := I) a (chartTest (I := I) x₀ ψ)) ⊆
      (extChartAt I x₀).source := by
    intro x hx
    by_contra hn
    exact hx (pairing_eq_zero_of_notMem_tsupport a _
      (fun h => hn (tsupport_chartTest_subset hψc hψT h)))
  rw [energy, d.integral_chart (contMDiff_pairing ha ht).continuous hs]
  calc
    _ = ∫ y in (extChartAt I x₀).target, chartDiff (I := I) x₀ a y
        (d.density y • d.inverseMetric y (fderiv ℝ ψ y)) ∂Measure.addHaar := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (isOpen_extChartAt_target x₀).measurableSet] with y hy
      rw [d.pairing_eq _ _ ha ht y hy, chartDiff_chartTest hψ hψc hψT hy,
        map_smul, smul_eq_mul, d.inverseMetric_symm y hy]
    _ = _ := by
      have hs' := support_flux_test_subset ψ d.density d.inverseMetric (chartDiff (I := I) x₀ a)
      rw [integral_restrict_of_support (isOpen_extChartAt_target x₀).measurableSet (hs'.trans hψT),
        integral_restrict_of_support hψc.measurableSet hs']

lemma ChartEnergyData.forcing_chartTest (d : ChartEnergyData (I := I) μ x₀)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψT : tsupport ψ ⊆ (extChartAt I x₀).target) :
    ∫ x, f x * chartTest (I := I) x₀ ψ x ∂μ =
      ∫ y, (d.density y * f ((extChartAt I x₀).symm y)) * ψ y ∂Measure.addHaar := by
  have ht := chartTest_smooth hψ hψc hψT
  have hs : Function.support (fun x => f x * chartTest (I := I) x₀ ψ x) ⊆
      (extChartAt I x₀).source :=
    (Function.support_mul_subset_right _ _).trans
      ((subset_tsupport _).trans (tsupport_chartTest_subset hψc hψT))
  rw [d.integral_chart (r := fun x => f x * chartTest (I := I) x₀ ψ x)
    (hf.continuous.mul ht.continuous) hs]
  calc
    _ = ∫ y in (extChartAt I x₀).target,
        (d.density y * f ((extChartAt I x₀).symm y)) * ψ y ∂Measure.addHaar := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (isOpen_extChartAt_target x₀).measurableSet] with y hy
      rw [chartTest_symm x₀ ψ hy, mul_assoc]
    _ = _ := integral_restrict_of_support (isOpen_extChartAt_target x₀).measurableSet
      ((Function.support_mul_subset_right _ _).trans ((subset_tsupport ψ).trans hψT))

end Submission.Obl.SphereFlow__PoissonSurface__weak_solution
