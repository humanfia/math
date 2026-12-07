import Submission.Obl.SphereFlow__PoissonSurface__green_identity.Divergence
import Submission.Obl.SphereFlow__PoissonSurface__green_identity.Parts

/-!
# Green's identity for a function supported in a chart

* `integral_chart`: integrals over `M` of functions vanishing off a chart source are integrals
  over the chart target against `ρ · addHaar`;
* `local_green`: `∫ a L dμ = -∫ ⟨∇a, ∇w⟩ dμ` when `tsupport a` lies in one chart source.
-/

open Bundle Set Filter ContinuousLinearMap Module MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace Submission.Obl.SphereFlow__PoissonSurface__green_identity

open Submission.Obl.constant_curvature_sphere.ChartConnection
open Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- Integrals of functions vanishing off a chart source, computed in the chart. -/
theorem integral_chart {μ : Measure M} (x₀ : M) {ρ : E → ℝ}
    (hρc : ContinuousOn ρ (extChartAt I x₀).target)
    (hρpos : ∀ y ∈ (extChartAt I x₀).target, 0 < ρ y)
    (hmap : Measure.map (extChartAt I x₀) (μ.restrict (extChartAt I x₀).source) =
      ((Measure.addHaar : Measure E).restrict (extChartAt I x₀).target).withDensity
        (fun y => ENNReal.ofReal (ρ y)))
    {f : M → ℝ} (hf0 : ∀ x ∉ (extChartAt I x₀).source, f x = 0)
    (hfc : ContinuousOn (fun y => f ((extChartAt I x₀).symm y)) (extChartAt I x₀).target) :
    ∫ x, f x ∂μ = ∫ y in (extChartAt I x₀).target,
      ρ y * f ((extChartAt I x₀).symm y) ∂(Measure.addHaar : Measure E) := by
  have hS : MeasurableSet (extChartAt I x₀).source :=
    (isOpen_extChartAt_source (I := I) x₀).measurableSet
  have hT : MeasurableSet (extChartAt I x₀).target :=
    (isOpen_extChartAt_target (I := I) x₀).measurableSet
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf0]
  have h1 : ∫ x in (extChartAt I x₀).source, f x ∂μ =
      ∫ x in (extChartAt I x₀).source,
        (fun y => f ((extChartAt I x₀).symm y)) (extChartAt I x₀ x) ∂μ := by
    apply setIntegral_congr_fun hS
    intro x hx
    simp only [(extChartAt I x₀).left_inv hx]
  have hφm : AEMeasurable (extChartAt I x₀) (μ.restrict (extChartAt I x₀).source) :=
    (continuousOn_extChartAt (I := I) x₀).aemeasurable hS
  have hgm : AEStronglyMeasurable (fun y => f ((extChartAt I x₀).symm y))
      (Measure.map (extChartAt I x₀) (μ.restrict (extChartAt I x₀).source)) := by
    rw [hmap]
    exact (hfc.aestronglyMeasurable hT).mono_ac (withDensity_absolutelyContinuous _ _)
  rw [h1, ← integral_map hφm hgm, hmap]
  have hdm : AEMeasurable (fun y => ENNReal.ofReal (ρ y))
      ((Measure.addHaar : Measure E).restrict (extChartAt I x₀).target) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hρc.aemeasurable hT)
  rw [integral_withDensity_eq_integral_toReal_smul₀ hdm
    (Eventually.of_forall fun y => ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun hT
  intro y hy
  simp only [ENNReal.toReal_ofReal (hρpos y hy).le, smul_eq_mul]

theorem continuous_of_chart {f : M → ℝ}
    (hf : ∀ x₀ : M, ContinuousOn (fun y => f ((extChartAt I x₀).symm y)) (extChartAt I x₀).target) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  have h1 := (hf x).continuousAt ((isOpen_extChartAt_target (I := I) x).mem_nhds
    (mem_extChartAt_target x))
  have h2 : ContinuousAt (extChartAt I x) x := continuousAt_extChartAt x
  have h3 : ContinuousAt (fun z => f ((extChartAt I x).symm (extChartAt I x z))) x :=
    ContinuousAt.comp (f := extChartAt I x) (g := fun y => f ((extChartAt I x).symm y)) h1 h2
  apply h3.congr
  filter_upwards [(isOpen_extChartAt_source (I := I) x).mem_nhds (mem_extChartAt_source x)]
    with z hz
  simp only [(extChartAt I x).left_inv hz]

variable [CompactSpace M]

/-- Green's identity for a function supported in one chart. -/
theorem local_green (hE : finrank ℝ E = 2)
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g₀) cov)
    {μ : Measure M} (x₀ : M) {ρ : E → ℝ} {Q : E → (E →L[ℝ] ℝ) →L[ℝ] E}
    (hD : ChartDatum I g₀ x₀ ρ Q)
    (hmap : Measure.map (extChartAt I x₀) (μ.restrict (extChartAt I x₀).source) =
      ((Measure.addHaar : Measure E).restrict (extChartAt I x₀).target).withDensity
        (fun y => ENNReal.ofReal (ρ y)))
    {a w L Pa : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    (haS : tsupport a ⊆ (extChartAt I x₀).source) (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    (hL : LapPred I g₀ cov w L) (hPa : PairPred I g₀ a w Pa) :
    ∫ x, a x * L x ∂μ = - ∫ x, Pa x ∂μ := by
  set φ := extChartAt I x₀ with hφ
  have hTo : IsOpen φ.target := isOpen_extChartAt_target x₀
  have hT : MeasurableSet φ.target := hTo.measurableSet
  let e : Basis (Fin 2) ℝ E := Module.finBasisOfFinrankEq ℝ E hE
  set ν : Measure E := Measure.addHaar with hν
  -- the function `a` in the chart, extended by zero
  set ψ : E → ℝ := φ.target.indicator (fun y => a (φ.symm y)) with hψ_def
  have hat : ContDiffOn ℝ ∞ (fun y => a (φ.symm y)) φ.target :=
    contDiffOn_comp_extChartAt_symm (I := I) x₀ ha
  set K := tsupport a with hK_def
  have hKc : IsCompact K := (isClosed_tsupport a).isCompact
  have hφK : IsCompact (φ '' K) :=
    hKc.image_of_continuousOn ((continuousOn_extChartAt (I := I) x₀).mono haS)
  have hφKT : φ '' K ⊆ φ.target := by
    rintro _ ⟨x, hx, rfl⟩; exact φ.map_source (haS hx)
  have hψ0 : ∀ y ∉ φ '' K, ψ y = 0 := by
    intro y hy
    by_cases hyT : y ∈ φ.target
    · rw [hψ_def, indicator_of_mem hyT]
      apply image_eq_zero_of_notMem_tsupport
      intro hK
      exact hy ⟨φ.symm y, hK, φ.right_inv hyT⟩
    · rw [hψ_def, indicator_of_notMem hyT]
  have hψT : EqOn ψ (fun y => a (φ.symm y)) φ.target := fun y hy => by
    rw [hψ_def, indicator_of_mem hy]
  have hψs : ContDiff ℝ ∞ ψ :=
    contDiff_of_contDiffOn_of_vanish hTo (hat.congr hψT) hφK.isClosed hφKT hψ0
  have hψsupp : tsupport ψ ⊆ φ '' K := by
    apply closure_minimal _ hφK.isClosed
    intro y hy
    by_contra h
    exact hy (hψ0 y h)
  have hψc : HasCompactSupport ψ := hφK.of_isClosed_subset (isClosed_tsupport ψ) hψsupp
  have hψU : tsupport ψ ⊆ φ.target := hψsupp.trans hφKT
  have hψd : ∀ y ∈ φ.target, fderiv ℝ ψ y = fderiv ℝ (fun y => a (φ.symm y)) y := by
    intro y hy
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hTo.mem_nhds hy] with z hz
    exact hψT hz
  -- the flux field and the divergence identity
  set F := fluxField (I := I) x₀ ρ Q w with hF_def
  have hFs : ContDiffOn ℝ ∞ F φ.target := contDiffOn_fluxField hD.rho_smooth hD.Q_smooth hw
  have hdiv : ∀ y ∈ φ.target, divE e F y = ρ y * L (φ.symm y) := fun y hy =>
    chart_divergence hE g₀ hg cov htor hmet hD e hw hL hy
  have hLc : ContinuousOn (fun y => L (φ.symm y)) φ.target :=
    continuousOn_lap_chart hE g₀ hg cov htor hmet hD e hw hL
  -- the pairing in the chart
  have hwt : ContDiffOn ℝ ∞ (fun y => w (φ.symm y)) φ.target :=
    contDiffOn_comp_extChartAt_symm (I := I) x₀ hw
  have hPchart : ∀ y ∈ φ.target, Pa (φ.symm y) =
      fderiv ℝ (fun y => w (φ.symm y)) y (Q y (fderiv ℝ (fun y => a (φ.symm y)) y)) := by
    intro y hy
    have := hD.Q_pair a w Pa ha hw hPa (φ.symm y) (φ.map_target hy)
    rwa [φ.right_inv hy] at this
  have hPc : ContinuousOn (fun y => Pa (φ.symm y)) φ.target := by
    have h1 : ContinuousOn (fderiv ℝ (fun y => w (φ.symm y))) φ.target :=
      hwt.continuousOn_fderiv_of_isOpen hTo (by simp)
    have h2 : ContinuousOn (fderiv ℝ (fun y => a (φ.symm y))) φ.target :=
      hat.continuousOn_fderiv_of_isOpen hTo (by simp)
    exact (h1.clm_apply (hD.Q_smooth.continuousOn.clm_apply h2)).congr hPchart
  -- vanishing off the chart source
  have ha0 : ∀ x ∉ φ.source, a x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (haS h)
  have hPa0 : ∀ x ∉ φ.source, Pa x = 0 := by
    intro x hx
    have hxK : x ∉ K := fun h => hx (haS h)
    apply hPa.eq_zero_of_eventuallyEq_zero g₀ hE
    filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds hxK] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  -- transfer both integrals to the chart
  have hρc : ContinuousOn ρ φ.target := hD.rho_smooth.continuousOn
  rw [integral_chart x₀ hρc hD.rho_pos hmap (f := fun x => a x * L x)
      (fun x hx => by simp [ha0 x hx]) (hat.continuousOn.mul hLc),
    integral_chart x₀ hρc hD.rho_pos hmap hPa0 hPc]
  -- the left side is `∫ ψ div F`
  have hL1 : ∫ y in φ.target, ρ y * (a (φ.symm y) * L (φ.symm y)) ∂ν =
      ∫ y, ψ y * divE e F y ∂ν := by
    have h0 : ∀ y ∉ φ.target, ψ y * divE e F y = 0 := by
      intro y hy
      simp [hψ_def, indicator_of_notMem hy]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
    apply setIntegral_congr_fun hT
    intro y hy
    simp only [hψT hy, hdiv y hy]
    ring
  -- the right side is `∫ Dψ(F)`
  have hR1 : ∫ y in φ.target, ρ y * Pa (φ.symm y) ∂ν = ∫ y, fderiv ℝ ψ y (F y) ∂ν := by
    have h0 : ∀ y ∉ φ.target, fderiv ℝ ψ y (F y) = 0 := by
      intro y hy
      have hy' : y ∉ tsupport ψ := fun h => hy (hψU h)
      have hev : ψ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy'] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      have : fderiv ℝ ψ y = 0 := by
        rw [hev.fderiv_eq]
        simp
      simp [this]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
    apply setIntegral_congr_fun hT
    intro y hy
    simp only [hψd y hy, hPchart y hy, hF_def, fluxField, map_smul, smul_eq_mul]
    rw [hD.Q_symm y hy]
    rfl
  rw [hL1, hR1]
  exact integral_mul_divE ν e hTo (hψs.of_le (by simp)) hψc hψU (hFs.of_le (by simp))

end Submission.Obl.SphereFlow__PoissonSurface__green_identity
