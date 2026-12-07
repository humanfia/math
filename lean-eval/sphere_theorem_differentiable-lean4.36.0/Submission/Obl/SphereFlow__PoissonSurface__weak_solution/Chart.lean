import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.Energy
import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.ChartMeasure
import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.Ellipticity
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.Chart

open Bundle MeasureTheory Set Filter Topology
open scoped Manifold ContDiff NNReal ENNReal

namespace Submission.Obl.SphereFlow__PoissonSurface__weak_solution

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

open Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap
open Submission.Obl.SphereFlow__conformal_surface_rounding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]

/-- Pull back a differential by the inverse chart. The expression remains
linear in smooth functions even outside the target of the chart. -/
noncomputable def chartDiff (x₀ : M) (a : M → ℝ) (y : E) : E →L[ℝ] ℝ :=
  (mvfderiv I a ((extChartAt I x₀).symm y)).comp
    (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y)

lemma chartDiff_eq_fderiv (x₀ : M) {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a)
    {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    chartDiff (I := I) x₀ a y = fderiv ℝ (a ∘ (extChartAt I x₀).symm) y := by
  have hψ := ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀ y hy).contMDiffAt
    ((isOpen_extChartAt_target x₀).mem_nhds hy)).mdifferentiableAt (by simp)
  ext v
  have h := congrArg (fun L => L v)
    (mvfderiv_comp y ((ha ((extChartAt I x₀).symm y)).mdifferentiableAt (by simp)) hψ).symm
  rw [mvfderiv_eq_fderiv] at h
  exact h

lemma contDiffOn_chartDiff (x₀ : M) {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) :
    ContDiffOn ℝ ∞ (chartDiff (I := I) x₀ a) (extChartAt I x₀).target := by
  apply ((contDiffOn_comp_extChartAt_symm x₀ ha).fderiv_of_isOpen
    (isOpen_extChartAt_target x₀) (m := ∞) (by simp)).congr
  intro y hy
  exact chartDiff_eq_fderiv x₀ ha hy

lemma chartDiff_add (x₀ : M) {a b : M → ℝ}
    (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b) (y : E) :
    chartDiff (I := I) x₀ (a + b) y = chartDiff (I := I) x₀ a y + chartDiff (I := I) x₀ b y := by
  ext v
  simp only [chartDiff, mvfderiv_add ((ha _).mdifferentiableAt (by simp))
    ((hb _).mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply, add_apply]
  rfl

lemma chartDiff_smul (x₀ : M) {a : M → ℝ}
    (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) (c : ℝ) (y : E) :
    chartDiff (I := I) x₀ (c • a) y = c • chartDiff (I := I) x₀ a y := by
  apply ContinuousLinearMap.ext
  intro v
  change mvfderiv I (c • a) _ _ = c * mvfderiv I a _ _
  exact mvfderiv_const_mul c ((ha _).mdifferentiableAt (by simp)) _

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E] [BorelSpace E]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (μ : Measure M) [IsFiniteMeasure μ]

/-- The geometric and measure data supplied by the chart hypotheses. -/
structure ChartEnergyData (x₀ : M) where
  density : E → ℝ
  inverseMetric : E → (E →L[ℝ] ℝ) →L[ℝ] E
  density_smooth : ContDiffOn ℝ ∞ density (extChartAt I x₀).target
  density_pos : ∀ y ∈ (extChartAt I x₀).target, 0 < density y
  map_density : Measure.map (extChartAt I x₀) (μ.restrict (extChartAt I x₀).source) =
    (Measure.addHaar.restrict (extChartAt I x₀).target).withDensity
      (fun y => ENNReal.ofReal (density y))
  inverseMetric_smooth : ContDiffOn ℝ ∞ inverseMetric (extChartAt I x₀).target
  inverseMetric_symm : ∀ y ∈ (extChartAt I x₀).target, ∀ ℓ ℓ' : E →L[ℝ] ℝ,
    ℓ' (inverseMetric y ℓ) = ℓ (inverseMetric y ℓ')
  inverseMetric_pos : ∀ y ∈ (extChartAt I x₀).target, ∀ ℓ : E →L[ℝ] ℝ,
    ℓ ≠ 0 → 0 < ℓ (inverseMetric y ℓ)
  pairing_eq : ∀ a b : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ a → ContMDiff I 𝓘(ℝ, ℝ) ∞ b →
    ∀ y ∈ (extChartAt I x₀).target,
      pairing (I := I) a b ((extChartAt I x₀).symm y) =
        chartDiff (I := I) x₀ b y (inverseMetric y (chartDiff (I := I) x₀ a y))

variable {μ}

lemma ChartEnergyData.local_domination {x₀ : M} (d : ChartEnergyData (I := I) μ x₀)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x₀).target) :
    ∃ c : ℝ≥0, Measure.map (extChartAt I x₀).symm (Measure.addHaar.restrict K) ≤ (c : ℝ≥0∞) • μ :=
  chart_inverse_local_domination (extChartAt I x₀) (isOpen_extChartAt_source x₀).measurableSet
    ((continuousOn_extChartAt x₀).aemeasurable (isOpen_extChartAt_source x₀).measurableSet)
    ((continuousOn_extChartAt_symm x₀).aemeasurable (isOpen_extChartAt_target x₀).measurableSet)
    d.density d.density_smooth.continuousOn d.density_pos d.map_density hK hKT

/-- Coordinate derivatives are bounded in local `L²` by the global Dirichlet energy. -/
lemma ChartEnergyData.local_energy_bound {x₀ : M} (d : ChartEnergyData (I := I) μ x₀)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x₀).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ a →
      (∫ y, ‖chartDiff (I := I) x₀ a y‖ ^ 2 ∂Measure.addHaar.restrict K) ≤ C * energy I μ a a := by
  obtain ⟨r, hr, hcoer⟩ := compact_dual_coercivity hK
    (d.inverseMetric_smooth.continuousOn.mono hKT)
    (fun y hy ℓ hℓ => d.inverseMetric_pos y (hKT hy) ℓ hℓ)
  obtain ⟨c, hc⟩ := d.local_domination hK hKT
  refine ⟨(c : ℝ) / r, div_nonneg c.coe_nonneg hr.le, ?_⟩
  intro a ha
  have hp : Integrable (pairing (I := I) a a) μ :=
    smooth_integrable I μ (contMDiff_pairing ha ha)
  have hψ : AEMeasurable (extChartAt I x₀).symm (Measure.addHaar.restrict K) :=
    ((continuousOn_extChartAt_symm x₀).mono hKT).aemeasurable hK.measurableSet
  have hpi : Integrable (fun y => pairing (I := I) a a ((extChartAt I x₀).symm y))
      (Measure.addHaar.restrict K) :=
    (integrable_map_measure (hp.aestronglyMeasurable.mono_ac
      (Measure.absolutelyContinuous_of_le_smul hc)) hψ).mp (hp.of_measure_le_smul (by simp) hc)
  have hdi := ((contDiffOn_chartDiff x₀ ha).continuousOn.mono hKT).norm.pow 2
  have hpoint : ∀ᵐ y ∂Measure.addHaar.restrict K,
      r * ‖chartDiff (I := I) x₀ a y‖ ^ 2 ≤
        pairing (I := I) a a ((extChartAt I x₀).symm y) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    rw [d.pairing_eq a a ha ha y (hKT hy)]
    exact hcoer y hy _
  have hfirst := integral_mono_ae ((hdi.integrableOn_compact hK).const_mul r) hpi hpoint
  rw [integral_const_mul] at hfirst
  have hlast := integral_le_of_measure_domination hc hp (pairing_self_nonneg a)
  rw [integral_map hψ (hp.aestronglyMeasurable.mono_ac
    (Measure.absolutelyContinuous_of_le_smul hc))] at hlast
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hr).mpr
  have h := hfirst.trans hlast
  dsimp [energy] at *
  nlinarith

end Submission.Obl.SphereFlow__PoissonSurface__weak_solution
