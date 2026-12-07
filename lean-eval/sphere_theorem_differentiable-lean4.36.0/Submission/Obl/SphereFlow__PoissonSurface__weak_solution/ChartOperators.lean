import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.Chart
import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.LocalLimits

open Bundle MeasureTheory Set Filter Topology UniformSpace
open scoped Manifold ContDiff NNReal ENNReal

namespace Submission.Obl.SphereFlow__PoissonSurface__weak_solution

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E] [BorelSpace E]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {μ : Measure M} [IsFiniteMeasure μ]
  {x₀ : M} {K : Set E}

lemma chartDiff_memLp (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x₀).target)
    (a : EnergyTest I μ) : MemLp (chartDiff (I := I) x₀ a.1) 2 (Measure.addHaar.restrict K) :=
  memLp_two_continuousOn_compact hK ((contDiffOn_chartDiff x₀ a.2.1).continuousOn.mono hKT)

noncomputable def localDerivativeL2Linear
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x₀).target) :
    EnergyTest I μ →ₗ[ℝ] Lp (E →L[ℝ] ℝ) 2 (Measure.addHaar.restrict K) where
  toFun a := (chartDiff_memLp hK hKT a).toLp _
  map_add' a b := by
    apply Lp.ext
    filter_upwards [(chartDiff_memLp hK hKT (a + b)).coeFn_toLp,
      (chartDiff_memLp hK hKT a).coeFn_toLp, (chartDiff_memLp hK hKT b).coeFn_toLp,
      Lp.coeFn_add ((chartDiff_memLp hK hKT a).toLp _) ((chartDiff_memLp hK hKT b).toLp _)]
      with y hab ha hb hadd
    simp only [hab, hadd, Pi.add_apply, ha, hb]
    exact chartDiff_add x₀ a.2.1 b.2.1 y
  map_smul' c a := by
    apply Lp.ext
    filter_upwards [(chartDiff_memLp hK hKT (c • a)).coeFn_toLp,
      (chartDiff_memLp hK hKT a).coeFn_toLp,
      Lp.coeFn_smul c ((chartDiff_memLp hK hKT a).toLp _)] with y hca ha hsmul
    simp only [RingHom.id_apply, hca, hsmul, Pi.smul_apply, ha]
    exact chartDiff_smul x₀ a.2.1 c y

lemma localDerivativeL2Linear_coe
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x₀).target) (a : EnergyTest I μ) :
    (localDerivativeL2Linear hK hKT a : E → E →L[ℝ] ℝ) =ᵐ[Measure.addHaar.restrict K]
      chartDiff (I := I) x₀ a.1 :=
  (chartDiff_memLp hK hKT a).coeFn_toLp

noncomputable def ChartEnergyData.localDerivativeL2 (d : ChartEnergyData (I := I) μ x₀)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x₀).target) :
    EnergyTest I μ →L[ℝ] Lp (E →L[ℝ] ℝ) 2 (Measure.addHaar.restrict K) := by
  let C := (d.local_energy_bound hK hKT).choose
  have hC := (d.local_energy_bound hK hKT).choose_spec
  exact (localDerivativeL2Linear hK hKT).mkContinuous (Real.sqrt C) (by
    intro a
    have ha := hC.2 a.1 a.2.1
    rw [← energy_norm_sq] at ha
    have hn : ‖localDerivativeL2Linear hK hKT a‖ ^ 2 =
        ∫ y, ‖chartDiff (I := I) x₀ a.1 y‖ ^ 2 ∂Measure.addHaar.restrict K :=
      norm_sq_toLp (chartDiff_memLp hK hKT a)
    have hs : (Real.sqrt C * ‖a‖) ^ 2 = C * ‖a‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC.1]
    have hnonneg := mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg a)
    nlinarith [norm_nonneg (localDerivativeL2Linear hK hKT a)])

lemma ChartEnergyData.localDerivativeL2_coe (d : ChartEnergyData (I := I) μ x₀)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x₀).target) (a : EnergyTest I μ) :
    (d.localDerivativeL2 hK hKT a : E → E →L[ℝ] ℝ) =ᵐ[Measure.addHaar.restrict K]
      chartDiff (I := I) x₀ a.1 :=
  localDerivativeL2Linear_coe hK hKT a

/-- The coordinate weak derivative represented by an energy completion element. -/
lemma ChartEnergyData.exists_local_gradient (d : ChartEnergyData (I := I) μ x₀)
    (z : Completion (EnergyTest I μ)) :
    ∃ G : E → E →L[ℝ] ℝ,
      (∀ K hK hKT, G =ᵐ[Measure.addHaar.restrict K]
        (energyExtension (d.localDerivativeL2 (K := K) hK hKT) z : E → E →L[ℝ] ℝ)) ∧
      (∀ K : Set E, IsCompact K → K ⊆ (extChartAt I x₀).target →
        MemLp G 2 (Measure.addHaar.restrict K)) :=
  exists_local_energy_extension (V := EnergyTest I μ) (F := E →L[ℝ] ℝ) Measure.addHaar (isOpen_extChartAt_target x₀)
    (fun a => chartDiff (I := I) x₀ a.1)
    (fun _ hK hKT => d.localDerivativeL2 hK hKT)
    (fun _ hK hKT => d.localDerivativeL2_coe hK hKT) z

/-- Restriction of a global square-integrable function to inverse chart coordinates. -/
noncomputable def ChartEnergyData.localValueL2 (d : ChartEnergyData (I := I) μ x₀)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x₀).target) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (Measure.addHaar.restrict K) :=
  pullbackL2AE (extChartAt I x₀).symm
    (((continuousOn_extChartAt_symm x₀).mono hKT).aemeasurable hK.measurableSet)
    (d.local_domination hK hKT).choose (d.local_domination hK hKT).choose_spec

lemma ChartEnergyData.localValueL2_coe (d : ChartEnergyData (I := I) μ x₀)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x₀).target) (u : Lp ℝ 2 μ) :
    (d.localValueL2 hK hKT u : E → ℝ) =ᵐ[Measure.addHaar.restrict K]
      fun y => u ((extChartAt I x₀).symm y) :=
  pullbackL2AE_coe _ _ _ _ u

lemma ChartEnergyData.localValueL2_smooth (d : ChartEnergyData (I := I) μ x₀)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x₀).target) (a : EnergyTest I μ) :
    (d.localValueL2 hK hKT (energyToL2Linear I μ a) : E → ℝ) =ᵐ[Measure.addHaar.restrict K]
      fun y => a.1 ((extChartAt I x₀).symm y) := by
  refine (d.localValueL2_coe hK hKT _).trans ?_
  exact ae_of_ae_map (((continuousOn_extChartAt_symm x₀).mono hKT).aemeasurable hK.measurableSet)
    ((Measure.absolutelyContinuous_of_le_smul (d.local_domination hK hKT).choose_spec).ae_eq
      (energyToL2Linear_coe I μ a))

lemma ChartEnergyData.localValue_memLp (d : ChartEnergyData (I := I) μ x₀)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x₀).target) (u : Lp ℝ 2 μ) :
    MemLp (fun y => u ((extChartAt I x₀).symm y)) 2 (Measure.addHaar.restrict K) :=
  MemLp.ae_eq (d.localValueL2_coe hK hKT u) (Lp.memLp _)

end Submission.Obl.SphereFlow__PoissonSurface__weak_solution
