import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.IntegrationByParts
import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.ChartIntegral
import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.Center

open Bundle MeasureTheory Set Filter Topology UniformSpace
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__PoissonSurface__weak_solution

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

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

lemma ChartEnergyData.completion_chart_energy (d : ChartEnergyData (I := I) μ x₀)
    (z : Completion (EnergyTest I μ)) {G : E → E →L[ℝ] ℝ}
    (hG : ∀ K hK hKT, G =ᵐ[Measure.addHaar.restrict K]
      (energyExtension (d.localDerivativeL2 (K := K) hK hKT) z : E → E →L[ℝ] ℝ))
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψT : tsupport ψ ⊆ (extChartAt I x₀).target) :
    (∫ y, G y (d.density y • d.inverseMetric y (fderiv ℝ ψ y)) ∂Measure.addHaar) =
      inner ℝ z (energyCenter I μ (chartTest (I := I) x₀ ψ)
        (chartTest_smooth hψ hψc hψT) : Completion (EnergyTest I μ)) := by
  let K := tsupport ψ
  have hK : IsCompact K := hψc
  let D := d.localDerivativeL2 hK hψT
  let t := energyCenter I μ (chartTest (I := I) x₀ ψ) (chartTest_smooth hψ hψc hψT)
  have hw : MemLp (fun y => d.density y • d.inverseMetric y (fderiv ℝ ψ y)) 2
      (Measure.addHaar.restrict K) :=
    memLp_two_continuousOn_compact hK ((d.density_smooth.continuousOn.mono hψT).smul
      ((d.inverseMetric_smooth.continuousOn.mono hψT).clm_apply
        (hψ.fderiv_right (m := ∞) (by simp)).continuous.continuousOn))
  let q := l2IntegralAgainst (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)) hw
  have heq : q (energyExtension D z) = inner ℝ z (t : Completion (EnergyTest I μ)) := by
    refine Completion.induction_on z ?_ ?_
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro a
      rw [energyExtension_coe, Completion.inner_coe, energy_inner]
      dsimp only [q, D, t, energyCenter]
      rw [l2IntegralAgainst_eq_of_ae _ hw _ (d.localDerivativeL2_coe hK hψT a),
        energy_energyCentered_right I μ a.1 (chartTest_smooth hψ hψc hψT)]
      exact (d.energy_chartTest a.2.1 hψ hψc hψT).symm
  dsimp only [q, D] at heq
  rw [l2IntegralAgainst_eq_of_ae _ hw _ (hG K hK hψT).symm] at heq
  change (∫ y in K, G y (d.density y • d.inverseMetric y (fderiv ℝ ψ y))
    ∂Measure.addHaar) = _ at heq
  rw [integral_restrict_of_support hK.measurableSet
    (support_flux_test_subset ψ d.density d.inverseMetric G)] at heq
  exact heq

/-- The variational equation has precisely the required coordinate divergence form. -/
lemma ChartEnergyData.variational_local_equation (d : ChartEnergyData (I := I) μ x₀)
    (C : ℝ) (hC : 0 ≤ C)
    (hP : ∀ a : EnergyTest I μ, (∫ x, a.1 x ^ 2 ∂μ) ≤ C * energy I μ a.1 a.1)
    (f : EnergyTest I μ) {G : E → E →L[ℝ] ℝ}
    (hG : ∀ K hK hKT, G =ᵐ[Measure.addHaar.restrict K]
      (energyExtension (d.localDerivativeL2 (K := K) hK hKT)
        (variationalVector (energyToL2 I μ C hC hP) (energyToL2 I μ C hC hP f)) : E → E →L[ℝ] ℝ))
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψT : tsupport ψ ⊆ (extChartAt I x₀).target) :
    (∫ y, fderiv ℝ ψ y ((d.density y • d.inverseMetric y) (G y)) ∂Measure.addHaar) =
      -∫ y, (d.density y * f.1 ((extChartAt I x₀).symm y)) * ψ y ∂Measure.addHaar := by
  let J := energyToL2 I μ C hC hP
  let z := variationalVector J (J f)
  let t := energyCenter I μ (chartTest (I := I) x₀ ψ) (chartTest_smooth hψ hψc hψT)
  calc
    _ = ∫ y, G y (d.density y • d.inverseMetric y (fderiv ℝ ψ y)) ∂Measure.addHaar := by
      apply integral_congr_ae
      apply ae_of_all
      intro y
      by_cases hy : y ∈ tsupport ψ
      · simp only [smul_apply, map_smul, smul_eq_mul, d.inverseMetric_symm y (hψT hy)]
      · have hd : fderiv ℝ ψ y = 0 := image_eq_zero_of_notMem_tsupport
          (fun h => hy (tsupport_fderiv_subset ℝ h))
        simp only [hd, zero_apply, map_zero, smul_zero]
    _ = inner ℝ z (t : Completion (EnergyTest I μ)) :=
      d.completion_chart_energy z hG hψ hψc hψT
    _ = -inner ℝ (J f) (J t) := variationalVector_test J (J f) t
    _ = -∫ x, f.1 x * chartTest (I := I) x₀ ψ x ∂μ := by
      dsimp only [J]
      rw [energyToL2_apply, energyToL2_apply, energyToL2Linear_inner]
      exact congrArg Neg.neg (integral_mul_energyCentered I μ f.2.1
        (chartTest_smooth hψ hψc hψT) f.2.2)
    _ = _ := congrArg Neg.neg (d.forcing_chartTest f.2.1 hψ hψc hψT)

end Submission.Obl.SphereFlow__PoissonSurface__weak_solution
