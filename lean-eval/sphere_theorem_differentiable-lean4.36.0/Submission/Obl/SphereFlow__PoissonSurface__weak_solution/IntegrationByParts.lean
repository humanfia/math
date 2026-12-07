import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.ChartOperators
import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.IntegralFunctionals

open Bundle MeasureTheory Set Filter Topology UniformSpace
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__PoissonSurface__weak_solution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

lemma support_directionalDeriv_subset (ψ : E → ℝ) (v : E) :
    Function.support (fun y => fderiv ℝ ψ y v) ⊆ tsupport ψ := by
  intro y hy
  apply tsupport_fderiv_subset ℝ
  apply subset_tsupport
  intro heq
  exact hy (by change fderiv ℝ ψ y v = 0; rw [heq]; rfl)

/-- Classical integration by parts only needs smoothness of the first factor
near the compact support of the test function. -/
lemma local_integral_mul_fderiv {U : Set E} (hU : IsOpen U) {a ψ : E → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) (v : E) :
    (∫ y in tsupport ψ, a y * fderiv ℝ ψ y v ∂Measure.addHaar) =
      -∫ y in tsupport ψ, fderiv ℝ a y v * ψ y ∂Measure.addHaar := by
  have hda := ha.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hdψ : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.fderiv_right (by simp)
  have hK : IsCompact (tsupport ψ) := hψc
  have h1 : Function.support (fun y => fderiv ℝ a y v * ψ y) ⊆ tsupport ψ :=
    (Function.support_mul_subset_right _ _).trans (subset_tsupport ψ)
  have h2 : Function.support (fun y => a y * fderiv ℝ ψ y v) ⊆ tsupport ψ :=
    (Function.support_mul_subset_right _ _).trans (support_directionalDeriv_subset ψ v)
  have h3 : Function.support (fun y => a y * ψ y) ⊆ tsupport ψ :=
    (Function.support_mul_subset_right _ _).trans (subset_tsupport ψ)
  have hi1 : Integrable (fun y => fderiv ℝ a y v * ψ y) Measure.addHaar :=
    (integrableOn_iff_integrable_of_support_subset h1).mp
      ((((hda.continuousOn.mono hψU).clm_apply continuousOn_const).mul
        hψ.continuous.continuousOn).integrableOn_compact hK)
  have hi2 : Integrable (fun y => a y * fderiv ℝ ψ y v) Measure.addHaar :=
    (integrableOn_iff_integrable_of_support_subset h2).mp
      (((ha.continuousOn.mono hψU).mul
        (hdψ.continuous.continuousOn.clm_apply continuousOn_const)).integrableOn_compact hK)
  have hi3 : Integrable (fun y => a y * ψ y) Measure.addHaar :=
    (integrableOn_iff_integrable_of_support_subset h3).mp
      (((ha.continuousOn.mono hψU).mul hψ.continuous.continuousOn).integrableOn_compact hK)
  rw [integral_restrict_of_support hK.measurableSet h2,
    integral_restrict_of_support hK.measurableSet h1]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi1 hi2 hi3
    (fun y hy => ((ha y (hψU hy)).contDiffAt (hU.mem_nhds (hψU hy))).differentiableAt (by simp))
    (fun y _ => hψ.differentiable (by simp) y)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {μ : Measure M} [IsFiniteMeasure μ]
  {x₀ : M}

set_option maxHeartbeats 800000 in
/-- The local `L²` derivative of a completion element is its distributional derivative. -/
lemma ChartEnergyData.completion_ibp (d : ChartEnergyData (I := I) μ x₀)
    (C : ℝ) (hC : 0 ≤ C)
    (hP : ∀ a : EnergyTest I μ, (∫ x, a.1 x ^ 2 ∂μ) ≤ C * energy I μ a.1 a.1)
    (z : Completion (EnergyTest I μ)) {G : E → E →L[ℝ] ℝ}
    (hG : ∀ K hK hKT, G =ᵐ[Measure.addHaar.restrict K]
      (energyExtension (d.localDerivativeL2 (K := K) hK hKT) z : E → E →L[ℝ] ℝ))
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψT : tsupport ψ ⊆ (extChartAt I x₀).target) (v : E) :
    (∫ y, (energyExtension (energyToL2 I μ C hC hP) z) ((extChartAt I x₀).symm y) *
      fderiv ℝ ψ y v ∂Measure.addHaar) = -∫ y, G y v * ψ y ∂Measure.addHaar := by
  let K := tsupport ψ
  have hK : IsCompact K := hψc
  let J := energyToL2 I μ C hC hP
  let V := d.localValueL2 hK hψT
  let D := d.localDerivativeL2 hK hψT
  have hψd : MemLp (fun y => fderiv ℝ ψ y v) 2 (Measure.addHaar.restrict K) :=
    memLp_two_continuousOn_compact hK
      (((hψ.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const).continuousOn)
  have hψv : MemLp (fun y => ψ y • v) 2 (Measure.addHaar.restrict K) :=
    memLp_two_continuousOn_compact hK (hψ.continuous.smul continuous_const).continuousOn
  let p := l2IntegralAgainst (ContinuousLinearMap.mul ℝ ℝ) hψd
  let q := l2IntegralAgainst (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)) hψv
  have heq : p (V (energyExtension J z)) = -q (energyExtension D z) := by
    refine Completion.induction_on z ?_ ?_
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro a
      rw [energyExtension_coe, energyExtension_coe]
      dsimp only [p, q, V, D, J]
      rw [energyToL2_apply]
      rw [l2IntegralAgainst_eq_of_ae _ hψd _ (d.localValueL2_smooth hK hψT a),
        l2IntegralAgainst_eq_of_ae _ hψv _ (d.localDerivativeL2_coe hK hψT a)]
      change (∫ y in K, a.1 ((extChartAt I x₀).symm y) * fderiv ℝ ψ y v ∂Measure.addHaar) =
        -∫ y in K, chartDiff (I := I) x₀ a.1 y (ψ y • v) ∂Measure.addHaar
      have h := local_integral_mul_fderiv (isOpen_extChartAt_target x₀)
        (Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.contDiffOn_comp_extChartAt_symm
          x₀ a.2.1) hψ hψc hψT v
      refine h.trans ?_
      apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
      rw [chartDiff_eq_fderiv x₀ a.2.1 (hψT hy), map_smul, smul_eq_mul, mul_comm]
  dsimp only [p, q, V, D] at heq
  rw [l2IntegralAgainst_eq_of_ae _ hψd _ (d.localValueL2_coe hK hψT _),
    l2IntegralAgainst_eq_of_ae _ hψv _ (hG K hK hψT).symm] at heq
  have hleft : Function.support (fun y =>
      (energyExtension J z) ((extChartAt I x₀).symm y) * fderiv ℝ ψ y v) ⊆ K :=
    (Function.support_mul_subset_right _ _).trans (support_directionalDeriv_subset ψ v)
  have hright : Function.support (fun y => G y v * ψ y) ⊆ K :=
    (Function.support_mul_subset_right _ _).trans (subset_tsupport ψ)
  have heq' : (∫ y in K, (energyExtension J z) ((extChartAt I x₀).symm y) *
      fderiv ℝ ψ y v ∂Measure.addHaar) = -∫ y in K, G y v * ψ y ∂Measure.addHaar := by
    simpa only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.id_apply,
      map_smul, smul_eq_mul, mul_comm] using heq
  rw [integral_restrict_of_support hK.measurableSet hleft,
    integral_restrict_of_support hK.measurableSet hright] at heq'
  exact heq'

end Submission.Obl.SphereFlow__PoissonSurface__weak_solution
