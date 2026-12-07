import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.Center

open Bundle MeasureTheory Filter Topology UniformSpace
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__PoissonSurface__weak_solution

set_option linter.unusedSectionVars false

lemma real_l2_inner_of_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u v : Lp ℝ 2 μ) {f g : X → ℝ} (hu : (u : X → ℝ) =ᵐ[μ] f) (hv : (v : X → ℝ) =ᵐ[μ] g) :
    inner ℝ u v = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, hv] with x hx hy
  change v x * u x = f x * g x
  rw [hx, hy, mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {μ : Measure M} [IsFiniteMeasure μ]

/-- Green's identity transfers from smooth functions to the variational solution. -/
lemma variational_transposed
    (C : ℝ) (hC : 0 ≤ C)
    (hP : ∀ a : EnergyTest I μ, (∫ x, a.1 x ^ 2 ∂μ) ≤ C * energy I μ a.1 a.1)
    (f : EnergyTest I μ) {h L : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hL : Continuous L)
    (hgreen : ∀ a : EnergyTest I μ, ∫ x, a.1 x * L x ∂μ = -energy I μ a.1 h) :
    (∫ x, (energyExtension (energyToL2 I μ C hC hP)
      (variationalVector (energyToL2 I μ C hC hP) (energyToL2 I μ C hC hP f))) x * L x ∂μ) =
      ∫ x, f.1 x * h x ∂μ := by
  let J := energyToL2 I μ C hC hP
  let v := energyCenter I μ h hh
  let Lc : C(M, ℝ) := ⟨L, hL⟩
  let L₂ := ContinuousMap.toLp 2 μ ℝ Lc
  have hL₂ : (L₂ : M → ℝ) =ᵐ[μ] L := ContinuousMap.coeFn_toLp μ Lc
  have hgg : ∀ a : EnergyTest I μ, inner ℝ (J a) L₂ = -inner ℝ a v := by
    intro a
    dsimp only [J]
    rw [energyToL2_apply]
    rw [real_l2_inner_of_ae _ _ (energyToL2Linear_coe I μ a) hL₂, energy_inner]
    change (∫ x, a.1 x * L x ∂μ) = -energy I μ a.1 (energyCentered μ h)
    rw [energy_energyCentered_right I μ a.1 hh]
    exact hgreen a
  have heq := variationalVector_weak J (J f) v L₂ hgg
  rw [real_l2_inner_of_ae _ _ Filter.EventuallyEq.rfl hL₂] at heq
  have hr : inner ℝ (J f) (J v) = ∫ x, f.1 x * h x ∂μ := by
    dsimp only [J]
    rw [energyToL2_apply, energyToL2_apply]
    rw [real_l2_inner_of_ae _ _ (energyToL2Linear_coe I μ f) (energyToL2Linear_coe I μ v)]
    exact integral_mul_energyCentered I μ f.2.1 hh f.2.2
  exact heq.trans hr

end Submission.Obl.SphereFlow__PoissonSurface__weak_solution
