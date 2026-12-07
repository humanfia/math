import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.Chart

open Bundle MeasureTheory Set Filter Topology
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__PoissonSurface__weak_solution

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- A chart test function extended by zero to the manifold. -/
noncomputable def chartTest (x₀ : M) (ψ : E → ℝ) : M → ℝ :=
  (extChartAt I x₀).source.indicator (fun x => ψ (extChartAt I x₀ x))

lemma chartTest_eq (x₀ : M) (ψ : E → ℝ) {x : M} (hx : x ∈ (extChartAt I x₀).source) :
    chartTest (I := I) x₀ ψ x = ψ (extChartAt I x₀ x) :=
  indicator_of_mem hx _

lemma chartTest_eq_zero (x₀ : M) (ψ : E → ℝ) {x : M} (hx : x ∉ (extChartAt I x₀).source) :
    chartTest (I := I) x₀ ψ x = 0 :=
  indicator_of_notMem hx _

lemma chartTest_symm (x₀ : M) (ψ : E → ℝ) {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    chartTest (I := I) x₀ ψ ((extChartAt I x₀).symm y) = ψ y := by
  rw [chartTest_eq x₀ ψ ((extChartAt I x₀).map_target hy),
    (extChartAt I x₀).right_inv hy]

lemma tsupport_chartTest {x₀ : M} {ψ : E → ℝ} (hψc : HasCompactSupport ψ)
    (hψT : tsupport ψ ⊆ (extChartAt I x₀).target) :
    tsupport (chartTest (I := I) x₀ ψ) ⊆ (extChartAt I x₀).symm '' tsupport ψ := by
  apply closure_minimal
  · intro x hx
    by_cases hxS : x ∈ (extChartAt I x₀).source
    · refine ⟨extChartAt I x₀ x, subset_tsupport ψ ?_, (extChartAt I x₀).left_inv hxS⟩
      simpa only [Function.mem_support, chartTest_eq x₀ ψ hxS] using hx
    · exact False.elim (hx (chartTest_eq_zero x₀ ψ hxS))
  · exact (hψc.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hψT)).isClosed

lemma tsupport_chartTest_subset {x₀ : M} {ψ : E → ℝ} (hψc : HasCompactSupport ψ)
    (hψT : tsupport ψ ⊆ (extChartAt I x₀).target) :
    tsupport (chartTest (I := I) x₀ ψ) ⊆ (extChartAt I x₀).source := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := tsupport_chartTest hψc hψT hx
  exact (extChartAt I x₀).map_target (hψT hy)

lemma chartTest_smooth {x₀ : M} {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψT : tsupport ψ ⊆ (extChartAt I x₀).target) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (chartTest (I := I) x₀ ψ) := by
  apply contMDiff_of_tsupport
  intro x hx
  have hxS := tsupport_chartTest_subset hψc hψT hx
  have heq : chartTest (I := I) x₀ ψ =ᶠ[𝓝 x] fun x => ψ (extChartAt I x₀ x) := by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hxS] with y hy
    exact chartTest_eq x₀ ψ hy
  apply ContMDiffAt.congr_of_eventuallyEq _ heq
  exact hψ.contMDiff.contMDiffAt.comp x (contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hxS))


lemma chartDiff_chartTest {x₀ : M} {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψT : tsupport ψ ⊆ (extChartAt I x₀).target)
    {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    chartDiff (I := I) x₀ (chartTest (I := I) x₀ ψ) y = fderiv ℝ ψ y := by
  rw [chartDiff_eq_fderiv x₀ (chartTest_smooth hψ hψc hψT) hy]
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hy] with z hz
  exact chartTest_symm x₀ ψ hz

end Submission.Obl.SphereFlow__PoissonSurface__weak_solution
