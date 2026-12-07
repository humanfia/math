import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Interface

/-!
# `R2`-valued charts of a boundaryless surface

The charts used by the geometric layer: the preferred chart at a point, followed by the model
homeomorphism `H ≃ₜ E` (the model is boundaryless) and a fixed linear identification `E ≃L R2`.
-/

open Set Filter Topology
open scoped ContDiff Manifold

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The linear identification of the model space with `R2`. -/
noncomputable def eR2 (hdim : Module.finrank ℝ E = 2) : E ≃L[ℝ] R2 :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [hdim])

/-- The chart at `x₀`, with values in `R2`. -/
noncomputable def chR2 (hdim : Module.finrank ℝ E = 2) (x₀ : M) : OpenPartialHomeomorph M R2 :=
  (chartAt H x₀).trans ((I.toHomeomorph.trans (eR2 hdim).toHomeomorph).toOpenPartialHomeomorph)

variable {I}

theorem chR2_apply (hdim : Module.finrank ℝ E = 2) (x₀ x : M) :
    chR2 I hdim x₀ x = eR2 hdim (extChartAt I x₀ x) := rfl

theorem chR2_symm_apply (hdim : Module.finrank ℝ E = 2) (x₀ : M) (y : R2) :
    (chR2 I hdim x₀).symm y = (extChartAt I x₀).symm ((eR2 hdim).symm y) := rfl

theorem chR2_source (hdim : Module.finrank ℝ E = 2) (x₀ : M) :
    (chR2 I hdim x₀).source = (chartAt H x₀).source := by
  simp [chR2]

theorem chR2_target (hdim : Module.finrank ℝ E = 2) (x₀ : M) :
    (chR2 I hdim x₀).target = (eR2 hdim).symm ⁻¹' (extChartAt I x₀).target := by
  ext y
  simp [chR2, I.range_eq_univ]

theorem mem_chR2_source (hdim : Module.finrank ℝ E = 2) (x₀ : M) :
    x₀ ∈ (chR2 I hdim x₀).source := by
  rw [chR2_source]; exact mem_chart_source H x₀

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
