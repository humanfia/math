import Mathlib
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.Disks
import ChallengeDeps

/-! The frozen embedded disks and their conformally weighted area and length. -/

open Set MeasureTheory
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The exact class of parametrized embedded disks quantified over in o139. -/
abbrev IsEmbeddedDisk (I : ModelWithCorners ℝ E H) (F : ℝ × ℝ → M) : Prop :=
  Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.IsEmbeddedDisk (I := I) F

abbrev EmbeddedDisk (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] :=
  {F : ℝ × ℝ → M // IsEmbeddedDisk I F}

/-- Area of a parametrized disk in the conformal metric. -/
noncomputable def diskArea (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (u : M → ℝ) (F : ℝ × ℝ → M) : ℝ :=
  ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
    Real.exp (2 * u (F p)) * Real.sqrt
      (diskGram g F p (1, 0) (1, 0) * diskGram g F p (0, 1) (0, 1) -
        diskGram g F p (1, 0) (0, 1) ^ 2)

/-- Boundary length of a parametrized disk in the conformal metric. -/
noncomputable def diskLength (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (u : M → ℝ) (F : ℝ × ℝ → M) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    Real.exp (u (F (Real.cos θ, Real.sin θ))) * Real.sqrt
      (diskGram g F (Real.cos θ, Real.sin θ)
        (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ))

theorem diskArea_nonneg (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (u : M → ℝ) (F : ℝ × ℝ → M) : 0 ≤ diskArea g u F := by
  apply integral_nonneg
  intro p
  exact mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

theorem diskLength_nonneg (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (u : M → ℝ) (F : ℝ × ℝ → M) : 0 ≤ diskLength g u F := by
  apply intervalIntegral.integral_nonneg_of_forall (by positivity)
  intro θ
  exact mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
