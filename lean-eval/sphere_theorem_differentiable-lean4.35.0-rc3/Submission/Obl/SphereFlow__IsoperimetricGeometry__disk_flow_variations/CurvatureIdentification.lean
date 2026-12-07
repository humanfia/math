import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.SurfaceCurvature

open Set Filter Bundle CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (SurfaceFrame)

open Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- A curvature specified using global smooth fields agrees with the
curvature computed in a smooth local orthonormal frame. -/
theorem SurfaceFrame.gaussianCurvature_eq_of_global_frames {K : M → ℝ}
    (hK : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x : M, inner ℝ (X x) (X x) = 1 → inner ℝ (Y x) (Y x) = 1 →
        inner ℝ (X x) (Y x) = 0 → inner ℝ (curv cov X Y Y x) (X x) = K x)
    {U : Set M} (hU : IsOpen U) (s : SurfaceFrame (I := I) U)
    {x : M} (hx : x ∈ U) : SurfaceFrame.gaussianCurvature cov s x = K x := by
  obtain ⟨X, hX, heX⟩ := exists_contMDiff_section_eventuallyEq hU hx s.smooth_first
  obtain ⟨Y, hY, heY⟩ := exists_contMDiff_section_eventuallyEq hU hx s.smooth_second
  have hon := s.orthonormal x hx
  have hXX : inner ℝ (X x) (X x) = 1 := by rw [heX.self_of_nhds]; exact hon.1
  have hYY : inner ℝ (Y x) (Y x) = 1 := by rw [heY.self_of_nhds]; exact hon.2.1
  have hXY : inner ℝ (X x) (Y x) = 0 := by rw [heX.self_of_nhds, heY.self_of_nhds]; exact hon.2.2
  have h := hK X Y hX hY x hXX hYY hXY
  rw [curv_congr_germ_on cov hU hx hX.contMDiffOn s.smooth_first
    hY.contMDiffOn s.smooth_second hY.contMDiffOn s.smooth_second heX heY heY,
    heX.self_of_nhds] at h
  exact h

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
