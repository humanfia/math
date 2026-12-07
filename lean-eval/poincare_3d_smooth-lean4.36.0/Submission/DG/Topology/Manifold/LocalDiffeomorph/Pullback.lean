-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/LocalDiffeomorph/Pullback.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Topology.Manifold.Homeomorph.Transport
import Submission.DG.Topology.Manifold.LocalDiffeomorph.Open

set_option maxSynthPendingDepth 3


set_option autoImplicit false
noncomputable section
open Function
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

variable {E F H K X Y Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace K Y] [IsManifold J ∞ Y]
  [TopologicalSpace Z] [ChartedSpace H Z]

theorem isLocalDiffeomorphAt_pullback_of_comp (h : X ≃ₜ Y) (f : Z → X) (x : Z)
    (hf : IsLocalDiffeomorphAt I J ∞ (h ∘ f) x) :
    let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace (H := K) h
    IsLocalDiffeomorphAt I J ∞ f x := by
  let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace (H := K) h
  let d := DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph (I := J) (n := ∞) h
  have hcomp := hf.comp (K := J) (P := X) (d.symm.isLocalDiffeomorph (h (f x)))
  have heq : d.symm ∘ (h ∘ f) = f := by funext y; exact h.symm_apply_apply _
  rwa [heq] at hcomp

theorem isLocalDiffeomorph_pullback_of_comp (h : X ≃ₜ Y) (f : Z → X)
    (hf : IsLocalDiffeomorph I J ∞ (h ∘ f)) :
    let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace (H := K) h
    IsLocalDiffeomorph I J ∞ f := fun x => isLocalDiffeomorphAt_pullback_of_comp h f x (hf x)

end DifferentialGeometry.Topology
