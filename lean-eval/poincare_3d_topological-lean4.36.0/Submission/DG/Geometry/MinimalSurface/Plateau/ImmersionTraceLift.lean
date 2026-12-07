-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Derivative/ImmersionLiftRegularity.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/ImmersionTraceLift.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Calculus.Inverse.SmoothLocalInverse
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Submission.DG.Geometry.MinimalSurface.Plateau.MorreyDisk

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Derivative/ImmersionLiftRegularity.lean ======
section




noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]




theorem contDiffAt_lift_of_immersion {f : E → F} {s : Set E} {ψ : G → E} {x : G}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hx : ψ x ∈ s)
    (hi : Injective (fderiv ℝ f (ψ x))) (hψ : ContinuousAt ψ x)
    (hc : ContDiffAt ℝ ∞ (f ∘ ψ) x) : ContDiffAt ℝ ∞ ψ x := by
  obtain ⟨r, U, V, hU, hxU, hV, hxV, _, hr, hleft, _⟩ :=
    exists_smooth_local_leftInverse hs hf hx hi
  have hrx : ContDiffAt ℝ ∞ r (f (ψ x)) :=
    (hr _ hxU).contDiffAt (hU.mem_nhds hxU)
  apply (hrx.comp x hc).congr_of_eventuallyEq
  filter_upwards [hψ (hV.mem_nhds hxV)] with y hy
  exact (hleft (ψ y) hy).symm

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Derivative/ImmersionLiftRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/ImmersionTraceLift.lean ======
section




noncomputable section

open Set Filter Function Manifold ContinuousMap
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

set_option backward.isDefEq.respectTransparency false in

theorem contDiffAt_parameterLift_of_manifoldImmersion {f : E → M} {ψ : G → E} {x : G}
    (hf : ContMDiff 𝓘(ℝ, E) I ∞ f)
    (hi : Injective (mfderiv 𝓘(ℝ, E) I f (ψ x))) (hψ : ContinuousAt ψ x)
    (hc : ContMDiffAt 𝓘(ℝ, G) I ∞ (f ∘ ψ) x) : ContDiffAt ℝ ∞ ψ x := by
  let c := extChartAt I (f (ψ x))
  let s : Set E := f ⁻¹' (chartAt H (f (ψ x))).source
  have hs : IsOpen s := (chartAt H (f (ψ x))).open_source.preimage hf.continuous
  have hx : ψ x ∈ s := mem_chart_source H (f (ψ x))
  have hg : ContDiffOn ℝ ∞ (c ∘ f) s :=
    ((contMDiffOn_extChartAt (I := I) (x := f (ψ x)) (n := ∞)).comp hf.contMDiffOn
      (fun _ hy => hy)).contDiffOn
  have hd : fderiv ℝ (c ∘ f) (ψ x) = mfderiv 𝓘(ℝ, E) I f (ψ x) := by
    rw [(hf.mdifferentiable (by simp) (ψ x)).mfderiv]
    simp only [writtenInExtChartAt, mfld_simps, c, fderivWithin_univ]
    simp [tangentSpaceCastModel]
    rfl
  have hca : ContMDiffAt I 𝓘(ℝ, F) ∞ (↑c : M → F) (f (ψ x)) :=
    (contMDiffOn_extChartAt (I := I) (x := f (ψ x)) (n := ∞)).contMDiffAt
      ((chartAt H (f (ψ x))).open_source.mem_nhds (mem_chart_source H (f (ψ x))))
  have hcomp : ContDiffAt ℝ ∞ ((c ∘ f) ∘ ψ) x := by
    simpa only [Function.comp_assoc] using (hca.comp x hc).contDiffAt
  exact DifferentialGeometry.Analysis.contDiffAt_lift_of_immersion hs hg hx (hd ▸ hi) hψ hcomp

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/ImmersionTraceLift.lean ======
