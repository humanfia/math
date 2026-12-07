-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Variation/EndpointGerms.lean, DifferentialGeometry/Geometry/Comparison/Variation/EndpointAccelerationGerm.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Comparison.Variation.SecondVariation
import Submission.DG.Geometry.Geodesic.Flow.CrossVectorFieldReduction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Variation/EndpointGerms.lean ======
section



noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian.Variation

open Filter
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped ContDiff _root_.Manifold _root_.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem centralVariationAcceleration_eq_zero_of_geodesic_germ
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (b : ℝ)
    {beta : ℝ → M}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun u ↦ f u b) 0)
    (hbeta : HasGeodesicEquationAt (I := I) g beta 0)
    (heq : (fun u ↦ f u b) =ᶠ[𝓝 (0 : ℝ)] beta) :
    centralVariationAcceleration (I := I) g f b = 0 := by
  exact covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2
    (I := I) g (fun u ↦ f u b) 0 hf
    (HasGeodesicEquationAt.congr_of_eventuallyEq_at heq.eq_of_nhds heq hbeta)

theorem centralVariationAcceleration_eq_zero_of_isGeodesicAt_germ
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) (b : ℝ) {beta : ℝ → M}
    (hbeta : IsGeodesicAt (I := I) g beta 0)
    (heq : (fun u ↦ f u b) =ᶠ[𝓝 (0 : ℝ)] beta) :
    centralVariationAcceleration (I := I) g f b = 0 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hcurve : ContMDiff 𝓘(ℝ, ℝ) I (8 : ℕ) (fun u ↦ f u b) := by
    have hincl : ContMDiff 𝓘(ℝ, ℝ)
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ) (fun u : ℝ ↦ (u, b)) :=
      contMDiff_id.prodMk contMDiff_const
    exact (hf : ContMDiff _ _ _ _).comp hincl
  exact centralVariationAcceleration_eq_zero_of_geodesic_germ g f b
    (hcurve.contMDiffAt.of_le
      (by exact_mod_cast (by norm_num : (2 : ℕ) ≤ 8)))
    (IsGeodesicAt.hasGeodesicEquationAt (I := I) g hbeta) heq

theorem centralVariationAcceleration_eq_zero_of_eventually_constant
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (c : ℝ) (p : M)
    (heq : (fun u ↦ f u c) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ p) :
    centralVariationAcceleration (I := I) g f c = 0 := by
  have hvel : ∀ᶠ u in 𝓝 (0 : ℝ),
      mfderiv 𝓘(ℝ, ℝ) I (fun r ↦ f r c) u (1 : ℝ) =
        (0 : TangentSpace I (f u c)) := by
    filter_upwards [heq.eventually_nhds] with u hu
    have hueq : (fun r ↦ f r c) =ᶠ[𝓝 u] fun _ ↦ p := hu
    rw [hueq.mfderiv_eq, mfderiv_const]
    rfl
  change covDerivAlong (I := I) g (fun u ↦ f u c)
    (fun u ↦ mfderiv 𝓘(ℝ, ℝ) I (fun r ↦ f r c) u (1 : ℝ)) 0 = 0
  calc
    _ = covDerivAlong (I := I) g (fun u ↦ f u c)
        (fun u ↦ (0 : TangentSpace I (f u c))) 0 :=
      covDerivAlong_congr_of_eventuallyEq (I := I) g (fun u ↦ f u c) hvel
    _ = 0 := covDerivAlong_zero (I := I) g (fun u ↦ f u c) 0

end DifferentialGeometry.Geometry.Riemannian.Variation
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Variation/EndpointGerms.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Variation/EndpointAccelerationGerm.lean ======
section


open Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.Variation

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem centralVariationAcceleration_eq_of_endpoint_germ
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (b : ℝ)
    {beta : ℝ → M} (heq : (fun u ↦ f u b) =ᶠ[𝓝 (0 : ℝ)] beta) :
    (centralVariationAcceleration g f b : E) =
      (covDerivAlong g beta (fun u ↦ mfderiv 𝓘(ℝ, ℝ) I beta u (1 : ℝ)) 0 : E) := by
  have hvel : ∀ᶠ u in 𝓝 (0 : ℝ),
      (mfderiv 𝓘(ℝ, ℝ) I (fun r ↦ f r b) u (1 : ℝ) : E) =
        (mfderiv 𝓘(ℝ, ℝ) I beta u (1 : ℝ) : E) := by
    filter_upwards [heq.eventually_nhds] with u hu
    have hueq : (fun r ↦ f r b) =ᶠ[𝓝 u] beta := hu
    exact congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) (u : ℝ) →L[ℝ] TangentSpace I (f u b) ↦ L (1 : ℝ))
      (hueq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I))
  exact covDerivAlong_congr_curve g
    (fun u ↦ mfderiv 𝓘(ℝ, ℝ) I (fun r ↦ f r b) u (1 : ℝ))
    (fun u ↦ mfderiv 𝓘(ℝ, ℝ) I beta u (1 : ℝ)) heq hvel

end DifferentialGeometry.Geometry.Riemannian.Variation
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Variation/EndpointAccelerationGerm.lean ======
