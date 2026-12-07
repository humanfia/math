import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.CoordinateMetric
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.CurvatureCoordinates

open Set Finset
open scoped Topology ContDiff Manifold
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In an orthonormal basis the intrinsic Ricci trace is the tensor-array contraction. -/
theorem trace_eq_arrayRicci {n : ℕ} (G : E →L[ℝ] E →L[ℝ] ℝ)
    (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (e : Module.Basis (Fin n) ℝ E)
    (he : ∀ i j, G (e i) (e j) = if i = j then 1 else 0) (i j : Fin n) :
    LinearMap.trace ℝ E ((R.flip (e i)).flip (e j)) =
      ricciArray (intrinsicArray G R e) i j := by
  rw [LinearMap.trace_eq_matrix_trace ℝ e]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, basis_repr_eq_metric G e he,
    LinearMap.flip_apply, ricciArray, intrinsicArray]

variable [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [CompactSpace M]

/-- A coordinate basis normalized to any prescribed orthonormal frame at its center. -/
noncomputable def normalizedCoordinateBasis (G : E →L[ℝ] E →L[ℝ] ℝ) (x : M)
    (V : Fin (Module.finrank ℝ E) → E)
    (hV : ∀ i j, G (V i) (V j) = if i = j then 1 else 0) :
    Module.Basis (Fin (Module.finrank ℝ E)) ℝ E :=
  (gramIdentityBasis G V hV).map
    (coordinateFrameEquiv (I := I) x x (mem_chart_source H x)).symm.toLinearEquiv

theorem normalizedCoordinateBasis_frame (G : E →L[ℝ] E →L[ℝ] ℝ) (x : M)
    (V : Fin (Module.finrank ℝ E) → E)
    (hV : ∀ i j, G (V i) (V j) = if i = j then 1 else 0)
    (i : Fin (Module.finrank ℝ E)) :
    frameMap I x x (normalizedCoordinateBasis (I := I) G x V hV i) = V i := by
  rw [← coordinateFrameEquiv_apply x x (mem_chart_source H x)]
  change coordinateFrameEquiv (I := I) x x (mem_chart_source H x)
    ((coordinateFrameEquiv (I := I) x x (mem_chart_source H x)).symm
      (gramIdentityBasis G V hV i)) = V i
  rw [ContinuousLinearEquiv.apply_symm_apply, gramIdentityBasis_apply]

/-- The transport generator has Ricci-array entries in every orthonormal tangent basis. -/
theorem timeGenerator_repr_ricci
    (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hS : UniqueDiffOn ℝ S) (hg : MetricTests g S) (hflow : RicciTests g D S)
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hR : RepresentsCurvature D S R)
    {t : ℝ} (ht : t ∈ S) (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ E)
    (he : ∀ i j, (g t).inner x (e i) (e j) = if i = j then 1 else 0) (i j : Fin n) :
    e.repr (timeGenerator g S t x (e i)) j =
      ricciArray (intrinsicArray (metricAt (g t) x) (R t x) e) i j := by
  rw [basis_repr_eq_metric (metricAt (g t) x) e he]
  change metricAt (g t) x (metricGenerator (metricAt (g t) x)
    (metricRate (fun r => metricAt (g r) x) S t) (e i)) (e j) = _
  rw [metricGenerator_pairing _ _ (metric_inner_isInvertible (g t) x),
    metricRate_eq_ricci g D S hS hg hflow R hR ht x,
    trace_eq_arrayRicci (metricAt (g t) x) (R t x) e he]

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
