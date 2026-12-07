-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SurfaceShrinker.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Geometry.Metric.RicciSoliton.Defs
import Submission.DG.Geometry.Metric.Completeness
import Submission.DG.Geometry.Curvature.Metric.Defs
import Submission.DG.Geometry.Metric.RicciSoliton.SurfaceMorse
import Submission.DG.Geometry.Metric.RicciSoliton.SurfaceIsometry
import Submission.DG.Geometry.Curvature.Coordinates.RiemannTensorBridge
import Submission.DG.Geometry.Metric.ModelChange
import Submission.DG.Geometry.Metric.Convergence.Naturality.PullbackCross

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem complete_surface_shrinker_compact_constant_scalar
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    {sigma : ℝ} (hsigma : 0 < sigma) (hdim : Module.finrank ℝ E = 2)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsoliton : gradientRicciSoliton (I := I) g f sigma)
    (hnonflat : ∃ x : M, metricScalarAt (I := I) g x ≠ 0) :
    CompactSpace M ∧ ∀ x : M, metricScalarAt (I := I) g x = sigma := by
  have hcompact : CompactSpace M := by
    by_contra hnc
    let _ : NoncompactSpace M := not_compactSpace_iff.mp hnc
    let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := (toEuclidean (E := E)).trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim)).toContinuousLinearEquiv
    let J := I.transContinuousLinearEquiv L
    let Phi : M ≃ₘ⟮I, J⟯ M := ContinuousLinearEquiv.toTransContinuousLinearEquiv I M L
    let k : SmoothRiemannianMetric J M := g.transContinuousLinearEquiv L
    let u : C^∞⟮J, M; ℝ⟯ := f.comp Phi.symm.toContMDiffMap
    have hk : RiemannianMetricComplete (I := J) k :=
      RiemannianMetricComplete.pullbackCross g Phi.symm hcomplete
    have hu : gradientRicciSoliton (I := J) k u sigma :=
      gradientRicciSoliton_pullbackCross hsoliton Phi.symm
    have hdimJ : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 :=
      finrank_euclideanSpace_fin
    obtain ⟨e, b, hmetric, hp⟩ :=
      gradientRicciSoliton_exists_gaussian_isometry_of_finrank_eq_two_of_noncompact
        (I := J) hk hu hsigma hdimJ
    have hmetric' : Diffeomorph.pullbackMetricCross
        (euclideanMetric (E := EuclideanSpace ℝ (Fin 2))) (Phi.trans e) = g := by
      rw [← Diffeomorph.pullbackMetricCross_trans, hmetric]
      exact SmoothRiemannianMetric.pullback_transContinuousLinearEquiv g L
    obtain ⟨x, hx⟩ := hnonflat
    refine hx ?_
    have hcross := DifferentialGeometry.CheegerGromovCompactness.metricScalar_cross (I := I) (J := 𝓡 2)
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 2))) (Phi.trans e) x
    rw [hmetric'] at hcross
    rw [hcross]
    exact metricScalarAt_eq_zero_of_metricRm04At_eq_zero _ _
      (euclideanMetric_metricRm04At_eq_zero _)
  refine ⟨hcompact, ?_⟩
  obtain ⟨C, hnormalized⟩ :=
    gradientRicciSoliton_exists_normalized (I := I) hcomplete hsoliton hsigma
  intro x
  have hhat : metricScalarAt (I := I)
      (scaleMetric (I := I) sigma hsigma g) x = 1 :=
    normalizedGradientRicciSoliton_scalar_eq_one_of_compact_of_finrank_eq_two
      (I := I) hnormalized hdim x
  rw [metricScalarAt_scaleMetric] at hhat
  have hmul := congrArg (fun t : ℝ => sigma * t) hhat
  field_simp at hmul
  linarith

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
