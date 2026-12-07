-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/SourcePartialCoordinates.lean, DifferentialGeometry/Geometry/Connection/SourceCovariantPartial.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Submission.DG.Geometry.Metric.SourceTangentSmooth
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Submission.DG.Geometry.Connection.SourceSectionPairing
import Submission.DG.Geometry.Comparison.Variation.Coordinates.FixedChartIdentities
import Submission.DG.Geometry.Connection.LeviCivita.Christoffel.CorrectionAtBasepoint

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/SourcePartialCoordinates.lean ======
section




noncomputable section

open Set Function Bundle Manifold
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

set_option backward.isDefEq.respectTransparency false in



theorem chartCoord_source_mfderiv {U : V → M} {z : V}
    (hU : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) U z) (p : M)
    (hp : U z ∈ (chartAt E p).source) :
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearMapAt ℝ (U z)).comp
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) U z) =
      fderiv ℝ ((extChartAt 𝓘(ℝ, E) p) ∘ U) z := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hp,
    ← mfderiv_comp z (mdifferentiableAt_extChartAt hp) hU, mfderiv_eq_fderiv]
  ext v
  rfl

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/SourcePartialCoordinates.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/SourceCovariantPartial.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry Filter
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]


def sourceCovariantPartial (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : A → M) (z v w : A) : TangentSpace 𝓘(ℝ, E) (U z) :=
  sourceSectionCovariantDerivative g U (fun q => mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) U q w) z v

omit [FiniteDimensional ℝ E] in
private theorem chartCoord_self (p : M) (X : TangentSpace 𝓘(ℝ, E) p) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearMapAt ℝ p X = X :=
  (DifferentialGeometry.Geometry.Connection.trivToE_basepoint p X).trans
    (tangentSpaceModelContinuousLinearEquiv_apply p X)



theorem sourceCovariantPartial_chart
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : A → M} {s : Set A}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ U s)
    {z : A} (hz : z ∈ s) (v w : A) :
    let F := (extChartAt 𝓘(ℝ, E) (U z)) ∘ U
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (U z)).continuousLinearMapAt ℝ (U z)
        (sourceCovariantPartial g U z v w) =
      fderiv ℝ (fun q => fderiv ℝ F q w) z v +
        chartChristoffelContraction g (U z) (fderiv ℝ F z v) (fderiv ℝ F z w) (F z) := by
  let F := (extChartAt 𝓘(ℝ, E) (U z)) ∘ U
  have hUz := (hU z hz).contMDiffAt (hs.mem_nhds hz)
  have hF : ContDiffAt ℝ 2 F z :=
    ((contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (x := U z)).comp z hUz).contDiffAt.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hrepnear : (fun q =>
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (U z)).continuousLinearMapAt ℝ (U q)
        (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) U q w)) =ᶠ[𝓝 z] (fun q => fderiv ℝ F q w) := by
    filter_upwards [hs.mem_nhds hz, hUz.continuousAt
      ((chartAt E (U z)).open_source.mem_nhds (mem_chart_source E (U z)))] with q hq hchart
    exact congrArg (fun L => L w) (chartCoord_source_mfderiv
      (((hU q hq).contMDiffAt (hs.mem_nhds hq)).mdifferentiableAt (by simp)) (U z) hchart)
  let line : ℝ → A := fun t => z + t • v
  have hl0 : line 0 = z := by simp [line]
  have hl : HasDerivAt line v 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have ht : Tendsto line (𝓝 0) (𝓝 z) := by
    have h := hl.continuousAt
    change Tendsto line (𝓝 0) (𝓝 (line 0)) at h
    rwa [hl0] at h
  have hrep : chartRepAt (U ∘ line) (fun t => mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) U (line t) w) 0 =ᶠ[𝓝 0]
      (fun t => fderiv ℝ F (line t) w) := by
    filter_upwards [ht.eventually hrepnear] with t hq
    change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (U (line 0))).continuousLinearMapAt ℝ
      (U (line t)) (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) U (line t) w) = _
    rw [hl0]
    exact hq
  have hdpartial : DifferentiableAt ℝ (fun q => fderiv ℝ F q w) z :=
    ((hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have hrepderiv := (hdpartial.hasFDerivAt.comp_hasDerivAt_of_eq (x := 0) hl hl0.symm).congr_of_eventuallyEq hrep
  have hcurvederiv : HasDerivAt (chartCurve (I := 𝓘(ℝ, E)) (U z) (U ∘ line))
      (fderiv ℝ F z v) 0 :=
    (hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
      (x := 0) hl hl0.symm
  have hcov := covDerivAlong_chartCoord g (U ∘ line)
    (fun t => mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) U (line t) w) 0
  rw [chartCoord_self] at hcov ⊢
  refine hcov.trans ?_
  rw [chartCovDerivAlong_def, hrepderiv.deriv, hrep.eq_of_nhds]
  simp only [Function.comp_apply, hl0]
  rw [hcurvederiv.deriv]
  simp only [hl0, chartCurve_def, Function.comp_apply]
  rfl




theorem sourceCovariantPartial_symm
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : A → M} {s : Set A}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ U s)
    {z : A} (hz : z ∈ s) (v w : A) :
    sourceCovariantPartial g U z v w = sourceCovariantPartial g U z w v := by
  let F := (extChartAt 𝓘(ℝ, E) (U z)) ∘ U
  have hF : ContDiffAt ℝ 2 F z :=
    ((contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (x := U z)).comp z
      ((hU z hz).contMDiffAt (hs.mem_nhds hz))).contDiffAt.of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hpartial (a b : A) : fderiv ℝ (fun q => fderiv ℝ F q a) z b =
      fderiv ℝ (fderiv ℝ F) z b a := by
    rw [fderiv_clm_apply hd (differentiableAt_const a)]
    simp
  have hvw := sourceCovariantPartial_chart g hs hU hz v w
  have hwv := sourceCovariantPartial_chart g hs hU hz w v
  rw [chartCoord_self] at hvw hwv
  rw [hvw, hwv]
  change fderiv ℝ (fun q => fderiv ℝ F q w) z v + _ =
    fderiv ℝ (fun q => fderiv ℝ F q v) z w + _
  rw [hpartial, hpartial,
    (hF.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])).eq v w,
    chartChristoffelContraction_symm g (U z) (fderiv ℝ F z v) (fderiv ℝ F z w)]

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/SourceCovariantPartial.lean ======
