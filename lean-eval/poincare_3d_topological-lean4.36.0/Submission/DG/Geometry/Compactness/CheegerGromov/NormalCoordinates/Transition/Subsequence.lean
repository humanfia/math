-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/Overlap.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/Subsequence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Basic
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Framed
import Submission.DG.Geometry.Comparison.NormalCoordinates.Smoothness
import Submission.DG.Analysis.Calculus.MapConvergence.SmoothInverseOn
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Bounds
import Submission.DG.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalCoordinates.TransitionBounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/Overlap.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle
open scoped Manifold ContDiff Bundle
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential

universe u uE uH

section Raw

variable {E : Type uE} [NormedAddCommGroup E]
variable [NormedSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

def NormalOverlapOn
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (x y : Y.M) (U : Set E) : Prop :=
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  ∀ z : E, z ∈ U →
    z ∈ (expMapDiffeo (I := I) Y.metric x).source ∧
      expMapDiffeo (I := I) Y.metric x z ∈
        (normalChartAt (I := I) Y.metric y).source

omit [NeZero (Module.finrank ℝ E)] in
theorem normalTransition_contDiffOn
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x y : Y.M) {U : Set E}
    (hUx :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      U ⊆ Metric.ball (0 : E) (expMapC2Radius (I := I) Y.metric x))
    (hmaps :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      Set.MapsTo (fun z => expMapDiffeo (I := I) Y.metric x z) U
        ((fun v : E =>
          (expMap (I := I) Y.metric y (show TangentSpace I y from v) : Y.M)) ''
            Metric.ball (0 : E) (expMapC2Radius (I := I) Y.metric y))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalTransition (I := I) Y x y) U := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  rw [← contMDiffOn_iff_contDiffOn]
  have hexp : ContMDiffOn 𝓘(ℝ, E) I ∞
      (fun z => expMapDiffeo (I := I) Y.metric x z) U :=
    (exp_map_diffeo_cont_mdiff_on_exp_ball (I := I) Y x).mono hUx
  have hchart : ContMDiffOn I 𝓘(ℝ, E) ∞ (normalChartAt (I := I) Y.metric y)
      ((fun v : E =>
        (expMap (I := I) Y.metric y (show TangentSpace I y from v) : Y.M)) ''
          Metric.ball (0 : E) (expMapC2Radius (I := I) Y.metric y)) :=
    normal_chart_at_cont_mdiff_on_infty (I := I) Y.metric y
  exact hchart.comp hexp hmaps

omit [NeZero (Module.finrank Real E)] in
theorem normalOverlap_of_map
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x y : Y.M)
    {U V : Set E}
    (hUx :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      U ⊆ Metric.ball (0 : E) (expMapC2Radius (I := I) Y.metric x))
    (hVy :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      V ⊆ Metric.ball (0 : E) (expMapC2Radius (I := I) Y.metric y))
    (hmaps :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      Set.MapsTo (fun z => expMapDiffeo (I := I) Y.metric x z) U
        ((fun v : E =>
          (expMap (I := I) Y.metric y (show TangentSpace I y from v) : Y.M)) '' V)) :
    NormalOverlapOn (I := I) Y x y U := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro z hz
  have hzx : z ∈ (expMapDiffeo (I := I) Y.metric x).source :=
    mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Y.metric x (by
      simpa only [Metric.mem_ball, dist_zero_right] using hUx hz)
  refine ⟨hzx, ?_⟩
  obtain ⟨v, hv, hvz⟩ := hmaps hz
  change (expMap (I := I) Y.metric y (show TangentSpace I y from v) : Y.M) =
    expMapDiffeo (I := I) Y.metric x z at hvz
  have hvy : v ∈ (expMapDiffeo (I := I) Y.metric y).source :=
    mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Y.metric y (by
      simpa only [Metric.mem_ball, dist_zero_right] using hVy hv)
  rw [normalChartAt_source_eq]
  rw [← hvz, ← expMapDiffeo_apply_eq (I := I) Y.metric y hvy]
  exact (expMapDiffeo (I := I) Y.metric y).map_source hvy

omit [NeZero (Module.finrank Real E)] in
theorem normalTransition_mapsTo
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x y : Y.M)
    {U V : Set E}
    (hVy :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      V ⊆ Metric.ball (0 : E) (expMapC2Radius (I := I) Y.metric y))
    (hmaps :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      Set.MapsTo (fun z => expMapDiffeo (I := I) Y.metric x z) U
        ((fun v : E =>
          (expMap (I := I) Y.metric y (show TangentSpace I y from v) : Y.M)) '' V)) :
    Set.MapsTo (normalTransition (I := I) Y x y) U V := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro z hz
  obtain ⟨v, hv, hvz⟩ := hmaps hz
  change (expMap (I := I) Y.metric y (show TangentSpace I y from v) : Y.M) =
    expMapDiffeo (I := I) Y.metric x z at hvz
  have hvy : v ∈ (normalChartAt (I := I) Y.metric y).target :=
    ball_subset_normalChartAt_target (I := I) Y.metric y (by
      simpa only [Metric.mem_ball, dist_zero_right] using hVy hv)
  change normalChartAt (I := I) Y.metric y
      (expMapDiffeo (I := I) Y.metric x z) ∈ V
  rw [← hvz, ← normalChartAt_symm_apply (I := I) Y.metric y hvy]
  rw [normalChartAt_right_inv (I := I) Y.metric y hvy]
  exact hv

omit [NeZero (Module.finrank Real E)] in
theorem NormalOverlapOn.decode
    {Y : PointedRiemannianManifold.{u, uE, uH} (I := I)} {x y : Y.M}
    {U : Set E} (h : NormalOverlapOn (I := I) Y x y U)
    {z : E} (hz : z ∈ U) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    (normalChartAt (I := I) Y.metric y).symm
        (normalTransition (I := I) Y x y z) =
      (normalChartAt (I := I) Y.metric x).symm z := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  obtain ⟨_hzx, hzy⟩ := h z hz
  change (normalChartAt (I := I) Y.metric x).symm z ∈
    (normalChartAt (I := I) Y.metric y).source at hzy
  change (normalChartAt (I := I) Y.metric y).symm
      (normalChartAt (I := I) Y.metric y
        ((normalChartAt (I := I) Y.metric x).symm z)) =
    (normalChartAt (I := I) Y.metric x).symm z
  exact normalChartAt_left_inv (I := I) Y.metric y hzy

omit [NeZero (Module.finrank Real E)] in
theorem NormalOverlapOn.cancel
    {Y : PointedRiemannianManifold.{u, uE, uH} (I := I)} {x y : Y.M}
    {U : Set E} (h : NormalOverlapOn (I := I) Y x y U)
    {z : E} (hz : z ∈ U) :
    normalTransition (I := I) Y y x
        (normalTransition (I := I) Y x y z) = z := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  obtain ⟨hzx, hzy⟩ := h z hz
  change (normalChartAt (I := I) Y.metric x).symm z ∈
    (normalChartAt (I := I) Y.metric y).source at hzy
  have hzt : z ∈ (normalChartAt (I := I) Y.metric x).target := by
    rwa [normalChartAt_target_eq]
  change normalChartAt (I := I) Y.metric x
      ((normalChartAt (I := I) Y.metric y).symm
        (normalChartAt (I := I) Y.metric y
          ((normalChartAt (I := I) Y.metric x).symm z))) = z
  rw [normalChartAt_left_inv (I := I) Y.metric y hzy]
  exact normalChartAt_right_inv (I := I) Y.metric x hzt

end Raw

section Framed

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

def FramedNormalOverlapOn
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (x y : Y.M) (U : Set E) : Prop :=
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  ∀ z : E, z ∈ U →
    z ∈ (framedExpDiffeo (I := I) Y.metric x).source ∧
      framedExpDiffeo (I := I) Y.metric x z ∈
        (framedChartAt (I := I) Y.metric y).source

private theorem mem_framed_source
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (x : Y.M) {z : E}
    (hz :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      z ∈ Metric.ball (0 : E) (metricCoerciveExpRadius (I := I) Y.metric x)) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    z ∈ (framedExpDiffeo (I := I) Y.metric x).source := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [framedExp_source]
  apply mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Y.metric x
  apply norm_lt_expMapC2Radius_of_sqrt_inner_lt (I := I) Y.metric x
  calc
    Real.sqrt
        (Y.metric.inner x
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (normalFrame (I := I) Y.metric x z))
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (normalFrame (I := I) Y.metric x z))) =
      Real.sqrt
        (Y.metric.inner x (normalFrame (I := I) Y.metric x z)
          (normalFrame (I := I) Y.metric x z)) := by
            rfl
    _ = ‖z‖ := normalFrame_sqrt (I := I) Y.metric x z
    _ < metricCoerciveExpRadius (I := I) Y.metric x := hz

theorem framedOverlap_of_map
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (x y : Y.M) {U V : Set E}
    (hUx :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      U ⊆ Metric.ball (0 : E) (metricCoerciveExpRadius (I := I) Y.metric x))
    (hVy :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      V ⊆ Metric.ball (0 : E) (metricCoerciveExpRadius (I := I) Y.metric y))
    (hmaps :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      Set.MapsTo (fun z => framedExpDiffeo (I := I) Y.metric x z) U
        (framedExpMap (I := I) Y.metric y '' V)) :
    FramedNormalOverlapOn (I := I) Y x y U := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro z hz
  have hzx : z ∈ (framedExpDiffeo (I := I) Y.metric x).source :=
    mem_framed_source (I := I) Y x (hUx hz)
  refine ⟨hzx, ?_⟩
  obtain ⟨v, hv, hvz⟩ := hmaps hz
  have hvy : v ∈ (framedExpDiffeo (I := I) Y.metric y).source :=
    mem_framed_source (I := I) Y y (hVy hv)
  have heq : framedExpDiffeo (I := I) Y.metric y v =
      framedExpDiffeo (I := I) Y.metric x z :=
    (framedExp_eq_expMap (I := I) Y.metric y hvy).trans hvz
  rw [← heq]
  exact (framedExpDiffeo (I := I) Y.metric y).map_source hvy

theorem framedTransition_mapsTo
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (x y : Y.M) {U V : Set E}
    (hVy :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      V ⊆ Metric.ball (0 : E) (metricCoerciveExpRadius (I := I) Y.metric y))
    (hmaps :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      Set.MapsTo (fun z => framedExpDiffeo (I := I) Y.metric x z) U
        (framedExpMap (I := I) Y.metric y '' V)) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    Set.MapsTo (framedTransition (I := I) Y.metric x y) U V := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro z hz
  obtain ⟨v, hv, hvz⟩ := hmaps hz
  have hvy : v ∈ (framedExpDiffeo (I := I) Y.metric y).source :=
    mem_framed_source (I := I) Y y (hVy hv)
  have hvTarget : v ∈ (framedChartAt (I := I) Y.metric y).target := by
    change v ∈ (framedExpDiffeo (I := I) Y.metric y).source
    exact hvy
  have heq : framedExpDiffeo (I := I) Y.metric y v =
      framedExpDiffeo (I := I) Y.metric x z :=
    (framedExp_eq_expMap (I := I) Y.metric y hvy).trans hvz
  rw [framedTrans_apply]
  rw [← heq]
  change framedChartAt (I := I) Y.metric y
      ((framedChartAt (I := I) Y.metric y).symm v) ∈ V
  exact (framedChartAt (I := I) Y.metric y).right_inv hvTarget |>.symm ▸ hv

omit [NeZero (Module.finrank Real E)] in
theorem FramedNormalOverlapOn.decode
    {Y : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {x y : Y.M} {U : Set E}
    (h : FramedNormalOverlapOn (I := I) Y x y U)
    {z : E} (hz : z ∈ U) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    (framedChartAt (I := I) Y.metric y).symm
        (framedTransition (I := I) Y.metric x y z) =
      (framedChartAt (I := I) Y.metric x).symm z := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  obtain ⟨_hzx, hzy⟩ := h z hz
  change (framedChartAt (I := I) Y.metric y).symm
      (framedChartAt (I := I) Y.metric y
        ((framedChartAt (I := I) Y.metric x).symm z)) =
    (framedChartAt (I := I) Y.metric x).symm z
  exact (framedChartAt (I := I) Y.metric y).left_inv hzy

omit [NeZero (Module.finrank Real E)] in
theorem FramedNormalOverlapOn.cancel
    {Y : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {x y : Y.M} {U : Set E}
    (h : FramedNormalOverlapOn (I := I) Y x y U)
    {z : E} (hz : z ∈ U) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    framedTransition (I := I) Y.metric y x
        (framedTransition (I := I) Y.metric x y z) = z := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  obtain ⟨hzx, hzy⟩ := h z hz
  have hzt : z ∈ (framedChartAt (I := I) Y.metric x).target := by
    change z ∈ (framedExpDiffeo (I := I) Y.metric x).source
    exact hzx
  rw [framedTrans_apply]
  change framedChartAt (I := I) Y.metric x
      ((framedChartAt (I := I) Y.metric y).symm
        (framedTransition (I := I) Y.metric x y z)) = z
  rw [h.decode hz]
  have hxInv := (framedChartAt (I := I) Y.metric x).right_inv hzt
  exact hxInv

end Framed

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/Overlap.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/Subsequence.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Filter Topology

section HCGNormalTransition

open Bundle
open scoped Manifold ContDiff Bundle
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential

universe u uE uH

section NormalTransitionCompactness

variable {E : Type uE} [NormedAddCommGroup E]
variable [NormedSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_normal_transition_subsequence
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (metricInput : NormalCoordMetricBounds (I := I) X)
    (x y : ∀ k : ℕ, (X.obj k).M)
    {U V Ua Va : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (hUa : IsOpen Ua) (hVa : IsOpen Va)
    (hUanorm : ∃ Z : Real, ∀ z ∈ Ua, ‖z‖ ≤ Z)
    (hVanorm : ∃ Z : Real, ∀ z ∈ Va, ‖z‖ ≤ Z)
    (hUmetric : ∀ k, U ⊆ Metric.ball (0 : E) (metricInput.radius k (x k)))
    (hVmetric : ∀ k, V ⊆ Metric.ball (0 : E) (metricInput.radius k (y k)))
    (hUametric : ∀ k, Ua ⊆ Metric.ball (0 : E) (metricInput.radius k (x k)))
    (hVametric : ∀ k, Va ⊆ Metric.ball (0 : E) (metricInput.radius k (y k)))
    (hUexp : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) :=
        (X.obj k).t2TangentBundle
      U ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric (x k)))
    (hVexp : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) :=
        (X.obj k).t2TangentBundle
      V ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric (y k)))
    (hUaexp : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) :=
        (X.obj k).t2TangentBundle
      Ua ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric (x k)))
    (hVaexp : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) :=
        (X.obj k).t2TangentBundle
      Va ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric (y k)))
    (hJ : ∀ k, ContDiffOn Real (⊤ : ℕ∞)
      (normalTransition (I := I) (X.obj k) (x k) (y k)) U)
    (hJbar : ∀ k, ContDiffOn Real (⊤ : ℕ∞)
      (normalTransition (I := I) (X.obj k) (y k) (x k)) V)
    (hovlJ : ∀ k, NormalOverlapOn (I := I) (X.obj k) (x k) (y k) U)
    (hovlJbar : ∀ k, NormalOverlapOn (I := I) (X.obj k) (y k) (x k) V)
    (hmapJ : ∀ k, Set.MapsTo
      (normalTransition (I := I) (X.obj k) (x k) (y k)) U Va)
    (hmapJbar : ∀ k, Set.MapsTo
      (normalTransition (I := I) (X.obj k) (y k) (x k)) V Ua)
    (hLeft : ∀ k, ∀ z ∈ U,
      normalTransition (I := I) (X.obj k) (y k) (x k)
        (normalTransition (I := I) (X.obj k) (x k) (y k) z) = z)
    (hRight : ∀ k, ∀ w ∈ V,
      normalTransition (I := I) (X.obj k) (x k) (y k)
        (normalTransition (I := I) (X.obj k) (y k) (x k) w) = w) :
    ∃ (φ : ℕ → ℕ) (Jinf : E → E) (Jbarinf : E → E),
      StrictMono φ ∧ ContDiffOn ℝ (⊤ : ℕ∞) Jinf U ∧
        ContDiffOn ℝ (⊤ : ℕ∞) Jbarinf V ∧
        MapCInfConvergenceOnCompacts U
          (fun k => normalTransition (I := I) (X.obj (φ k))
            (x (φ k)) (y (φ k))) Jinf ∧
        MapCInfConvergenceOnCompacts V
          (fun k => normalTransition (I := I) (X.obj (φ k))
            (y (φ k)) (x (φ k))) Jbarinf ∧
        (∀ z ∈ U, Jinf z ∈ V → Jbarinf (Jinf z) = z) ∧
        (∀ w ∈ V, Jbarinf w ∈ U → Jinf (Jbarinf w) = w) := by
  apply exists_smooth_inverse_limit_subsequence_on hU hV
    (fun k => normalTransition (I := I) (X.obj k) (x k) (y k))
    (fun k => normalTransition (I := I) (X.obj k) (y k) (x k))
    hJ hJbar
  · exact MetricIsometry.normal_bounds_on (I := I) X metricInput x y U Va hU hVa
      hVanorm hUmetric hVametric hUexp hVaexp hJ hovlJ hmapJ
  · exact MetricIsometry.normal_bounds_on (I := I) X metricInput y x V Ua hV hUa
      hUanorm hVmetric hUametric hVexp hUaexp hJbar hovlJbar hmapJbar
  · exact hLeft
  · exact hRight

end NormalTransitionCompactness

end HCGNormalTransition

end CheegerGromovCompactness
end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Transition/Subsequence.lean ======
