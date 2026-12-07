-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Exponential/NormalBall/Geodesic.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Phase/GeodesicRealization.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Phase/SymmetricFlow.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Phase/Smallness.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Phase/EndpointInverse.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/LocalGeometry.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Phase/Endpoint.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Exponential.NormalBall.Metric
import Submission.DG.Geometry.Geodesic.Naturality.OpenSubtype
import Submission.DG.Geometry.Geodesic.Naturality.PullbackCross
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Bounds
import Submission.DG.Analysis.Calculus.Derivative.Right
import Submission.DG.Geometry.Connection.LeviCivita.Christoffel.CorrectionContraction
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.Flow
import Submission.DG.Analysis.ODE.Flow.GlobalSliceSmoothness
import Submission.DG.Analysis.ODE.PhaseFlow.EndpointInverse
import Submission.DG.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalCoordinates.RadiusProfile
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.ChartFamily
import Submission.DG.Geometry.Exponential.Variation.Smoothness
import Submission.DG.Geometry.Exponential.Intrinsic.Geodesic.Basic
import Submission.DG.Geometry.Exponential.DiagonalExponential.LocalInverse
import Submission.DG.Geometry.Exponential.MinimizingGeodesic
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Metric.Instances

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Exponential/NormalBall/Geodesic.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

open Bundle Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace NormalCoordinates

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable [T2Space (TangentBundle I M)]

namespace NormalBallChart

def inner {p : M} (c : NormalBallChart (I := I) p) : Opens E :=
  ⟨Metric.ball (0 : E) (c.radius / 4), Metric.isOpen_ball⟩

def innerImage {p : M} (c : NormalBallChart (I := I) p) : Opens M :=
  ⟨c.restrictBall '' (c.inner : Set E), image_opens_isOpen c.restrictBall
    (by
      convert! c.inner_subset using 1)⟩

noncomputable def innerDiffeo {p : M}
    (c : NormalBallChart (I := I) p) :
    Diffeomorph (modelWithCornersSelf Real E) I c.inner c.innerImage ∞ := by
  have hsub : (c.inner : Set E) ⊆ c.restrictBall.source := by
    convert! c.inner_subset using 1
  let V : Opens M :=
    ⟨c.restrictBall '' (c.inner : Set E), image_opens_isOpen c.restrictBall hsub⟩
  have hV : V = c.innerImage := by
    apply Opens.ext
    rfl
  rw [← hV]
  exact PartialDiffeomorph.toOpensDiffeo c.restrictBall hsub

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
private theorem innerSigma {p : M}
    (c : NormalBallChart (I := I) p) :
    SigmaCompactSpace c.inner := by
  let : LocallyCompactSpace c.inner := c.inner.2.locallyCompactSpace
  infer_instance

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
private theorem innerImageSigma {p : M}
    (c : NormalBallChart (I := I) p) :
    SigmaCompactSpace c.innerImage := by
  let : SigmaCompactSpace c.inner := c.innerSigma
  apply isSigmaCompact_univ_iff.mp
  have hrange : Set.range (c.innerDiffeo : c.inner → c.innerImage) = Set.univ :=
    Set.range_eq_univ.mpr c.innerDiffeo.surjective
  rw [← hrange]
  exact isSigmaCompact_range c.innerDiffeo.continuous

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
private theorem innerDiffeo_apply {p : M}
    (c : NormalBallChart (I := I) p) (z : c.inner) :
    ((c.innerDiffeo z : c.innerImage) : M) = c.hom (z : E) := by
  change c.restrictBall (z : E) = c.hom (z : E)
  exact c.restrict_ball_apply (z : E)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
private theorem innerDiffeo_mfd {p : M}
    (c : NormalBallChart (I := I) p) (z : c.inner) (v : E) :
    mfderiv (modelWithCornersSelf Real E) I
        (c.innerDiffeo : c.inner → c.innerImage) z v =
      mfderiv (modelWithCornersSelf Real E) I
        (fun u : E => c.hom u) (z : E) v := by
  have h := PartialDiffeomorph.mfderiv_toOpensDiffeo c.restrictBall
    (by
      convert! c.inner_subset using 1) z v
  convert! h using 1

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private theorem metric_ext
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold (modelWithCornersSelf Real E) ∞ N]
    {g g' : SmoothRiemannianMetric (modelWithCornersSelf Real E) N}
    (h : ∀ (z : N) (v w : TangentSpace (modelWithCornersSelf Real E) z),
      g.inner z v w = g'.inner z v w) :
    g = g' := by
  obtain ⟨i₁, s₁, p₁, b₁, c₁⟩ := g
  obtain ⟨i₂, s₂, p₂, b₂, c₂⟩ := g'
  have hi : i₁ = i₂ :=
    funext fun z => ContinuousLinearMap.ext fun v =>
      ContinuousLinearMap.ext fun w => h z v w
  subst hi
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
theorem totalMetric_inner_eq
    (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p) :
    letI : SigmaCompactSpace c.inner := c.innerSigma
    letI : SigmaCompactSpace c.innerImage := c.innerImageSigma
    (c.totalMetric g).restrictOpen
        (I := modelWithCornersSelf Real E) c.inner =
      Diffeomorph.pullbackMetricCross
        (g.restrictOpen (I := I) c.innerImage) c.innerDiffeo := by
  let : SigmaCompactSpace c.inner := c.innerSigma
  let : SigmaCompactSpace c.innerImage := c.innerImageSigma
  apply metric_ext
  intro z v w
  let vE := tangentSpaceModelContinuousLinearEquiv
    (I := modelWithCornersSelf Real E) z v
  let wE := tangentSpaceModelContinuousLinearEquiv
    (I := modelWithCornersSelf Real E) z w
  have hv : (tangentSpaceModelContinuousLinearEquiv
      (I := modelWithCornersSelf Real E) z).symm vE = v := by
    exact ContinuousLinearEquiv.symm_apply_apply _ v
  have hw : (tangentSpaceModelContinuousLinearEquiv
      (I := modelWithCornersSelf Real E) z).symm wE = w := by
    exact ContinuousLinearEquiv.symm_apply_apply _ w
  rw [← hv, ← hw]
  have hleft :
      ((c.totalMetric g).restrictOpen
        (I := modelWithCornersSelf Real E) c.inner).inner z
          ((tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) z).symm vE)
          ((tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) z).symm wE) =
        c.metric g (z : E) vE wE := by
    rw [SmoothRiemannianMetric.restrictOpen_inner]
    simpa only [tangentSpaceModelContinuousLinearEquiv_symm_apply] using
      c.totalMetric_inner g (z : E) z.2 vE wE
  have hright :
      (Diffeomorph.pullbackMetricCross
        (g.restrictOpen (I := I) c.innerImage) c.innerDiffeo).inner z
          ((tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) z).symm vE)
          ((tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) z).symm wE) =
        c.metric g (z : E) vE wE := by
    rw [Diffeomorph.pullbackMetricCross_inner,
      SmoothRiemannianMetric.restrictOpen_inner, innerDiffeo_apply]
    rw [show mfderiv (modelWithCornersSelf Real E) I
        (c.innerDiffeo : c.inner → c.innerImage) z
          ((tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) z).symm vE) =
        mfderiv (modelWithCornersSelf Real E) I
          (fun u : E => c.hom u) (z : E) vE by
      simpa only [tangentSpaceModelContinuousLinearEquiv_symm_apply] using
        c.innerDiffeo_mfd z vE]
    rw [show mfderiv (modelWithCornersSelf Real E) I
        (c.innerDiffeo : c.inner → c.innerImage) z
          ((tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) z).symm wE) =
        mfderiv (modelWithCornersSelf Real E) I
          (fun u : E => c.hom u) (z : E) wE by
      simpa only [tangentSpaceModelContinuousLinearEquiv_symm_apply] using
        c.innerDiffeo_mfd z wE]
    exact c.metric_apply g (z : E) vE wE
  exact hleft.trans hright.symm

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
theorem cov_map_germ
    (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p)
    (V : ContMDiffSection (modelWithCornersSelf Real E) E
      (∞ : WithTop ℕ∞)
      (TangentSpace (modelWithCornersSelf Real E) : E → Type _))
    (Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (z : c.inner) (v : E)
    (hEq :
      (fun u : E => Z (c.hom u)) =ᶠ[nhds (z : E)]
        (fun u : E =>
          mfderiv (modelWithCornersSelf Real E) I c.hom u (V u))) :
    mfderiv (modelWithCornersSelf Real E) I c.hom (z : E)
        (((DifferentialGeometry.Geometry.Curvature.metricCov
          (I := modelWithCornersSelf Real E) (M := E)
          (c.totalMetric g)).toFun (fun u : E => V u) (z : E)) v) =
      ((DifferentialGeometry.Geometry.Curvature.metricCov (I := I) (M := M) g).toFun
        (fun y : M => Z y) (c.hom (z : E)))
        (mfderiv (modelWithCornersSelf Real E) I c.hom (z : E) v) := by
  classical
  let : SigmaCompactSpace c.inner := c.innerSigma
  let : SigmaCompactSpace c.innerImage := c.innerImageSigma
  let U := c.inner
  let W := c.innerImage
  let Phi := c.innerDiffeo
  let VU := DifferentialGeometry.Geometry.Curvature.restrictOpenTangentSection
    (I := modelWithCornersSelf Real E) U V
  let PW := DifferentialGeometry.Geometry.Curvature.pushFwdSectionCross
    (I := modelWithCornersSelf Real E) (J := I) Phi VU
  have hback :
      Filter.Tendsto (fun a : W => ((Phi.symm a : U) : E))
        (nhds (Phi z)) (nhds (z : E)) := by
    have hc : ContinuousAt (fun a : W => ((Phi.symm a : U) : E))
        (Phi z) :=
      (continuous_subtype_val.comp Phi.symm.continuous).continuousAt
    have hz : ((Phi.symm (Phi z) : U) : E) = (z : E) := by
      simpa only using congrArg Subtype.val (Phi.symm_apply_apply z)
    rw [← hz]
    exact hc
  have hEqOpen :
      (fun y : W =>
        Geometry.Curvature.restrictOpenTangentSection (I := I) W Z y) =ᶠ[
          nhds (Phi z)]
        (fun y : W => PW y) := by
    filter_upwards [hback.eventually hEq] with a ha
    let u : U := Phi.symm a
    have hau : Phi u = a := Phi.apply_symm_apply a
    rw [← hau]
    simp only [PW, VU,
      Geometry.Curvature.restrictOpenTangentSection_apply,
      Geometry.Curvature.pushFwdSectionCross_apply_at_image]
    rw [c.innerDiffeo_apply u, c.innerDiffeo_mfd u (V (u : E))]
    exact ha
  have hres := Geometry.Curvature.metricCov_restrictOpen_globalSection
    (I := modelWithCornersSelf Real E) (c.totalMetric g) U V z v
  rw [c.totalMetric_inner_eq g] at hres
  have hpull := Geometry.Curvature.metricCov_pullbackCross
    (I := modelWithCornersSelf Real E) (J := I)
    (g.restrictOpen (I := I) W) Phi VU z v
  have hfield :
      (Geometry.Curvature.metricCov (I := I) (M := W)
        (g.restrictOpen (I := I) W)).toFun
          (Geometry.Curvature.restrictOpenTangentField (I := I) W
            (fun y : M => Z y)) (Phi z) =
        (Geometry.Curvature.metricCov (I := I) (M := W)
          (g.restrictOpen (I := I) W)).toFun
            (fun y : W => PW y) (Phi z) := by
    apply Geometry.Curvature.metricCov_congr_nhds
      (I := I) (M := W) (g.restrictOpen (I := I) W)
      (Geometry.Curvature.mdiffAt_restrictOpen_section (I := I) W Z (Phi z))
      (PW.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    convert! hEqOpen using 1
  have htgt := Geometry.Curvature.metricCov_restrictOpen_globalSection
    (I := I) g W Z (Phi z)
      (mfderiv (modelWithCornersSelf Real E) I (Phi : U → W) z v)
  have htoAmbient :
      ((Geometry.Curvature.metricCov (I := I) (M := W)
          (g.restrictOpen (I := I) W)).toFun
        (fun y : W => PW y) (Phi z))
        (mfderiv (modelWithCornersSelf Real E) I (Phi : U → W) z v) =
      ((Geometry.Curvature.metricCov (I := I) (M := M) g).toFun
        (fun y : M => Z y) (Phi z : M))
        (mfderiv (modelWithCornersSelf Real E) I (Phi : U → W) z v) := by
    rw [← hfield]
    exact htgt
  have hpbAmbient := htoAmbient
  rw [← hpull] at hpbAmbient
  have hleft := c.innerDiffeo_mfd z
    (((Geometry.Curvature.metricCov
      (I := modelWithCornersSelf Real E) (M := E)
      (c.totalMetric g)).toFun (fun u : E => V u) (z : E)) v)
  have hdir := c.innerDiffeo_mfd z v
  have hbase := c.innerDiffeo_apply z
  rw [← hleft, ← hres, ← hdir, ← hbase]
  exact hpbAmbient

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
theorem geo_map (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p)
    (gamma : Real → E) (s : Set Real) (hs : IsOpen s)
    (hmem : ∀ t ∈ s, gamma t ∈ (c.inner : Set E))
    (hgamma : ContMDiffOn (modelWithCornersSelf Real Real)
      (modelWithCornersSelf Real E) ∞ gamma s)
    (hgeo : Geodesic.IsGeodesicOn (I := modelWithCornersSelf Real E)
      (c.totalMetric g) gamma s) :
    Geodesic.IsGeodesicOn (I := I) g (fun t ↦ c.hom (gamma t)) s := by
  classical
  let : SigmaCompactSpace c.inner := c.innerSigma
  let : SigmaCompactSpace c.innerImage := c.innerImageSigma
  let z0 : c.inner := ⟨0, by
    change (0 : E) ∈ Metric.ball (0 : E) (c.radius / 4)
    rw [Metric.mem_ball, dist_self]
    exact div_pos c.radius_pos (by norm_num)⟩
  let gammaQ : Real → c.inner := fun t ↦
    if ht : t ∈ s then ⟨gamma t, hmem t ht⟩ else z0
  have hval : ∀ t ∈ s, (gammaQ t : E) = gamma t := by
    intro t ht
    simp only [gammaQ, dite_eq_left ht]
  have hbaseSmooth : ContMDiffOn (modelWithCornersSelf Real Real)
      (modelWithCornersSelf Real E) ∞ (fun t ↦ (gammaQ t : E)) s :=
    hgamma.congr hval
  have hqSmooth : ContMDiffOn (modelWithCornersSelf Real Real)
      (modelWithCornersSelf Real E) ∞ gammaQ s := by
    intro t ht
    exact (codRestr_contMDiffAt
      (I := modelWithCornersSelf Real Real)
      (J := modelWithCornersSelf Real E)
      (V := c.inner) (f := fun r ↦ (gammaQ r : E))
      (fun r ↦ (gammaQ r).2)
      ((hbaseSmooth t ht).contMDiffAt (hs.mem_nhds ht))).contMDiffWithinAt
  have hqGeoAmbient : Geodesic.IsGeodesicOn
      (I := modelWithCornersSelf Real E) (c.totalMetric g)
      (fun t ↦ (gammaQ t : E)) s := by
    intro t ht
    have hev : (fun r ↦ (gammaQ r : E)) =ᶠ[nhds t] gamma :=
      Set.EqOn.eventuallyEq_of_mem hval (hs.mem_nhds ht)
    exact Geodesic.HasGeodesicEquationAt.congr_of_eventuallyEq_at
      (hval t ht) hev (hgeo t ht)
  have hqGeoRestr : Geodesic.IsGeodesicOn
      (I := modelWithCornersSelf Real E)
      ((c.totalMetric g).restrictOpen
        (I := modelWithCornersSelf Real E) c.inner) gammaQ s :=
    (Geodesic.geodesicOn_open_iff
      (I := modelWithCornersSelf Real E) (c.totalMetric g)
      c.inner gammaQ s).2 hqGeoAmbient
  rw [c.totalMetric_inner_eq g] at hqGeoRestr
  have hmapRestr := Geodesic.geodesicOn_mapLocal
    (I := modelWithCornersSelf Real E) (J := I)
    (g.restrictOpen (I := I) c.innerImage)
    c.innerDiffeo gammaQ s hs hqSmooth hqGeoRestr
  have hmapAmbient : Geodesic.IsGeodesicOn (I := I) g
      (fun t ↦ ((c.innerDiffeo (gammaQ t) : c.innerImage) : M)) s :=
    (Geodesic.geodesicOn_open_iff (I := I) g c.innerImage
      (fun t ↦ c.innerDiffeo (gammaQ t)) s).1 hmapRestr
  intro t ht
  have hev : (fun r ↦ c.hom (gamma r)) =ᶠ[nhds t]
      (fun r ↦ ((c.innerDiffeo (gammaQ r) : c.innerImage) : M)) := by
    filter_upwards [hs.mem_nhds ht] with r hr
    rw [← hval r hr]
    exact (c.innerDiffeo_apply (gammaQ r)).symm
  exact Geodesic.HasGeodesicEquationAt.congr_of_eventuallyEq_at
    hev.self_of_nhds hev (hmapAmbient t ht)

end NormalBallChart
end NormalCoordinates
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/NormalBall/Geodesic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Phase/GeodesicRealization.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

variable {E : Type uE} [NormedAddCommGroup E]
variable {H : Type uH} [TopologicalSpace H]

section RawPhaseRealization

variable [NormedSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] in
theorem normalPhaseVF_eq
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (x : Y.M) (a : E) (z : E × E) :
    Geodesic.chartPhaseVF (I := 𝓘(Real, E))
        (normalTotal (I := I) Y x) a z =
      PhaseFlow.phaseField (normalAccel (I := I) Y x) z := by
  unfold Geodesic.chartPhaseVF PhaseFlow.phaseField normalAccel
  have h := DifferentialGeometry.Geometry.Connection.const_cov_eq_contr
    (g := normalTotal (I := I) Y x) (a := a)
    (z := z.1) (v := z.2) (w := z.2)
  have hc :
      tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z.1
          ((DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric
            (I := 𝓘(Real, E)) (normalTotal (I := I) Y x)
            (constantModelVectorField z.2) z.1)
            ((tangentSpaceModelContinuousLinearEquiv
              (I := 𝓘(Real, E)) z.1).symm z.2)) =
        Geodesic.chartChristoffelContraction
          (normalTotal (I := I) Y x) a z.2 z.2 z.1 := by
    rw [show constantModelVectorField z.2 =
      (fun p : E => (tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(Real, E)) p).symm z.2) from rfl]
    exact h
  rw [hc]

omit [NeZero (Module.finrank ℝ E)] in
theorem normalPhase_contDiff
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    ContDiff Real ∞
      (PhaseFlow.phaseField (normalAccel (I := I) Y x) : E × E → E × E) := by
  have h := Geodesic.chartPhaseVF_contDiffOn (I := 𝓘(Real, E))
    (normalTotal (I := I) Y x) (0 : E)
  have heq := h.congr
    (fun z _ ↦ (normalPhaseVF_eq (I := I) Y x (0 : E) z).symm)
  have heq' : ContDiffOn Real ∞
      (PhaseFlow.phaseField (normalAccel (I := I) Y x) : E × E → E × E)
      Set.univ := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_target,
      interior_univ, Set.univ_prod_univ] using heq
  exact contDiffOn_univ.mp heq'

omit [NeZero (Module.finrank ℝ E)] in
theorem normalGeoOn_of_phase
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (x : Y.M) {Z : Real → E × E} {s : Set Real} (hs : IsOpen s)
    (hZ : ∀ t ∈ s, HasDerivAt Z
      (PhaseFlow.phaseField (normalAccel (I := I) Y x) (Z t)) t) :
    Geodesic.IsGeodesicOn (I := 𝓘(Real, E))
      (normalTotal (I := I) Y x) (fun t ↦ (Z t).1) s := by
  intro t ht
  let gamma : Real → E := fun r ↦ (Z r).1
  let velocity : Real → E := fun r ↦ (Z r).2
  have hgamma : ∀ r ∈ s, HasDerivAt gamma (velocity r) r := by
    intro r hr
    have hfst := ((hZ r hr).hasFDerivAt.fst).hasDerivAt
    simpa only [gamma, velocity, PhaseFlow.phaseField,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hfst
  have hvel : ∀ r ∈ s, HasDerivAt velocity
      (normalAccel (I := I) Y x (Z r)) r := by
    intro r hr
    have hsnd := ((hZ r hr).hasFDerivAt.snd).hasDerivAt
    simpa only [velocity, PhaseFlow.phaseField, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply,
      one_smul] using hsnd
  have hchart : Geodesic.chartLocalCurve (I := 𝓘(Real, E)) gamma t = gamma := by
    funext r
    simp only [Geodesic.chartLocalCurve_def, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq]
  have hderiv : (fun r ↦ deriv gamma r) =ᶠ[nhds t] velocity := by
    filter_upwards [hs.mem_nhds ht] with r hr
    exact (hgamma r hr).deriv
  have hacc : HasDerivAt (fun r ↦ deriv gamma r)
      (normalAccel (I := I) Y x (Z t)) t :=
    (hvel t ht).congr_of_eventuallyEq hderiv
  refine ⟨velocity t, normalAccel (I := I) Y x (Z t), ?_, ?_, ?_, ?_⟩
  · change HasDerivAt gamma (velocity t) t
    exact hgamma t ht
  · filter_upwards [hs.mem_nhds ht] with r hr
    rw [hchart]
    exact (hgamma r hr).differentiableAt.hasDerivAt
  · change HasDerivAt (fun r ↦ deriv gamma r)
      (normalAccel (I := I) Y x (Z t)) t
    exact hacc
  · have hfield := congrArg Prod.snd
      (normalPhaseVF_eq (I := I) Y x (gamma t) (Z t))
    have hneg : -Geodesic.chartChristoffelContraction (I := 𝓘(Real, E))
        (normalTotal (I := I) Y x) (gamma t) (velocity t) (velocity t) (gamma t) =
          normalAccel (I := I) Y x (Z t) := by
      simpa only [Geodesic.chartPhaseVF, PhaseFlow.phaseField, gamma, velocity] using hfield
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    rw [← hneg]
    abel

omit [NeZero (Module.finrank ℝ E)] in
theorem normalGeoOn_of_right
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (x : Y.M) {Z : Real → E × E} {a b : Real} (hab : a < b)
    (hZcont : ContinuousOn Z (Set.Icc a b))
    (hfield : ContinuousOn
      (fun t ↦ PhaseFlow.phaseField (normalAccel (I := I) Y x) (Z t))
      (Set.Icc a b))
    (hZright : ∀ t ∈ Set.Ico a b, HasDerivWithinAt Z
      (PhaseFlow.phaseField (normalAccel (I := I) Y x) (Z t))
      (Set.Ici t) t) :
    Geodesic.IsGeodesicOn (I := 𝓘(Real, E))
      (normalTotal (I := I) Y x) (fun t ↦ (Z t).1) (Set.Ioo a b) := by
  apply normalGeoOn_of_phase (I := I) Y x isOpen_Ioo
  intro t ht
  exact hasDerivAt_of_right hab hZcont hfield hZright ht

omit [NeZero (Module.finrank ℝ E)] in
theorem normalFlow_contDiff
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (x : Y.M) {Z : Real → E × E} {a b : Real} (hab : a < b)
    (hZcont : ContinuousOn Z (Set.Icc a b))
    (hZright : ∀ t ∈ Set.Ico a b, HasDerivWithinAt Z
      (PhaseFlow.phaseField (normalAccel (I := I) Y x) (Z t))
      (Set.Ici t) t) :
    ContDiffOn Real ∞ Z (Set.Ioo a b) :=
  contDiffOn_of_right hab (normalPhase_contDiff (I := I) Y x) hZcont hZright

omit [NeZero (Module.finrank ℝ E)] in
theorem normalFlow_geoOn
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordMetricBounds (I := I) X)
    (k : Nat) (x : (X.obj k).M) {r : Real}
    (hrMetric : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) (h.radius k x))
    (hrQuarter :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) :=
        (X.obj k).t2TangentBundle
      Metric.ball (0 : E) r ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric x / 4))
    (R : NNReal) {Z : Real → E × E}
    (hZcont : ContinuousOn Z (Set.Icc 0 1))
    (hZright : ∀ t ∈ Set.Ico 0 1, HasDerivWithinAt Z
      (PhaseFlow.phaseField (normalAccel (I := I) (X.obj k) x) (Z t))
      (Set.Ici t) t)
    (hZmem : ∀ t ∈ Set.Icc 0 1, Z t ∈ normalPhaseBox r R) :
    Geodesic.IsGeodesicOn (I := 𝓘(Real, E))
      (normalTotal (I := I) (X.obj k) x) (fun t ↦ (Z t).1)
      (Set.Ioo 0 1) := by
  have hacc : ContinuousOn
      (fun t ↦ normalAccel (I := I) (X.obj k) x (Z t)) (Set.Icc 0 1) :=
    (normalAccel_lip (I := I) h k x hrMetric hrQuarter R).continuousOn.comp
      hZcont hZmem
  have hfield : ContinuousOn
      (fun t ↦ PhaseFlow.phaseField
        (normalAccel (I := I) (X.obj k) x) (Z t)) (Set.Icc 0 1) := by
    simpa only [PhaseFlow.phaseField] using hZcont.snd.prodMk hacc
  exact normalGeoOn_of_right (I := I) (X.obj k) x zero_lt_one
    hZcont hfield hZright

end RawPhaseRealization

section ControlledPhaseRealization

variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

section ChartPhase

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
variable [T2Space (TangentBundle I M)]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
theorem chartPhaseVF_eq (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p) (a : E) (z : E × E) :
    Geodesic.chartPhaseVF (I := 𝓘(Real, E))
        (c.totalMetric g) a z =
      PhaseFlow.phaseField (c.accel g) z := by
  unfold Geodesic.chartPhaseVF PhaseFlow.phaseField NormalBallChart.accel
  have h := DifferentialGeometry.Geometry.Connection.const_cov_eq_contr
    (g := c.totalMetric g) (a := a)
    (z := z.1) (v := z.2) (w := z.2)
  have hc :
      tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) z.1
          ((DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric
            (I := 𝓘(Real, E)) (c.totalMetric g)
            (constantModelVectorField z.2) z.1)
            ((tangentSpaceModelContinuousLinearEquiv
              (I := 𝓘(Real, E)) z.1).symm z.2)) =
        Geodesic.chartChristoffelContraction
          (c.totalMetric g) a z.2 z.2 z.1 := by
    rw [show constantModelVectorField z.2 =
      (fun p : E => (tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(Real, E)) p).symm z.2) from rfl]
    exact h
  rw [hc]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
theorem chartPhase_contDiff (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p) :
    ContDiff Real ∞
      (PhaseFlow.phaseField (c.accel g) : E × E → E × E) := by
  have h := Geodesic.chartPhaseVF_contDiffOn (I := 𝓘(Real, E))
    (c.totalMetric g) (0 : E)
  have heq := h.congr
    (fun z _ ↦ (chartPhaseVF_eq (I := I) g c (0 : E) z).symm)
  have heq' : ContDiffOn Real ∞
      (PhaseFlow.phaseField (c.accel g) : E × E → E × E)
      Set.univ := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_target,
      interior_univ, Set.univ_prod_univ] using heq
  exact contDiffOn_univ.mp heq'

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
theorem chartGeoOn_of_phase (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p)
    {Z : Real → E × E} {s : Set Real} (hs : IsOpen s)
    (hZ : ∀ t ∈ s, HasDerivAt Z
      (PhaseFlow.phaseField (c.accel g) (Z t)) t) :
    Geodesic.IsGeodesicOn (I := 𝓘(Real, E))
      (c.totalMetric g) (fun t ↦ (Z t).1) s := by
  intro t ht
  let gamma : Real → E := fun r ↦ (Z r).1
  let velocity : Real → E := fun r ↦ (Z r).2
  have hgamma : ∀ r ∈ s, HasDerivAt gamma (velocity r) r := by
    intro r hr
    have hfst := ((hZ r hr).hasFDerivAt.fst).hasDerivAt
    simpa only [gamma, velocity, PhaseFlow.phaseField,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hfst
  have hvel : ∀ r ∈ s, HasDerivAt velocity
      (c.accel g (Z r)) r := by
    intro r hr
    have hsnd := ((hZ r hr).hasFDerivAt.snd).hasDerivAt
    simpa only [velocity, PhaseFlow.phaseField, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply,
      one_smul] using hsnd
  have hchart : Geodesic.chartLocalCurve (I := 𝓘(Real, E)) gamma t = gamma := by
    funext r
    simp only [Geodesic.chartLocalCurve_def, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq]
  have hderiv : (fun r ↦ deriv gamma r) =ᶠ[nhds t] velocity := by
    filter_upwards [hs.mem_nhds ht] with r hr
    exact (hgamma r hr).deriv
  have hacc : HasDerivAt (fun r ↦ deriv gamma r)
      (c.accel g (Z t)) t :=
    (hvel t ht).congr_of_eventuallyEq hderiv
  refine ⟨velocity t, c.accel g (Z t), ?_, ?_, ?_, ?_⟩
  · change HasDerivAt gamma (velocity t) t
    exact hgamma t ht
  · filter_upwards [hs.mem_nhds ht] with r hr
    rw [hchart]
    exact (hgamma r hr).differentiableAt.hasDerivAt
  · change HasDerivAt (fun r ↦ deriv gamma r) (c.accel g (Z t)) t
    exact hacc
  · have hfield := congrArg Prod.snd
      (chartPhaseVF_eq (I := I) g c (gamma t) (Z t))
    have hneg : -Geodesic.chartChristoffelContraction (I := 𝓘(Real, E))
        (c.totalMetric g) (gamma t) (velocity t) (velocity t) (gamma t) =
          c.accel g (Z t) := by
      simpa only [Geodesic.chartPhaseVF, PhaseFlow.phaseField, gamma, velocity] using hfield
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    rw [← hneg]
    abel

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
theorem chartGeoOn_of_right (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p)
    {Z : Real → E × E} {a b : Real} (hab : a < b)
    (hZcont : ContinuousOn Z (Set.Icc a b))
    (hfield : ContinuousOn
      (fun t ↦ PhaseFlow.phaseField (c.accel g) (Z t))
      (Set.Icc a b))
    (hZright : ∀ t ∈ Set.Ico a b, HasDerivWithinAt Z
      (PhaseFlow.phaseField (c.accel g) (Z t))
      (Set.Ici t) t) :
    Geodesic.IsGeodesicOn (I := 𝓘(Real, E))
      (c.totalMetric g) (fun t ↦ (Z t).1) (Set.Ioo a b) := by
  apply chartGeoOn_of_phase (I := I) g c isOpen_Ioo
  intro t ht
  exact hasDerivAt_of_right hab hZcont hfield hZright ht

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
theorem chartFlow_contDiff (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p)
    {Z : Real → E × E} {a b : Real} (hab : a < b)
    (hZcont : ContinuousOn Z (Set.Icc a b))
    (hZright : ∀ t ∈ Set.Ico a b, HasDerivWithinAt Z
      (PhaseFlow.phaseField (c.accel g) (Z t))
      (Set.Ici t) t) :
    ContDiffOn Real ∞ Z (Set.Ioo a b) :=
  contDiffOn_of_right hab (chartPhase_contDiff (I := I) g c) hZcont hZright

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
theorem chartFlow_geoOn (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p) (b : c.MetricBounds g)
    {r : Real}
    (hrMetric : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) b.radius)
    (hrQuarter : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) (c.radius / 4))
    (R : NNReal) {Z : Real → E × E}
    (hZcont : ContinuousOn Z (Set.Icc 0 1))
    (hZright : ∀ t ∈ Set.Ico 0 1, HasDerivWithinAt Z
      (PhaseFlow.phaseField (c.accel g) (Z t))
      (Set.Ici t) t)
    (hZmem : ∀ t ∈ Set.Icc 0 1, Z t ∈ normalPhaseBox r R) :
    Geodesic.IsGeodesicOn (I := 𝓘(Real, E))
      (c.totalMetric g) (fun t ↦ (Z t).1)
      (Set.Ioo 0 1) := by
  have hacc : ContinuousOn
      (fun t ↦ c.accel g (Z t)) (Set.Icc 0 1) :=
    (chartAccel_lip (I := I) g c b hrMetric hrQuarter R).continuousOn.comp
      hZcont hZmem
  have hfield : ContinuousOn
      (fun t ↦ PhaseFlow.phaseField (c.accel g) (Z t)) (Set.Icc 0 1) := by
    simpa only [PhaseFlow.phaseField] using hZcont.snd.prodMk hacc
  exact chartGeoOn_of_right (I := I) g c zero_lt_one
    hZcont hfield hZright

end ChartPhase

end ControlledPhaseRealization

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Phase/GeodesicRealization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Phase/SymmetricFlow.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set Metric
open scoped Manifold ContDiff NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

variable {E : Type uE} [NormedAddCommGroup E]
variable {H : Type uH} [TopologicalSpace H]

section RawPhaseSym

variable [NormedSpace Real E] [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_normal_biflow
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordMetricBounds (I := I) X)
    (k : Nat) (x : (X.obj k).M) {r : Real}
    (hrMetric : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) (h.radius k x))
    (hrQuarter :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) :=
        (X.obj k).t2TangentBundle
      Metric.ball (0 : E) r ⊆ Metric.ball (0 : E)
        (Geometry.Riemannian.expMapC2Radius (I := I) (X.obj k).metric x / 4))
    (q : NNReal) (hq : 0 < q)
    (hqPos : 6 * (q : Real) < r)
    (hqAcc : 3 * h.metricC 1 * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real)) :
    ∃ Φ : (E × E) → Real → E × E,
      (∀ z ∈ Metric.closedBall (0 : E × E) q, Φ z 0 = z) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q,
        ContinuousOn (Φ z) (Icc (-1) 1)) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc (-1) 1,
        HasDerivWithinAt (Φ z)
          (PhaseFlow.phaseField (normalAccel (I := I) (X.obj k) x) (Φ z t))
          (Icc (-1) 1) t) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Ioo (-1) 1,
        HasDerivAt (Φ z)
          (PhaseFlow.phaseField (normalAccel (I := I) (X.obj k) x) (Φ z t)) t) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc (-1) 1,
        Φ z t ∈ normalPhaseBox r (2 * q)) ∧
      Φ 0 1 = 0 ∧
      ApproximatesLinearOn (fun z ↦ (z.1, (Φ z 1).1)) PhaseFlow.freeDiag
        (Metric.closedBall (0 : E × E) q)
        (PhaseFlow.phaseErr (normalPhaseK h (2 * q))) ∧
      ContDiffOn Real ∞ (fun z ↦ (z.1, (Φ z 1).1))
        (Metric.ball (0 : E × E) q) := by
  let P : NNReal := 6 * q
  let V : NNReal := 2 * q
  let half : NNReal := 1 / 2
  let speed : NNReal := 1 / 3
  let T : Real := 3 / 2
  let A : NNReal :=
    ⟨3 * h.metricC 1 * (V : Real) ^ 2,
      mul_nonneg (mul_nonneg (by norm_num) (h.metricC_nonneg 1)) (sq_nonneg _)⟩
  have hP : 0 < P := by
    dsimp only [P]
    positivity
  have hV : 0 < V := by
    dsimp only [V]
    positivity
  have hbox : PhaseFlow.phaseBox (E := E) P V ⊆ normalPhaseBox r V := by
    intro z hz
    refine ⟨?_, hz.2⟩
    rw [mem_ball_zero_iff]
    have hP_lt : (P : Real) < r := by
      change 6 * (q : Real) < r
      exact hqPos
    exact hz.1.trans_lt hP_lt
  have haLip : LipschitzOnWith (normalPhaseK h V)
      (normalAccel (I := I) (X.obj k) x) (PhaseFlow.phaseBox P V) :=
    (normalAccel_lip (I := I) h k x hrMetric hrQuarter V).mono hbox
  have haNorm : ∀ z ∈ PhaseFlow.phaseBox (E := E) P V,
      ‖normalAccel (I := I) (X.obj k) x z‖ ≤ (A : Real) := by
    intro z hz
    change ‖normalAccel (I := I) (X.obj k) x z‖ ≤
      3 * h.metricC 1 * (V : Real) ^ 2
    exact normalAccel_norm (I := I) h k x hrMetric hrQuarter V z (hbox hz)
  have hVP : V ≤ speed * P := by
    rw [← NNReal.coe_le_coe]
    change (2 : Real) * (q : Real) ≤ (1 / 3 : Real) * (6 * (q : Real))
    nlinarith
  have hAV : A ≤ speed * V := by
    rw [← NNReal.coe_le_coe]
    change 3 * h.metricC 1 * (2 * (q : Real)) ^ 2 ≤
      (1 / 3 : Real) * (2 * (q : Real))
    nlinarith [hqAcc]
  have hfence : (speed : Real) * T ≤ 1 - (half : Real) := by
    norm_num [speed, T, half]
  obtain ⟨Φ, hΦ⟩ := PhaseFlow.exists_fenced_on (E := E)
    (T := T) (by positivity) hP hV haLip haNorm hVP hAV hfence
  have hqP : q ≤ half * P := by
    rw [← NNReal.coe_le_coe]
    change (q : Real) ≤ (1 / 2 : Real) * (6 * (q : Real))
    nlinarith [q.coe_nonneg]
  have hqV : q ≤ half * V := by
    rw [← NNReal.coe_le_coe]
    change (q : Real) ≤ (1 / 2 : Real) * (2 * (q : Real))
    nlinarith
  have hscale := PhaseFlow.scale_maps_ball (E := E) hP hV hqP hqV
  have hspecWide : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      Φ z 0 = z ∧
      ContinuousOn (Φ z) (Icc (-T) T) ∧
      (∀ t ∈ Icc (-T) T, HasDerivWithinAt (Φ z)
        (PhaseFlow.phaseField (normalAccel (I := I) (X.obj k) x) (Φ z t))
        (Icc (-T) T) t) ∧
      (∀ t ∈ Ioo (-T) T, HasDerivAt (Φ z)
        (PhaseFlow.phaseField (normalAccel (I := I) (X.obj k) x) (Φ z t)) t) ∧
      ∀ t ∈ Icc (-T) T, Φ z t ∈ normalPhaseBox r V := by
    intro z hz
    obtain ⟨hΦ0, hΦcont, hΦwithin, hΦat, hΦmem⟩ := hΦ z (hscale hz)
    exact ⟨hΦ0, hΦcont, hΦwithin, hΦat, fun t ht ↦ hbox (hΦmem t ht)⟩
  have hsmallIcc : Icc (-1 : Real) 1 ⊆ Icc (-T) T := by
    intro t ht
    constructor <;> dsimp only [T] <;> linarith [ht.1, ht.2]
  have hsmallIoo : Ioo (-1 : Real) 1 ⊆ Ioo (-T) T := by
    intro t ht
    constructor <;> dsimp only [T] <;> linarith [ht.1, ht.2]
  have hspec : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      Φ z 0 = z ∧
      ContinuousOn (Φ z) (Icc (-1) 1) ∧
      (∀ t ∈ Icc (-1) 1, HasDerivWithinAt (Φ z)
        (PhaseFlow.phaseField (normalAccel (I := I) (X.obj k) x) (Φ z t))
        (Icc (-1) 1) t) ∧
      (∀ t ∈ Ioo (-1) 1, HasDerivAt (Φ z)
        (PhaseFlow.phaseField (normalAccel (I := I) (X.obj k) x) (Φ z t)) t) ∧
      ∀ t ∈ Icc (-1) 1, Φ z t ∈ normalPhaseBox r V := by
    intro z hz
    obtain ⟨hΦ0, hΦcont, hΦwithin, hΦat, hΦmem⟩ := hspecWide z hz
    refine ⟨hΦ0, hΦcont.mono hsmallIcc, ?_, ?_, fun t ht ↦ hΦmem t (hsmallIcc ht)⟩
    · intro t ht
      exact (hΦwithin t (hsmallIcc ht)).mono hsmallIcc
    · intro t ht
      exact hΦat t (hsmallIoo ht)
  have hinit : ∀ z ∈ Metric.closedBall (0 : E × E) q, Φ z 0 = z :=
    fun z hz ↦ (hspec z hz).1
  have hcont : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      ContinuousOn (Φ z) (Icc (-1) 1) := fun z hz ↦ (hspec z hz).2.1
  have hwithin : ∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc (-1) 1,
      HasDerivWithinAt (Φ z)
        (PhaseFlow.phaseField (normalAccel (I := I) (X.obj k) x) (Φ z t))
        (Icc (-1) 1) t := fun z hz ↦ (hspec z hz).2.2.1
  have hderiv : ∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Ioo (-1) 1,
      HasDerivAt (Φ z)
        (PhaseFlow.phaseField (normalAccel (I := I) (X.obj k) x) (Φ z t)) t :=
    fun z hz ↦ (hspec z hz).2.2.2.1
  have hmem : ∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc (-1) 1,
      Φ z t ∈ normalPhaseBox r V := fun z hz ↦ (hspec z hz).2.2.2.2
  have hcont01 : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      ContinuousOn (Φ z) (Icc 0 1) := by
    intro z hz
    exact (hcont z hz).mono (by intro t ht; exact ⟨by linarith [ht.1], ht.2⟩)
  have hderiv01 : ∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Ico 0 1,
      HasDerivWithinAt (Φ z)
        (PhaseFlow.phaseField (normalAccel (I := I) (X.obj k) x) (Φ z t))
        (Ici t) t := by
    intro z hz t ht
    exact (hderiv z hz t ⟨by linarith [ht.1], ht.2⟩).hasDerivWithinAt
  have hzeroMem : (0 : E × E) ∈ Metric.closedBall (0 : E × E) q := by
    simp
  have hzeroDeriv : ∀ t ∈ Ioo (-T) T,
      HasDerivAt (fun _ : Real ↦ (0 : E × E))
        (PhaseFlow.phaseField (normalAccel (I := I) (X.obj k) x) 0) t := by
    intro t _ht
    have hfield : PhaseFlow.phaseField
        (normalAccel (I := I) (X.obj k) x) 0 = (0 : E × E) := by
      ext <;> simp [PhaseFlow.phaseField]
    rw [hfield]
    exact hasDerivAt_const t (0 : E × E)
  have hzeroEq : EqOn (Φ 0) (fun _ : Real ↦ (0 : E × E)) (Ioo (-T) T) :=
    Analysis.ODE.Flow.orbit_unique_smooth
      (v := PhaseFlow.phaseField (normalAccel (I := I) (X.obj k) x))
      ((normalPhase_contDiff (I := I) (X.obj k) x).of_le (by simp))
      (a := -T) (b := T) (t₀ := 0)
      (by dsimp only [T]; norm_num)
      (fun t ht ↦ (hspecWide 0 hzeroMem).2.2.2.1 t ht)
      hzeroDeriv
      (by simpa using (hspecWide 0 hzeroMem).1)
  have hzeroEnd : Φ 0 1 = 0 := by
    simpa using hzeroEq (by dsimp only [T]; norm_num)
  have happ := normalDiag_approx (I := I) h k x hrMetric hrQuarter V
    hinit hcont01 hderiv01
      (fun z hz t ht ↦ hmem z hz t ⟨by linarith [ht.1], ht.2.le⟩)
  have hslice : ContDiffOn Real ∞ (fun z ↦ Φ z 1)
      (Metric.ball (0 : E × E) q) := by
    apply Analysis.ODE.Flow.flow_slice_smooth
      (v := PhaseFlow.phaseField (normalAccel (I := I) (X.obj k) x))
      (D := Metric.ball (0 : E × E) q) (a := -T) (b := T) (t₀ := 0)
      (F := Φ)
    · exact normalPhase_contDiff (I := I) (X.obj k) x
    · exact Metric.isOpen_ball
    · dsimp only [T]
      norm_num
    · intro z hz
      exact (hspecWide z (Metric.ball_subset_closedBall hz)).1
    · intro z hz
      exact (hspecWide z (Metric.ball_subset_closedBall hz)).2.1
    · intro z hz t ht
      exact (hspecWide z (Metric.ball_subset_closedBall hz)).2.2.2.1 t ht
    · dsimp only [T]
      norm_num
  have hendSmooth : ContDiffOn Real ∞ (fun z ↦ (z.1, (Φ z 1).1))
      (Metric.ball (0 : E × E) q) :=
    (contDiff_fst.contDiffOn : ContDiffOn Real ∞ (fun z : E × E ↦ z.1) _).prodMk
      hslice.fst
  simpa only [V] using
    ⟨Φ, hinit, hcont, hwithin, hderiv, hmem, hzeroEnd, happ, hendSmooth⟩

end RawPhaseSym

section ControlledPhaseSym

variable [InnerProductSpace Real E] [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_chartBiflow
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p) (b : c.MetricBounds g) {r : Real}
    (hrMetric : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) b.radius)
    (hrQuarter : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) (c.radius / 4))
    (q : NNReal) (hq : 0 < q)
    (hqPos : 6 * (q : Real) < r)
    (hqAcc : 3 * b.C 1 * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real)) :
    ∃ Φ : (E × E) → Real → E × E,
      (∀ z ∈ Metric.closedBall (0 : E × E) q, Φ z 0 = z) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q,
        ContinuousOn (Φ z) (Icc (-1) 1)) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc (-1) 1,
        HasDerivWithinAt (Φ z)
          (PhaseFlow.phaseField (c.accel g) (Φ z t))
          (Icc (-1) 1) t) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Ioo (-1) 1,
        HasDerivAt (Φ z)
          (PhaseFlow.phaseField (c.accel g) (Φ z t)) t) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc (-1) 1,
        Φ z t ∈ normalPhaseBox r (2 * q)) ∧
      Φ 0 1 = 0 ∧
      ApproximatesLinearOn (fun z ↦ (z.1, (Φ z 1).1)) PhaseFlow.freeDiag
        (Metric.closedBall (0 : E × E) q)
        (PhaseFlow.phaseErr (chartPhaseK g b (2 * q))) ∧
      ContDiffOn Real ∞ (fun z ↦ (z.1, (Φ z 1).1))
        (Metric.ball (0 : E × E) q) := by
  let P : NNReal := 6 * q
  let V : NNReal := 2 * q
  let half : NNReal := 1 / 2
  let speed : NNReal := 1 / 3
  let T : Real := 3 / 2
  let A : NNReal :=
    ⟨3 * b.C 1 * (V : Real) ^ 2,
      mul_nonneg (mul_nonneg (by norm_num) (b.C_nonneg 1)) (sq_nonneg _)⟩
  have hP : 0 < P := by
    dsimp only [P]
    positivity
  have hV : 0 < V := by
    dsimp only [V]
    positivity
  have hbox : PhaseFlow.phaseBox (E := E) P V ⊆ normalPhaseBox r V := by
    intro z hz
    refine ⟨?_, hz.2⟩
    rw [mem_ball_zero_iff]
    have hP_lt : (P : Real) < r := by
      change 6 * (q : Real) < r
      exact hqPos
    exact hz.1.trans_lt hP_lt
  have haLip : LipschitzOnWith (chartPhaseK g b V)
      (c.accel g) (PhaseFlow.phaseBox P V) :=
    (chartAccel_lip (I := I) g c b hrMetric hrQuarter V).mono hbox
  have haNorm : ∀ z ∈ PhaseFlow.phaseBox (E := E) P V,
      ‖c.accel g z‖ ≤ (A : Real) := by
    intro z hz
    change ‖c.accel g z‖ ≤ 3 * b.C 1 * (V : Real) ^ 2
    exact chartAccel_norm (I := I) g c b hrMetric hrQuarter V z (hbox hz)
  have hVP : V ≤ speed * P := by
    rw [← NNReal.coe_le_coe]
    change (2 : Real) * (q : Real) ≤ (1 / 3 : Real) * (6 * (q : Real))
    nlinarith
  have hAV : A ≤ speed * V := by
    rw [← NNReal.coe_le_coe]
    change 3 * b.C 1 * (2 * (q : Real)) ^ 2 ≤
      (1 / 3 : Real) * (2 * (q : Real))
    nlinarith [hqAcc]
  have hfence : (speed : Real) * T ≤ 1 - (half : Real) := by
    norm_num [speed, T, half]
  obtain ⟨Φ, hΦ⟩ := PhaseFlow.exists_fenced_on (E := E)
    (T := T) (by positivity) hP hV haLip haNorm hVP hAV hfence
  have hqP : q ≤ half * P := by
    rw [← NNReal.coe_le_coe]
    change (q : Real) ≤ (1 / 2 : Real) * (6 * (q : Real))
    nlinarith [q.coe_nonneg]
  have hqV : q ≤ half * V := by
    rw [← NNReal.coe_le_coe]
    change (q : Real) ≤ (1 / 2 : Real) * (2 * (q : Real))
    nlinarith
  have hscale := PhaseFlow.scale_maps_ball (E := E) hP hV hqP hqV
  have hspecWide : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      Φ z 0 = z ∧
      ContinuousOn (Φ z) (Icc (-T) T) ∧
      (∀ t ∈ Icc (-T) T, HasDerivWithinAt (Φ z)
        (PhaseFlow.phaseField (c.accel g) (Φ z t))
        (Icc (-T) T) t) ∧
      (∀ t ∈ Ioo (-T) T, HasDerivAt (Φ z)
        (PhaseFlow.phaseField (c.accel g) (Φ z t)) t) ∧
      ∀ t ∈ Icc (-T) T, Φ z t ∈ normalPhaseBox r V := by
    intro z hz
    obtain ⟨hΦ0, hΦcont, hΦwithin, hΦat, hΦmem⟩ := hΦ z (hscale hz)
    exact ⟨hΦ0, hΦcont, hΦwithin, hΦat, fun t ht ↦ hbox (hΦmem t ht)⟩
  have hsmallIcc : Icc (-1 : Real) 1 ⊆ Icc (-T) T := by
    intro t ht
    constructor <;> dsimp only [T] <;> linarith [ht.1, ht.2]
  have hsmallIoo : Ioo (-1 : Real) 1 ⊆ Ioo (-T) T := by
    intro t ht
    constructor <;> dsimp only [T] <;> linarith [ht.1, ht.2]
  have hspec : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      Φ z 0 = z ∧
      ContinuousOn (Φ z) (Icc (-1) 1) ∧
      (∀ t ∈ Icc (-1) 1, HasDerivWithinAt (Φ z)
        (PhaseFlow.phaseField (c.accel g) (Φ z t))
        (Icc (-1) 1) t) ∧
      (∀ t ∈ Ioo (-1) 1, HasDerivAt (Φ z)
        (PhaseFlow.phaseField (c.accel g) (Φ z t)) t) ∧
      ∀ t ∈ Icc (-1) 1, Φ z t ∈ normalPhaseBox r V := by
    intro z hz
    obtain ⟨hΦ0, hΦcont, hΦwithin, hΦat, hΦmem⟩ := hspecWide z hz
    refine ⟨hΦ0, hΦcont.mono hsmallIcc, ?_, ?_, fun t ht ↦ hΦmem t (hsmallIcc ht)⟩
    · intro t ht
      exact (hΦwithin t (hsmallIcc ht)).mono hsmallIcc
    · intro t ht
      exact hΦat t (hsmallIoo ht)
  have hinit : ∀ z ∈ Metric.closedBall (0 : E × E) q, Φ z 0 = z :=
    fun z hz ↦ (hspec z hz).1
  have hcont : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      ContinuousOn (Φ z) (Icc (-1) 1) := fun z hz ↦ (hspec z hz).2.1
  have hwithin : ∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc (-1) 1,
      HasDerivWithinAt (Φ z)
        (PhaseFlow.phaseField (c.accel g) (Φ z t))
        (Icc (-1) 1) t := fun z hz ↦ (hspec z hz).2.2.1
  have hderiv : ∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Ioo (-1) 1,
      HasDerivAt (Φ z)
        (PhaseFlow.phaseField (c.accel g) (Φ z t)) t :=
    fun z hz ↦ (hspec z hz).2.2.2.1
  have hmem : ∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc (-1) 1,
      Φ z t ∈ normalPhaseBox r V := fun z hz ↦ (hspec z hz).2.2.2.2
  have hcont01 : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      ContinuousOn (Φ z) (Icc 0 1) := by
    intro z hz
    exact (hcont z hz).mono (by intro t ht; exact ⟨by linarith [ht.1], ht.2⟩)
  have hderiv01 : ∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Ico 0 1,
      HasDerivWithinAt (Φ z)
        (PhaseFlow.phaseField (c.accel g) (Φ z t))
        (Ici t) t := by
    intro z hz t ht
    exact (hderiv z hz t ⟨by linarith [ht.1], ht.2⟩).hasDerivWithinAt
  have hzeroMem : (0 : E × E) ∈ Metric.closedBall (0 : E × E) q := by
    simp
  have hzeroDeriv : ∀ t ∈ Ioo (-T) T,
      HasDerivAt (fun _ : Real ↦ (0 : E × E))
        (PhaseFlow.phaseField (c.accel g) 0) t := by
    intro t _ht
    have hfield : PhaseFlow.phaseField (c.accel g) 0 = (0 : E × E) := by
      ext <;> simp [PhaseFlow.phaseField]
    rw [hfield]
    exact hasDerivAt_const t (0 : E × E)
  have hzeroEq : EqOn (Φ 0) (fun _ : Real ↦ (0 : E × E)) (Ioo (-T) T) :=
    Analysis.ODE.Flow.orbit_unique_smooth
      (v := PhaseFlow.phaseField (c.accel g))
      ((chartPhase_contDiff (I := I) g c).of_le (by simp))
      (a := -T) (b := T) (t₀ := 0)
      (by dsimp only [T]; norm_num)
      (fun t ht ↦ (hspecWide 0 hzeroMem).2.2.2.1 t ht)
      hzeroDeriv
      (by simpa using (hspecWide 0 hzeroMem).1)
  have hzeroEnd : Φ 0 1 = 0 := by
    simpa using hzeroEq (by dsimp only [T]; norm_num)
  have happ := chartDiag_approx (I := I) g c b hrMetric hrQuarter V
    hinit hcont01 hderiv01
      (fun z hz t ht ↦ hmem z hz t ⟨by linarith [ht.1], ht.2.le⟩)
  have hslice : ContDiffOn Real ∞ (fun z ↦ Φ z 1)
      (Metric.ball (0 : E × E) q) := by
    apply Analysis.ODE.Flow.flow_slice_smooth
      (v := PhaseFlow.phaseField (c.accel g))
      (D := Metric.ball (0 : E × E) q) (a := -T) (b := T) (t₀ := 0)
      (F := Φ)
    · exact chartPhase_contDiff (I := I) g c
    · exact Metric.isOpen_ball
    · dsimp only [T]
      norm_num
    · intro z hz
      exact (hspecWide z (Metric.ball_subset_closedBall hz)).1
    · intro z hz
      exact (hspecWide z (Metric.ball_subset_closedBall hz)).2.1
    · intro z hz t ht
      exact (hspecWide z (Metric.ball_subset_closedBall hz)).2.2.2.1 t ht
    · dsimp only [T]
      norm_num
  have hendSmooth : ContDiffOn Real ∞ (fun z ↦ (z.1, (Φ z 1).1))
      (Metric.ball (0 : E × E) q) :=
    (contDiff_fst.contDiffOn : ContDiffOn Real ∞ (fun z : E × E ↦ z.1) _).prodMk
      hslice.fst
  simpa only [V] using
    ⟨Φ, hinit, hcont, hwithin, hderiv, hmem, hzeroEnd, happ, hendSmooth⟩

end ControlledPhaseSym

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Phase/SymmetricFlow.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Phase/Smallness.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

open Filter Set Topology
open scoped Manifold ContDiff NNReal Topology

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

variable {E : Type uE} [NormedAddCommGroup E]
variable {H : Type uH} [TopologicalSpace H]

section RawPhaseSmallness

variable [InnerProductSpace Real E] [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

namespace NormalRadiusProfile

def phaseRadius
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    {hb : NormalCoordMetricBounds (I := I) X}
    (h : NormalRadiusProfile hd hb) (R : Real) : Real :=
  h.ratio * hd.mu R / 4

theorem phaseRadius_pos
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    {hb : NormalCoordMetricBounds (I := I) X}
    (h : NormalRadiusProfile hd hb) (R : Real) : 0 < h.phaseRadius R := by
  dsimp only [phaseRadius]
  exact div_pos (h.floor_pos R) (by norm_num)

theorem phaseRadius_metric
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    {hb : NormalCoordMetricBounds (I := I) X}
    (h : NormalRadiusProfile hd hb) {k : Nat} {x : (X.obj k).M} {R : Real}
    (hx : hd.dist k x (X.obj k).basepoint ≤ R) :
    Metric.ball (0 : E) (h.phaseRadius R) ⊆
      Metric.ball (0 : E) (hb.radius k x) := by
  apply Metric.ball_subset_ball
  calc
    h.phaseRadius R ≤ h.ratio * hd.mu R := by
      dsimp only [phaseRadius]
      nlinarith [h.floor_pos R]
    _ ≤ hb.radius k x := h.floor_le_radius hx

theorem phaseRadius_exp
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    {hb : NormalCoordMetricBounds (I := I) X}
    (h : NormalRadiusProfile hd hb) {k : Nat} {x : (X.obj k).M} {R : Real}
    (hx : hd.dist k x (X.obj k).basepoint ≤ R) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    Metric.ball (0 : E) (h.phaseRadius R) ⊆ Metric.ball (0 : E)
      (Geometry.Riemannian.expMapC2Radius (I := I) (X.obj k).metric x / 4) := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  apply Metric.ball_subset_ball
  dsimp only [phaseRadius]
  exact div_le_div_of_nonneg_right (h.floor_le_exp hx) (by norm_num)

end NormalRadiusProfile

omit [NeZero (Module.finrank Real E)] in
@[simp] theorem normalPhaseK_zero
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordMetricBounds (I := I) X) : normalPhaseK h 0 = 0 := by
  apply NNReal.eq
  simp [normalPhaseK]
  rfl

omit [NeZero (Module.finrank Real E)] in
theorem normalPhaseK_cont
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordMetricBounds (I := I) X) :
    Continuous (normalPhaseK h) := by
  unfold normalPhaseK
  apply Continuous.subtype_mk
  fun_prop

omit [NeZero (Module.finrank Real E)] in
theorem normalPhaseK_lim
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordMetricBounds (I := I) X) :
    Tendsto (normalPhaseK h) (nhds 0) (nhds 0) := by
  have hcont : Tendsto (normalPhaseK h) (nhds (0 : NNReal))
      (nhds (normalPhaseK h 0)) := (normalPhaseK_cont h).continuousAt
  simpa using hcont

omit [NeZero (Module.finrank Real E)] in
theorem normalPhaseErr_lim
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordMetricBounds (I := I) X) :
    Tendsto (fun R ↦ PhaseFlow.phaseErr (normalPhaseK h R))
      (nhds 0) (nhds 0) :=
  PhaseFlow.phaseErr_tendsto.comp (normalPhaseK_lim h)

omit [NeZero (Module.finrank Real E)] in
theorem normalPhaseErr_lt_ev
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordMetricBounds (I := I) X)
    {eps : NNReal} (heps : 0 < eps) :
    ∀ᶠ R in nhds 0, PhaseFlow.phaseErr (normalPhaseK h R) < eps :=
  normalPhaseErr_lim h (Iio_mem_nhds heps)

omit [NeZero (Module.finrank Real E)] in
theorem exists_normal_q_lt
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordMetricBounds (I := I) X)
    {r : Real} (hr : 0 < r) {eps : NNReal} (heps : 0 < eps) :
    ∃ q : NNReal, 0 < q ∧
      4 * (q : Real) < r ∧
      3 * h.metricC 1 * (2 * (q : Real)) ^ 2 ≤ (q : Real) ∧
      PhaseFlow.phaseErr (normalPhaseK h (2 * q)) < eps := by
  have htwo : Tendsto (fun q : NNReal ↦ 2 * q) (nhds 0) (nhds 0) := by
    have hcont : Continuous (fun q : NNReal ↦ 2 * q) :=
      continuous_const.mul continuous_id
    have hAt : Tendsto (fun q : NNReal ↦ 2 * q) (nhds (0 : NNReal))
        (nhds ((fun q : NNReal ↦ 2 * q) 0)) := hcont.continuousAt
    simpa using hAt
  have herrEv : ∀ᶠ q : NNReal in nhds 0,
      PhaseFlow.phaseErr (normalPhaseK h (2 * q)) < eps :=
    htwo (normalPhaseErr_lt_ev (I := I) h heps)
  obtain ⟨δ, hδ, herr⟩ := Metric.eventually_nhds_iff_ball.mp herrEv
  let C : Real := h.metricC 1
  have hC : 0 ≤ C := h.metricC_nonneg 1
  let accelBound : Real := 1 / (24 * (C + 1))
  have hden : 0 < 24 * (C + 1) := mul_pos (by norm_num) (by linarith)
  have haccelBound : 0 < accelBound := one_div_pos.mpr hden
  let qReal : Real := min (δ / 4) (min (r / 8) accelBound)
  have hqReal : 0 < qReal := by
    dsimp only [qReal]
    exact lt_min (div_pos hδ (by norm_num))
      (lt_min (div_pos hr (by norm_num)) haccelBound)
  let q : NNReal := ⟨qReal, hqReal.le⟩
  have hqδ : qReal ≤ δ / 4 := min_le_left _ _
  have hqRadius : qReal ≤ r / 8 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hqAccel : qReal ≤ accelBound :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hqBall : q ∈ Metric.ball (0 : NNReal) δ := by
    rw [Metric.mem_ball, NNReal.dist_eq]
    change |qReal - 0| < δ
    rw [sub_zero, abs_of_pos hqReal]
    exact hqδ.trans_lt (div_lt_self hδ (by norm_num))
  have herrQ : PhaseFlow.phaseErr (normalPhaseK h (2 * q)) < eps :=
    herr q hqBall
  have hqRadius' : 4 * qReal < r := by
    nlinarith
  have hqProd : qReal * (24 * (C + 1)) ≤ 1 := by
    apply (le_div_iff₀ hden).mp
    simpa only [accelBound, one_div] using hqAccel
  have hlinear : 12 * C * qReal ≤ 1 := by
    nlinarith
  have hmul : 0 ≤ qReal * (1 - 12 * C * qReal) :=
    mul_nonneg hqReal.le (sub_nonneg.mpr hlinear)
  refine ⟨q, ?_, ?_, ?_, herrQ⟩
  · exact_mod_cast hqReal
  · change 4 * qReal < r
    exact hqRadius'
  · change 3 * C * (2 * qReal) ^ 2 ≤ qReal
    nlinarith

namespace NormalRadiusProfile

theorem exists_phase_q
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    {hb : NormalCoordMetricBounds (I := I) X}
    (h : NormalRadiusProfile hd hb) (R : Real)
    {eps : NNReal} (heps : 0 < eps) :
    ∃ q : NNReal, 0 < q ∧
      4 * (q : Real) < h.phaseRadius R ∧
      3 * hb.metricC 1 * (2 * (q : Real)) ^ 2 ≤ (q : Real) ∧
      PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) < eps :=
  exists_normal_q_lt (I := I) hb (h.phaseRadius_pos R) heps

theorem exists_phase_scale
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    {hb : NormalCoordMetricBounds (I := I) X}
    (h : NormalRadiusProfile hd hb) :
    let N : NNReal :=
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊
    let T : NNReal := N⁻¹
    ∃ aq aδ : Real,
      0 < aq ∧ 0 < aδ ∧
      ∀ R, 0 ≤ R →
        ∃ q : NNReal,
          (q : Real) = aq * hd.mu R ∧
          6 * (q : Real) < h.phaseRadius R ∧
          3 * hb.metricC 1 * (2 * (q : Real)) ^ 2 ≤
            (2 / 3 : Real) * (q : Real) ∧
          PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) < T ∧
          N * (T - PhaseFlow.phaseErr (normalPhaseK hb (2 * q)))⁻¹ *
              PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) < 1 / 24 ∧
          aδ * hd.mu R ≤
            ((T - PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) : NNReal) : Real) *
              ((q : Real) / 2) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E)))
  let N : NNReal :=
    ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
      (E × E) →L[Real] (E × E))‖₊
  let T : NNReal := N⁻¹
  have hT : 0 < T := PhaseFlow.freeDiagInv_pos (E := E)
  have hTReal : (0 : Real) < T := by exact_mod_cast hT
  let epsInv : NNReal := T / (48 * (N + 1))
  have hepsInv : 0 < epsInv := by
    dsimp only [epsInv]
    exact div_pos hT (mul_pos (by norm_num) (by positivity))
  have htwo : Tendsto (fun q : NNReal ↦ 2 * q) (nhds 0) (nhds 0) := by
    have hcont : Continuous (fun q : NNReal ↦ 2 * q) :=
      continuous_const.mul continuous_id
    have hAt : Tendsto (fun q : NNReal ↦ 2 * q) (nhds (0 : NNReal))
        (nhds ((fun q : NNReal ↦ 2 * q) 0)) := hcont.continuousAt
    simpa using hAt
  have herrEv : ∀ᶠ q : NNReal in nhds 0,
      PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) < epsInv :=
    htwo (normalPhaseErr_lt_ev (I := I) hb hepsInv)
  obtain ⟨eps, heps, herr⟩ := Metric.eventually_nhds_iff_ball.mp herrEv
  let C : Real := hb.metricC 1
  have hC : 0 ≤ C := hb.metricC_nonneg 1
  have hμ0 : 0 < hd.mu 0 := hd.mu_pos 0
  let accelBound : Real := 1 / (36 * (C + 1))
  have hden : 0 < 36 * (C + 1) := mul_pos (by norm_num) (by linarith)
  have haccel : 0 < accelBound := one_div_pos.mpr hden
  let aq : Real := min (h.ratio / 48)
    (min (eps / (2 * hd.mu 0)) (accelBound / hd.mu 0))
  have haq : 0 < aq := by
    dsimp only [aq]
    exact lt_min (div_pos h.ratio_pos (by norm_num))
      (lt_min (div_pos heps (mul_pos (by norm_num) hμ0))
        (div_pos haccel hμ0))
  let aδ : Real := (T : Real) * aq / 4
  have haδ : 0 < aδ := by
    dsimp only [aδ]
    exact div_pos (mul_pos hTReal haq) (by norm_num)
  refine ⟨aq, aδ, haq, haδ, ?_⟩
  intro R hR
  have hμR : 0 < hd.mu R := hd.mu_pos R
  have hμle : hd.mu R ≤ hd.mu 0 := hd.mu_antitone hR
  let qReal : Real := aq * hd.mu R
  have hqReal : 0 < qReal := mul_pos haq hμR
  let q : NNReal := ⟨qReal, hqReal.le⟩
  have haqRatio : aq ≤ h.ratio / 48 := min_le_left _ _
  have haqEps : aq ≤ eps / (2 * hd.mu 0) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have haqAccel : aq ≤ accelBound / hd.mu 0 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hqEps : qReal ≤ eps / 2 := by
    calc
      qReal = aq * hd.mu R := rfl
      _ ≤ aq * hd.mu 0 := mul_le_mul_of_nonneg_left hμle haq.le
      _ ≤ (eps / (2 * hd.mu 0)) * hd.mu 0 :=
        mul_le_mul_of_nonneg_right haqEps hμ0.le
      _ = eps / 2 := by field_simp [ne_of_gt hμ0]
  have hqAccel : qReal ≤ accelBound := by
    calc
      qReal = aq * hd.mu R := rfl
      _ ≤ aq * hd.mu 0 := mul_le_mul_of_nonneg_left hμle haq.le
      _ ≤ (accelBound / hd.mu 0) * hd.mu 0 :=
        mul_le_mul_of_nonneg_right haqAccel hμ0.le
      _ = accelBound := by field_simp [ne_of_gt hμ0]
  have hqBall : q ∈ Metric.ball (0 : NNReal) eps := by
    rw [Metric.mem_ball, NNReal.dist_eq]
    change |qReal - 0| < eps
    rw [sub_zero, abs_of_pos hqReal]
    exact hqEps.trans_lt (half_lt_self heps)
  have herrQ : PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) < epsInv :=
    herr q hqBall
  have hN1 : (1 : NNReal) ≤ N + 1 := by
    exact le_add_of_nonneg_left N.2
  have hden_ge : (2 : NNReal) ≤ 48 * (N + 1) := by
    calc
      (2 : NNReal) = 2 * 1 := by norm_num
      _ ≤ 2 * (N + 1) := mul_le_mul_of_nonneg_left hN1 (by norm_num)
      _ ≤ 48 * (N + 1) :=
        mul_le_mul_of_nonneg_right (by norm_num) (N + 1).2
  have heps_le : epsInv ≤ T / 2 := by
    dsimp only [epsInv]
    exact div_le_div_of_nonneg_left T.2 (by norm_num) hden_ge
  have herrHalf : PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) < T / 2 :=
    herrQ.trans_le heps_le
  have hqRadius : 6 * (q : Real) < h.phaseRadius R := by
    have haRatio : 6 * aq < h.ratio / 4 := by
      nlinarith [h.ratio_pos]
    calc
      6 * (q : Real) = (6 * aq) * hd.mu R := by
        change 6 * qReal = _
        dsimp only [qReal]
        ring
      _ < (h.ratio / 4) * hd.mu R := mul_lt_mul_of_pos_right haRatio hμR
      _ = h.phaseRadius R := by
        dsimp only [phaseRadius]
        ring
  have hqProd : qReal * (36 * (C + 1)) ≤ 1 := by
    calc
      qReal * (36 * (C + 1)) ≤ accelBound * (36 * (C + 1)) :=
        mul_le_mul_of_nonneg_right hqAccel hden.le
      _ = 1 := by
        dsimp only [accelBound]
        field_simp [ne_of_gt hden]
  have hlinear : 18 * C * qReal ≤ 1 := by
    nlinarith [mul_nonneg hC hqReal.le]
  have hmul : 0 ≤ qReal * (1 - 18 * C * qReal) :=
    mul_nonneg hqReal.le (sub_nonneg.mpr hlinear)
  have hqAcc : 3 * hb.metricC 1 * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real) := by
    change 3 * C * (2 * qReal) ^ 2 ≤ (2 / 3 : Real) * qReal
    nlinarith
  have herrOut : PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) < T := by
    calc
      PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) < T / 2 := herrHalf
      _ < T := by exact_mod_cast (half_lt_self hTReal)
  have hinvErr :
      N * (T - PhaseFlow.phaseErr (normalPhaseK hb (2 * q)))⁻¹ *
          PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) < 1 / 24 := by
    let c : NNReal := PhaseFlow.phaseErr (normalPhaseK hb (2 * q))
    have hdenInv : 0 < 48 * (N + 1) :=
      mul_pos (by norm_num) (by positivity)
    have hsmall : c * (48 * (N + 1)) < T := by
      apply (lt_div_iff₀ hdenInv).mp
      simpa only [c, epsInv] using herrQ
    have hfac : 24 * N + 1 ≤ 48 * (N + 1) := by
      nlinarith [N.2]
    have hcFac : c * (24 * N + 1) < T :=
      (mul_le_mul_of_nonneg_left hfac c.2).trans_lt hsmall
    have honeFac : (1 : NNReal) ≤ 24 * N + 1 := by
      exact le_add_of_nonneg_left (mul_nonneg (by norm_num) N.2)
    have hct : c < T := by
      calc
        c = c * 1 := by rw [mul_one]
        _ ≤ c * (24 * N + 1) :=
          mul_le_mul_of_nonneg_left honeFac c.2
        _ < T := hcFac
    have hdiff : 0 < T - c := tsub_pos_iff_lt.mpr hct
    have hnum : 24 * (N * c) < T - c := by
      rw [lt_tsub_iff_right]
      calc
        24 * (N * c) + c = c * (24 * N + 1) := by ring
        _ < T := hcFac
    rw [show N * (T - c)⁻¹ * c = (N * c) / (T - c) by
      rw [div_eq_mul_inv]
      ring]
    rw [div_lt_iff₀ hdiff]
    rw [show (1 / 24 : NNReal) * (T - c) = (T - c) / 24 by ring]
    exact (lt_div_iff₀ (by norm_num : (0 : NNReal) < 24)).2 <| by
      simpa only [mul_comm] using hnum
  have herrReal :
      (PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) : Real) < (T : Real) / 2 := by
    exact_mod_cast herrHalf
  have hmargin : (T : Real) / 2 ≤
      ((T - PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) : NNReal) : Real) := by
    rw [NNReal.coe_sub herrOut.le]
    linarith
  have hδlower : aδ * hd.mu R ≤
      ((T - PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) : NNReal) : Real) *
        ((q : Real) / 2) := by
    calc
      aδ * hd.mu R = ((T : Real) / 2) * (qReal / 2) := by
        dsimp only [aδ, qReal]
        ring
      _ ≤ ((T - PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) : NNReal) : Real) *
          (qReal / 2) :=
        mul_le_mul_of_nonneg_right hmargin (div_nonneg hqReal.le (by norm_num))
      _ = ((T - PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) : NNReal) : Real) *
          ((q : Real) / 2) := rfl
  exact ⟨q, rfl, hqRadius, hqAcc, herrOut, hinvErr, hδlower⟩

end NormalRadiusProfile

end RawPhaseSmallness

section ControlledPhaseSmallness

variable [InnerProductSpace Real E] [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

omit [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)] [I.Boundaryless] in
@[simp] theorem chartPhaseK_zero
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) {p : M}
    {c : NormalBallChart (I := I) p} (b : c.MetricBounds g) :
    chartPhaseK g b 0 = 0 := by
  apply NNReal.eq
  simp [chartPhaseK]
  rfl

omit [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)] [I.Boundaryless] in
theorem chartPhaseK_cont
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) {p : M}
    {c : NormalBallChart (I := I) p} (b : c.MetricBounds g) :
    Continuous (chartPhaseK g b) := by
  unfold chartPhaseK
  apply Continuous.subtype_mk
  fun_prop

omit [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)] [I.Boundaryless] in
theorem chartPhaseK_lim
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) {p : M}
    {c : NormalBallChart (I := I) p} (b : c.MetricBounds g) :
    Tendsto (chartPhaseK g b) (nhds 0) (nhds 0) := by
  have hcont : Tendsto (chartPhaseK g b) (nhds (0 : NNReal))
      (nhds (chartPhaseK g b 0)) := (chartPhaseK_cont g b).continuousAt
  simpa using hcont

omit [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)] [I.Boundaryless] in
theorem chartPhaseErr_lim
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (g : SmoothRiemannianMetric I M) {p : M}
    {c : NormalBallChart (I := I) p} (b : c.MetricBounds g) :
    Tendsto (fun R ↦ PhaseFlow.phaseErr (chartPhaseK g b R))
      (nhds 0) (nhds 0) :=
  PhaseFlow.phaseErr_tendsto.comp (chartPhaseK_lim g b)

omit [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)] [I.Boundaryless] in
theorem chartPhaseErr_lt_ev
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [hSigma : SigmaCompactSpace M] [hT2 : T2Space M]
    [hTangentT2 : T2Space (TangentBundle I M)]
    (g : SmoothRiemannianMetric I M) {p : M}
    {c : NormalBallChart (I := I) p} (b : c.MetricBounds g)
    {eps : NNReal} (heps : 0 < eps) :
    ∀ᶠ R in nhds 0, PhaseFlow.phaseErr (chartPhaseK g b R) < eps := by
  let _ := hSigma
  let _ := hT2
  let _ := hTangentT2
  exact chartPhaseErr_lim g b (Iio_mem_nhds heps)

omit [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)] [I.Boundaryless] in
theorem exists_chart_q_lt
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
    [T2Space (TangentBundle I M)]
    (g : SmoothRiemannianMetric I M) {p : M}
    {c : NormalBallChart (I := I) p} (b : c.MetricBounds g)
    {r : Real} (hr : 0 < r) {eps : NNReal} (heps : 0 < eps) :
    ∃ q : NNReal, 0 < q ∧
      4 * (q : Real) < r ∧
      3 * b.C 1 * (2 * (q : Real)) ^ 2 ≤ (q : Real) ∧
      PhaseFlow.phaseErr (chartPhaseK g b (2 * q)) < eps := by
  have htwo : Tendsto (fun q : NNReal ↦ 2 * q) (nhds 0) (nhds 0) := by
    have hcont : Continuous (fun q : NNReal ↦ 2 * q) :=
      continuous_const.mul continuous_id
    have hAt : Tendsto (fun q : NNReal ↦ 2 * q) (nhds (0 : NNReal))
        (nhds ((fun q : NNReal ↦ 2 * q) 0)) := hcont.continuousAt
    simpa using hAt
  have herrEv : ∀ᶠ q : NNReal in nhds 0,
      PhaseFlow.phaseErr (chartPhaseK g b (2 * q)) < eps :=
    htwo (chartPhaseErr_lt_ev g b heps)
  obtain ⟨δ, hδ, herr⟩ := Metric.eventually_nhds_iff_ball.mp herrEv
  let C : Real := b.C 1
  have hC : 0 ≤ C := b.C_nonneg 1
  let accelBound : Real := 1 / (24 * (C + 1))
  have hden : 0 < 24 * (C + 1) := mul_pos (by norm_num) (by linarith)
  have haccelBound : 0 < accelBound := one_div_pos.mpr hden
  let qReal : Real := min (δ / 4) (min (r / 8) accelBound)
  have hqReal : 0 < qReal := by
    dsimp only [qReal]
    exact lt_min (div_pos hδ (by norm_num))
      (lt_min (div_pos hr (by norm_num)) haccelBound)
  let q : NNReal := ⟨qReal, hqReal.le⟩
  have hqδ : qReal ≤ δ / 4 := min_le_left _ _
  have hqRadius : qReal ≤ r / 8 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hqAccel : qReal ≤ accelBound :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hqBall : q ∈ Metric.ball (0 : NNReal) δ := by
    rw [Metric.mem_ball, NNReal.dist_eq]
    change |qReal - 0| < δ
    rw [sub_zero, abs_of_pos hqReal]
    exact hqδ.trans_lt (div_lt_self hδ (by norm_num))
  have herrQ : PhaseFlow.phaseErr (chartPhaseK g b (2 * q)) < eps :=
    herr q hqBall
  have hqRadius' : 4 * qReal < r := by
    nlinarith
  have hqProd : qReal * (24 * (C + 1)) ≤ 1 := by
    apply (le_div_iff₀ hden).mp
    simpa only [accelBound, one_div] using hqAccel
  have hlinear : 12 * C * qReal ≤ 1 := by
    nlinarith
  have hmul : 0 ≤ qReal * (1 - 12 * C * qReal) :=
    mul_nonneg hqReal.le (sub_nonneg.mpr hlinear)
  refine ⟨q, ?_, ?_, ?_, herrQ⟩
  · exact_mod_cast hqReal
  · change 4 * qReal < r
    exact hqRadius'
  · change 3 * C * (2 * qReal) ^ 2 ≤ qReal
    nlinarith

omit [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)] [I.Boundaryless] in
theorem exists_chart_biq_lt
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
    [T2Space (TangentBundle I M)]
    (g : SmoothRiemannianMetric I M) {p : M}
    {c : NormalBallChart (I := I) p} (b : c.MetricBounds g)
    {r : Real} (hr : 0 < r) {eps : NNReal} (heps : 0 < eps) :
    ∃ q : NNReal, 0 < q ∧
      6 * (q : Real) < r ∧
      3 * b.C 1 * (2 * (q : Real)) ^ 2 ≤
        (2 / 3 : Real) * (q : Real) ∧
      PhaseFlow.phaseErr (chartPhaseK g b (2 * q)) < eps := by
  have htwo : Tendsto (fun q : NNReal ↦ 2 * q) (nhds 0) (nhds 0) := by
    have hcont : Continuous (fun q : NNReal ↦ 2 * q) :=
      continuous_const.mul continuous_id
    have hAt : Tendsto (fun q : NNReal ↦ 2 * q) (nhds (0 : NNReal))
        (nhds ((fun q : NNReal ↦ 2 * q) 0)) := hcont.continuousAt
    simpa using hAt
  have herrEv : ∀ᶠ q : NNReal in nhds 0,
      PhaseFlow.phaseErr (chartPhaseK g b (2 * q)) < eps :=
    htwo (chartPhaseErr_lt_ev g b heps)
  obtain ⟨epsBall, hepsBall, herr⟩ :=
    Metric.eventually_nhds_iff_ball.mp herrEv
  let C : Real := b.C 1
  have hC : 0 ≤ C := b.C_nonneg 1
  let accelBound : Real := 1 / (18 * (C + 1))
  have hden : 0 < 18 * (C + 1) := mul_pos (by norm_num) (by linarith)
  have haccelBound : 0 < accelBound := one_div_pos.mpr hden
  let qReal : Real := min (epsBall / 4) (min (r / 12) accelBound)
  have hqReal : 0 < qReal := by
    dsimp only [qReal]
    exact lt_min (div_pos hepsBall (by norm_num))
      (lt_min (div_pos hr (by norm_num)) haccelBound)
  let q : NNReal := ⟨qReal, hqReal.le⟩
  have hqEps : qReal ≤ epsBall / 4 := min_le_left _ _
  have hqRadius : qReal ≤ r / 12 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hqAccel : qReal ≤ accelBound :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hqBall : q ∈ Metric.ball (0 : NNReal) epsBall := by
    rw [Metric.mem_ball, NNReal.dist_eq]
    change |qReal - 0| < epsBall
    rw [sub_zero, abs_of_pos hqReal]
    exact hqEps.trans_lt (div_lt_self hepsBall (by norm_num))
  have herrQ : PhaseFlow.phaseErr (chartPhaseK g b (2 * q)) < eps :=
    herr q hqBall
  have hqRadius' : 6 * qReal < r := by
    nlinarith
  have hqProd : qReal * (18 * (C + 1)) ≤ 1 := by
    apply (le_div_iff₀ hden).mp
    simpa only [accelBound, one_div] using hqAccel
  have hlinear : 18 * C * qReal ≤ 1 := by
    nlinarith
  have hcoef : 12 * C * qReal ≤ (2 / 3 : Real) := by
    nlinarith
  have hmul : 0 ≤ qReal * ((2 / 3 : Real) - 12 * C * qReal) :=
    mul_nonneg hqReal.le (sub_nonneg.mpr hcoef)
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hqReal
  · change 6 * qReal < r
    exact hqRadius'
  · change 3 * C * (2 * qReal) ^ 2 ≤ (2 / 3 : Real) * qReal
    nlinarith
  · exact herrQ

omit [FiniteDimensional Real E] [CompleteSpace E] [I.Boundaryless] in
theorem exists_chart_biq
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
    [T2Space (TangentBundle I M)]
    (g : SmoothRiemannianMetric I M) {p : M}
    {c : NormalBallChart (I := I) p} (b : c.MetricBounds g)
    {r : Real} (hr : 0 < r) :
    ∃ q : NNReal, 0 < q ∧
      6 * (q : Real) < r ∧
      3 * b.C 1 * (2 * (q : Real)) ^ 2 ≤
        (2 / 3 : Real) * (q : Real) ∧
      PhaseFlow.phaseErr (chartPhaseK g b (2 * q)) <
        ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))‖₊⁻¹ := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E)))
  exact exists_chart_biq_lt (I := I) g b hr
    (PhaseFlow.freeDiagInv_pos (E := E))

omit [FiniteDimensional Real E] [CompleteSpace E] [I.Boundaryless] in
theorem exists_chart_biq_inv
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
    [T2Space (TangentBundle I M)]
    (g : SmoothRiemannianMetric I M) {p : M}
    {c : NormalBallChart (I := I) p} (b : c.MetricBounds g)
    {r : Real} (hr : 0 < r) :
    let N : NNReal :=
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊
    let T : NNReal := N⁻¹
    ∃ q : NNReal, 0 < q ∧
      6 * (q : Real) < r ∧
      3 * b.C 1 * (2 * (q : Real)) ^ 2 ≤
        (2 / 3 : Real) * (q : Real) ∧
      PhaseFlow.phaseErr (chartPhaseK g b (2 * q)) < T ∧
      N * (T - PhaseFlow.phaseErr (chartPhaseK g b (2 * q)))⁻¹ *
          PhaseFlow.phaseErr (chartPhaseK g b (2 * q)) < 1 / 24 := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E)))
  let N : NNReal :=
    ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
      (E × E) →L[Real] (E × E))‖₊
  let T : NNReal := N⁻¹
  have hT : 0 < T := PhaseFlow.freeDiagInv_pos (E := E)
  let epsInv : NNReal := T / (48 * (N + 1))
  have hepsInv : 0 < epsInv := by
    dsimp only [epsInv]
    exact div_pos hT (mul_pos (by norm_num) (by positivity))
  obtain ⟨q, hq, hqWide, hqAccel, herrQ⟩ :=
    exists_chart_biq_lt (I := I) g b hr hepsInv
  have hN1 : (1 : NNReal) ≤ N + 1 := by
    exact le_add_of_nonneg_left N.2
  have hden_ge : (2 : NNReal) ≤ 48 * (N + 1) := by
    calc
      (2 : NNReal) = 2 * 1 := by norm_num
      _ ≤ 2 * (N + 1) := mul_le_mul_of_nonneg_left hN1 (by norm_num)
      _ ≤ 48 * (N + 1) :=
        mul_le_mul_of_nonneg_right (by norm_num) (N + 1).2
  have heps_le : epsInv ≤ T / 2 := by
    dsimp only [epsInv]
    exact div_le_div_of_nonneg_left T.2 (by norm_num) hden_ge
  have herrHalf :
      PhaseFlow.phaseErr (chartPhaseK g b (2 * q)) < T / 2 :=
    herrQ.trans_le heps_le
  have herr :
      PhaseFlow.phaseErr (chartPhaseK g b (2 * q)) < T :=
    herrHalf.trans (half_lt_self hT)
  have hinvErr :
      N * (T - PhaseFlow.phaseErr (chartPhaseK g b (2 * q)))⁻¹ *
          PhaseFlow.phaseErr (chartPhaseK g b (2 * q)) < 1 / 24 := by
    let cErr : NNReal := PhaseFlow.phaseErr (chartPhaseK g b (2 * q))
    have hdenInv : 0 < 48 * (N + 1) :=
      mul_pos (by norm_num) (by positivity)
    have hsmall : cErr * (48 * (N + 1)) < T := by
      apply (lt_div_iff₀ hdenInv).mp
      simpa only [cErr, epsInv] using herrQ
    have hfac : 24 * N + 1 ≤ 48 * (N + 1) := by
      nlinarith [N.2]
    have hcFac : cErr * (24 * N + 1) < T :=
      (mul_le_mul_of_nonneg_left hfac cErr.2).trans_lt hsmall
    have honeFac : (1 : NNReal) ≤ 24 * N + 1 := by
      exact le_add_of_nonneg_left (mul_nonneg (by norm_num) N.2)
    have hct : cErr < T := by
      calc
        cErr = cErr * 1 := by rw [mul_one]
        _ ≤ cErr * (24 * N + 1) :=
          mul_le_mul_of_nonneg_left honeFac cErr.2
        _ < T := hcFac
    have hdiff : 0 < T - cErr := tsub_pos_iff_lt.mpr hct
    have hnum : 24 * (N * cErr) < T - cErr := by
      rw [lt_tsub_iff_right]
      calc
        24 * (N * cErr) + cErr = cErr * (24 * N + 1) := by ring
        _ < T := hcFac
    rw [show N * (T - cErr)⁻¹ * cErr = (N * cErr) / (T - cErr) by
      rw [div_eq_mul_inv]
      ring]
    rw [div_lt_iff₀ hdiff]
    rw [show (1 / 24 : NNReal) * (T - cErr) = (T - cErr) / 24 by ring]
    exact (lt_div_iff₀ (by norm_num : (0 : NNReal) < 24)).2 <| by
      simpa only [mul_comm] using hnum
  exact ⟨q, hq, hqWide, hqAccel, herr, hinvErr⟩

end ControlledPhaseSmallness

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Phase/Smallness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Phase/EndpointInverse.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

universe u uE uH

open Filter Set Topology Metric
open scoped Manifold ContDiff NNReal Topology

namespace DifferentialGeometry
namespace CheegerGromovCompactness

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

theorem exists_normal_q
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordMetricBounds (I := I) X) {r : Real} (hr : 0 < r) :
    ∃ q : NNReal, 0 < q ∧
      4 * (q : Real) < r ∧
      3 * h.metricC 1 * (2 * (q : Real)) ^ 2 ≤ (q : Real) ∧
      PhaseFlow.phaseErr (normalPhaseK h (2 * q)) <
        ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))‖₊⁻¹ := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E)))
  let threshold : NNReal :=
    ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
      (E × E) →L[Real] (E × E))‖₊⁻¹
  have hthreshold : 0 < threshold := PhaseFlow.freeDiagInv_pos (E := E)
  have htwo : Tendsto (fun q : NNReal ↦ 2 * q) (nhds 0) (nhds 0) := by
    have hcont : Continuous (fun q : NNReal ↦ 2 * q) :=
      continuous_const.mul continuous_id
    have hAt : Tendsto (fun q : NNReal ↦ 2 * q) (nhds (0 : NNReal))
        (nhds ((fun q : NNReal ↦ 2 * q) 0)) := hcont.continuousAt
    simpa using hAt
  have herrEv : ∀ᶠ q : NNReal in nhds 0,
      PhaseFlow.phaseErr (normalPhaseK h (2 * q)) < threshold :=
    htwo (normalPhaseErr_lt_ev (I := I) h hthreshold)
  obtain ⟨eps, heps, herr⟩ := Metric.eventually_nhds_iff_ball.mp herrEv
  let C : Real := h.metricC 1
  have hC : 0 ≤ C := h.metricC_nonneg 1
  let accelBound : Real := 1 / (24 * (C + 1))
  have hden : 0 < 24 * (C + 1) := mul_pos (by norm_num) (by linarith)
  have haccelBound : 0 < accelBound := one_div_pos.mpr hden
  let qReal : Real := min (eps / 4) (min (r / 8) accelBound)
  have hqReal : 0 < qReal := by
    dsimp only [qReal]
    exact lt_min (div_pos heps (by norm_num))
      (lt_min (div_pos hr (by norm_num)) haccelBound)
  let q : NNReal := ⟨qReal, hqReal.le⟩
  have hqEps : qReal ≤ eps / 4 := by
    exact min_le_left _ _
  have hqRadius : qReal ≤ r / 8 := by
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hqAccel : qReal ≤ accelBound := by
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hqBall : q ∈ Metric.ball (0 : NNReal) eps := by
    rw [Metric.mem_ball, NNReal.dist_eq]
    change |qReal - 0| < eps
    rw [sub_zero, abs_of_pos hqReal]
    exact hqEps.trans_lt (div_lt_self heps (by norm_num))
  have herrQ : PhaseFlow.phaseErr (normalPhaseK h (2 * q)) < threshold :=
    herr q hqBall
  have hqRadius' : 4 * qReal < r := by
    nlinarith
  have hqProd : qReal * (24 * (C + 1)) ≤ 1 := by
    apply (le_div_iff₀ hden).mp
    simpa only [accelBound, one_div] using hqAccel
  have hlinear : 12 * C * qReal ≤ 1 := by
    nlinarith
  have hmul : 0 ≤ qReal * (1 - 12 * C * qReal) :=
    mul_nonneg hqReal.le (sub_nonneg.mpr hlinear)
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hqReal
  · change 4 * qReal < r
    exact hqRadius'
  · change 3 * C * (2 * qReal) ^ 2 ≤ qReal
    nlinarith
  · simpa only [threshold] using herrQ

theorem exists_normal_inv
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordMetricBounds (I := I) X)
    (k : Nat) (x : (X.obj k).M) {r : Real} (hr : 0 < r)
    (hrMetric : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) (h.radius k x))
    (hrQuarter :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
      Metric.ball (0 : E) r ⊆ Metric.ball (0 : E)
        (Geometry.Riemannian.expMapC2Radius (I := I) (X.obj k).metric x / 4)) :
    ∃ (q : NNReal) (Φ : (E × E) → Real → E × E)
        (e : OpenPartialHomeomorph (E × E) (E × E)) (δ : Real),
      0 < q ∧
      4 * (q : Real) < r ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, Φ z 0 = z) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q,
        ContinuousOn (Φ z) (Icc 0 1)) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Ico 0 1,
        HasDerivWithinAt (Φ z)
          (PhaseFlow.phaseField (normalAccel (I := I) (X.obj k) x) (Φ z t))
          (Ici t) t) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc 0 1,
        Φ z t ∈ normalPhaseBox r (2 * q)) ∧
      0 < δ ∧
      e.source = Metric.ball (0 : E × E) q ∧
      (e : E × E → E × E) = (fun z ↦ (z.1, (Φ z 1).1)) ∧
      Metric.closedBall ((fun z ↦ (z.1, (Φ z 1).1)) 0) δ ⊆ e.target := by
  obtain ⟨q, hq, hqRadius, hqAccel, herr⟩ :=
    exists_normal_q (I := I) h hr
  obtain ⟨Φ, hΦ0, hΦcont, hΦderiv, hΦbox, happrox⟩ :=
    exists_normalFlow (I := I) h k x hrMetric hrQuarter q hq hqRadius hqAccel
  obtain ⟨e, δ, hδ, hsource, hcoe, htarget, _⟩ :=
    PhaseFlow.exists_quant_inv hq happrox herr
  exact ⟨q, Φ, e, δ, hq, hqRadius, hΦ0, hΦcont, hΦderiv, hΦbox,
    hδ, hsource, hcoe, htarget⟩

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Phase/EndpointInverse.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/LocalGeometry.lean ======
section



open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set TopologicalSpace
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

def normalQuarter
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    Opens E := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact ⟨Metric.ball (0 : E)
    (expMapC2Radius (I := I) Y.metric x / 4), Metric.isOpen_ball⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem normalQuarter_sub
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    (normalQuarter (I := I) Y x : Set E) ⊆
      (normalExpPD (I := I) Y x).source := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  rw [normalExpPD_source]
  exact normalInner_sub (I := I) Y x

def normalQuarterImage
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    Opens Y.M := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact ⟨(normalExpPD (I := I) Y x : E → Y.M) ''
      (normalQuarter (I := I) Y x : Set E),
    image_opens_isOpen (normalExpPD (I := I) Y x)
      (normalQuarter_sub (I := I) Y x)⟩

noncomputable def normalQuarterDiffeo
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    Diffeomorph 𝓘(Real, E) I (normalQuarter (I := I) Y x)
      (normalQuarterImage (I := I) Y x) (∞ : WithTop ℕ∞) := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  unfold normalQuarterImage
  exact PartialDiffeomorph.toOpensDiffeo (normalExpPD (I := I) Y x)
    (normalQuarter_sub (I := I) Y x)

omit [NeZero (Module.finrank ℝ E)] in
theorem normalQuarterSigma
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    SigmaCompactSpace (normalQuarter (I := I) Y x) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : LocallyCompactSpace (normalQuarter (I := I) Y x) :=
    (normalQuarter (I := I) Y x).2.locallyCompactSpace
  infer_instance

omit [NeZero (Module.finrank ℝ E)] in
theorem normalQuarterImageSigma
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    SigmaCompactSpace (normalQuarterImage (I := I) Y x) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : SigmaCompactSpace (normalQuarter (I := I) Y x) :=
    normalQuarterSigma (I := I) Y x
  apply isSigmaCompact_univ_iff.mp
  have hrange : Set.range (normalQuarterDiffeo (I := I) Y x :
      normalQuarter (I := I) Y x → normalQuarterImage (I := I) Y x) =
      Set.univ := Set.range_eq_univ.mpr
        (normalQuarterDiffeo (I := I) Y x).surjective
  rw [← hrange]
  exact isSigmaCompact_range (normalQuarterDiffeo (I := I) Y x).continuous

omit [NeZero (Module.finrank ℝ E)] in
theorem quarterDiffeo_apply
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (z : normalQuarter (I := I) Y x) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    ((normalQuarterDiffeo (I := I) Y x z :
      normalQuarterImage (I := I) Y x) : Y.M) =
      expMapDiffeo (I := I) Y.metric x (z : E) := by
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem quarterDiffeo_mfd
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (z : normalQuarter (I := I) Y x) (v : E) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    mfderiv 𝓘(Real, E) I
        (normalQuarterDiffeo (I := I) Y x :
          normalQuarter (I := I) Y x → normalQuarterImage (I := I) Y x) z
        ((tangentSpaceModelContinuousLinearEquiv
          (I := modelWithCornersSelf Real E) z).symm v) =
      mfderiv 𝓘(Real, E) I
        (fun u : E ↦ expMapDiffeo (I := I) Y.metric x u) (z : E)
        ((tangentSpaceModelContinuousLinearEquiv
          (I := modelWithCornersSelf Real E) (z : E)).symm v) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  have h := PartialDiffeomorph.mfderiv_toOpensDiffeo
    (normalExpPD (I := I) Y x) (normalQuarter_sub (I := I) Y x) z
      ((tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real E) z).symm v)
  exact h

omit [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)] in
private theorem metric_ext
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(Real, E) ∞ M]
    {g g' : SmoothRiemannianMetric 𝓘(Real, E) M}
    (h : ∀ (z : M) (v w : E),
      g.inner z
          ((tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) z).symm v)
          ((tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) z).symm w) =
        g'.inner z
          ((tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) z).symm v)
          ((tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) z).symm w)) : g = g' := by
  obtain ⟨i₁, s₁, p₁, b₁, c₁⟩ := g
  obtain ⟨i₂, s₂, p₂, b₂, c₂⟩ := g'
  have hi : i₁ = i₂ :=
    funext fun z => ContinuousLinearMap.ext fun v =>
      ContinuousLinearMap.ext fun w => by
        simpa using h z
          (tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) z v)
          (tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) z w)
  subst hi
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem normalTotal_quarter
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : SigmaCompactSpace (normalQuarter (I := I) Y x) :=
      normalQuarterSigma (I := I) Y x
    letI : SigmaCompactSpace (normalQuarterImage (I := I) Y x) :=
      normalQuarterImageSigma (I := I) Y x
    (normalTotal (I := I) Y x).restrictOpen (I := 𝓘(Real, E))
        (normalQuarter (I := I) Y x) =
      Diffeomorph.pullbackMetricCross
        (Y.metric.restrictOpen (I := I) (normalQuarterImage (I := I) Y x))
        (normalQuarterDiffeo (I := I) Y x) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : SigmaCompactSpace (normalQuarter (I := I) Y x) :=
    normalQuarterSigma (I := I) Y x
  let : SigmaCompactSpace (normalQuarterImage (I := I) Y x) :=
    normalQuarterImageSigma (I := I) Y x
  apply metric_ext (M := normalQuarter (I := I) Y x)
  intro z v w
  have hv : (show TangentSpace (modelWithCornersSelf Real E) (z : E) from
      (tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real E) z).symm v) =
        (tangentSpaceModelContinuousLinearEquiv
          (I := modelWithCornersSelf Real E) (z : E)).symm v := by
    apply (tangentSpaceModelContinuousLinearEquiv
      (I := modelWithCornersSelf Real E) (z : E)).injective
    simp only [      tangentSpaceModelContinuousLinearEquiv_symm_apply]
  have hw : (show TangentSpace (modelWithCornersSelf Real E) (z : E) from
      (tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real E) z).symm w) =
        (tangentSpaceModelContinuousLinearEquiv
          (I := modelWithCornersSelf Real E) (z : E)).symm w := by
    apply (tangentSpaceModelContinuousLinearEquiv
      (I := modelWithCornersSelf Real E) (z : E)).injective
    simp only [      tangentSpaceModelContinuousLinearEquiv_symm_apply]
  rw [SmoothRiemannianMetric.restrictOpen_inner,
    Diffeomorph.pullbackMetricCross_inner,
    SmoothRiemannianMetric.restrictOpen_inner]
  rw [quarterDiffeo_apply, quarterDiffeo_mfd, quarterDiffeo_mfd]
  calc
    _ = normalCoordMetric (I := I) Y x (z : E) v w := by
      have hinner :
          (normalTotal (I := I) Y x).inner (z : E)
              (show TangentSpace (modelWithCornersSelf Real E) (z : E) from
                (tangentSpaceModelContinuousLinearEquiv
                  (I := modelWithCornersSelf Real E) z).symm v)
              (show TangentSpace (modelWithCornersSelf Real E) (z : E) from
                (tangentSpaceModelContinuousLinearEquiv
                  (I := modelWithCornersSelf Real E) z).symm w) =
            (normalTotal (I := I) Y x).inner (z : E)
              ((tangentSpaceModelContinuousLinearEquiv
                (I := modelWithCornersSelf Real E) (z : E)).symm v)
              ((tangentSpaceModelContinuousLinearEquiv
                (I := modelWithCornersSelf Real E) (z : E)).symm w) := by
        rw [hv, hw]
      exact hinner.trans (normalTotal_inner (I := I) Y x (z : E) z.2 v w)
    _ = _ := normal_coord_metric_apply (I := I) Y x (z : E) v w

omit [NeZero (Module.finrank ℝ E)] in
theorem normal_cov_map
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : SigmaCompactSpace (normalQuarter (I := I) Y x) :=
      normalQuarterSigma (I := I) Y x
    letI : SigmaCompactSpace (normalQuarterImage (I := I) Y x) :=
      normalQuarterImageSigma (I := I) Y x
    ∀ (V : ContMDiffSection 𝓘(Real, E) E (∞ : WithTop ℕ∞)
          (TangentSpace 𝓘(Real, E) : E → Type _))
      (Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
          (TangentSpace I : Y.M → Type _))
      (z : normalQuarter (I := I) Y x) (v : E),
    (fun y : normalQuarterImage (I := I) Y x =>
        DifferentialGeometry.Geometry.Curvature.restrictOpenTangentSection (I := I)
          (normalQuarterImage (I := I) Y x) Z y) =ᶠ[
      nhds (normalQuarterDiffeo (I := I) Y x z)]
      (fun y : normalQuarterImage (I := I) Y x =>
        DifferentialGeometry.Geometry.Curvature.pushFwdSectionCross
          (I := 𝓘(Real, E)) (J := I)
          (normalQuarterDiffeo (I := I) Y x)
          (DifferentialGeometry.Geometry.Curvature.restrictOpenTangentSection
            (I := 𝓘(Real, E)) (normalQuarter (I := I) Y x) V) y) →
    mfderiv 𝓘(Real, E) I
        (fun u : E ↦ expMapDiffeo (I := I) Y.metric x u) (z : E)
        (((DifferentialGeometry.Geometry.Curvature.metricCov (I := 𝓘(Real, E))
          (M := E) (normalTotal (I := I) Y x)).toFun
          (fun u : E => V u) (z : E))
          (show TangentSpace (modelWithCornersSelf Real E) (z : E) from
            (tangentSpaceModelContinuousLinearEquiv
              (I := modelWithCornersSelf Real E) z).symm v)) =
      ((DifferentialGeometry.Geometry.Curvature.metricCov (I := I) (M := Y.M) Y.metric).toFun
        (fun y : Y.M => Z y)
        (expMapDiffeo (I := I) Y.metric x (z : E)))
        (mfderiv 𝓘(Real, E) I
          (fun u : E ↦ expMapDiffeo (I := I) Y.metric x u) (z : E)
          ((tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) (z : E)).symm v)) := by
  classical
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : SigmaCompactSpace (normalQuarter (I := I) Y x) :=
    normalQuarterSigma (I := I) Y x
  let : SigmaCompactSpace (normalQuarterImage (I := I) Y x) :=
    normalQuarterImageSigma (I := I) Y x
  intro V Z z v hEq
  let U := normalQuarter (I := I) Y x
  let W := normalQuarterImage (I := I) Y x
  let Phi := normalQuarterDiffeo (I := I) Y x
  let VU := DifferentialGeometry.Geometry.Curvature.restrictOpenTangentSection
    (I := 𝓘(Real, E)) U V
  let PW := DifferentialGeometry.Geometry.Curvature.pushFwdSectionCross
    (I := 𝓘(Real, E)) (J := I) Phi VU
  have hres := DifferentialGeometry.Geometry.Curvature.metricCov_restrictOpen_globalSection
    (I := 𝓘(Real, E)) (normalTotal (I := I) Y x) U V z
      ((tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real E) z).symm v)
  rw [normalTotal_quarter (I := I) Y x] at hres
  have hpull := DifferentialGeometry.Geometry.Curvature.metricCov_pullbackCross
    (I := 𝓘(Real, E)) (J := I)
    (Y.metric.restrictOpen (I := I) W) Phi VU z
      ((tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real E) z).symm v)
  have hfield :
      (DifferentialGeometry.Geometry.Curvature.metricCov (I := I) (M := W)
        (Y.metric.restrictOpen (I := I) W)).toFun
          (DifferentialGeometry.Geometry.Curvature.restrictOpenTangentField (I := I) W
            (fun y : Y.M => Z y)) (Phi z) =
        (DifferentialGeometry.Geometry.Curvature.metricCov (I := I) (M := W)
          (Y.metric.restrictOpen (I := I) W)).toFun
            (fun y : W => PW y) (Phi z) := by
    apply DifferentialGeometry.Geometry.Curvature.metricCov_congr_nhds
      (I := I) (M := W) (Y.metric.restrictOpen (I := I) W)
      (DifferentialGeometry.Geometry.Curvature.mdiffAt_restrictOpen_section (I := I) W Z (Phi z))
      (PW.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    change (fun y : W =>
        DifferentialGeometry.Geometry.Curvature.restrictOpenTangentSection
          (I := I) W Z y) =ᶠ[𝓝 (Phi z)] (fun y : W => PW y) at hEq
    exact hEq
  have htgt := DifferentialGeometry.Geometry.Curvature.metricCov_restrictOpen_globalSection
    (I := I) Y.metric W Z (Phi z)
      (mfderiv 𝓘(Real, E) I (Phi : U → W) z
        ((tangentSpaceModelContinuousLinearEquiv
          (I := modelWithCornersSelf Real E) z).symm v))
  have htoAmbient :
      ((DifferentialGeometry.Geometry.Curvature.metricCov (I := I) (M := W)
          (Y.metric.restrictOpen (I := I) W)).toFun
        (fun y : W => PW y) (Phi z))
        (mfderiv 𝓘(Real, E) I (Phi : U → W) z
          ((tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) z).symm v)) =
      ((DifferentialGeometry.Geometry.Curvature.metricCov (I := I) (M := Y.M) Y.metric).toFun
        (fun y : Y.M => Z y) (Phi z : Y.M))
        (mfderiv 𝓘(Real, E) I (Phi : U → W) z
          ((tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) z).symm v)) := by
    rw [← hfield]
    exact htgt
  have hpbAmbient := htoAmbient
  rw [← hpull] at hpbAmbient
  let c : TangentSpace (modelWithCornersSelf Real E) (z : E) :=
    ((DifferentialGeometry.Geometry.Curvature.metricCov
      (I := modelWithCornersSelf Real E)
      (M := E) (normalTotal (I := I) Y x)).toFun
      (fun u : E => V u) (z : E))
      (show TangentSpace (modelWithCornersSelf Real E) (z : E) from
        (tangentSpaceModelContinuousLinearEquiv
          (I := modelWithCornersSelf Real E) z).symm v)
  let cm : E := show E from c
  have hcz :
      (tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real E) z).symm cm =
        (show TangentSpace (modelWithCornersSelf Real E) z from c) := by
    apply (tangentSpaceModelContinuousLinearEquiv
      (I := modelWithCornersSelf Real E) z).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change cm = (show E from c)
    rfl
  have hcbase :
      (tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real E) (z : E)).symm cm = c := by
    apply (tangentSpaceModelContinuousLinearEquiv
      (I := modelWithCornersSelf Real E) (z : E)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change cm = (show E from c)
    rfl
  have hresC := hres
  change _ = (show TangentSpace (modelWithCornersSelf Real E) z from c) at hresC
  have hleftRaw := quarterDiffeo_mfd (I := I) Y x z cm
  have hleft :
      mfderiv (modelWithCornersSelf Real E) I
          (normalQuarterDiffeo (I := I) Y x :
            normalQuarter (I := I) Y x → normalQuarterImage (I := I) Y x) z
          (show TangentSpace (modelWithCornersSelf Real E) z from c) =
        mfderiv (modelWithCornersSelf Real E) I
          (fun u : E ↦ expMapDiffeo (I := I) Y.metric x u) (z : E) c := by
    rw [hcz, hcbase] at hleftRaw
    exact hleftRaw
  have hdir := quarterDiffeo_mfd (I := I) Y x z v
  have hbase := quarterDiffeo_apply (I := I) Y x z
  change mfderiv (modelWithCornersSelf Real E) I
      (fun u : E ↦ expMapDiffeo (I := I) Y.metric x u) (z : E) c = _
  rw [← hleft, ← hresC, ← hdir, ← hbase]
  exact hpbAmbient

omit [NeZero (Module.finrank ℝ E)] in
theorem normalGeo_map
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (gamma : Real → E) (s : Set Real) (hs : IsOpen s)
    (hmem : ∀ t ∈ s, gamma t ∈ (normalQuarter (I := I) Y x : Set E))
    (hgamma : ContMDiffOn 𝓘(Real, Real) 𝓘(Real, E) ∞ gamma s)
    (hgeo : Geometry.Riemannian.Geodesic.IsGeodesicOn (I := 𝓘(Real, E))
      (normalTotal (I := I) Y x) gamma s) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    Geometry.Riemannian.Geodesic.IsGeodesicOn (I := I) Y.metric
      (fun t ↦ expMapDiffeo (I := I) Y.metric x (gamma t)) s := by
  classical
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : SigmaCompactSpace (normalQuarter (I := I) Y x) :=
    normalQuarterSigma (I := I) Y x
  let : SigmaCompactSpace (normalQuarterImage (I := I) Y x) :=
    normalQuarterImageSigma (I := I) Y x
  let z0 : normalQuarter (I := I) Y x := ⟨0, by
    change (0 : E) ∈ Metric.ball (0 : E)
      (expMapC2Radius (I := I) Y.metric x / 4)
    rw [Metric.mem_ball, dist_self]
    exact div_pos (expMapC2Radius_pos (I := I) Y.metric x) (by norm_num)⟩
  let gammaQ : Real → normalQuarter (I := I) Y x := fun t ↦
    if ht : t ∈ s then ⟨gamma t, hmem t ht⟩ else z0
  have hval : ∀ t ∈ s, (gammaQ t : E) = gamma t := by
    intro t ht
    simp only [gammaQ, dite_eq_left ht]
  have hbaseSmooth : ContMDiffOn 𝓘(Real, Real) 𝓘(Real, E) ∞
      (fun t ↦ (gammaQ t : E)) s :=
    hgamma.congr hval
  have hqSmooth : ContMDiffOn 𝓘(Real, Real) 𝓘(Real, E) ∞ gammaQ s := by
    intro t ht
    exact (codRestr_contMDiffAt (I := 𝓘(Real, Real)) (J := 𝓘(Real, E))
      (V := normalQuarter (I := I) Y x) (f := fun r ↦ (gammaQ r : E))
      (fun r ↦ (gammaQ r).2)
      ((hbaseSmooth t ht).contMDiffAt (hs.mem_nhds ht))).contMDiffWithinAt
  have hqGeoAmbient : Geometry.Riemannian.Geodesic.IsGeodesicOn
      (I := 𝓘(Real, E)) (normalTotal (I := I) Y x)
      (fun t ↦ (gammaQ t : E)) s := by
    intro t ht
    have hev : (fun r ↦ (gammaQ r : E)) =ᶠ[nhds t] gamma :=
      (Set.EqOn.eventuallyEq_of_mem hval (hs.mem_nhds ht))
    exact Geometry.Riemannian.Geodesic.HasGeodesicEquationAt.congr_of_eventuallyEq_at
      (hval t ht) hev (hgeo t ht)
  have hqGeoRestr : Geometry.Riemannian.Geodesic.IsGeodesicOn
      (I := 𝓘(Real, E))
      ((normalTotal (I := I) Y x).restrictOpen (I := 𝓘(Real, E))
        (normalQuarter (I := I) Y x)) gammaQ s :=
    (Geometry.Riemannian.Geodesic.geodesicOn_open_iff
      (I := 𝓘(Real, E)) (normalTotal (I := I) Y x)
      (normalQuarter (I := I) Y x) gammaQ s).2 hqGeoAmbient
  rw [normalTotal_quarter (I := I) Y x] at hqGeoRestr
  have hmapRestr := Geometry.Riemannian.Geodesic.geodesicOn_mapLocal
    (I := 𝓘(Real, E)) (J := I)
    (Y.metric.restrictOpen (I := I) (normalQuarterImage (I := I) Y x))
    (normalQuarterDiffeo (I := I) Y x) gammaQ s hs hqSmooth hqGeoRestr
  have hmapAmbient : Geometry.Riemannian.Geodesic.IsGeodesicOn (I := I)
      Y.metric
      (fun t ↦ ((normalQuarterDiffeo (I := I) Y x (gammaQ t) :
        normalQuarterImage (I := I) Y x) : Y.M)) s :=
    (Geometry.Riemannian.Geodesic.geodesicOn_open_iff (I := I) Y.metric
      (normalQuarterImage (I := I) Y x)
      (fun t ↦ normalQuarterDiffeo (I := I) Y x (gammaQ t)) s).1 hmapRestr
  intro t ht
  have hev : (fun r ↦ expMapDiffeo (I := I) Y.metric x (gamma r)) =ᶠ[nhds t]
      (fun r ↦ ((normalQuarterDiffeo (I := I) Y x (gammaQ r) :
        normalQuarterImage (I := I) Y x) : Y.M)) := by
    filter_upwards [hs.mem_nhds ht] with r hr
    rw [← hval r hr]
    exact (quarterDiffeo_apply (I := I) Y x (gammaQ r)).symm
  exact Geometry.Riemannian.Geodesic.HasGeodesicEquationAt.congr_of_eventuallyEq_at
    hev.self_of_nhds hev (hmapAmbient t ht)

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/LocalGeometry.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Phase/Endpoint.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Filter Set Bundle Manifold
open scoped Manifold ContDiff ENNReal NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

private theorem exists_smooth_q
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordMetricBounds (I := I) X) {r : Real} (hr : 0 < r) :
    ∃ q : NNReal, 0 < q ∧
      6 * (q : Real) < r ∧
      3 * h.metricC 1 * (2 * (q : Real)) ^ 2 ≤
        (2 / 3 : Real) * (q : Real) ∧
      PhaseFlow.phaseErr (normalPhaseK h (2 * q)) <
        ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))‖₊⁻¹ := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E)))
  let threshold : NNReal :=
    ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
      (E × E) →L[Real] (E × E))‖₊⁻¹
  have hthreshold : 0 < threshold := PhaseFlow.freeDiagInv_pos (E := E)
  have htwo : Tendsto (fun q : NNReal ↦ 2 * q) (nhds 0) (nhds 0) := by
    have hcont : Continuous (fun q : NNReal ↦ 2 * q) :=
      continuous_const.mul continuous_id
    have hAt : Tendsto (fun q : NNReal ↦ 2 * q) (nhds (0 : NNReal))
        (nhds ((fun q : NNReal ↦ 2 * q) 0)) := hcont.continuousAt
    simpa using hAt
  have herrEv : ∀ᶠ q : NNReal in nhds 0,
      PhaseFlow.phaseErr (normalPhaseK h (2 * q)) < threshold :=
    htwo (normalPhaseErr_lt_ev (I := I) h hthreshold)
  obtain ⟨eps, heps, herr⟩ := Metric.eventually_nhds_iff_ball.mp herrEv
  let C : Real := h.metricC 1
  have hC : 0 ≤ C := h.metricC_nonneg 1
  let accelBound : Real := 1 / (18 * (C + 1))
  have hden : 0 < 18 * (C + 1) := mul_pos (by norm_num) (by linarith)
  have haccelBound : 0 < accelBound := one_div_pos.mpr hden
  let qReal : Real := min (eps / 4) (min (r / 12) accelBound)
  have hqReal : 0 < qReal := by
    dsimp only [qReal]
    exact lt_min (div_pos heps (by norm_num))
      (lt_min (div_pos hr (by norm_num)) haccelBound)
  let q : NNReal := ⟨qReal, hqReal.le⟩
  have hqEps : qReal ≤ eps / 4 := min_le_left _ _
  have hqRadius : qReal ≤ r / 12 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hqAccel : qReal ≤ accelBound :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hqBall : q ∈ Metric.ball (0 : NNReal) eps := by
    rw [Metric.mem_ball, NNReal.dist_eq]
    change |qReal - 0| < eps
    rw [sub_zero, abs_of_pos hqReal]
    exact hqEps.trans_lt (div_lt_self heps (by norm_num))
  have herrQ : PhaseFlow.phaseErr (normalPhaseK h (2 * q)) < threshold :=
    herr q hqBall
  have hqRadius' : 6 * qReal < r := by
    nlinarith
  have hqProd : qReal * (18 * (C + 1)) ≤ 1 := by
    apply (le_div_iff₀ hden).mp
    simpa only [accelBound, one_div] using hqAccel
  have hlinear : 18 * C * qReal ≤ 1 := by
    nlinarith
  have hcoef : 12 * C * qReal ≤ (2 / 3 : Real) := by
    nlinarith
  have hmul : 0 ≤ qReal * ((2 / 3 : Real) - 12 * C * qReal) :=
    mul_nonneg hqReal.le (sub_nonneg.mpr hcoef)
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hqReal
  · change 6 * qReal < r
    exact hqRadius'
  · change 3 * C * (2 * qReal) ^ 2 ≤ (2 / 3 : Real) * qReal
    nlinarith
  · simpa only [threshold] using herrQ

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem normal_enorm
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
      Y.riemBundle (I := I)
    IsMetricNorm (I := I) (M := Y.M) Y.metric := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  intro y v
  exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) Y.metric y v

noncomputable def normalTangent
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (z : E × E)
    (c : NormalChartAt (I := I) Y x := c2RadiusNormalBallChart (I := I) Y x) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    TangentBundle I Y.M := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact c.tangent z

noncomputable def normalPair
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (z : E × E)
    (c : NormalChartAt (I := I) Y x := c2RadiusNormalBallChart (I := I) Y x) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    Y.M × Y.M := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact c.pair z

def IsNormalDiag
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) (q : NNReal) (δ : Real)
    (e : OpenPartialHomeomorph (E × E) (E × E))
    (c : NormalChartAt (I := I) Y x := c2RadiusNormalBallChart (I := I) Y x) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    Prop := by
  let _ := hconn
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  letI : SigmaCompactSpace Y.M := Y.sigmaCompact
  letI : T2Space Y.M := Y.t2
  letI : ConnectedSpace Y.M := hconn
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  letI : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  letI : T3Space Y.M := inferInstance
  letI : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  letI : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
  letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
  letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  exact
    e.source = Metric.ball (0 : E × E) q ∧
    e 0 = 0 ∧
    ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
    Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
    ContDiffOn Real ∞ e.symm e.target ∧
    ∀ z ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) Y x (e z) (c := c) =
        diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
          (normalTangent (I := I) Y x z (c := c))

def NormalDiagFence
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (q : NNReal) (e : OpenPartialHomeomorph (E × E) (E × E))
    (c : NormalChartAt (I := I) Y x := c2RadiusNormalBallChart (I := I) Y x) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    Prop := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact ∀ z ∈ Metric.closedBall (0 : E × E) q,
    z.1 ∈ Metric.ball (0 : E) c.radius ∧
    (e z).1 ∈ Metric.ball (0 : E) c.radius ∧
    (e z).2 ∈ Metric.ball (0 : E) c.radius

omit [NeZero (Module.finrank ℝ E)] in
theorem normal_launch_mfd
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    {Z : Real → E × E}
    (hZat : HasDerivAt Z
      (PhaseFlow.phaseField (normalAccel (I := I) Y x) (Z 0)) 0)
    (hpos :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      (Z 0).1 ∈ Metric.ball (0 : E)
        (expMapC2Radius (I := I) Y.metric x)) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    mfderiv 𝓘(Real, Real) I
        (fun t : Real ↦ expMapDiffeo (I := I) Y.metric x (Z t).1) 0 1 =
      mfderiv 𝓘(Real, E) I
        (fun u : E ↦ expMapDiffeo (I := I) Y.metric x u) (Z 0).1 (Z 0).2 := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let gamma : Real → E := fun t ↦ (Z t).1
  have hgammaDeriv : HasDerivAt gamma (Z 0).2 0 := by
    have hfst := (hZat.hasFDerivAt.fst).hasDerivAt
    simpa only [gamma, PhaseFlow.phaseField, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.toSpanSingleton_apply,
      one_smul] using hfst
  have hgammaMd : MDifferentiableAt 𝓘(Real, Real) 𝓘(Real, E) gamma 0 := by
    rw [mdifferentiableAt_iff_differentiableAt]
    exact hgammaDeriv.differentiableAt
  have hExpMd : MDifferentiableAt 𝓘(Real, E) I
      (fun u : E ↦ expMapDiffeo (I := I) Y.metric x u) (Z 0).1 :=
    (((exp_map_diffeo_cont_mdiff_on_exp_ball (I := I) Y x) (Z 0).1 hpos).contMDiffAt
      (Metric.isOpen_ball.mem_nhds hpos)).mdifferentiableAt (by simp)
  have hgammaMfd : mfderiv 𝓘(Real, Real) 𝓘(Real, E) gamma 0 1 = (Z 0).2 := by
    rw [mfderiv_eq_fderiv]
    exact (fderiv_apply_one_eq_deriv (f := gamma) (x := (0 : Real))).trans
      hgammaDeriv.deriv
  have hcomp := mfderiv_comp_apply
    (I := 𝓘(Real, Real)) (I' := 𝓘(Real, E)) (I'' := I)
    (g := fun u : E ↦ expMapDiffeo (I := I) Y.metric x u)
    (f := gamma) (x := (0 : Real)) hExpMd hgammaMd (1 : Real)
  change mfderiv 𝓘(Real, Real) I
      (fun t : Real ↦ expMapDiffeo (I := I) Y.metric x (Z t).1) 0 1 =
    mfderiv 𝓘(Real, E) I
      (fun u : E ↦ expMapDiffeo (I := I) Y.metric x u) (gamma 0)
        (mfderiv 𝓘(Real, Real) 𝓘(Real, E) gamma 0 1) at hcomp
  calc
    mfderiv 𝓘(Real, Real) I
        (fun t : Real ↦ expMapDiffeo (I := I) Y.metric x (Z t).1) 0 1 =
      mfderiv 𝓘(Real, E) I
        (fun u : E ↦ expMapDiffeo (I := I) Y.metric x u) (gamma 0)
          (mfderiv 𝓘(Real, Real) 𝓘(Real, E) gamma 0 1) := by
      simpa only [gamma, Function.comp_apply] using hcomp
    _ = mfderiv 𝓘(Real, E) I
        (fun u : E ↦ expMapDiffeo (I := I) Y.metric x u) (Z 0).1 (Z 0).2 := by
      rw [hgammaMfd]

theorem normal_end_eq_intr
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M)
    {r : Real} {R : NNReal} {Z : Real → E × E}
    (hrQuarter :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      Metric.ball (0 : E) r ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) Y.metric x / 4))
    (hZcont : ContinuousOn Z (Icc (-1) 1))
    (hZwithin : ∀ t ∈ Icc (-1) 1, HasDerivWithinAt Z
      (PhaseFlow.phaseField (normalAccel (I := I) Y x) (Z t))
      (Icc (-1) 1) t)
    (hZmem : ∀ t ∈ Icc (-1) 1, Z t ∈ normalPhaseBox r R) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    expMapDiffeo (I := I) Y.metric x (Z 1).1 =
      expMapIntrinsic (I := I) Y.metric (normal_enorm (I := I) Y)
        (expMapDiffeo (I := I) Y.metric x (Z 0).1)
        (mfderiv 𝓘(Real, Real) I
          (fun t : Real ↦ expMapDiffeo (I := I) Y.metric x (Z t).1) 0 1) := by
  let _ := hconn
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M := Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  let gamma : Real → E := fun t ↦ (Z t).1
  let Gamma : Real → Y.M :=
    fun t ↦ expMapDiffeo (I := I) Y.metric x (gamma t)
  have hright : ∀ t ∈ Ico (-1) 1, HasDerivWithinAt Z
      (PhaseFlow.phaseField (normalAccel (I := I) Y x) (Z t)) (Ici t) t := by
    intro t ht
    exact Analysis.ODE.Flow.hasDerivWithinAt_Ici_of_Icc
      (hZwithin t ⟨ht.1, ht.2.le⟩) ht
  have hZsmooth : ContDiffOn Real ∞ Z (Ioo (-1) 1) :=
    normalFlow_contDiff (I := I) Y x (by norm_num) hZcont hright
  have hgamma : ContMDiffOn 𝓘(Real, Real) 𝓘(Real, E) ∞ gamma (Ioo (-1) 1) := by
    rw [contMDiffOn_iff_contDiffOn]
    exact hZsmooth.fst
  have hZat : ∀ t ∈ Ioo (-1) 1, HasDerivAt Z
      (PhaseFlow.phaseField (normalAccel (I := I) Y x) (Z t)) t := by
    intro t ht
    exact (hZwithin t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hgeo : Geodesic.IsGeodesicOn (I := 𝓘(Real, E))
      (normalTotal (I := I) Y x) gamma (Ioo (-1) 1) := by
    simpa only [gamma] using
      normalGeoOn_of_phase (I := I) Y x isOpen_Ioo hZat
  have hmem : ∀ t ∈ Ioo (-1) 1,
      gamma t ∈ (normalQuarter (I := I) Y x : Set E) := by
    intro t ht
    exact hrQuarter (hZmem t (Ioo_subset_Icc_self ht)).1
  have hGammaGeo : Geodesic.IsGeodesicOn (I := I) Y.metric Gamma (Ioo (-1) 1) := by
    simpa only [Gamma, gamma] using
      normalGeo_map (I := I) Y x gamma (Ioo (-1) 1) isOpen_Ioo
        hmem hgamma hgeo
  have hGammaCont : ContinuousOn Gamma (Icc (-1) 1) := by
    have hExp :=
      (exp_map_diffeo_cont_mdiff_on_exp_ball (I := I) Y x).continuousOn
    apply hExp.comp hZcont.fst
    intro t ht
    have hquarter := hrQuarter (hZmem t ht).1
    exact (Metric.ball_subset_ball (by
      nlinarith [expMapC2Radius_pos (I := I) Y.metric x])) hquarter
  simpa only [Gamma, gamma] using
    (geo_end_eq_intr (I := I) Y.metric (normal_enorm (I := I) Y)
      (Gamma 0)
      (mfderiv 𝓘(Real, Real) I Gamma 0 1)
      hGammaCont hGammaGeo rfl rfl)

theorem normal_end_eq_diag
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) {r : Real} {R : NNReal} {Z : Real → E × E}
    (hrQuarter :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      Metric.ball (0 : E) r ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) Y.metric x / 4))
    (hZcont : ContinuousOn Z (Icc (-1) 1))
    (hZwithin : ∀ t ∈ Icc (-1) 1, HasDerivWithinAt Z
      (PhaseFlow.phaseField (normalAccel (I := I) Y x) (Z t))
      (Icc (-1) 1) t)
    (hZmem : ∀ t ∈ Icc (-1) 1, Z t ∈ normalPhaseBox r R) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    normalPair (I := I) Y x ((Z 0).1, (Z 1).1) =
      diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
        (normalTangent (I := I) Y x (Z 0)) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M := Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  have h0 : (0 : Real) ∈ Icc (-1) 1 := by norm_num
  have hZat : HasDerivAt Z
      (PhaseFlow.phaseField (normalAccel (I := I) Y x) (Z 0)) 0 :=
    (hZwithin 0 h0).hasDerivAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have hpos : (Z 0).1 ∈ Metric.ball (0 : E)
      (expMapC2Radius (I := I) Y.metric x) := by
    have hquarter := hrQuarter (hZmem 0 h0).1
    exact (Metric.ball_subset_ball (by
      nlinarith [expMapC2Radius_pos (I := I) Y.metric x])) hquarter
  have hlaunch := normal_launch_mfd (I := I) Y x hZat hpos
  have hend := normal_end_eq_intr (I := I) Y hcomplete hconn x
    hrQuarter hZcont hZwithin hZmem
  rw [hlaunch] at hend
  rw [normalPair, normalTangent, diagExp_apply]
  exact Prod.ext rfl hend

theorem exists_normal_diag
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (h : NormalCoordMetricBounds (I := I) X)
    (k : Nat) (x : (X.obj k).M) {r : Real} (hr : 0 < r)
    (hcomplete : MetricComplete (I := I) (X.obj k))
    (hconn :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (hrMetric : Metric.ball (0 : E) r ⊆
      Metric.ball (0 : E) (h.radius k x))
    (hrQuarter :
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) :=
        (X.obj k).t2TangentBundle
      Metric.ball (0 : E) r ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric x / 4)) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : IsManifold I 1 (X.obj k).M := IsManifold.of_le
      (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    letI : T2Space (X.obj k).M := (X.obj k).t2
    letI : ConnectedSpace (X.obj k).M := hconn
    letI : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj k).M :=
      Manifold.metrizableSpace I (X.obj k).M
    letI : T3Space (X.obj k).M := inferInstance
    letI : RiemannianBundle
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle (I := I)
    letI : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
      (X.obj k).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : (X.obj k).M ↦ TangentSpace I y) :=
      (X.obj k).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
    letI : CompleteSpace (X.obj k).M :=
      MetricComplete.complete (I := I) (X.obj k) hcomplete
    ∃ (q : NNReal) (Φ : (E × E) → Real → E × E)
        (e : OpenPartialHomeomorph (E × E) (E × E)) (δ : Real),
      0 < q ∧
      4 * (q : Real) < r ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, Φ z 0 = z) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q,
        ContinuousOn (Φ z) (Icc (-1) 1)) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc (-1) 1,
        HasDerivWithinAt (Φ z)
          (PhaseFlow.phaseField (normalAccel (I := I) (X.obj k) x) (Φ z t))
          (Icc (-1) 1) t) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Ioo (-1) 1,
        HasDerivAt (Φ z)
          (PhaseFlow.phaseField (normalAccel (I := I) (X.obj k) x) (Φ z t)) t) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc (-1) 1,
        Φ z t ∈ normalPhaseBox r (2 * q)) ∧
      ApproximatesLinearOn (fun z ↦ (z.1, (Φ z 1).1)) PhaseFlow.freeDiag
        (Metric.closedBall (0 : E × E) q)
        (PhaseFlow.phaseErr (normalPhaseK h (2 * q))) ∧
      ContDiffOn Real ∞ (fun z ↦ (z.1, (Φ z 1).1))
        (Metric.ball (0 : E × E) q) ∧
      0 < δ ∧
      e.source = Metric.ball (0 : E × E) q ∧
      (e : E × E → E × E) = (fun z ↦ (z.1, (Φ z 1).1)) ∧
      Metric.closedBall ((fun z ↦ (z.1, (Φ z 1).1)) 0) δ ⊆ e.target ∧
      δ = ((‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ -
          PhaseFlow.phaseErr (normalPhaseK h (2 * q)) : NNReal) : Real) *
        ((q : Real) / 2) ∧
      ContDiffOn Real ∞ e.symm e.target ∧
      ∀ z ∈ Metric.closedBall (0 : E × E) q,
        normalPair (I := I) (X.obj k) x (e z) =
          diagExp (I := I) (X.obj k).metric
            (normal_enorm (I := I) (X.obj k))
            (normalTangent (I := I) (X.obj k) x z) := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) hcomplete
  obtain ⟨q, hq, hqWide, hqAccel, herr⟩ :=
    exists_smooth_q (I := I) h hr
  have hqRadius : 4 * (q : Real) < r := by nlinarith [hqWide]
  obtain ⟨Φ, hΦ0, hΦcont, hΦwithin, hΦat, hΦbox, _hΦzero,
      happrox, hΦsmooth⟩ :=
    exists_normal_biflow (I := I) h k x hrMetric hrQuarter q hq
      hqWide hqAccel
  obtain ⟨e, δ, hδ, hsource, hcoe, htarget, hδeq⟩ :=
    PhaseFlow.exists_quant_inv hq happrox herr
  have happroxOpen : ApproximatesLinearOn
      (fun z ↦ (z.1, (Φ z 1).1))
      (PhaseFlow.freeDiagCLE (E := E) : (E × E) →L[Real] (E × E))
      (Metric.ball (0 : E × E) q)
      (PhaseFlow.phaseErr (normalPhaseK h (2 * q))) := by
    simpa only [PhaseFlow.freeDiagCLE_coe] using
      happrox.mono_set Metric.ball_subset_closedBall
  have hinvSmooth : ContDiffOn Real ∞ e.symm e.target :=
    PhaseFlow.inv_smooth_of_approx happroxOpen (Or.inr herr)
      Metric.isOpen_ball hΦsmooth e hsource hcoe
  refine ⟨q, Φ, e, δ, hq, hqRadius, hΦ0, hΦcont, hΦwithin, hΦat,
    hΦbox, happrox, hΦsmooth, hδ, hsource, hcoe, htarget, hδeq, hinvSmooth, ?_⟩
  intro z hz
  have hdiag := normal_end_eq_diag (I := I) (X.obj k) hcomplete hconn x
    hrQuarter (hΦcont z hz) (hΦwithin z hz) (hΦbox z hz)
  rw [hcoe]
  simpa only [hΦ0 z hz] using hdiag

namespace NormalRadiusProfile

theorem exists_flow_at
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    {hb : NormalCoordMetricBounds (I := I) X}
    (h : NormalRadiusProfile hd hb)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (R : Real) (q : NNReal) (hq : 0 < q)
    (hqWide : 6 * (q : Real) < h.phaseRadius R)
    (hqAccel : 3 * hb.metricC 1 * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real))
    (herr : PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) <
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹) :
    ∃ δ : Real,
      0 < δ ∧
      δ = ((‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ -
          PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) : NNReal) : Real) *
        ((q : Real) / 2) ∧
      ∀ k (x : (X.obj k).M),
        hd.dist k x (X.obj k).basepoint ≤ R →
        ∃ (Φ : (E × E) → Real → E × E)
            (e : OpenPartialHomeomorph (E × E) (E × E)),
          (∀ z ∈ Metric.closedBall (0 : E × E) q, Φ z 0 = z) ∧
          (∀ z ∈ Metric.closedBall (0 : E × E) q,
            IsIntegralCurveOn (Φ z)
              (fun _ ↦ MetricKoszul.metricSpray
                (normalCoordMetric (I := I) (X.obj k) x))
              (Icc 0 1)) ∧
          (∀ z ∈ Metric.closedBall (0 : E × E) q,
            ∀ t ∈ Icc (0 : Real) 1,
              (Φ z t).1 ∈ Metric.ball (0 : E) (h.phaseRadius R)) ∧
          (e : E × E → E × E) = (fun z ↦ (z.1, (Φ z 1).1)) ∧
          IsNormalDiag (I := I) (X.obj k) (hcomplete.complete k) (hconn k)
            x q δ e ∧
          NormalDiagFence (I := I) (X.obj k) x q e := by
  let δ : Real := ((‖((PhaseFlow.freeDiagCLE (E := E)).symm :
      (E × E) →L[Real] (E × E))‖₊⁻¹ -
        PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) : NNReal) : Real) *
    ((q : Real) / 2)
  have hmargin : 0 <
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ -
          PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) :=
    tsub_pos_iff_lt.mpr herr
  have hqReal : (0 : Real) < q := by exact_mod_cast hq
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact mul_pos (by exact_mod_cast hmargin) (div_pos hqReal (by norm_num))
  refine ⟨δ, hδ, rfl, ?_⟩
  intro k x hx
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : ChartedSpace H (X.obj k).M := (X.obj k).charted
  let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
  let : IsManifold I 1 (X.obj k).M := IsManifold.of_le
    (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
  let : T2Space (X.obj k).M := (X.obj k).t2
  let : ConnectedSpace (X.obj k).M := hconn k
  let : T2Space (TangentBundle I (X.obj k).M) :=
    (X.obj k).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj k).M :=
    Manifold.metrizableSpace I (X.obj k).M
  let : T3Space (X.obj k).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle (I := I)
  let : (y : (X.obj k).M) → InnerProductSpace Real (TangentSpace I y) :=
    (X.obj k).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj k).M ↦ TangentSpace I y) :=
    (X.obj k).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj k).M := (X.obj k).emetricSpace (I := I)
  let : CompleteSpace (X.obj k).M :=
    MetricComplete.complete (I := I) (X.obj k) (hcomplete.complete k)
  have hrMetric := h.phaseRadius_metric hx
  have hrQuarter := h.phaseRadius_exp hx
  obtain ⟨Φ, hΦ0, hΦcont, hΦwithin, _hΦat, hΦbox, hΦzero,
      happrox, hΦsmooth⟩ :=
    exists_normal_biflow (I := I) hb k x hrMetric hrQuarter q hq
      hqWide hqAccel
  obtain ⟨e, δ', _hδ', hsource, hcoe, htarget, hδeq⟩ :=
    PhaseFlow.exists_quant_inv hq happrox herr
  have hδ'eq : δ' = δ := by
    simpa only [δ] using hδeq
  have heSmooth : ContDiffOn Real ∞ (e : E × E → E × E) e.source := by
    rw [hsource, hcoe]
    exact hΦsmooth
  have heZero : e 0 = 0 := by
    rw [hcoe]
    simp only [Prod.fst_zero, hΦzero]
    rfl
  have htargetE : Metric.closedBall (e 0) δ' ⊆ e.target := by
    simpa only [hcoe] using htarget
  have htarget' : Metric.closedBall (0 : E × E) δ ⊆ e.target := by
    simpa only [heZero, hδ'eq] using htargetE
  have happroxOpen : ApproximatesLinearOn
      (fun z ↦ (z.1, (Φ z 1).1))
      (PhaseFlow.freeDiagCLE (E := E) : (E × E) →L[Real] (E × E))
      (Metric.ball (0 : E × E) q)
      (PhaseFlow.phaseErr (normalPhaseK hb (2 * q))) := by
    simpa only [PhaseFlow.freeDiagCLE_coe] using
      happrox.mono_set Metric.ball_subset_closedBall
  have hinvSmooth : ContDiffOn Real ∞ e.symm e.target :=
    PhaseFlow.inv_smooth_of_approx happroxOpen (Or.inr herr)
      Metric.isOpen_ball hΦsmooth e hsource hcoe
  have hdiag : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) (X.obj k) x (e z) =
        diagExp (I := I) (X.obj k).metric
          (normal_enorm (I := I) (X.obj k))
          (normalTangent (I := I) (X.obj k) x z) := by
    intro z hz
    have hzdiag := normal_end_eq_diag (I := I) (X.obj k)
      (hcomplete.complete k) (hconn k) x hrQuarter
      (hΦcont z hz) (hΦwithin z hz) (hΦbox z hz)
    rw [hcoe]
    simpa only [hΦ0 z hz] using hzdiag
  have hsmall : Icc (0 : Real) 1 ⊆ Icc (-1) 1 := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hstay : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      ∀ t ∈ Icc (0 : Real) 1,
        (Φ z t).1 ∈ Metric.ball (0 : E) (h.phaseRadius R) := by
    intro z hz t ht
    exact (hΦbox z hz t (hsmall ht)).1
  have hcurve : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      IsIntegralCurveOn (Φ z)
        (fun _ ↦ MetricKoszul.metricSpray
          (normalCoordMetric (I := I) (X.obj k) x))
        (Icc 0 1) := by
    intro z hz t ht
    have htWide : t ∈ Icc (-1 : Real) 1 := hsmall ht
    have hpos := hstay z hz t ht
    have hco : IsCoercive
        (normalCoordMetric (I := I) (X.obj k) x (Φ z t).1) :=
      (hb.metric_equiv k x).coercive (hrMetric hpos)
    have hspray := normalPhase_eq_spray (I := I) (X.obj k) x (Φ z t)
      (hrQuarter hpos) hco
    change HasDerivWithinAt (Φ z)
      (MetricKoszul.metricSpray
        (normalCoordMetric (I := I) (X.obj k) x) (Φ z t))
      (Icc 0 1) t
    rw [← hspray]
    exact (hΦwithin z hz t htWide).mono hsmall
  have heDiag : IsNormalDiag (I := I) (X.obj k)
      (hcomplete.complete k) (hconn k) x q δ e := by
    change e.source = Metric.ball (0 : E × E) q ∧
      e 0 = 0 ∧
      ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
      Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
      ContDiffOn Real ∞ e.symm e.target ∧
      ∀ z ∈ Metric.closedBall (0 : E × E) q,
        normalPair (I := I) (X.obj k) x (e z) =
          diagExp (I := I) (X.obj k).metric
            (normal_enorm (I := I) (X.obj k))
            (normalTangent (I := I) (X.obj k) x z)
    exact ⟨hsource, heZero, heSmooth, htarget', hinvSmooth, hdiag⟩
  have hfence : NormalDiagFence (I := I) (X.obj k) x q e := by
    intro z hz
    have hzNorm : ‖z‖ ≤ (q : Real) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    have hqr : (q : Real) < h.phaseRadius R := by
      nlinarith [hqWide]
    have hzFirst : z.1 ∈ Metric.ball (0 : E) (h.phaseRadius R) := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (norm_fst_le z).trans_lt (hzNorm.trans_lt hqr)
    have htime : (1 : Real) ∈ Set.Icc (-1) 1 := by norm_num
    have hzEnd : (Φ z 1).1 ∈ Metric.ball (0 : E) (h.phaseRadius R) :=
      (hΦbox z hz 1 htime).1
    have hExpPos := expMapC2Radius_pos (I := I) (X.obj k).metric x
    have hrNormal : Metric.ball (0 : E) (h.phaseRadius R) ⊆
        normalBall (I := I) (X.obj k) x := by
      intro v hv
      have hvQuarter := hrQuarter hv
      change v ∈ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric x)
      exact Metric.ball_subset_ball (by nlinarith) hvQuarter
    have hzFirst' := hrNormal hzFirst
    have hzEnd' := hrNormal hzEnd
    rw [hcoe]
    exact ⟨hzFirst', hzFirst', hzEnd'⟩
  exact ⟨Φ, e, hΦ0, hcurve, hstay, hcoe, heDiag, hfence⟩

theorem exists_uniform_flow
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    {hb : NormalCoordMetricBounds (I := I) X}
    (h : NormalRadiusProfile hd hb)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (R : Real) :
    ∃ (q : NNReal) (δ : Real),
      0 < q ∧
      4 * (q : Real) < h.phaseRadius R ∧
      0 < δ ∧
      δ = ((‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ -
          PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) : NNReal) : Real) *
        ((q : Real) / 2) ∧
      ∀ k (x : (X.obj k).M),
        hd.dist k x (X.obj k).basepoint ≤ R →
        ∃ (Φ : (E × E) → Real → E × E)
            (e : OpenPartialHomeomorph (E × E) (E × E)),
          (∀ z ∈ Metric.closedBall (0 : E × E) q, Φ z 0 = z) ∧
          (∀ z ∈ Metric.closedBall (0 : E × E) q,
            IsIntegralCurveOn (Φ z)
              (fun _ ↦ MetricKoszul.metricSpray
                (normalCoordMetric (I := I) (X.obj k) x))
              (Icc 0 1)) ∧
          (∀ z ∈ Metric.closedBall (0 : E × E) q,
            ∀ t ∈ Icc (0 : Real) 1,
              (Φ z t).1 ∈ Metric.ball (0 : E) (h.phaseRadius R)) ∧
          (e : E × E → E × E) = (fun z ↦ (z.1, (Φ z 1).1)) ∧
          IsNormalDiag (I := I) (X.obj k) (hcomplete.complete k) (hconn k)
            x q δ e := by
  obtain ⟨q, hq, hqWide, hqAccel, herr⟩ :=
    exists_smooth_q (I := I) hb (h.phaseRadius_pos R)
  obtain ⟨δ, hδ, hδeq, hflow⟩ :=
    h.exists_flow_at hcomplete hconn R q hq hqWide hqAccel herr
  have hqRadius : 4 * (q : Real) < h.phaseRadius R := by
    nlinarith [hqWide]
  refine ⟨q, δ, hq, hqRadius, hδ, hδeq, ?_⟩
  intro k x hx
  obtain ⟨Φ, e, hΦ0, hΦcurve, hΦstay, he, hdiag, _hfence⟩ := hflow k x hx
  exact ⟨Φ, e, hΦ0, hΦcurve, hΦstay, he, hdiag⟩

theorem exists_uniform_diag
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    {hb : NormalCoordMetricBounds (I := I) X}
    (h : NormalRadiusProfile hd hb)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (R : Real) :
    ∃ (q : NNReal) (δ : Real),
      0 < q ∧
      4 * (q : Real) < h.phaseRadius R ∧
      0 < δ ∧
      δ = ((‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ -
          PhaseFlow.phaseErr (normalPhaseK hb (2 * q)) : NNReal) : Real) *
        ((q : Real) / 2) ∧
      ∀ k (x : (X.obj k).M),
        hd.dist k x (X.obj k).basepoint ≤ R →
        ∃ e : OpenPartialHomeomorph (E × E) (E × E),
          IsNormalDiag (I := I) (X.obj k) (hcomplete.complete k) (hconn k)
            x q δ e := by
  obtain ⟨q, δ, hq, hqR, hδ, hδeq, hflow⟩ :=
    h.exists_uniform_flow hcomplete hconn R
  refine ⟨q, δ, hq, hqR, hδ, hδeq, ?_⟩
  intro k x hx
  obtain ⟨_Φ, e, _h0, _hcurve, _hstay, _hcoe, he⟩ := hflow k x hx
  exact ⟨e, he⟩

end NormalRadiusProfile

theorem normal_inv_eq
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) (y z : E × E) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun p : Y.M ↦ TangentSpace I p) :=
      Y.riemBundle (I := I)
    letI : (p : Y.M) → InnerProductSpace Real (TangentSpace I p) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun p : Y.M ↦ TangentSpace I p) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    normalPair (I := I) Y x y =
        diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
          (normalTangent (I := I) Y x z) →
    (diagExpInv (I := I) Y.metric (normal_enorm (I := I) Y) x
        (normalPair (I := I) Y x y)).proj =
      (normalPair (I := I) Y x y).1 →
    expMapIntrinsic (I := I) Y.metric (normal_enorm (I := I) Y)
        (normalPair (I := I) Y x y).1
        (diagExpInv (I := I) Y.metric (normal_enorm (I := I) Y) x
          (normalPair (I := I) Y x y)).snd =
      (normalPair (I := I) Y x y).2 →
    Real.sqrt (Y.metric.inner (normalPair (I := I) Y x y).1
        (diagExpInv (I := I) Y.metric (normal_enorm (I := I) Y) x
          (normalPair (I := I) Y x y)).snd
        (diagExpInv (I := I) Y.metric (normal_enorm (I := I) Y) x
          (normalPair (I := I) Y x y)).snd) <
      expDiffeoRadius (I := I) Y.metric (normal_enorm (I := I) Y)
        (normalPair (I := I) Y x y).1 →
    Real.sqrt (Y.metric.inner (normalPair (I := I) Y x y).1
        (normalTangent (I := I) Y x z).snd
        (normalTangent (I := I) Y x z).snd) <
      expDiffeoRadius (I := I) Y.metric (normal_enorm (I := I) Y)
        (normalPair (I := I) Y x y).1 →
    diagExpInv (I := I) Y.metric (normal_enorm (I := I) Y) x
        (normalPair (I := I) Y x y) =
      normalTangent (I := I) Y x z := by
  let _ := hconn
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M := Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun p : Y.M ↦ TangentSpace I p) :=
    Y.riemBundle (I := I)
  let : (p : Y.M) → InnerProductSpace Real (TangentSpace I p) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun p : Y.M ↦ TangentSpace I p) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  intro hdiag hproj hintr hsmallInv hsmallTan
  let pair := normalPair (I := I) Y x y
  let tangent := normalTangent (I := I) Y x z
  let inv := diagExpInv (I := I) Y.metric (normal_enorm (I := I) Y) x pair
  have hbase : pair.1 = tangent.proj := by
    have hfst := congrArg Prod.fst hdiag
    simpa only [pair, tangent, diagExp_fst] using hfst
  have htanIntr : expMapIntrinsic (I := I) Y.metric
      (normal_enorm (I := I) Y) pair.1 tangent.snd = pair.2 := by
    have hsnd := congrArg Prod.snd hdiag
    rw [diagExp_snd, ← hbase] at hsnd
    exact hsnd.symm
  have hInvSource := expDiffeo_mem_of_lt (I := I) Y.metric
    (normal_enorm (I := I) Y) pair.1 hsmallInv
  have hInvExp : expMapDiffeo (I := I) Y.metric pair.1 inv.snd = pair.2 :=
    (expDiffeo_eq_intr (I := I) Y.metric (normal_enorm (I := I) Y)
      pair.1 hsmallInv).trans hintr
  have hInvChart :=
    (expMapDiffeo (I := I) Y.metric pair.1).left_inv' hInvSource
  rw [hInvExp] at hInvChart
  have hTanSource := expDiffeo_mem_of_lt (I := I) Y.metric
    (normal_enorm (I := I) Y) pair.1 hsmallTan
  have hTanExp : expMapDiffeo (I := I) Y.metric pair.1 tangent.snd = pair.2 :=
    (expDiffeo_eq_intr (I := I) Y.metric (normal_enorm (I := I) Y)
      pair.1 hsmallTan).trans htanIntr
  have hTanChart :=
    (expMapDiffeo (I := I) Y.metric pair.1).left_inv' hTanSource
  rw [hTanExp] at hTanChart
  refine TotalSpace.ext (hproj.trans hbase) ?_
  exact heq_of_eq (hInvChart.symm.trans hTanChart)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem chart_launch_mfd
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) {x : Y.M}
    (c : NormalChartAt (I := I) Y x) {Z : Real → E × E}
    (hZat :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      HasDerivAt Z (PhaseFlow.phaseField (c.accel Y.metric) (Z 0)) 0)
    (hpos :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      (Z 0).1 ∈ Metric.ball (0 : E) c.radius) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    mfderiv 𝓘(Real, Real) I
        (fun t : Real ↦ c.hom (Z t).1) 0 1 =
      mfderiv 𝓘(Real, E) I c.hom (Z 0).1 (Z 0).2 := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let gamma : Real → E := fun t ↦ (Z t).1
  have hgammaDeriv : HasDerivAt gamma (Z 0).2 0 := by
    have hfst := (hZat.hasFDerivAt.fst).hasDerivAt
    simpa only [gamma, PhaseFlow.phaseField, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.toSpanSingleton_apply,
      one_smul] using hfst
  have hgammaMd : MDifferentiableAt 𝓘(Real, Real) 𝓘(Real, E) gamma 0 := by
    rw [mdifferentiableAt_iff_differentiableAt]
    exact hgammaDeriv.differentiableAt
  have hExpMd : MDifferentiableAt 𝓘(Real, E) I c.hom (Z 0).1 :=
    ((c.smooth_to (Z 0).1 hpos).contMDiffAt
      (Metric.isOpen_ball.mem_nhds hpos)).mdifferentiableAt (by simp)
  have hgammaMfd :
      mfderiv 𝓘(Real, Real) 𝓘(Real, E) gamma 0 1 = (Z 0).2 := by
    rw [mfderiv_eq_fderiv]
    exact (fderiv_apply_one_eq_deriv (f := gamma) (x := (0 : Real))).trans
      hgammaDeriv.deriv
  have hcomp := mfderiv_comp_apply
    (I := 𝓘(Real, Real)) (I' := 𝓘(Real, E)) (I'' := I)
    (g := c.hom) (f := gamma) (x := (0 : Real)) hExpMd hgammaMd (1 : Real)
  change mfderiv 𝓘(Real, Real) I (fun t : Real ↦ c.hom (Z t).1) 0 1 =
    mfderiv 𝓘(Real, E) I c.hom (gamma 0)
      (mfderiv 𝓘(Real, Real) 𝓘(Real, E) gamma 0 1) at hcomp
  calc
    mfderiv 𝓘(Real, Real) I
        (fun t : Real ↦ c.hom (Z t).1) 0 1 =
      mfderiv 𝓘(Real, E) I c.hom (gamma 0)
        (mfderiv 𝓘(Real, Real) 𝓘(Real, E) gamma 0 1) := by
      simpa only [gamma, Function.comp_apply] using hcomp
    _ = mfderiv 𝓘(Real, E) I c.hom (Z 0).1 (Z 0).2 := by
      rw [hgammaMfd]

theorem chart_end_eq_intr
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) (c : NormalChartAt (I := I) Y x)
    {r : Real} {R : NNReal} {Z : Real → E × E}
    (hrQuarter :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) (c.radius / 4))
    (hZcont : ContinuousOn Z (Icc (-1) 1))
    (hZwithin :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      ∀ t ∈ Icc (-1) 1, HasDerivWithinAt Z
        (PhaseFlow.phaseField (c.accel Y.metric) (Z t))
        (Icc (-1) 1) t)
    (hZmem : ∀ t ∈ Icc (-1) 1, Z t ∈ normalPhaseBox r R) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    c.hom (Z 1).1 =
      expMapIntrinsic (I := I) Y.metric (normal_enorm (I := I) Y)
        (c.hom (Z 0).1)
        (mfderiv 𝓘(Real, Real) I
          (fun t : Real ↦ c.hom (Z t).1) 0 1) := by
  let _ := hconn
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  let gamma : Real → E := fun t ↦ (Z t).1
  let Gamma : Real → Y.M := fun t ↦ c.hom (gamma t)
  have hright : ∀ t ∈ Ico (-1) 1, HasDerivWithinAt Z
      (PhaseFlow.phaseField (c.accel Y.metric) (Z t)) (Ici t) t := by
    intro t ht
    exact Analysis.ODE.Flow.hasDerivWithinAt_Ici_of_Icc
      (hZwithin t ⟨ht.1, ht.2.le⟩) ht
  have hZsmooth : ContDiffOn Real ∞ Z (Ioo (-1) 1) :=
    chartFlow_contDiff (I := I) Y.metric c (by norm_num) hZcont hright
  have hgamma : ContMDiffOn 𝓘(Real, Real) 𝓘(Real, E) ∞ gamma
      (Ioo (-1) 1) := by
    rw [contMDiffOn_iff_contDiffOn]
    exact hZsmooth.fst
  have hZat : ∀ t ∈ Ioo (-1) 1, HasDerivAt Z
      (PhaseFlow.phaseField (c.accel Y.metric) (Z t)) t := by
    intro t ht
    exact (hZwithin t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hgeo : Geodesic.IsGeodesicOn (I := 𝓘(Real, E))
      (c.totalMetric Y.metric) gamma (Ioo (-1) 1) := by
    simpa only [gamma] using
      chartGeoOn_of_phase (I := I) Y.metric c isOpen_Ioo hZat
  have hmem : ∀ t ∈ Ioo (-1) 1, gamma t ∈ (c.inner : Set E) := by
    intro t ht
    exact hrQuarter (hZmem t (Ioo_subset_Icc_self ht)).1
  have hGammaGeo : Geodesic.IsGeodesicOn (I := I) Y.metric Gamma
      (Ioo (-1) 1) := by
    simpa only [Gamma, gamma] using
      c.geo_map Y.metric gamma (Ioo (-1) 1) isOpen_Ioo hmem hgamma hgeo
  have hGammaCont : ContinuousOn Gamma (Icc (-1) 1) := by
    apply c.smooth_to.continuousOn.comp hZcont.fst
    intro t ht
    exact c.inner_subset (hrQuarter (hZmem t ht).1)
  simpa only [Gamma, gamma] using
    (geo_end_eq_intr (I := I) Y.metric (normal_enorm (I := I) Y)
      (Gamma 0)
      (mfderiv 𝓘(Real, Real) I Gamma 0 1)
      hGammaCont hGammaGeo rfl rfl)

theorem chart_end_eq_diag
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) (c : NormalChartAt (I := I) Y x)
    {r : Real} {R : NNReal} {Z : Real → E × E}
    (hrQuarter :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) (c.radius / 4))
    (hZcont : ContinuousOn Z (Icc (-1) 1))
    (hZwithin :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      ∀ t ∈ Icc (-1) 1, HasDerivWithinAt Z
        (PhaseFlow.phaseField (c.accel Y.metric) (Z t))
        (Icc (-1) 1) t)
    (hZmem : ∀ t ∈ Icc (-1) 1, Z t ∈ normalPhaseBox r R) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    normalPair (I := I) Y x ((Z 0).1, (Z 1).1) (c := c) =
      diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
        (normalTangent (I := I) Y x (Z 0) (c := c)) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  have h0 : (0 : Real) ∈ Icc (-1) 1 := by norm_num
  have hZat : HasDerivAt Z
      (PhaseFlow.phaseField (c.accel Y.metric) (Z 0)) 0 :=
    (hZwithin 0 h0).hasDerivAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have hpos : (Z 0).1 ∈ Metric.ball (0 : E) c.radius :=
    c.inner_subset (hrQuarter (hZmem 0 h0).1)
  have hlaunch := chart_launch_mfd (I := I) Y c hZat hpos
  have hend := chart_end_eq_intr (I := I) Y hcomplete hconn x c
    hrQuarter hZcont hZwithin hZmem
  rw [hlaunch] at hend
  rw [normalPair, normalTangent, diagExp_apply]
  exact Prod.ext rfl hend

theorem exists_chart_diag
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) (c : NormalChartAt (I := I) Y x)
    (b :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      c.MetricBounds Y.metric)
    {r : Real} (hr : 0 < r)
    (hrMetric :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) b.radius)
    (hrQuarter :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) (c.radius / 4)) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
      Y.riemBundle (I := I)
    letI : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    ∃ (q : NNReal) (Φ : (E × E) → Real → E × E)
        (e : OpenPartialHomeomorph (E × E) (E × E)) (δ : Real),
      0 < q ∧
      4 * (q : Real) < r ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, Φ z 0 = z) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q,
        ContinuousOn (Φ z) (Icc (-1) 1)) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc (-1) 1,
        HasDerivWithinAt (Φ z)
          (PhaseFlow.phaseField (c.accel Y.metric) (Φ z t))
          (Icc (-1) 1) t) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Ioo (-1) 1,
        HasDerivAt (Φ z)
          (PhaseFlow.phaseField (c.accel Y.metric) (Φ z t)) t) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc (-1) 1,
        Φ z t ∈ normalPhaseBox r (2 * q)) ∧
      Φ 0 1 = 0 ∧
      ApproximatesLinearOn (fun z ↦ (z.1, (Φ z 1).1)) PhaseFlow.freeDiag
        (Metric.closedBall (0 : E × E) q)
        (PhaseFlow.phaseErr (chartPhaseK Y.metric b (2 * q))) ∧
      ContDiffOn Real ∞ (fun z ↦ (z.1, (Φ z 1).1))
        (Metric.ball (0 : E × E) q) ∧
      0 < δ ∧
      e.source = Metric.ball (0 : E × E) q ∧
      (e : E × E → E × E) = (fun z ↦ (z.1, (Φ z 1).1)) ∧
      Metric.closedBall ((fun z ↦ (z.1, (Φ z 1).1)) 0) δ ⊆ e.target ∧
      δ = ((‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ -
          PhaseFlow.phaseErr (chartPhaseK Y.metric b (2 * q)) : NNReal) : Real) *
        ((q : Real) / 2) ∧
      ContDiffOn Real ∞ e.symm e.target ∧
      ∀ z ∈ Metric.closedBall (0 : E × E) q,
        normalPair (I := I) Y x (e z) (c := c) =
          diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
            (normalTangent (I := I) Y x z (c := c)) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  obtain ⟨q, hq, hqWide, hqAccel, herr⟩ :=
    exists_chart_biq (I := I) Y.metric b hr
  have hqRadius : 4 * (q : Real) < r := by nlinarith [hqWide]
  obtain ⟨Φ, hΦ0, hΦcont, hΦwithin, hΦat, hΦbox, hΦzero,
      happrox, hΦsmooth⟩ :=
    exists_chartBiflow (I := I) Y.metric c b hrMetric hrQuarter q hq
      hqWide hqAccel
  obtain ⟨e, δ, hδ, hsource, hcoe, htarget, hδeq⟩ :=
    PhaseFlow.exists_quant_inv hq happrox herr
  have happroxOpen : ApproximatesLinearOn
      (fun z ↦ (z.1, (Φ z 1).1))
      (PhaseFlow.freeDiagCLE (E := E) : (E × E) →L[Real] (E × E))
      (Metric.ball (0 : E × E) q)
      (PhaseFlow.phaseErr (chartPhaseK Y.metric b (2 * q))) := by
    simpa only [PhaseFlow.freeDiagCLE_coe] using
      happrox.mono_set Metric.ball_subset_closedBall
  have hinvSmooth : ContDiffOn Real ∞ e.symm e.target :=
    PhaseFlow.inv_smooth_of_approx happroxOpen (Or.inr herr)
      Metric.isOpen_ball hΦsmooth e hsource hcoe
  refine ⟨q, Φ, e, δ, hq, hqRadius, hΦ0, hΦcont, hΦwithin, hΦat,
    hΦbox, hΦzero, happrox, hΦsmooth, hδ, hsource, hcoe, htarget, hδeq,
    hinvSmooth, ?_⟩
  intro z hz
  have hdiag := chart_end_eq_diag (I := I) Y hcomplete hconn x c
    hrQuarter (hΦcont z hz) (hΦwithin z hz) (hΦbox z hz)
  rw [hcoe]
  simpa only [hΦ0 z hz] using hdiag

theorem exists_chart_diag_of
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) (c : NormalChartAt (I := I) Y x)
    (b :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      c.MetricBounds Y.metric)
    {r : Real}
    (hrMetric :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) b.radius)
    (hrQuarter :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) (c.radius / 4))
    (q : NNReal) (hq : 0 < q) (hqWide : 6 * (q : Real) < r)
    (hqAccel :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      3 * b.C 1 * (2 * (q : Real)) ^ 2 ≤
        (2 / 3 : Real) * (q : Real))
    (herr :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      PhaseFlow.phaseErr (chartPhaseK Y.metric b (2 * q)) <
        ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))‖₊⁻¹) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    ∃ (δ : Real) (e : OpenPartialHomeomorph (E × E) (E × E)),
      0 < δ ∧
      δ = ((‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ -
          PhaseFlow.phaseErr (chartPhaseK Y.metric b (2 * q)) : NNReal) : Real) *
        ((q : Real) / 2) ∧
      IsNormalDiag (I := I) Y hcomplete hconn x q δ e (c := c) ∧
      NormalDiagFence (I := I) Y x q e (c := c) ∧
      ApproximatesLinearOn
        (e.symm : E × E → E × E)
        ((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))
        e.target
        (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
            (E × E) →L[Real] (E × E))‖₊ *
          (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
            (E × E) →L[Real] (E × E))‖₊⁻¹ -
              PhaseFlow.phaseErr (chartPhaseK Y.metric b (2 * q)))⁻¹ *
          PhaseFlow.phaseErr (chartPhaseK Y.metric b (2 * q))) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  obtain ⟨Φ, hΦ0, hΦcont, hΦwithin, _hΦat, hΦbox, hΦzero,
      happrox, hΦsmooth⟩ :=
    exists_chartBiflow (I := I) Y.metric c b hrMetric hrQuarter q hq
      hqWide hqAccel
  obtain ⟨e, δ, hδ, hsource, hcoe, htarget, hδeq, hinvApprox⟩ :=
    PhaseFlow.exists_quant_inv_bi hq happrox herr
  have happroxOpen : ApproximatesLinearOn
      (fun z ↦ (z.1, (Φ z 1).1))
      (PhaseFlow.freeDiagCLE (E := E) : (E × E) →L[Real] (E × E))
      (Metric.ball (0 : E × E) q)
      (PhaseFlow.phaseErr (chartPhaseK Y.metric b (2 * q))) := by
    simpa only [PhaseFlow.freeDiagCLE_coe] using
      happrox.mono_set Metric.ball_subset_closedBall
  have hinvSmooth : ContDiffOn Real ∞ e.symm e.target :=
    PhaseFlow.inv_smooth_of_approx happroxOpen (Or.inr herr)
      Metric.isOpen_ball hΦsmooth e hsource hcoe
  have heZero : e 0 = 0 := by
    rw [hcoe]
    simp only [Prod.fst_zero, hΦzero]
    rfl
  have heSmooth : ContDiffOn Real ∞ (e : E × E → E × E) e.source := by
    rw [hsource, hcoe]
    exact hΦsmooth
  have htargetE : Metric.closedBall (e 0) δ ⊆ e.target := by
    simpa only [hcoe] using htarget
  have htarget' : Metric.closedBall (0 : E × E) δ ⊆ e.target := by
    simpa only [heZero] using htargetE
  have hdiag : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) Y x (e z) (c := c) =
        diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
          (normalTangent (I := I) Y x z (c := c)) := by
    intro z hz
    have hzdiag := chart_end_eq_diag (I := I) Y hcomplete hconn x c
      hrQuarter (hΦcont z hz) (hΦwithin z hz) (hΦbox z hz)
    rw [hcoe]
    simpa only [hΦ0 z hz] using hzdiag
  have hIsDiag :
      IsNormalDiag (I := I) Y hcomplete hconn x q δ e (c := c) := by
    change e.source = Metric.ball (0 : E × E) q ∧
      e 0 = 0 ∧
      ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
      Metric.closedBall (0 : E × E) δ ⊆ e.target ∧
      ContDiffOn Real ∞ e.symm e.target ∧
      ∀ z ∈ Metric.closedBall (0 : E × E) q,
        normalPair (I := I) Y x (e z) (c := c) =
          diagExp (I := I) Y.metric (normal_enorm (I := I) Y)
            (normalTangent (I := I) Y x z (c := c))
    exact ⟨hsource, heZero, heSmooth, htarget', hinvSmooth, hdiag⟩
  have hrChart : Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) c.radius := by
    intro z hz
    exact Metric.ball_subset_ball (by nlinarith [c.radius_pos]) (hrQuarter hz)
  have hfence : NormalDiagFence (I := I) Y x q e (c := c) := by
    intro z hz
    have hzNorm : ‖z‖ ≤ (q : Real) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    have hqr : (q : Real) < r := by nlinarith [hqWide]
    have hzFirst : z.1 ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (norm_fst_le z).trans_lt (hzNorm.trans_lt hqr)
    have htime : (1 : Real) ∈ Set.Icc (-1) 1 := by norm_num
    have hzEnd : (Φ z 1).1 ∈ Metric.ball (0 : E) r :=
      (hΦbox z hz 1 htime).1
    rw [hcoe]
    exact ⟨hrChart hzFirst, hrChart hzFirst, hrChart hzEnd⟩
  exact ⟨δ, e, hδ, hδeq, hIsDiag, hfence, hinvApprox⟩

theorem exists_chart_diag_at
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn : letI : TopologicalSpace Y.M := Y.topology; ConnectedSpace Y.M)
    (x : Y.M) (c : NormalChartAt (I := I) Y x)
    (b :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      c.MetricBounds Y.metric)
    {r : Real} (hr : 0 < r)
    (hrMetric :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) b.radius)
    (hrQuarter :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) (c.radius / 4)) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    ∃ (q : NNReal) (δ : Real)
        (e : OpenPartialHomeomorph (E × E) (E × E)),
      0 < q ∧
      4 * (q : Real) < r ∧
      0 < δ ∧
      δ = ((‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ -
          PhaseFlow.phaseErr (chartPhaseK Y.metric b (2 * q)) : NNReal) : Real) *
        ((q : Real) / 2) ∧
      IsNormalDiag (I := I) Y hcomplete hconn x q δ e (c := c) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  obtain ⟨q, hq, hqWide, hqAccel, herr⟩ :=
    exists_chart_biq (I := I) Y.metric b hr
  obtain ⟨δ, e, hδ, hδeq, hdiag, _hfence, _hinvApprox⟩ :=
    exists_chart_diag_of (I := I) Y hcomplete hconn x c b hrMetric
      hrQuarter q hq hqWide hqAccel herr
  exact ⟨q, δ, e, hq, by nlinarith [hqWide], hδ, hδeq, hdiag⟩

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Phase/Endpoint.lean ======
