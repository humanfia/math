-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/SectionAlongSmooth.lean, DifferentialGeometry/Geometry/Metric/CurveUnitTangent.lean, DifferentialGeometry/Geometry/Curvature/Curve.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskBoundaryMetric.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/ConformalConnection.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskCovariantChain.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskBoundaryAcceleration.lean, DifferentialGeometry/Geometry/Curvature/DiskBoundary.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Comparison.Variation.Covariant.TwoParameterFields
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Submission.DG.Geometry.Metric.CurveSpeedCalculus
import Submission.DG.Geometry.Metric.SourceTangentSmooth
import Submission.DG.Geometry.Metric.SmoothTangentScaling
import Submission.DG.Geometry.Connection.SectionAlongRegularity
import Submission.DG.Geometry.Comparison.Variation.FirstVariation.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskConormal
import Mathlib.Analysis.Calculus.TangentCone.Real
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskCovariantCoordinates

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/SectionAlongSmooth.lean ======
section




noncomputable section

open Bundle Manifold DifferentialGeometry
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]



theorem contMDiff_covDerivAlong (g : SmoothRiemannianMetric I M)
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => TotalSpace.mk' E (γ t) (V t))) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => TotalSpace.mk' E (γ t) (covDerivAlong g γ V t)) := by
  have h := cov_snd_smooth g (fun _ t : ℝ => γ t) (fun _ t => V t)
    (hV.comp contMDiff_snd)
  exact h.comp (contMDiff_const.prodMk contMDiff_id :
    ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun t : ℝ => ((0 : ℝ), t)))

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/SectionAlongSmooth.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/CurveUnitTangent.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]



def riemannianCurveUnitTangent (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : ℝ → M) (t : ℝ) : TangentSpace 𝓘(ℝ, E) (γ t) :=
  (riemannianCurveSpeed g γ t)⁻¹ • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1


theorem riemannianCurveSpeed_pos (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : ℝ → M} {t : ℝ} (ht : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1 ≠ 0) :
    0 < riemannianCurveSpeed g γ t := Real.sqrt_pos.mpr (g.pos _ _ ht)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
theorem contDiffAt_riemannianCurveSpeed (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    {t : ℝ} (ht : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1 ≠ 0) :
    ContDiffAt ℝ ∞ (riemannianCurveSpeed g γ) t := by
  have hV : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun t => TotalSpace.mk' E (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1)) :=
    contMDiffOn_univ.mp (contMDiffOn_source_partial isOpen_univ hγ.contMDiffOn (by simp) 1)
  have hs : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞
      (fun s => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (γ s)
        (g.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s 1)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s 1))) t := by
    apply ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
    · exact g.contMDiff.contMDiffAt.comp t hγ.contMDiffAt
    · exact hV.contMDiffAt
    · exact hV.contMDiffAt
  exact (contMDiffAt_totalSpace.mp hs).2.contDiffAt.sqrt (ne_of_gt (g.pos _ _ ht))


theorem contDiff_riemannianCurveSpeed (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1 ≠ 0) :
    ContDiff ℝ ∞ (riemannianCurveSpeed g γ) :=
  contDiff_iff_contDiffAt.mpr (fun t => contDiffAt_riemannianCurveSpeed g hγ (hi t))



theorem contMDiff_riemannianCurveUnitTangent (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1 ≠ 0) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun t => TotalSpace.mk' E (γ t) (riemannianCurveUnitTangent g γ t)) := by
  have hV := contMDiffOn_univ.mp
    (contMDiffOn_source_partial isOpen_univ hγ.contMDiffOn (m := ∞) (by simp) 1)
  have hs := (contDiff_riemannianCurveSpeed g hγ hi).inv
    (fun t => ne_of_gt (riemannianCurveSpeed_pos g (hi t)))
  intro t
  exact contMDiffAt_tangent_smul hs.contMDiff.contMDiffAt hV.contMDiffAt


theorem riemannianCurveUnitTangent_inner_self (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : ℝ → M} {t : ℝ} (ht : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1 ≠ 0) :
    g.inner (γ t) (riemannianCurveUnitTangent g γ t)
      (riemannianCurveUnitTangent g γ t) = 1 := by
  have hp := g.pos _ _ ht
  have hs := Real.sq_sqrt hp.le
  have hn := ne_of_gt (Real.sqrt_pos.mpr hp)
  simp only [riemannianCurveUnitTangent, riemannianCurveSpeed, map_smul,
    smul_apply, smul_eq_mul]
  field_simp [hn, hs]
  exact (div_eq_one_iff_eq (pow_ne_zero 2 hn)).mpr hs.symm

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/CurveUnitTangent.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/Curve.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]



def riemannianCurveCurvature (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : ℝ → M) (t : ℝ) : TangentSpace 𝓘(ℝ, E) (γ t) :=
  (riemannianCurveSpeed g γ t)⁻¹ •
    covDerivAlong g γ (riemannianCurveUnitTangent g γ) t



theorem contMDiff_riemannianCurveCurvature (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1 ≠ 0) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun t => TotalSpace.mk' E (γ t) (riemannianCurveCurvature g γ t)) := by
  have hD := contMDiff_covDerivAlong g (contMDiff_riemannianCurveUnitTangent g hγ hi)
  have hs := (contDiff_riemannianCurveSpeed g hγ hi).inv
    (fun t => ne_of_gt (riemannianCurveSpeed_pos g (hi t)))
  intro t
  exact contMDiffAt_tangent_smul hs.contMDiff.contMDiffAt hD.contMDiffAt



theorem riemannianCurveCurvature_orthogonal (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1 ≠ 0) (t : ℝ) :
    g.inner (γ t) (riemannianCurveCurvature g γ t) (riemannianCurveUnitTangent g γ t) = 0 := by
  have hT := contMDiff_riemannianCurveUnitTangent g hγ hi
  have hr := (contDiffAt_chartRepAt_of_section (hT.contMDiffAt (x := t))).differentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hd := inner_deriv_at (by simp : (1 : WithTop ℕ∞) ≤ ∞) g γ
    (riemannianCurveUnitTangent g γ) (riemannianCurveUnitTangent g γ) t hγ.contMDiffAt hr hr
  have heq : (fun s => g.inner (γ s) (riemannianCurveUnitTangent g γ s)
      (riemannianCurveUnitTangent g γ s)) = fun _ => (1 : ℝ) :=
    funext (fun s => riemannianCurveUnitTangent_inner_self g (hi s))
  rw [heq] at hd
  have hz := hd.unique (hasDerivAt_const t (1 : ℝ))
  rw [g.symm (γ t) (riemannianCurveUnitTangent g γ t)] at hz
  have hzero : g.inner (γ t)
      (covDerivAlong g γ (riemannianCurveUnitTangent g γ) t)
      (riemannianCurveUnitTangent g γ t) = 0 := by linarith
  simp only [riemannianCurveCurvature, map_smul, smul_apply, smul_eq_mul, hzero, mul_zero]




theorem riemannianCurveCurvature_inner_normal (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    {t : ℝ} (ht : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1 ≠ 0)
    (N : TangentSpace 𝓘(ℝ, E) (γ t))
    (hN : g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1) N = 0) :
    g.inner (γ t) (riemannianCurveCurvature g γ t) N =
      g.inner (γ t) (covDerivAlong g γ (fun s => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s 1) t) N /
        riemannianCurveSpeed g γ t ^ 2 := by
  have hV := contMDiffOn_univ.mp
    (contMDiffOn_source_partial isOpen_univ hγ.contMDiffOn (m := ∞) (by simp) 1)
  have hr := (contDiffAt_chartRepAt_of_section (hV.contMDiffAt (x := t))).differentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hs := (contDiffAt_riemannianCurveSpeed g hγ ht).inv
    (ne_of_gt (riemannianCurveSpeed_pos g ht))
  unfold riemannianCurveCurvature riemannianCurveUnitTangent
  erw [covDerivAlong_smulFun g γ (fun s => (riemannianCurveSpeed g γ s)⁻¹)
    (fun s => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s 1) t (hs.differentiableAt (by simp)) hr]
  simp only [map_smul, smul_apply, smul_eq_mul, map_add, add_apply, hN, mul_zero, zero_add]
  ring

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/Curve.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskBoundaryMetric.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem contMDiff_diskMapBoundary {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hDs : Metric.closedBall 0 1 ⊆ s) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (U ∘ circleMap 0 1) := by
  intro θ
  have hz : circleMap 0 1 θ ∈ Metric.closedBall (0 : ℂ) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right]
  exact ((hU _ (hDs hz)).contMDiffAt (hs.mem_nhds (hDs hz))).comp θ
    (contDiff_circleMap 0 1).contMDiff.contMDiffAt

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem mfderiv_diskMapBoundary {U : ℂ → M} {θ : ℝ}
    (hU : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (circleMap 0 1 θ)) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (U ∘ circleMap 0 1) θ (1 : ℝ) =
      diskMapPartial U (circleMap 0 1 θ) (Complex.I * circleMap 0 1 θ) := by
  have h := congrArg (fun p : TangentBundle 𝓘(ℝ, E) M => (p.2 : E))
    (tangent_velocity_comp hU (differentiable_circleMap 0 1 θ))
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (U ∘ circleMap 0 1) θ (1 : ℝ) =
    diskMapPartial U (circleMap 0 1 θ) (deriv (circleMap 0 1) θ) at h
  simpa only [deriv_circleMap, mul_comm] using h



theorem riemannianCurveSpeed_diskMapBoundary
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {θ : ℝ}
    (hU : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (circleMap 0 1 θ))
    (hconf : DiskMapConformalAt g U (circleMap 0 1 θ)) :
    riemannianCurveSpeed g (U ∘ circleMap 0 1) θ =
      Real.sqrt (diskMapConformalCoefficient g U (circleMap 0 1 θ)) := by
  unfold riemannianCurveSpeed
  erw [mfderiv_diskMapBoundary hU]
  exact hconf.boundary_arclengthDensity (by simp)

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskBoundaryMetric.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/ConformalConnection.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem fderiv_conformalPairing_within
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s K : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hconf : ∀ q ∈ K, DiskMapConformalAt g U q)
    {z : ℂ} (hz : z ∈ s) (hzK : z ∈ K) (hK : UniqueDiffWithinAt ℝ K z) (v w x : ℂ) :
    fderiv ℝ (fun q => g.inner (U q) (diskMapPartial U q w) (diskMapPartial U q x)) z v =
      fderiv ℝ (diskMapConformalCoefficient g U) z v * inner ℝ w x := by
  have heq : EqOn (fun q => g.inner (U q) (diskMapPartial U q w) (diskMapPartial U q x))
      (fun q => diskMapConformalCoefficient g U q * inner ℝ w x) K :=
    fun q hq => (hconf q hq).inner_partials w x
  have ha := ((contDiffOn_diskMapConformalCoefficient g hs hU z hz).contDiffAt
    (hs.mem_nhds hz)).differentiableAt (by simp)
  have hp := ((contDiffOn_diskMapMetricPairing g hs hU w x z hz).contDiffAt
    (hs.mem_nhds hz)).differentiableAt (by simp)
  have hd := fderivWithin_congr' (𝕜 := ℝ) heq hzK
  rw [fderivWithin_eq_fderiv hK hp, fderivWithin_eq_fderiv hK (ha.mul_const _)] at hd
  rw [hd, (ha.hasFDerivAt.mul_const (inner ℝ w x)).fderiv]
  simp [mul_comm]




theorem diskMapCovariantPartial_inner_conformal
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s K : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hconf : ∀ q ∈ K, DiskMapConformalAt g U q)
    {z : ℂ} (hz : z ∈ s) (hzK : z ∈ K) (hK : UniqueDiffWithinAt ℝ K z) (v w x : ℂ) :
    g.inner (U z) (diskMapCovariantPartial g U z v w) (diskMapPartial U z x) =
      (fderiv ℝ (diskMapConformalCoefficient g U) z v * inner ℝ w x +
        fderiv ℝ (diskMapConformalCoefficient g U) z w * inner ℝ v x -
        fderiv ℝ (diskMapConformalCoefficient g U) z x * inner ℝ v w) / 2 := by
  have hv := fderiv_conformalPairing_within g hs hU hconf hz hzK hK v w x
  have hw := fderiv_conformalPairing_within g hs hU hconf hz hzK hK w v x
  have hx := fderiv_conformalPairing_within g hs hU hconf hz hzK hK x v w
  rw [fderiv_diskMapMetricPairing g hs hU hz] at hv hw hx
  rw [g.symm (U z) (diskMapPartial U z w)] at hv
  rw [g.symm (U z) (diskMapPartial U z v)] at hw hx
  rw [diskMapCovariantPartial_symm g hs hU hz w v] at hw
  rw [diskMapCovariantPartial_symm g hs hU hz x v,
    diskMapCovariantPartial_symm g hs hU hz x w] at hx
  linarith



theorem diskMapCovariantPartial_inner_conformal_closedDisk
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hDs : Metric.closedBall 0 1 ⊆ s)
    (hconf : ∀ q ∈ Metric.closedBall 0 1, DiskMapConformalAt g U q)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 1) (v w x : ℂ) :
    g.inner (U z) (diskMapCovariantPartial g U z v w) (diskMapPartial U z x) =
      (fderiv ℝ (diskMapConformalCoefficient g U) z v * inner ℝ w x +
        fderiv ℝ (diskMapConformalCoefficient g U) z w * inner ℝ v x -
        fderiv ℝ (diskMapConformalCoefficient g U) z x * inner ℝ v w) / 2 := by
  apply diskMapCovariantPartial_inner_conformal g hs hU hconf (hDs hz) hz
  apply uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1) _ z hz
  rw [interior_closedBall (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
  exact ⟨0, Metric.mem_ball_self (by norm_num)⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/ConformalConnection.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskCovariantChain.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry Filter
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]





theorem covDerivAlong_diskMapPartial
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    {c v : ℝ → ℂ} {t : ℝ} (hc : DifferentiableAt ℝ c t)
    (hv : DifferentiableAt ℝ v t) (hz : c t ∈ s) :
    covDerivAlong g (U ∘ c) (fun r => diskMapPartial U (c r) (v r)) t =
      diskMapCovariantPartial g U (c t) (deriv c t) (v t) +
        diskMapPartial U (c t) (deriv v t) := by
  let F := (extChartAt 𝓘(ℝ, E) (U (c t))) ∘ U
  have hUz := (hU (c t) hz).contMDiffAt (hs.mem_nhds hz)
  have hF : ContDiffAt ℝ 2 F (c t) :=
    ((contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (x := U (c t))).comp (c t) hUz).contDiffAt.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hDF := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hrepnear : (fun q =>
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (U (c t))).continuousLinearMapAt ℝ (U q) ∘L
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U q) =ᶠ[𝓝 (c t)] fderiv ℝ F := by
    filter_upwards [hs.mem_nhds hz, hUz.continuousAt
      ((chartAt E (U (c t))).open_source.mem_nhds (mem_chart_source E (U (c t))))] with q hq hchart
    exact chartCoord_source_mfderiv
      (((hU q hq).contMDiffAt (hs.mem_nhds hq)).mdifferentiableAt (by simp)) (U (c t)) hchart
  have hrep : chartRepAt (U ∘ c) (fun r => diskMapPartial U (c r) (v r)) t =ᶠ[𝓝 t]
      (fun r => fderiv ℝ F (c r) (v r)) := by
    filter_upwards [hc.continuousAt.eventually hrepnear] with r hr
    exact congrArg (fun L => L (v r)) hr
  have hd := (hDF.hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt).clm_apply hv.hasDerivAt
  have hdrep := hd.congr_of_eventuallyEq hrep
  have hcurve := (hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt
  have hcov := covDerivAlong_chartCoord g (U ∘ c)
    (fun r => diskMapPartial U (c r) (v r)) t
  have hself (X : TangentSpace 𝓘(ℝ, E) (U (c t))) :
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (U (c t))).continuousLinearMapAt ℝ (U (c t)) X = X :=
    (trivToE_basepoint (U (c t)) X).trans
      (tangentSpaceModelContinuousLinearEquiv_apply (U (c t)) X)
  erw [hself] at hcov
  have hsecond := diskMapCovariantPartial_chart g hs hU hz (deriv c t) (v t)
  rw [hself] at hsecond
  have hpartial : diskMapPartial U (c t) (deriv v t) = fderiv ℝ F (c t) (deriv v t) := by
    have hp := congrArg (fun L => L (deriv v t)) hrepnear.eq_of_nhds
    erw [hself] at hp
    exact hp
  have hsecondD : fderiv ℝ (fun q => fderiv ℝ F q (v t)) (c t) (deriv c t) =
      fderiv ℝ (fderiv ℝ F) (c t) (deriv c t) (v t) := by
    rw [fderiv_clm_apply hDF (differentiableAt_const (v t))]
    simp
  rw [hcov, hsecond, hpartial]
  rw [chartCovDerivAlong_def, hdrep.deriv, hrep.eq_of_nhds]
  change _ + _ = (fderiv ℝ (fun q => fderiv ℝ F q (v t)) (c t) (deriv c t) + _) + _
  rw [hsecondD]
  have hchart : deriv (chartCurve (I := 𝓘(ℝ, E)) (U (c t)) (U ∘ c)) t =
      fderiv ℝ F (c t) (deriv c t) := hcurve.deriv
  erw [hchart]
  exact add_right_comm _ _ _




theorem covDerivAlong_diskMapVelocity
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) {t : ℝ} (hz : c t ∈ s) :
    covDerivAlong g (U ∘ c)
      (fun r => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (U ∘ c) r (1 : ℝ)) t =
      diskMapCovariantPartial g U (c t) (deriv c t) (deriv c t) +
        diskMapPartial U (c t) (deriv (deriv c) t) := by
  have heq : ∀ᶠ r in 𝓝 t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (U ∘ c) r (1 : ℝ) =
      diskMapPartial U (c r) (deriv c r) := by
    filter_upwards [hc.continuous.continuousAt (hs.mem_nhds hz)] with r hr
    exact congrArg (fun p : TangentBundle 𝓘(ℝ, E) M => (p.2 : E))
      (tangent_velocity_comp (((hU _ hr).contMDiffAt (hs.mem_nhds hr)).mdifferentiableAt (by simp))
        (hc.differentiable (by simp) r))
  rw [DifferentialGeometry.Geometry.Riemannian.Variation.covDerivAlong_congr_of_eventuallyEq g (U ∘ c) heq]
  exact covDerivAlong_diskMapPartial g hs hU (hc.differentiable (by simp) t)
    ((contDiff_infty_iff_deriv.mp hc).2.differentiable (by simp) t) hz

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskCovariantChain.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskBoundaryAcceleration.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry InnerProductSpace
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]





theorem diskMapBoundaryAcceleration_inner_radial
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hDs : Metric.closedBall 0 1 ⊆ s)
    (hconf : ∀ q ∈ Metric.closedBall 0 1, DiskMapConformalAt g U q) (θ : ℝ) :
    let c := circleMap 0 1
    g.inner (U (c θ))
      (covDerivAlong g (U ∘ c) (fun r => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (U ∘ c) r (1 : ℝ)) θ)
      (diskMapPartial U (c θ) (c θ)) =
        -diskMapConformalCoefficient g U (c θ) -
          fderiv ℝ (diskMapConformalCoefficient g U) (c θ) (c θ) / 2 := by
  let c := circleMap 0 1
  have hc : ContDiff ℝ ∞ c := contDiff_circleMap 0 1
  have hnorm : ‖c θ‖ = 1 := by simp [c]
  have hz : c θ ∈ Metric.closedBall (0 : ℂ) 1 := by simp [Metric.mem_closedBall, dist_zero_right, hnorm]
  have hd (r : ℝ) : deriv c r = Complex.I * c r := by simp [c, mul_comm]
  have hdd : deriv (deriv c) θ = -c θ := by
    rw [funext hd, deriv_const_mul _ (hc.differentiable (by simp) θ), hd,
      ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  change g.inner (U (c θ)) _ _ = _
  rw [covDerivAlong_diskMapVelocity g hs hU hc (hDs hz), hd, hdd]
  have hneg : diskMapPartial (E := E) U (c θ) (-c θ) = -diskMapPartial U (c θ) (c θ) := by
    unfold diskMapPartial
    exact map_neg _ _
  rw [hneg]
  simp only [map_add, _root_.add_apply, map_neg, _root_.neg_apply]
  rw [diskMapCovariantPartial_inner_conformal_closedDisk g hs hU hDs hconf hz,
    (hconf _ hz).inner_partials]
  have horth : inner ℝ (Complex.I * c θ) (c θ) = 0 := by
    simp [Complex.inner, Complex.mul_re, Complex.mul_im, mul_comm]
  have hrad : inner ℝ (c θ) (c θ) = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  have htan : inner ℝ (Complex.I * c θ) (Complex.I * c θ) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_mul, Complex.norm_I, hnorm]
    norm_num
  rw [horth, hrad, htan]
  ring

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskBoundaryAcceleration.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/DiskBoundary.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry InnerProductSpace
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]




theorem diskMapBoundaryCurvature_density
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hDs : Metric.closedBall 0 1 ⊆ s)
    (hconf : ∀ q ∈ Metric.closedBall 0 1, DiskMapConformalAt g U q)
    (θ : ℝ) (ha : 0 < diskMapConformalCoefficient g U (circleMap 0 1 θ)) :
    let c := circleMap 0 1
    g.inner (U (c θ)) (riemannianCurveCurvature g (U ∘ c) θ)
      (diskMapInwardConormal g U (c θ)) * Real.sqrt (diskMapConformalCoefficient g U (c θ)) =
        1 + fderiv ℝ (diskMapConformalCoefficient g U) (c θ) (c θ) /
          (2 * diskMapConformalCoefficient g U (c θ)) := by
  let c := circleMap 0 1
  have hz (r : ℝ) : c r ∈ Metric.closedBall (0 : ℂ) 1 := by
    simp [c, Metric.mem_closedBall, dist_zero_right]
  have hγ := contMDiff_diskMapBoundary hs hU hDs
  have hd := ((hU _ (hDs (hz θ))).contMDiffAt (hs.mem_nhds (hDs (hz θ)))).mdifferentiableAt (by simp)
  have hvel : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (U ∘ c) θ (1 : ℝ) =
      diskMapPartial U (c θ) (Complex.I * c θ) := mfderiv_diskMapBoundary hd
  have hspeed : riemannianCurveSpeed g (U ∘ c) θ =
      Real.sqrt (diskMapConformalCoefficient g U (c θ)) :=
    riemannianCurveSpeed_diskMapBoundary g hd (hconf _ (hz θ))
  have hne : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (U ∘ c) θ (1 : ℝ) ≠ 0 := by
    intro hzero
    have hpos := Real.sqrt_pos.mpr ha
    have hzeroSpeed : riemannianCurveSpeed g (U ∘ c) θ = 0 := by
      simp [riemannianCurveSpeed, hzero]
    rw [hspeed] at hzeroSpeed
    linarith
  have horth : g.inner (U (c θ)) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (U ∘ c) θ (1 : ℝ))
      (diskMapPartial U (c θ) (c θ)) = 0 := by
    erw [hvel, (hconf _ (hz θ)).inner_partials]
    simp [Complex.inner, Complex.mul_re, Complex.mul_im, mul_comm]
  have hcurv := riemannianCurveCurvature_inner_normal g hγ hne
    (diskMapPartial U (c θ) (c θ)) horth
  erw [diskMapBoundaryAcceleration_inner_radial g hs hU hDs hconf θ,
    hspeed, Real.sq_sqrt ha.le] at hcurv
  change g.inner (U (c θ)) _ _ * _ = _
  rw [(hconf _ (hz θ)).inwardConormal_flux]
  erw [hcurv]
  field_simp
  ring

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/DiskBoundary.lean ======
