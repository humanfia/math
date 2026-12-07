-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/EndNeckDatum.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/NeckMarkSideBridge.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.Polar
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.Scalar
import Submission.DG.Geometry.Neck.NormalizedDatum
import Submission.DG.Geometry.Metric.CylinderAxial
import Submission.DG.Geometry.Metric.PolarCoordinates
import Submission.DG.Geometry.Metric.RoundCylinder
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.RecenterAux
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalDiffeomorphEmbedding
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.Arity
import Submission.DG.Topology.Manifold.LocalDiffeomorphImmersion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/EndNeckDatum.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Metric.sphere (0 : E3) 1
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
private local instance : Fact (Module.finrank ℝ E3 = 3) := ⟨by simp⟩

private def shift (r δ : ℝ) : bufferedCylinder δ → S2 × ℝ :=
  fun q => cylinderAxialDiffeomorph (I := 𝓡 2) r 1 (by norm_num) q.val
private theorem shift_smooth (r δ : ℝ) : ContMDiff IC IC ∞ (shift r δ) :=
  (cylinderAxialDiffeomorph (I := 𝓡 2) r 1 (by norm_num)).contMDiff.comp contMDiff_subtype_val
private theorem shift_derivative (r δ : ℝ) (q : bufferedCylinder δ)
    (v : TangentSpace IC q) : mfderiv IC IC (shift r δ) q v = v := by
  have h := congrArg (fun D => D v) (mfderiv_comp q
    ((cylinderAxialDiffeomorph (I := 𝓡 2) r 1 (by norm_num)).contMDiff.mdifferentiable (by decide : (∞ : WithTop ℕ∞) ≠ 0) q.val)
    ((contMDiff_subtype_val (I := IC) (U := bufferedCylinder δ)).mdifferentiable (by decide : (∞ : WithTop ℕ∞) ≠ 0) q))
  change mfderiv IC IC (shift r δ) q v = _ at h
  rw [ContinuousLinearMap.comp_apply, mfderiv_subtype_val] at h
  rw [cylinderAxialDiffeomorph_mfderiv] at h
  change mfderiv IC IC (shift r δ) q v = (v.1, 1 * v.2) at h
  exact h.trans (by change (v.1, 1 * v.2) = v; rw [one_mul]; rfl)
private theorem shift_end {r δ : ℝ} (hr : transitionEnd + δ⁻¹ + 1 < r)
    (q : bufferedCylinder δ) : transitionEnd < (shift r δ q).2 := by
  change transitionEnd < r + 1 * q.val.2
  have hq := q.property.1
  linarith

def endNeckMap (r δ : ℝ) (q : bufferedCylinder δ) : E3 := euclideanPolarMap (shift r δ q)

theorem endNeckMap_apply (r δ : ℝ) (q : bufferedCylinder δ) :
    endNeckMap r δ q = (r + q.val.2) • (q.val.1 : E3) := by
  simp only [endNeckMap, euclideanPolarMap, shift, cylinderAxialDiffeomorph_apply, one_mul]

private theorem end_smooth (r δ : ℝ) : ContMDiff IC (𝓡 3) ∞ (endNeckMap r δ) :=
  euclideanPolarMap_smooth.comp (shift_smooth r δ)
private theorem end_derivative (r δ : ℝ) (q : bufferedCylinder δ) (v : TangentSpace IC q) :
    mfderiv IC (𝓡 3) (endNeckMap r δ) q v =
      mfderiv IC (𝓡 3) euclideanPolarMap (shift r δ q) v := by
  have h := congrArg (fun D => D v) (mfderiv_comp q
    (euclideanPolarMap_smooth.mdifferentiable (by decide : (∞ : WithTop ℕ∞) ≠ 0) (shift r δ q))
    ((shift_smooth r δ).mdifferentiable (by decide : (∞ : WithTop ℕ∞) ≠ 0) q))
  change mfderiv IC (𝓡 3) (endNeckMap r δ) q v = _ at h
  rw [ContinuousLinearMap.comp_apply, shift_derivative] at h
  exact h
private theorem end_injective {r δ : ℝ} (hr : transitionEnd + δ⁻¹ + 1 < r) :
    Injective (endNeckMap r δ) := by
  intro q q' h
  have hs := euclideanPolarMap_injOn (transitionEnd_pos.trans (shift_end hr q))
    (transitionEnd_pos.trans (shift_end hr q')) h
  exact Subtype.val_injective
    ((cylinderAxialDiffeomorph (I := 𝓡 2) r 1 (by norm_num)).injective hs)
private theorem end_immersion {r δ : ℝ} (hr : transitionEnd + δ⁻¹ + 1 < r)
    (q : bufferedCylinder δ) : Injective (mfderiv IC (𝓡 3) (endNeckMap r δ) q) := by
  have hp := PartialDiffeomorph.isLocalDiffeomorphAt IC (𝓡 3) ∞
    (euclideanPolarDiffeomorph (n := 2))
    (transitionEnd_pos.trans (shift_end hr q))
  intro v w h
  rw [end_derivative, end_derivative] at h
  exact (hp.mfderivToContinuousLinearEquiv (by simp)).injective h

theorem endNeckMap_norm {r δ : ℝ} (hr : transitionEnd + δ⁻¹ + 1 < r)
    (q : bufferedCylinder δ) : ‖endNeckMap r δ q‖ = r + q.val.2 := by
  exact (euclideanPolarMap_norm_of_pos (transitionEnd_pos.trans (shift_end hr q))).trans
    (by simp only [shift, cylinderAxialDiffeomorph_apply, one_mul])

theorem endNeckMap_scalar {r δ : ℝ} (hr : transitionEnd + δ⁻¹ + 1 < r)
    (q : bufferedCylinder δ) : metricScalarAt metric (endNeckMap r δ q) = 1 := by
  apply metricScalarAt_cylindrical
  change transitionEnd ≤ ‖euclideanPolarMap (shift r δ q)‖
  rw [euclideanPolarMap_norm_of_pos (transitionEnd_pos.trans (shift_end hr q))]
  exact (shift_end hr q).le

private theorem end_tensor {r δ : ℝ} (hr : transitionEnd + δ⁻¹ + 1 < r)
    (q : bufferedCylinder δ) (v w : TangentSpace IC q) :
    metric.inner (endNeckMap r δ q)
      (mfderiv IC (𝓡 3) (endNeckMap r δ) q v)
    (mfderiv IC (𝓡 3) (endNeckMap r δ) q w) = (referenceMetric δ).inner q v w := by
  rw [end_derivative, end_derivative]
  rw [endNeckMap, referenceMetric, SmoothRiemannianMetric.restrictOpen_inner]
  let gS := scaleMetric 2 (by norm_num)
    (DifferentialGeometry.Geometry.roundMetric (E := E3) (n := 2))
  have hmetric := congrArg
    (fun g : SmoothRiemannianMetric IC (S2 × ℝ) => g.inner (q : S2 × ℝ) v w)
    (pullback_cylinderMetric_cylinderAxialDiffeomorph gS r 1 (by norm_num))
  have hpull := Diffeomorph.pullbackMetric_inner (cylinderMetric gS)
    (cylinderAxialDiffeomorph (I := 𝓡 2) r 1 (by norm_num))
    (q : S2 × ℝ) v w
  have htransport := hpull.symm.trans hmetric
  have hdv := cylinderAxialDiffeomorph_mfderiv
    (I := 𝓡 2) r 1 (by norm_num) (q : S2 × ℝ) v
  have hdw := cylinderAxialDiffeomorph_mfderiv
    (I := 𝓡 2) r 1 (by norm_num) (q : S2 × ℝ) w
  rw [hdv, hdw] at htransport
  simp only [one_mul] at htransport
  have hv : (v.1, v.2) = v := rfl
  have hw : (w.1, w.2) = w := rfl
  rw [hv, hw] at htransport
  have hgS : cylinderMetric gS = roundCylinderMetric (E := E3) (n := 2) := by
    rfl
  have hshift :
      cylinderAxialDiffeomorph (I := 𝓡 2) r 1 (by norm_num) (q : S2 × ℝ) =
        shift r δ q := by
    rfl
  rw [hgS, hshift] at htransport
  have htransport' :
      (roundCylinderMetric (E := E3) (n := 2)).inner (shift r δ q) v w =
        (roundCylinderMetric (E := E3) (n := 2)).inner (q : S2 × ℝ) v w := by
    exact htransport
  exact (metric_polar_pullback_cylindrical
    (shift r δ q) (shift_end hr q).le v w).trans htransport'

def endNeckDatum (r δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : transitionEnd + δ⁻¹ + 1 < r) (k : ℕ) (side : Bool) :
    normalizedDatum metric (r • (spherePoint : E3)) δ k := by
  have hc : endNeckMap r δ (cylinderCenter δ hδ) = r • (spherePoint : E3) := by
    rw [endNeckMap_apply]; simp only [cylinderCenter, add_zero]
  have hscalar : metricScalarAt metric (r • (spherePoint : E3)) = 1 := by
    rw [← hc]; exact endNeckMap_scalar hr _
  have hp : 0 < metricScalarAt metric (r • (spherePoint : E3)) := by rw [hscalar]; norm_num
  have hloc := isLocalDiffeomorph_of_injective_mfderiv (endNeckMap r δ) (end_smooth r δ)
    (end_immersion hr) (by simp)
  have he : pullbackMetricOfInjectiveLocalDiffeomorph (scaleMetric _ hp metric)
      (endNeckMap r δ) hloc (end_injective hr) = referenceMetric δ := by
    apply SmoothRiemannianMetric.ext_inner
    intro q v w
    rw [pullbackMetricOfInjectiveLocalDiffeomorph_inner, scaleMetric_inner, hscalar, one_mul]
    exact end_tensor hr q v w
  refine
    { precision_pos := hδ
      precision_lt_one := hδ1
      map := endNeckMap r δ
      smooth := end_smooth r δ
      injective := end_injective hr
      immersion := end_immersion hr
      center_eq := hc
      scalar_pos := hp
      retainedSide := side
      error_lt := ?_ }
  change metricDerivENormSupOn (controlledCylinder δ) k
    (pullbackMetricOfInjectiveLocalDiffeomorph (scaleMetric _ hp metric)
      (endNeckMap r δ) hloc (end_injective hr)) (referenceMetric δ) (referenceMetric δ) < _
  rw [he, metricDerivENormSupOn_self]
  exact ENNReal.ofReal_pos.mpr hδ

theorem endNeckDatum_map (r δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : transitionEnd + δ⁻¹ + 1 < r) (k : ℕ) (side : Bool) :
    (endNeckDatum r δ hδ hδ1 hr k side).map = endNeckMap r δ := rfl

theorem endNeckDatum_normalizedMetric (r δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : transitionEnd + δ⁻¹ + 1 < r) (k : ℕ) (side : Bool) :
    (endNeckDatum r δ hδ hδ1 hr k side).normalizedMetric = referenceMetric δ := by
  apply SmoothRiemannianMetric.ext_inner
  intro q v w
  rw [normalizedDatum.normalizedMetric_inner]
  have hc : endNeckMap r δ (cylinderCenter δ hδ) = r • (spherePoint : E3) := by
    rw [endNeckMap_apply]; simp only [cylinderCenter, add_zero]
  have hscalar : metricScalarAt metric (r • (spherePoint : E3)) = 1 := by
    rw [← hc]; exact endNeckMap_scalar hr _
  rw [hscalar, one_mul]
  exact end_tensor hr q v w

theorem endNeckDatum_retainedSide (r δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : transitionEnd + δ⁻¹ + 1 < r) (k : ℕ) (side : Bool) :
    (endNeckDatum r δ hδ hδ1 hr k side).retainedSide = side := rfl
end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/EndNeckDatum.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/NeckMarkSideBridge.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Function
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Neck (bufferedCylinder referenceMetric normalizedDatum
  spherePoint cylinderCenter)

universe u

private local instance : Fact (Module.finrank ℝ ThreeSpace = 2 + 1) := ⟨by simp [ThreeSpace]⟩

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {h : SmoothRiemannianMetric ThreeModel M} {δ : ℝ} {k : ℕ}

omit [T2Space M] [SigmaCompactSpace M] in
theorem NormalizedNeck.sphereMark_eq_of_chart_eq_of_center_eq {N₁ N₂ : NormalizedNeck h δ k}
    (hchart : N₁.chart = N₂.chart) (hcenter : N₁.center = N₂.center) :
    N₁.sphereMark = N₂.sphereMark := by
  have h₁ : N₂.chart ⟨(N₁.sphereMark, 0), by
      have := inv_pos.mpr N₁.delta_pos
      constructor <;> linarith⟩ = N₂.center := by
    rw [← hchart, ← hcenter]
    exact N₁.marked
  have h₂ : N₂.chart ⟨(N₂.sphereMark, 0), by
      have := inv_pos.mpr N₂.delta_pos
      constructor <;> linarith⟩ = N₂.center := N₂.marked
  have h₃ := N₂.chart_smooth.isEmbedding.injective (h₁.trans h₂.symm)
  have h₄ := congrArg (fun x : neckBuffer δ => ((x : Sphere 2 × ℝ).1)) h₃
  simpa using h₄

omit [T2Space M] [SigmaCompactSpace M] in
theorem NormalizedNeck.sphereMark_eq_spherePoint_iff_chart_cylinderCenter
    (N : NormalizedNeck h δ k) :
    N.sphereMark = spherePoint ↔
      N.chart (cylinderCenter δ N.delta_pos : neckBuffer δ) = N.center := by
  constructor
  · intro hmark
    have hp : (cylinderCenter δ N.delta_pos : neckBuffer δ) =
        ⟨(N.sphereMark, 0), by
          have := inv_pos.mpr N.delta_pos
          constructor <;> linarith⟩ := by
      apply Subtype.ext
      simp only [cylinderCenter, hmark]
    rw [hp]
    exact N.marked
  · intro hcenter
    have h₁ : N.chart ⟨(N.sphereMark, 0), by
        have := inv_pos.mpr N.delta_pos
        constructor <;> linarith⟩ = N.center := N.marked
    have h₃ := N.chart_smooth.isEmbedding.injective (h₁.trans hcenter.symm)
    have h₄ := congrArg (fun x : neckBuffer δ => ((x : Sphere 2 × ℝ).1)) h₃
    have h₅ : ((cylinderCenter δ N.delta_pos : neckBuffer δ) : Sphere 2 × ℝ) =
        (spherePoint, 0) :=
      rfl
    rw [h₅] at h₄
    simpa using h₄

omit [SigmaCompactSpace M] in
theorem NormalizedNeck.sphereMark_eq_spherePoint_of_datum (N : NormalizedNeck h δ k)
    (d : normalizedDatum h N.center δ k)
    (hchart : ∀ x : bufferedCylinder δ, d.map x = N.chart x) : N.sphereMark = spherePoint := by
  rw [N.sphereMark_eq_spherePoint_iff_chart_cylinderCenter]
  exact (hchart _).symm.trans ((rfl : d.map (cylinderCenter δ N.delta_pos : bufferedCylinder δ) =
    d.map (cylinderCenter δ d.precision_pos)).trans d.center_eq)

omit [SigmaCompactSpace M] in
theorem NormalizedNeck.not_exists_datum_of_sphereMark_ne (N : NormalizedNeck h δ k)
    (hne : N.sphereMark ≠ spherePoint) :
    ¬ ∃ d : normalizedDatum h N.center δ k,
        ∀ x : bufferedCylinder δ, d.map x = N.chart x := by
  rintro ⟨d, hchart⟩
  exact hne (N.sphereMark_eq_spherePoint_of_datum d hchart)

omit [T2Space M] [SigmaCompactSpace M] in
theorem NormalizedNeck.exists_sphereMark_ne_of_scalar_eq (N : NormalizedNeck h δ k)
    (y : Sphere 2) (hy : y ≠ N.sphereMark) (hmem : (y, 0) ∈ neckBuffer δ)
    (hscalar : metricScalarAt h (N.chart ⟨(y, 0), hmem⟩) = N.scale) :
    ∃ N' : NormalizedNeck h δ k, N'.sphereMark ≠ N.sphereMark ∧ N'.chart = N.chart ∧
      N'.normalizedMetric = N.normalizedMetric := by
  exact ⟨{ N with
    sphereMark := y
    center := N.chart ⟨(y, 0), hmem⟩
    marked := congrArg (fun q : neckBuffer δ => N.chart q) (Subtype.ext rfl)
    scale_scalar := hscalar.symm }, hy, rfl, rfl⟩

open DifferentialGeometry.PDE.RicciFlow.StandardCap
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
  (localDiffeomorphAt_isImmersionAtOfComplement)
open DifferentialGeometry.CheegerGromovCompactness

private local instance : Fact (Module.finrank ℝ ThreeSpace = 3) := ⟨by simp [ThreeSpace]⟩

theorem referenceMetric_eq_roundCylinderMetric_neckBuffer (δ : ℝ) :
    referenceMetric δ = roundCylinderMetric.restrictOpen (neckBuffer δ) := by
  rw [referenceMetric, roundCylinderMetric_eq_geometry]
  rfl

private theorem metricDerivNormSupOn_self_neckClosedTest (δ : ℝ) (k : ℕ)
    (g : SmoothRiemannianMetric NeckCylinderModel (neckBuffer δ)) :
    metricDerivNormSupOn (neckClosedTest δ) k g g g = 0 := by
  refine le_antisymm ?_ ?_
  · refine Real.sSup_le (fun r hr => ?_) le_rfl
    obtain ⟨a, _ha, x, _hx, rfl⟩ := hr
    exact le_of_eq (metricDerivNorm_self a g g x)
  · exact Real.sSup_nonneg (fun r hr => by
      obtain ⟨a, _ha, x, _hx, rfl⟩ := hr
      rw [metricDerivNorm_self])

private theorem endNeckMarker_mem (y : Sphere 2) {δ : ℝ} (hδ : 0 < δ) :
    ((y, 0) : Sphere 2 × ℝ) ∈ neckBuffer δ := by
  change -δ⁻¹ - 1 < (0 : ℝ) ∧ (0 : ℝ) < δ⁻¹ + 1
  have hi := inv_pos.mpr hδ
  constructor <;> linarith

private theorem endNeckMap_marker (r δ : ℝ) (hδ : 0 < δ) (y : Sphere 2) :
    endNeckMap r δ ⟨(y, 0), endNeckMarker_mem y hδ⟩ = r • (y : ThreeSpace) := by
  rw [endNeckMap_apply]
  simp only [add_zero]

private theorem metricScalarAt_endNeckMap_marker (r δ : ℝ) (hδ : 0 < δ)
    (hr : transitionEnd + δ⁻¹ + 1 < r) (y : Sphere 2) :
    metricScalarAt metric (r • (y : ThreeSpace)) = 1 := by
  rw [← endNeckMap_marker r δ hδ y]
  exact endNeckMap_scalar hr _

private theorem metricScalarAt_endNeckMap_center (r δ : ℝ) (hδ : 0 < δ)
    (hr : transitionEnd + δ⁻¹ + 1 < r) :
    metricScalarAt metric (r • (spherePoint : ThreeSpace)) = 1 :=
  metricScalarAt_endNeckMap_marker r δ hδ hr spherePoint

private theorem endNeckMap_isImmersion (r δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : transitionEnd + δ⁻¹ + 1 < r) (k : ℕ) :
    Manifold.IsImmersion NeckCylinderModel ThreeModel ∞
      (fun z : neckBuffer δ => endNeckMap r δ z) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) =
      Module.finrank ℝ ThreeSpace := by
    simp
  have hloc : IsLocalDiffeomorph NeckCylinderModel (𝓡 3) ∞ (endNeckMap r δ) :=
    isLocalDiffeomorph_of_injective_mfderiv (endNeckMap r δ)
      (endNeckDatum r δ hδ hδ1 hr k false).smooth
      (endNeckDatum r δ hδ hδ1 hr k false).immersion hdim
  have h : Manifold.IsImmersion NeckCylinderModel (𝓡 3) ∞ (endNeckMap r δ) :=
    Manifold.IsImmersionOfComplement.isImmersion fun z =>
      localDiffeomorphAt_isImmersionAtOfComplement (hloc z)
  exact h

private theorem endNeckMap_isEmbedding (r δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : transitionEnd + δ⁻¹ + 1 < r) (k : ℕ) :
    Topology.IsEmbedding (fun z : neckBuffer δ => endNeckMap r δ z) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) =
      Module.finrank ℝ ThreeSpace := by
    simp
  have h : _root_.Topology.IsOpenEmbedding (endNeckMap r δ) :=
    isOpenEmbedding_of_injective_immersion (endNeckMap r δ)
      (endNeckDatum r δ hδ hδ1 hr k false).smooth
      (endNeckDatum r δ hδ hδ1 hr k false).injective
      (endNeckDatum r δ hδ hδ1 hr k false).immersion hdim
  exact h.toIsEmbedding

def endNeckNormalizedNeck (r δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : transitionEnd + δ⁻¹ + 1 < r) (k : ℕ) (y : Sphere 2) :
    NormalizedNeck metric δ k where
  delta_pos := hδ
  delta_lt_one := hδ1
  sphereMark := y
  center := r • (y : ThreeSpace)
  chart := ⟨fun z : neckBuffer δ => endNeckMap r δ z,
    (endNeckDatum r δ hδ hδ1 hr k false).smooth.continuous⟩
  chart_smooth := ⟨endNeckMap_isImmersion r δ hδ hδ1 hr k,
    endNeckMap_isEmbedding r δ hδ hδ1 hr k⟩
  marked := endNeckMap_marker r δ hδ y
  scale := 1
  scale_pos := one_pos
  scale_scalar := (metricScalarAt_endNeckMap_marker r δ hδ hr y).symm
  normalizedMetric := (endNeckDatum r δ hδ hδ1 hr k false).normalizedMetric
  normalized_inner := by
    intro x V W
    have h := (endNeckDatum r δ hδ hδ1 hr k false).normalizedMetric_inner x V W
    rw [metricScalarAt_endNeckMap_center r δ hδ hr, one_mul] at h
    have h' : ((endNeckDatum r δ hδ hδ1 hr k false).normalizedMetric.inner x V W) =
        metric.inner ((fun z : neckBuffer δ => endNeckMap r δ z) x)
          (mfderiv NeckCylinderModel ThreeModel (fun z : neckBuffer δ => endNeckMap r δ z) x V)
          (mfderiv NeckCylinderModel ThreeModel
            (fun z : neckBuffer δ => endNeckMap r δ z) x W) := h
    rw [one_mul]
    exact h'
  closeness := by
    rw [endNeckDatum_normalizedMetric, referenceMetric_eq_roundCylinderMetric_neckBuffer,
      metricDerivNormSupOn_self_neckClosedTest]
    exact hδ

theorem endNeckNormalizedNeck_sphereMark (r δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : transitionEnd + δ⁻¹ + 1 < r) (k : ℕ) (y : Sphere 2) :
    (endNeckNormalizedNeck r δ hδ hδ1 hr k y).sphereMark = y := rfl

theorem endNeckNormalizedNeck_center (r δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : transitionEnd + δ⁻¹ + 1 < r) (k : ℕ) (y : Sphere 2) :
    (endNeckNormalizedNeck r δ hδ hδ1 hr k y).center = r • (y : ThreeSpace) := rfl

theorem endNeckNormalizedNeck_chart (r δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : transitionEnd + δ⁻¹ + 1 < r) (k : ℕ) (y : Sphere 2) :
    ((endNeckNormalizedNeck r δ hδ hδ1 hr k y).chart : neckBuffer δ → ThreeSpace) =
      fun z : neckBuffer δ => endNeckMap r δ z := rfl

theorem endNeckNormalizedNeck_normalizedMetric (r δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : transitionEnd + δ⁻¹ + 1 < r) (k : ℕ) (y : Sphere 2) :
    (endNeckNormalizedNeck r δ hδ hδ1 hr k y).normalizedMetric = referenceMetric δ :=
  endNeckDatum_normalizedMetric r δ hδ hδ1 hr k false

theorem neg_spherePoint_ne_spherePoint : (-spherePoint : Sphere 2) ≠ spherePoint :=
  fun h => ne_neg_of_mem_unit_sphere ℝ spherePoint h.symm

theorem endNeckNormalizedNeck_sphereMark_countermodel (r δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : transitionEnd + δ⁻¹ + 1 < r) (k : ℕ) :
    (endNeckNormalizedNeck r δ hδ hδ1 hr k (-spherePoint)).sphereMark ≠
        (endNeckNormalizedNeck r δ hδ hδ1 hr k spherePoint).sphereMark ∧
      (endNeckNormalizedNeck r δ hδ hδ1 hr k (-spherePoint)).chart =
        (endNeckNormalizedNeck r δ hδ hδ1 hr k spherePoint).chart ∧
      (endNeckNormalizedNeck r δ hδ hδ1 hr k (-spherePoint)).normalizedMetric =
        (endNeckNormalizedNeck r δ hδ hδ1 hr k spherePoint).normalizedMetric :=
  ⟨neg_spherePoint_ne_spherePoint, rfl, rfl⟩

theorem endNeckNormalizedNeck_exists_datum (r δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : transitionEnd + δ⁻¹ + 1 < r) (k : ℕ) :
    ∃ d : normalizedDatum metric
        (endNeckNormalizedNeck r δ hδ hδ1 hr k spherePoint).center δ k,
      ∀ x : bufferedCylinder δ,
        d.map x = (endNeckNormalizedNeck r δ hδ hδ1 hr k spherePoint).chart x :=
  ⟨endNeckDatum r δ hδ hδ1 hr k false, fun _ => rfl⟩

theorem endNeckNormalizedNeck_not_exists_datum_neg (r δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : transitionEnd + δ⁻¹ + 1 < r) (k : ℕ) :
    ¬ ∃ d : normalizedDatum metric
        (endNeckNormalizedNeck r δ hδ hδ1 hr k (-spherePoint)).center δ k,
      ∀ x : bufferedCylinder δ,
        d.map x = (endNeckNormalizedNeck r δ hδ hδ1 hr k (-spherePoint)).chart x := by
  refine NormalizedNeck.not_exists_datum_of_sphereMark_ne
    (endNeckNormalizedNeck r δ hδ hδ1 hr k (-spherePoint)) ?_
  rw [endNeckNormalizedNeck_sphereMark]
  exact neg_spherePoint_ne_spherePoint

theorem endNeckDatum_retainedSide_countermodel (r δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : transitionEnd + δ⁻¹ + 1 < r) (k : ℕ) :
    (endNeckDatum r δ hδ hδ1 hr k false).retainedSign ≠
        (endNeckDatum r δ hδ hδ1 hr k true).retainedSign ∧
      (endNeckDatum r δ hδ hδ1 hr k false).map =
        (endNeckDatum r δ hδ hδ1 hr k true).map ∧
      (endNeckDatum r δ hδ hδ1 hr k false).normalizedMetric =
        (endNeckDatum r δ hδ hδ1 hr k true).normalizedMetric := by
  refine ⟨?_, rfl, ?_⟩
  · rw [normalizedDatum.retainedSign, normalizedDatum.retainedSign,
      endNeckDatum_retainedSide, endNeckDatum_retainedSide]
    norm_num
  · rw [endNeckDatum_normalizedMetric, endNeckDatum_normalizedMetric]

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.Geometry.Neck

open scoped ContDiff ENNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}

private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3) :=
  ⟨by simp⟩

def normalizedDatum.withRetainedSide (d : normalizedDatum g x₀ δ k) (b : Bool) :
    normalizedDatum g x₀ δ k :=
  { d with retainedSide := b }

theorem normalizedDatum.withRetainedSide_retainedSide (d : normalizedDatum g x₀ δ k) (b : Bool) :
    (d.withRetainedSide b).retainedSide = b := rfl

theorem normalizedDatum.withRetainedSide_geometric_eq (d : normalizedDatum g x₀ δ k) (b : Bool) :
    (d.withRetainedSide b).map = d.map ∧ (d.withRetainedSide b).smooth = d.smooth ∧
      (d.withRetainedSide b).center_eq = d.center_eq ∧
      (d.withRetainedSide b).normalizedMetric = d.normalizedMetric ∧
      (d.withRetainedSide b).error_lt = d.error_lt :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem normalizedDatum.withRetainedSide_ne (d : normalizedDatum g x₀ δ k) (b : Bool)
    (hb : b ≠ d.retainedSide) : d.withRetainedSide b ≠ d := by
  intro h
  exact hb (by rw [← h, d.withRetainedSide_retainedSide])

theorem roundCylinderDatum_retainedSide_countermodel (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (k : ℕ) :
    (roundCylinderDatum δ hδ hδ1 k false).retainedSign ≠
        (roundCylinderDatum δ hδ hδ1 k true).retainedSign ∧
      (roundCylinderDatum δ hδ hδ1 k false).map =
        (roundCylinderDatum δ hδ hδ1 k true).map := by
  refine ⟨?_, rfl⟩
  · rw [normalizedDatum.retainedSign, normalizedDatum.retainedSign,
      roundCylinderDatum_retainedSide, roundCylinderDatum_retainedSide]
    norm_num

end DifferentialGeometry.Geometry.Neck


namespace DifferentialGeometry.Geometry.Neck.normalizedDatum

open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology.Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric ThreeModel M} {x₀ : M} {δ : ℝ} {k : ℕ}

private local instance : Fact (Module.finrank ℝ ThreeSpace = 2 + 1) := ⟨by simp [ThreeSpace]⟩

def toNormalizedNeck (d : normalizedDatum g x₀ δ k) :
    NormalizedNeck g δ k := by
  refine ⟨d.precision_pos, d.precision_lt_one, spherePoint, x₀,
    ⟨d.map, d.smooth.continuous⟩, ?_, ?_, metricScalarAt g x₀, d.scalar_pos, rfl,
    d.normalizedMetric, ?_, ?_⟩
  · exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_injective_mfderiv
      d.smooth d.injective d.immersion (by simp [ThreeSpace])
  · exact d.center_eq
  · exact d.normalizedMetric_inner
  · have hE := d.error_lt
    change metricDerivENormSupOn (controlledCylinder δ) k d.normalizedMetric
      (referenceMetric δ) (referenceMetric δ) < ENNReal.ofReal δ at hE
    rw [metricDerivENormSupOn_eq_ofReal_of_isCompact
      (isCompact_controlledCylinder δ) k d.normalizedMetric (referenceMetric δ) (referenceMetric δ)] at hE
    have hnorm : metricDerivNormSupOn (controlledCylinder δ) k d.normalizedMetric
        (referenceMetric δ) (referenceMetric δ) < δ :=
      (ENNReal.ofReal_lt_ofReal_iff d.precision_pos).mp hE
    have hset : controlledCylinder δ = neckClosedTest δ := by
      ext x
      rfl
    rw [hset] at hnorm
    rw [← referenceMetric_eq_roundCylinderMetric_neckBuffer δ]
    exact hnorm

@[simp] theorem toNormalizedNeck_chart (d : normalizedDatum g x₀ δ k) :
    (d.toNormalizedNeck.chart : neckBuffer δ → M) = d.map := by
  rfl

@[simp] theorem toNormalizedNeck_center (d : normalizedDatum g x₀ δ k) :
    d.toNormalizedNeck.center = x₀ := rfl

@[simp] theorem toNormalizedNeck_sphereMark (d : normalizedDatum g x₀ δ k) :
    d.toNormalizedNeck.sphereMark = spherePoint := rfl

end DifferentialGeometry.Geometry.Neck.normalizedDatum
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/NeckMarkSideBridge.lean ======
