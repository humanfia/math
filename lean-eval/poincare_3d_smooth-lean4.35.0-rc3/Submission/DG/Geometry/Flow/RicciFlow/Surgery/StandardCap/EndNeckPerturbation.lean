-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/SpatialCapFrontier.lean, DifferentialGeometry/Geometry/Neck/ScalarNormalization.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/EndNeckPerturbation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.NeckMarkSideBridge
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.NeckSpatialBridge
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckCap
import Submission.DG.Geometry.Neck.SpatialLevelEmbedding
import Submission.DG.Topology.SphereSeparation.StandardSphere
import Submission.DG.Topology.SphereSeparation.Transport
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.Distance
import Submission.DG.Topology.Manifold.SmoothEmbeddingDiffeomorph
import Submission.DG.Geometry.Neck.ScalarControl
import Submission.DG.Geometry.Metric.DerivativeScaleENorm
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.OpenEmbedding
import Submission.DG.Topology.SigmaCompactOpen

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/SpatialCapFrontier.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Topology.SphereSeparation
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap

private theorem exists_compactDomain_closedBall {r : ℝ} (hr : 0 < r) :
    ∃ K : CompactDomain ThreeSpace, K.carrier = Metric.closedBall (0 : ThreeSpace) r ∧
      Nonempty (CapCore K.carrier) := by
  let F := (LinearEquiv.smulOfNeZero ℝ ThreeSpace r hr.ne').toContinuousLinearEquiv.toDiffeomorph
  let e : Sphere 2 → ThreeSpace := F ∘ Subtype.val
  have he : IsSmoothEmbedding I2 I3 ∞ e :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_comp I2 I3
      Subtype.val (isSmoothEmbedding_coe_sphere (E := ThreeSpace) (n := 2)) F
  have hfront : range e = F '' Metric.sphere (0 : ThreeSpace) 1 := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.val,y.property,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
  let K := CompactDomain.ofSphereSides he (standardUnitSphereSides.image F.toHomeomorph) hfront
  have hK : K.carrier = F '' Metric.closedBall (0 : ThreeSpace) 1 := by
    change closure (F.toHomeomorph '' Metric.ball (0 : ThreeSpace) 1) =
      F.toHomeomorph '' Metric.closedBall (0 : ThreeSpace) 1
    rw [← F.toHomeomorph.image_closure, closure_ball _ one_ne_zero]
  have hscale : F '' Metric.closedBall (0 : ThreeSpace) 1 = Metric.closedBall (0 : ThreeSpace) r
    := by
    change (fun x : ThreeSpace => r • x) '' Metric.closedBall 0 1 = _
    rw [Set.image_smul, smul_closedBall' hr.ne']
    simp only [smul_zero,Real.norm_eq_abs,abs_of_pos hr,mul_one]
  refine ⟨K,hK.trans hscale,?_⟩
  rw [hK]
  exact ⟨CapCore.ball F.toPartialDiffeomorph (fun _ _ => mem_univ _) rfl⟩

theorem exists_spatial_neck_closed_ball_frontier
    {eps r : ℝ} (heps : 0 < eps) (hepssmall : eps < 1 / 11)
    (hr : transitionEnd + eps⁻¹ + 1 < r) {s : ℝ}
    (hs : s ∈ Ioo (-eps⁻¹) eps⁻¹) :
    ∃ nk : SpatialNeck metric eps (r • (spherePoint : ThreeSpace)),
      (∀ z : neckBuffer eps, nk.map z.val = (r + z.val.2) • (z.val.1 : ThreeSpace)) ∧
      ∃ K : CompactDomain ThreeSpace,
        K.carrier = Metric.closedBall (0 : ThreeSpace) (r+s) ∧ Nonempty (CapCore K.carrier) ∧
        (0 : ThreeSpace) ∈ interior K.carrier ∧
        frontier K.carrier = range (fun q : Sphere 2 => nk.map (q,s)) ∧
        IsSmoothEmbedding I2 I3 ∞ (fun q : Sphere 2 => nk.map (q,s)) ∧
        (∀ z ∈ frontier K.carrier, metricScalarAt metric z = 1) ∧
        (∀ q : Sphere 2, ∀ t : ℝ, s+t ∈ Ioo (-eps⁻¹) eps⁻¹ →
          (nk.map (q,s+t) ∈ K.carrier ↔ t ≤ 0)) ∧
        (∀ z ∈ K.carrier, riemannianEDistOf metric 0 z ≤ ENNReal.ofReal (r+s)) := by
  let d := endNeckDatum r eps heps (hepssmall.trans (by norm_num)) hr ⌈eps⁻¹⌉₊ true
  obtain ⟨nk,hmark,hmap⟩ := d.toNormalizedNeck.exists_spatialNeck le_rfl hepssmall le_rfl
  change SpatialNeck metric eps (r • (spherePoint : ThreeSpace)) at nk
  have hmap' (z : neckBuffer eps) : nk.map z.val = (r+z.val.2) • (z.val.1 : ThreeSpace) := by
    exact (hmap z).trans (endNeckMap_apply r eps z)
  have hlevel (q : Sphere 2) (v : ℝ) (hv : v ∈ Ioo (-eps⁻¹) eps⁻¹) :
      nk.map (q,v) = (r+v) • (q : ThreeSpace) :=
    hmap' ⟨(q,v),by constructor <;> linarith [hv.1,hv.2]⟩
  have hrs : 0 < r+s := by linarith [transitionEnd_pos,hs.1]
  obtain ⟨K,hK,hmodel⟩ := exists_compactDomain_closedBall hrs
  refine ⟨nk,hmap',K,hK,hmodel,?_,?_,?_,?_,?_,?_⟩
  · rw [hK,interior_closedBall _ hrs.ne']
    exact Metric.mem_ball_self hrs
  · rw [hK,frontier_closedBall _ hrs.ne']
    ext x
    constructor
    · intro hx
      have hn : ‖x‖ = r+s := by simpa only [Metric.mem_sphere,dist_zero_right] using hx
      let q : Sphere 2 := ⟨(r+s)⁻¹ • x,by
        rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hrs),hn]
        exact inv_mul_cancel₀ hrs.ne'⟩
      refine ⟨q, ?_⟩
      change nk.map (q,s) = x
      rw [hlevel q s hs]
      exact smul_inv_smul₀ hrs.ne' x
    · rintro ⟨q,rfl⟩
      change nk.map (q,s) ∈ Metric.sphere (0 : ThreeSpace) (r+s)
      rw [hlevel q s hs]
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hrs]
      have hq : ‖(q : ThreeSpace)‖ = 1 := by
        simpa only [Metric.mem_sphere,dist_zero_right] using q.property
      rw [hq,mul_one]
  · exact nk.isSmoothEmbedding_level (abs_lt.mpr hs)
  · intro z hz
    rw [hK,frontier_closedBall _ hrs.ne'] at hz
    apply metricScalarAt_cylindrical
    have hn : ‖z‖ = r+s := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    rw [hn]
    linarith [hs.1]
  · intro q t ht
    rw [hK,hlevel q (s+t) ht,
      Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs]
    have hp : 0 < r+(s+t) := by linarith [transitionEnd_pos,ht.1]
    have hq : ‖(q : ThreeSpace)‖ = 1 := by
      simpa only [Metric.mem_sphere,dist_zero_right] using q.property
    rw [abs_of_pos hp,hq,mul_one]
    constructor <;> intro hh <;> linarith
  · intro z hz
    rw [hK] at hz
    have hn : ‖z‖ ≤ r+s := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    rw [show riemannianEDistOf metric 0 z = ENNReal.ofReal ‖z‖ from edist_zero z]
    exact ENNReal.ofReal_le_ofReal hn

end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/SpatialCapFrontier.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/ScalarNormalization.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Neck
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
private local instance (δ : ℝ) : SigmaCompactSpace (bufferedCylinder δ) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen IC (bufferedCylinder δ).isOpen)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_normalizedDatum_of_cylinder_pullback_close
    (g : SmoothRiemannianMetric I M) {δ η q : ℝ} {k : ℕ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hη : 0 < η) (hηsmall : η ≤ 1 / 40000)
    (hηδ : 20000 * η ≤ δ) (hq : 0 < q) (hk : 2 ≤ k)
    (Φ : bufferedCylinder δ → M) (hΦ : IsLocalDiffeomorph IC I ∞ Φ)
    (hinj : Injective Φ)
    (hclose : metricDerivENormSupOn (controlledCylinder δ) k
      (pullbackMetricOfInjectiveLocalDiffeomorph (scaleMetric q hq g) Φ hΦ hinj)
      (referenceMetric δ) (referenceMetric δ) < ENNReal.ofReal η) :
    ∃ d : normalizedDatum g (Φ (cylinderCenter δ hδ)) δ k,
      d.map = Φ ∧ d.retainedSide = true ∧
      |metricScalarAt g (Φ (cylinderCenter δ hδ)) / q - 1| ≤ 4323 * η := by
  let p := Φ (cylinderCenter δ hδ)
  let c := metricScalarAt g p / q
  have hratio : |c-1| ≤ 4323 * η :=
    abs_scalar_ratio_sub_one_le_of_cylinder_pullback_enorm_lt
      (bufferedCylinder δ) g Φ hΦ hinj q hq (controlledCylinder δ) k hk
      η (by linarith) hclose (cylinderCenter δ hδ) (cylinderCenter_mem_controlledCylinder δ hδ)
  have hc : 0 < c := by linarith [(abs_le.mp hratio).1]
  have hp : 0 < metricScalarAt g p := (div_pos_iff.mp hc).resolve_right (fun h => hq.not_gt h.2)
    |>.1
  let G := pullbackMetricOfInjectiveLocalDiffeomorph (scaleMetric q hq g) Φ hΦ hinj
  have hscaled : scaleMetric c hc G =
      pullbackMetricOfInjectiveLocalDiffeomorph (scaleMetric (metricScalarAt g p) hp g) Φ hΦ hinj
        := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [scaleMetric_inner,pullbackMetricOfInjectiveLocalDiffeomorph_inner,
      pullbackMetricOfInjectiveLocalDiffeomorph_inner,scaleMetric_inner,scaleMetric_inner]
    dsimp only [c]
    field_simp
  have herr := metricDerivENormSupOn_scaleMetric_left_lt (controlledCylinder δ) k c hc
    G (referenceMetric δ) hclose
  have hsqrt : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff];norm_num
  have hbound : c * η + |c - 1| *Real.sqrt 3 < δ := by
    have hcle : c ≤ 2 := by linarith [(abs_le.mp hratio).2]
    have hh := mul_le_mul_of_nonneg_right hcle hη.le
    have hi := mul_le_mul_of_nonneg_left hsqrt (abs_nonneg (c-1))
    nlinarith
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ) = 3 := by norm_num
  rw [hscaled,hdim] at herr
  let hsm := hΦ.contMDiff
  let hm : ∀ x, Injective (mfderiv IC I Φ x) :=
    fun x => (hΦ x).mfderivToContinuousLinearEquiv (by simp) |>.injective
  let out : normalizedDatum g p δ k :=
    { precision_pos := hδ
      precision_lt_one := hδ1
      map := Φ
      smooth := hsm
      injective := hinj
      immersion := hm
      center_eq := rfl
      scalar_pos := hp
      error_lt := ?_
      retainedSide := true }
  case refine_1 =>
    exact herr.trans (ENNReal.ofReal_lt_ofReal_iff hδ |>.mpr hbound)
  exact ⟨out,rfl,rfl,hratio⟩

end DifferentialGeometry.Geometry.Neck
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/ScalarNormalization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/EndNeckPerturbation.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ E3 = 3) := ⟨by simp⟩
private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

private theorem end_neck_raw_metric_eq_reference
    (r δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : transitionEnd + δ⁻¹ + 1 < r) (k : ℕ) (side : Bool) :
    let d := endNeckDatum r δ hδ hδ1 hr k side
    let hd := isLocalDiffeomorph_of_injective_mfderiv d.map d.smooth d.immersion (by simp)
    pullbackMetricOfInjectiveLocalDiffeomorph metric d.map hd d.injective = referenceMetric δ := by
  let d := endNeckDatum r δ hδ hδ1 hr k side
  let hd := isLocalDiffeomorph_of_injective_mfderiv d.map d.smooth d.immersion (by simp)
  have hscalar : metricScalarAt metric (r • (spherePoint : E3)) = 1 := by
    have hcenter : endNeckMap r δ (cylinderCenter δ hδ) = r • (spherePoint : E3) := by
      rw [endNeckMap_apply]
      simp only [cylinderCenter, add_zero]
    rw [← hcenter]
    exact endNeckMap_scalar hr _
  apply (show pullbackMetricOfInjectiveLocalDiffeomorph metric d.map hd d.injective =
      d.normalizedMetric from ?_).trans (endNeckDatum_normalizedMetric r δ hδ hδ1 hr k side)
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [pullbackMetricOfInjectiveLocalDiffeomorph_inner, d.normalizedMetric_inner,
    hscalar, one_mul]

theorem endNeckDatum_metric_derivative_error
    (r δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : transitionEnd + δ⁻¹ + 1 < r) (k : ℕ) (side : Bool)
    (g : SmoothRiemannianMetric (𝓡 3) E3) :
    let d := endNeckDatum r δ hδ hδ1 hr k side
    let hd := isLocalDiffeomorph_of_injective_mfderiv d.map d.smooth d.immersion (by simp)
    metricDerivENormSupOn (controlledCylinder δ) k
      (pullbackMetricOfInjectiveLocalDiffeomorph g d.map hd d.injective)
      (referenceMetric δ) (referenceMetric δ) =
      metricDerivENormSupOn (endNeckMap r δ '' controlledCylinder δ) k g metric metric := by
  let d := endNeckDatum r δ hδ hδ1 hr k side
  let hd := isLocalDiffeomorph_of_injective_mfderiv d.map d.smooth d.immersion (by simp)
  have href := end_neck_raw_metric_eq_reference r δ hδ hδ1 hr k side
  let : SigmaCompactSpace (bufferedCylinder δ) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen IC (bufferedCylinder δ).isOpen)
  have hnorm := metricDerivENormSupOn_pullbackMetricOfInjectiveLocalDiffeomorph
    (controlledCylinder δ) k g metric metric d.map hd d.injective
  rw [href] at hnorm
  exact hnorm

theorem exists_end_normalizedDatum_of_metric_close
    (r δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : transitionEnd + δ⁻¹ + 1 < r) (k : ℕ) (hk : 2 ≤ k)
    (g : SmoothRiemannianMetric (𝓡 3) ThreeSpace) {η : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ 1 / 40000) (hηδ : 20000 * η ≤ δ)
    (hclose : metricDerivENormSupOn (endNeckMap r δ '' controlledCylinder δ) k
      g metric metric < ENNReal.ofReal η) :
    ∃ d : normalizedDatum g (r • (spherePoint : ThreeSpace)) δ k,
      d.map = endNeckMap r δ ∧ d.retainedSide = true ∧
      |metricScalarAt g (r • (spherePoint : ThreeSpace)) - 1| ≤ 4323 * η := by
  let old := endNeckDatum r δ hδ hδ1 hr k true
  let hlocal := isLocalDiffeomorph_of_injective_mfderiv old.map old.smooth old.immersion (by simp)
  have hraw : metricDerivENormSupOn (controlledCylinder δ) k
      (pullbackMetricOfInjectiveLocalDiffeomorph g old.map hlocal old.injective)
      (referenceMetric δ) (referenceMetric δ) < ENNReal.ofReal η := by
    rw [endNeckDatum_metric_derivative_error r δ hδ hδ1 hr k true g]
    exact hclose
  have hscale : scaleMetric (1:ℝ) zero_lt_one g = g :=
    SmoothRiemannianMetric.ext_inner (fun x v w => by rw [scaleMetric_inner,one_mul])
  have hresult := exists_normalizedDatum_of_cylinder_pullback_close g
    hδ hδ1 hη hηsmall hηδ zero_lt_one hk old.map hlocal old.injective
    (by rwa [hscale])
  have hcenter : old.map (cylinderCenter δ hδ) = r • (spherePoint : ThreeSpace) := old.center_eq
  rw [hcenter] at hresult
  simpa only [div_one,old,endNeckDatum_map] using hresult

theorem exists_end_spatialNeck_of_metric_close
    (r eps : ℝ) (heps : 0 < eps) (hsmall : eps < 1 / 11)
    (hr : transitionEnd + eps⁻¹ + 1 < r)
    (g : SmoothRiemannianMetric (𝓡 3) ThreeSpace) {η : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ 1 / 40000) (hηeps : 20000 * η ≤ eps)
    (hclose : metricDerivENormSupOn (endNeckMap r eps '' controlledCylinder eps) ⌈eps⁻¹⌉₊
      g metric metric < ENNReal.ofReal η) :
    ∃ nk : SpatialNeck g eps (r • (spherePoint : ThreeSpace)),
      (∀ z : neckBuffer eps, nk.map z.val = (r+z.val.2) • (z.val.1 : ThreeSpace)) ∧
      |metricScalarAt g (r • (spherePoint : ThreeSpace)) - 1| ≤ 4323 * η := by
  have hk : 2 ≤ ⌈eps⁻¹⌉₊ := by
    have hi : (2:ℝ) ≤ eps⁻¹ := by
      rw [inv_eq_one_div]
      apply (le_div_iff₀ heps).mpr
      linarith
    exact_mod_cast hi.trans (Nat.le_ceil _)
  obtain ⟨d, hd, _, hscalar⟩ := exists_end_normalizedDatum_of_metric_close r eps heps
    (hsmall.trans (by norm_num)) hr _ hk g hη hηsmall hηeps hclose
  obtain ⟨nk, _, hmap⟩ := d.toNormalizedNeck.exists_spatialNeck le_rfl hsmall le_rfl
  change SpatialNeck g eps (r • (spherePoint : ThreeSpace)) at nk
  refine ⟨nk,?_,hscalar⟩
  intro z
  exact (hmap z).trans ((congrFun hd z).trans (endNeckMap_apply r eps z))

theorem exists_spatial_cap_frontier_of_metric_close
    {eps r : ℝ} (heps : 0 < eps) (hepssmall : eps < 1 / 11)
    (hr : transitionEnd + eps⁻¹ + 1 < r) {s : ℝ}
    (hs : s ∈ Ioo (-eps⁻¹) eps⁻¹)
    (g : SmoothRiemannianMetric (𝓡 3) ThreeSpace) {η : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ 1 / 40000) (hηeps : 20000 * η ≤ eps)
    (hclose : metricDerivENormSupOn (endNeckMap r eps '' controlledCylinder eps) ⌈eps⁻¹⌉₊
      g metric metric < ENNReal.ofReal η) :
    ∃ nk : SpatialNeck g eps (r • (spherePoint : ThreeSpace)),
      (∀ z : neckBuffer eps, nk.map z.val = (r + z.val.2) • (z.val.1 : ThreeSpace)) ∧
      ∃ K : CompactDomain ThreeSpace,
        K.carrier = Metric.closedBall (0 : ThreeSpace) (r+s) ∧ Nonempty (CapCore K.carrier) ∧
        (0 : ThreeSpace) ∈ interior K.carrier ∧
        frontier K.carrier = range (fun q : Sphere 2 => nk.map (q,s)) ∧
        IsSmoothEmbedding I2 I3 ∞ (fun q : Sphere 2 => nk.map (q,s)) ∧
        (∀ q : Sphere 2, ∀ t : ℝ, s+t ∈ Ioo (-eps⁻¹) eps⁻¹ →
          (nk.map (q,s+t) ∈ K.carrier ↔ t ≤ 0)) ∧
        |metricScalarAt g (r • (spherePoint : ThreeSpace)) - 1| ≤ 4323 * η := by
  obtain ⟨old, hold, K, hK, hmodel, hzero, hfront, hsmooth, hscalar, hside, hdist⟩ :=
    exists_spatial_neck_closed_ball_frontier heps hepssmall hr hs
  obtain ⟨nk, hnk, hcenter⟩ := exists_end_spatialNeck_of_metric_close r eps heps hepssmall
    hr g hη hηsmall hηeps hclose
  have hmap (q : Sphere 2) (t : ℝ) (ht : t ∈ Ioo (-eps⁻¹) eps⁻¹) :
      nk.map (q,t) = old.map (q,t) := by
    let z : neckBuffer eps := ⟨(q,t),by constructor <;> linarith [ht.1,ht.2]⟩
    exact (hnk z).trans (hold z).symm
  refine ⟨nk,hnk,K,hK,hmodel,hzero,?_,?_,?_,hcenter⟩
  · rw [hfront]
    congr 1
    funext q
    exact (hmap q s hs).symm
  · exact nk.isSmoothEmbedding_level (abs_lt.mpr hs)
  · intro q t ht
    rw [hmap q (s+t) ht]
    exact hside q t ht

end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/EndNeckPerturbation.lean ======
