-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Neck/NormalizedFootprint.lean, DifferentialGeometry/Geometry/Neck/NormalizedLift.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoricalNeckIncomingAdapter.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/NeckTimeJetConvergence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ProspectiveNeckConvergence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.NeckSpatialBridge
import Submission.DG.Geometry.Neck.SpatialChart
import Submission.DG.Topology.Manifold.ImmersionRange
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBall
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoffRemainingFields
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCap
import Submission.DG.Geometry.Curvature.Naturality.Pullback.LocalCross
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistoricalIncomingScalarDerivative
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorIncomingPinching
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorIncoming
import Submission.DG.Geometry.Flow.RicciFlow.Solution.LocalPullback
import Submission.DG.Topology.Manifold.SmoothEmbeddingFromOpen
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.EqualDimensionImmersion
import Submission.DG.Geometry.Flow.RicciFlow.Scaling.ClosedWindow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Metric.IntrinsicTimeJetConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Metric.TimeJets
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ShrinkingCylinder
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Restriction
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import Submission.DG.Topology.SigmaCompactOpen
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.RecenterAux
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ShrinkingCylinderIsometries
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Limits.CylinderBackwardConvergence
import Submission.DG.Geometry.Metric.PullbackScaling
import Submission.DG.Geometry.Metric.Pullback.LocalComposition
import Submission.DG.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.NormalizedConvergence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Neck/NormalizedFootprint.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u

theorem NormalizedNeck.exists_compact_long_neck_footprint
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric ThreeModel M} {δ₀ δ eps : ℝ} {k : ℕ}
    (N : NormalizedNeck g δ₀ k) (hδ : δ₀ ≤ δ) (hδ1 : δ < 1)
    (hprecision : δ₀ ≤ eps) (hsmall : eps ≤ 1 / 8646) (hk : ⌈eps⁻¹⌉₊ ≤ k)
    (a : ℝ) (ha : 24 < a) (hpublic : δ⁻¹ + 1 ≤ a) (hfit : 4 * a < eps⁻¹) :
    ∃ K : Set M,
      K = N.chart '' {z : neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a} ∧
      IsCompact K ∧ IsConnected K ∧ N.center ∈ K ∧
      range (N.monoDelta hδ hδ1).chart ⊆ interior K ∧
      IsCompact (riemannianClosedBallOf g N.center (2 * a / Real.sqrt N.scale)) ∧
      riemannianClosedBallOf g N.center (2 * a / Real.sqrt N.scale) ⊆ interior K ∧
      K ⊆ riemannianBallOf g N.center (4 * a / Real.sqrt N.scale) ∧
      ∀ x ∈ K, N.scale / 2 ≤ metricScalarAt g x ∧ metricScalarAt g x ≤ 2 * N.scale := by
  have hepspos : 0 < eps := N.delta_pos.trans_le hprecision
  have hinv : eps⁻¹ ≤ δ₀⁻¹ := inv_anti₀ N.delta_pos hprecision
  have ha0 : 0 < a := by linarith
  have hsmall' : eps < 1 / 11 := hsmall.trans_lt (by norm_num)
  obtain ⟨nk,hmark,hmap⟩ := N.exists_spatialNeck hprecision hsmall' hk
  have hQ : 0 < metricScalarAt g N.center := N.scale_scalar ▸ N.scale_pos
  have h3 : 3 * a < eps⁻¹ := by linarith
  have hslab : (univ ×ˢ Icc (-(3*a)) (3*a) : Set NeckCylinder) ⊆
      univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
    intro z hz
    exact ⟨hz.1,(neg_lt_neg h3).trans_le hz.2.1,hz.2.2.trans_lt h3⟩
  let K := nk.map '' (univ ×ˢ Icc (-(3*a)) (3*a))
  have hK : IsCompact K := (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    (nk.map.contMDiffOn_toFun.continuousOn.mono (hslab.trans nk.domain))
  let : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
  have hconn : IsConnected K := (isConnected_univ.prod (isConnected_Icc (by linarith : -(3*a) ≤ 3*a))).image nk.map
    (nk.map.contMDiffOn_toFun.continuousOn.mono (hslab.trans nk.domain))
  have hp : N.center ∈ K := ⟨(nk.center,0),⟨mem_univ _,by constructor <;> linarith⟩,nk.center_eq⟩
  have hopen : IsOpen (nk.map '' (univ ×ˢ Ioo (-(3*a)) (3*a))) :=
    nk.map.toOpenPartialHomeomorph.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo)
      (fun z hz => nk.domain (hslab ⟨hz.1,hz.2.1.le,hz.2.2.le⟩))
  have hinter : nk.map '' (univ ×ˢ Ioo (-(3*a)) (3*a)) ⊆ interior K :=
    hopen.subset_interior_iff.mpr (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self))
  have hchart : range (N.monoDelta hδ hδ1).chart ⊆ interior K := by
    rintro x ⟨q,rfl⟩
    apply hinter
    refine ⟨q.val,⟨mem_univ _,?_,?_⟩,?_⟩
    · linarith [q.property.1]
    · linarith [q.property.2]
    · exact hmap (TopologicalSpace.Opens.inclusion (neckBuffer_le_of_le N.delta_pos hδ) q)
  have hball : riemannianClosedBallOf g N.center (2*a/Real.sqrt N.scale) ⊆ interior K := by
    have hcap := nk.ball_subset_image_slab (by linarith : 0 < 5*a/2)
      (by linarith : 5*a/2 < eps⁻¹)
    have hsqrt : 4/5 < Real.sqrt (1-eps) := by
      have hs := Real.sq_sqrt (by linarith : 0 ≤ 1-eps)
      nlinarith [Real.sqrt_nonneg (1-eps)]
    have hr : 2*a/Real.sqrt N.scale <
        (5*a/2)*Real.sqrt (1-eps)/Real.sqrt (metricScalarAt g N.center) := by
      rw [← N.scale_scalar]
      apply div_lt_div_of_pos_right _ (Real.sqrt_pos.mpr N.scale_pos)
      nlinarith
    intro x hx
    have hxopen : x ∈ riemannianBallOf g N.center
        ((5*a/2)*Real.sqrt (1-eps)/Real.sqrt (metricScalarAt g N.center)) := by
      exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hr)
    obtain ⟨z,hz,rfl⟩ := hcap hxopen
    apply hinter
    exact ⟨z,⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩,rfl⟩
  have hcball : IsCompact (riemannianClosedBallOf g N.center (2*a/Real.sqrt N.scale)) :=
    hK.of_isClosed_subset
      (isClosed_le (continuous_riemannianEDist g N.center) continuous_const)
      (hball.trans interior_subset)
  have houter : K ⊆ riemannianBallOf g N.center (4*a/Real.sqrt N.scale) := by
    have hdist := nk.image_slab_subset_closedBall (by linarith : 0 ≤ 3*a) h3
    have hsqrt : Real.sqrt (1+eps) < 11/10 := by
      have hs := Real.sq_sqrt (by linarith [hepspos] : 0 ≤ 1+eps)
      nlinarith [Real.sqrt_nonneg (1+eps)]
    have hr : (3*a+6)*Real.sqrt (1+eps)/Real.sqrt (metricScalarAt g N.center) <
        4*a/Real.sqrt N.scale := by
      rw [← N.scale_scalar]
      apply div_lt_div_of_pos_right _ (Real.sqrt_pos.mpr N.scale_pos)
      nlinarith
    intro x hx
    exact (hdist hx).trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (div_pos (by positivity) (Real.sqrt_pos.mpr N.scale_pos))).mpr hr)
  have hKexact : K = N.chart '' {z : neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a} := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hzbuf : z ∈ neckBuffer δ₀ := by
        constructor <;> linarith [hz.2.1,hz.2.2]
      exact ⟨⟨z,hzbuf⟩,hz.2,(hmap ⟨z,hzbuf⟩).symm⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.val,⟨mem_univ _,hz⟩,hmap z⟩
  refine ⟨K,hKexact,hK,hconn,hp,hchart,hcball,hball,houter,?_⟩
  intro x hx
  have hs := nk.scalar_bounds_on_image_window (image_mono hslab hx)
  rw [← N.scale_scalar] at hs
  constructor <;> nlinarith [N.scale_pos]


theorem NormalizedNeck.exists_buffered_long_neck_region
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric ThreeModel M} {δ₀ δ eps : ℝ} {k : ℕ}
    (N : NormalizedNeck g δ₀ k) (hδ : δ₀ ≤ δ) (hδ1 : δ < 1)
    (hprecision : δ₀ ≤ eps) (hsmall : eps ≤ 1 / 8646) (hk : ⌈eps⁻¹⌉₊ ≤ k)
    (a : ℝ) (ha : 24 < a) (hpublic : δ⁻¹ + 1 ≤ a) (hfit : 4 * a < eps⁻¹) :
    ∃ U K : Set M,
      U = N.chart '' {z : neckBuffer δ₀ | -a ≤ z.val.2 ∧ z.val.2 ≤ a} ∧
      K = N.chart '' {z : neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a} ∧
      IsCompact U ∧ IsConnected U ∧ IsCompact K ∧ IsConnected K ∧ U ⊆ interior K ∧
      N.center ∈ U ∧ range (N.monoDelta hδ hδ1).chart ⊆ interior U ∧
      riemannianClosedBallOf g N.center ((4*a/5) / Real.sqrt N.scale) ⊆ interior U ∧
      U ⊆ riemannianBallOf g N.center ((7*a/5) / Real.sqrt N.scale) ∧
      IsCompact (riemannianClosedBallOf g N.center (2*a/Real.sqrt N.scale)) ∧
      riemannianClosedBallOf g N.center (2*a/Real.sqrt N.scale) ⊆ interior K ∧
      K ⊆ riemannianBallOf g N.center (4*a/Real.sqrt N.scale) ∧
      ∀ x ∈ K, N.scale/2 ≤ metricScalarAt g x ∧ metricScalarAt g x ≤ 2*N.scale := by
  obtain ⟨K,hKexact,hK,hKconn,_,hchart,hcball,hball,houter,hscalar⟩ :=
    N.exists_compact_long_neck_footprint hδ hδ1 hprecision hsmall hk a ha hpublic hfit
  obtain ⟨nk,_,hmap⟩ := N.exists_spatialNeck hprecision (hsmall.trans_lt (by norm_num)) hk
  have hepspos : 0 < eps := N.delta_pos.trans_le hprecision
  have hinv : eps⁻¹ ≤ δ₀⁻¹ := inv_anti₀ N.delta_pos hprecision
  have ha0 : 0 < a := by linarith
  have haδ : a < eps⁻¹ := by linarith
  have hslab : (univ ×ˢ Icc (-a) a : Set NeckCylinder) ⊆ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
    intro z hz
    exact ⟨hz.1,(neg_lt_neg haδ).trans_le hz.2.1,hz.2.2.trans_lt haδ⟩
  let U := nk.map '' (univ ×ˢ Icc (-a) a)
  have hU : IsCompact U := (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    (nk.map.contMDiffOn_toFun.continuousOn.mono (hslab.trans nk.domain))
  let : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
  have hUconn : IsConnected U := (isConnected_univ.prod (isConnected_Icc (by linarith : -a ≤ a))).image nk.map
    (nk.map.contMDiffOn_toFun.continuousOn.mono (hslab.trans nk.domain))
  have hUexact : U = N.chart '' {z : neckBuffer δ₀ | -a ≤ z.val.2 ∧ z.val.2 ≤ a} := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hzbuf : z ∈ neckBuffer δ₀ := by constructor <;> linarith [hz.2.1,hz.2.2]
      exact ⟨⟨z,hzbuf⟩,hz.2,(hmap ⟨z,hzbuf⟩).symm⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.val,⟨mem_univ _,hz⟩,hmap z⟩
  have hinter : nk.map '' (univ ×ˢ Ioo (-a) a) ⊆ interior U := by
    have hopen := nk.map.toOpenPartialHomeomorph.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo)
      (fun z hz => nk.domain (hslab ⟨hz.1,hz.2.1.le,hz.2.2.le⟩))
    exact hopen.subset_interior_iff.mpr (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self))
  have hchartU : range (N.monoDelta hδ hδ1).chart ⊆ interior U := by
    rintro x ⟨q,rfl⟩
    apply hinter
    refine ⟨q.val,⟨mem_univ _,?_,?_⟩,?_⟩
    · linarith [q.property.1]
    · linarith [q.property.2]
    · exact hmap (TopologicalSpace.Opens.inclusion (neckBuffer_le_of_le N.delta_pos hδ) q)
  have hUK : U ⊆ interior K := by
    let V := nk.map '' (univ ×ˢ Ioo (-(3*a)) (3*a))
    have hVopen : IsOpen V := nk.map.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (isOpen_univ.prod isOpen_Ioo) (fun z hz => nk.domain ⟨hz.1,
        by linarith [hz.2.1],by linarith [hz.2.2]⟩)
    have hVK : V ⊆ K := by
      rw [hKexact]
      rintro x ⟨z,hz,rfl⟩
      have hzbuf : z ∈ neckBuffer δ₀ := by constructor <;> linarith [hz.2.1,hz.2.2]
      exact ⟨⟨z,hzbuf⟩,⟨hz.2.1.le,hz.2.2.le⟩,(hmap ⟨z,hzbuf⟩).symm⟩
    apply (image_mono ?_).trans (hVopen.subset_interior_iff.mpr hVK)
    intro z hz
    exact ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have hinner : riemannianClosedBallOf g N.center ((4*a/5)/Real.sqrt N.scale) ⊆ interior U := by
    have hcap := nk.ball_subset_image_slab (by linarith : 0 < 9*a/10) (by linarith : 9*a/10 < eps⁻¹)
    have hsqrt : 9/10 < Real.sqrt (1-eps) := by
      have hs := Real.sq_sqrt (by linarith : 0 ≤ 1-eps)
      nlinarith [Real.sqrt_nonneg (1-eps)]
    have hr : (4*a/5)/Real.sqrt N.scale < (9*a/10)*Real.sqrt (1-eps)/Real.sqrt (metricScalarAt g N.center) := by
      rw [← N.scale_scalar]
      apply div_lt_div_of_pos_right _ (Real.sqrt_pos.mpr N.scale_pos)
      nlinarith
    intro x hx
    obtain ⟨z,hz,rfl⟩ := hcap (hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (div_pos (mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith)))
        (Real.sqrt_pos.mpr nk.Q_pos))).mpr hr))
    exact hinter ⟨z,⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩,rfl⟩
  have hUouter : U ⊆ riemannianBallOf g N.center ((7*a/5)/Real.sqrt N.scale) := by
    have hsqrt : Real.sqrt (1+eps) < 11/10 := by
      have hs := Real.sq_sqrt (by linarith [hepspos] : 0 ≤ 1+eps)
      nlinarith [Real.sqrt_nonneg (1+eps)]
    have hr : (a+6)*Real.sqrt (1+eps)/Real.sqrt (metricScalarAt g N.center) < (7*a/5)/Real.sqrt N.scale := by
      rw [← N.scale_scalar]
      apply div_lt_div_of_pos_right _ (Real.sqrt_pos.mpr N.scale_pos)
      nlinarith
    intro x hx
    exact (nk.image_slab_subset_closedBall ha0.le haδ hx).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (div_pos (by positivity) (Real.sqrt_pos.mpr N.scale_pos))).mpr hr)
  refine ⟨U,K,hUexact,hKexact,hU,hUconn,hK,hKconn,hUK,?_,hchartU,hinner,hUouter,hcball,hball,houter,hscalar⟩
  exact ⟨(nk.center,0),⟨mem_univ _,by constructor <;> linarith⟩,nk.center_eq⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric ThreeModel M} {δ : ℝ} {k : ℕ}

private theorem interior_neckClosedSlab (δ R : ℝ) :
    interior {z : neckBuffer δ | -R ≤ z.val.2 ∧ z.val.2 ≤ R} =
      {z : neckBuffer δ | -R < z.val.2 ∧ z.val.2 < R} := by
  have hh := (neckBuffer δ).isOpen.isOpenEmbedding_subtypeVal.isOpenMap.preimage_interior_eq_interior_preimage (continuous_subtype_val : Continuous
      (Subtype.val : neckBuffer δ → NeckCylinder)) (univ ×ˢ Icc (-R) R)
  rw [interior_prod_eq, interior_univ, interior_Icc] at hh
  have hleft : (Subtype.val : neckBuffer δ → NeckCylinder) ⁻¹' (univ ×ˢ Icc (-R) R) =
      {z : neckBuffer δ | -R ≤ z.val.2 ∧ z.val.2 ≤ R} := by
    ext z
    simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_Icc, mem_ofPred_eq]
  have hright : (Subtype.val : neckBuffer δ → NeckCylinder) ⁻¹' (univ ×ˢ Ioo (-R) R) =
      {z : neckBuffer δ | -R < z.val.2 ∧ z.val.2 < R} := by
    ext z
    simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_Ioo, mem_ofPred_eq]
  exact hleft ▸ hright ▸ hh.symm

omit [T2Space M] in
theorem NormalizedNeck.interior_image_closedSlab (N : NormalizedNeck g δ k) (R : ℝ) :
    interior (N.chart '' {z : neckBuffer δ | -R ≤ z.val.2 ∧ z.val.2 ≤ R}) =
      N.chart '' {z : neckBuffer δ | -R < z.val.2 ∧ z.val.2 < R} := by
  have hopen : IsOpen (range N.chart) :=
    Manifold.isOpen_range_of_isSmoothEmbedding (by simp [ThreeSpace, Module.finrank_prod])
      N.chart_smooth
  have he : _root_.Topology.IsOpenEmbedding N.chart := ⟨N.chart_smooth.isEmbedding, hopen⟩
  have hh := he.isOpenMap.preimage_interior_eq_interior_preimage N.chart.continuous
    (N.chart '' {z : neckBuffer δ | -R ≤ z.val.2 ∧ z.val.2 ≤ R})
  rw [Set.preimage_image_eq _ N.chart_smooth.isEmbedding.injective,
    interior_neckClosedSlab δ R] at hh
  rw [← hh, image_preimage_eq_of_subset]
  exact (interior_subset.trans (image_subset_range _ _))

omit [T2Space M] in
theorem NormalizedNeck.isConnected_interior_image_closedSlab
    (N : NormalizedNeck g δ k) {R : ℝ} (hR : 0 < R) (hfit : R < δ⁻¹ + 1) :
    IsConnected (interior (N.chart '' {z : neckBuffer δ | -R ≤ z.val.2 ∧ z.val.2 ≤ R})) := by
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
  have hslab : IsConnected (univ ×ˢ Ioo (-R) R : Set NeckCylinder) :=
    isConnected_univ.prod (isConnected_Ioo (by linarith))
  have hsub : (univ ×ˢ Ioo (-R) R : Set NeckCylinder) ⊆
      range (Subtype.val : neckBuffer δ → NeckCylinder) := by
    intro z hz
    refine ⟨⟨z, ?_⟩, rfl⟩
    constructor <;> linarith [hz.2.1, hz.2.2]
  have hc := hslab.preimage_of_isOpenMap Subtype.val_injective
    (neckBuffer δ).isOpen.isOpenMap_subtype_val hsub
  rw [N.interior_image_closedSlab R]
  have hset : (Subtype.val : neckBuffer δ → NeckCylinder) ⁻¹' (univ ×ˢ Ioo (-R) R) =
      {z : neckBuffer δ | -R < z.val.2 ∧ z.val.2 < R} := by
    ext z
    simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_Ioo, mem_ofPred_eq]
  exact hset ▸ hc.image N.chart N.chart.continuous.continuousOn

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/NormalizedFootprint.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/NormalizedLift.lean ======
section


noncomputable section

open Bundle Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M V : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]
  [TopologicalSpace V] [ChartedSpace ThreeSpace V] [IsManifold ThreeModel ∞ V] [T2Space V]
  {g : SmoothRiemannianMetric ThreeModel M} {δ : ℝ} {k : ℕ}

namespace NormalizedNeck

def lift (N : NormalizedNeck g δ k) (f : V → M)
    (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
    (Φ : neckBuffer δ → V) (hΦ : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞ Φ)
    (hcomp : f ∘ Φ = ⇑N.chart) : NormalizedNeck (localPullMetric g f hf) δ k where
  delta_pos := N.delta_pos
  delta_lt_one := N.delta_lt_one
  sphereMark := N.sphereMark
  center := Φ ⟨(N.sphereMark, 0), by
    have := inv_pos.mpr N.delta_pos
    constructor <;> linarith⟩
  chart := ⟨Φ, hΦ.contMDiff.continuous⟩
  chart_smooth := hΦ
  marked := rfl
  scale := N.scale
  scale_pos := N.scale_pos
  scale_scalar := by
    rw [metricScalarAt_localPull]
    have hpoint := congrFun hcomp ⟨(N.sphereMark, 0), by
      have := inv_pos.mpr N.delta_pos
      constructor <;> linarith⟩
    change f (Φ _) = _ at hpoint
    rw [hpoint, N.marked]
    exact N.scale_scalar
  normalizedMetric := N.normalizedMetric
  normalized_inner := by
    intro x v w
    rw [N.normalized_inner, localPullMetric_inner]
    have hv := mfderiv_comp_apply x (hf.mdifferentiable (by decide) (Φ x))
      (hΦ.contMDiff.mdifferentiableAt (by decide)) v
    have hw := mfderiv_comp_apply x (hf.mdifferentiable (by decide) (Φ x))
      (hΦ.contMDiff.mdifferentiableAt (by decide)) w
    rw [hcomp] at hv hw
    have hp := congrFun hcomp x
    change f (Φ x) = N.chart x at hp
    have hslots := congrArg₂ (fun a b : ThreeSpace => g.inner (N.chart x) a b) hv hw
    have hpoint := congrArg (fun y : M => g.inner y
      (mfderiv ThreeModel ThreeModel f (Φ x) (mfderiv NeckCylinderModel ThreeModel Φ x v))
      (mfderiv ThreeModel ThreeModel f (Φ x) (mfderiv NeckCylinderModel ThreeModel Φ x w))) hp
    exact congrArg (fun a : ℝ => N.scale * a) (hslots.trans hpoint.symm)
  closeness := N.closeness

@[simp] theorem lift_chart (N : NormalizedNeck g δ k) (f : V → M)
    (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
    (Φ : neckBuffer δ → V) (hΦ : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞ Φ)
    (hcomp : f ∘ Φ = ⇑N.chart) :
    ((N.lift f hf Φ hΦ hcomp).chart : neckBuffer δ → V) = Φ := rfl

@[simp] theorem lift_scale (N : NormalizedNeck g δ k) (f : V → M)
    (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
    (Φ : neckBuffer δ → V) (hΦ : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞ Φ)
    (hcomp : f ∘ Φ = ⇑N.chart) :
    (N.lift f hf Φ hΦ hcomp).scale = N.scale := rfl

@[simp] theorem lift_normalizedMetric (N : NormalizedNeck g δ k) (f : V → M)
    (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
    (Φ : neckBuffer δ → V) (hΦ : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞ Φ)
    (hcomp : f ∘ Φ = ⇑N.chart) :
    (N.lift f hf Φ hΦ hcomp).normalizedMetric = N.normalizedMetric := rfl

@[simp] theorem lift_sphereMark (N : NormalizedNeck g δ k) (f : V → M)
    (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
    (Φ : neckBuffer δ → V) (hΦ : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞ Φ)
    (hcomp : f ∘ Φ = ⇑N.chart) :
    (N.lift f hf Φ hΦ hcomp).sphereMark = N.sphereMark := rfl

@[simp] theorem lift_center (N : NormalizedNeck g δ k) (f : V → M)
    (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
    (Φ : neckBuffer δ → V) (hΦ : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞ Φ)
    (hcomp : f ∘ Φ = ⇑N.chart) :
    (N.lift f hf Φ hΦ hcomp).center = Φ ⟨(N.sphereMark, 0), by
      have := inv_pos.mpr N.delta_pos
      constructor <;> linarith⟩ := rfl

theorem map_lift_center (N : NormalizedNeck g δ k) (f : V → M)
    (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
    (Φ : neckBuffer δ → V) (hΦ : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞ Φ)
    (hcomp : f ∘ Φ = ⇑N.chart) :
    f (N.lift f hf Φ hΦ hcomp).center = N.center := by
  change f (Φ _) = N.center
  exact (congrFun hcomp _).trans N.marked

theorem map_lift_chart (N : NormalizedNeck g δ k) (f : V → M)
    (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
    (Φ : neckBuffer δ → V) (hΦ : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞ Φ)
    (hcomp : f ∘ Φ = ⇑N.chart) :
    f ∘ (N.lift f hf Φ hΦ hcomp).chart = ⇑N.chart := hcomp

omit [T2Space M] in
theorem pullback_normalizedMetric
    (N : NormalizedNeck g δ k) (f : V → M)
    (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
    (Φ : neckBuffer δ → V) (hΦ : IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ Φ)
    (hcomp : f ∘ Φ = ⇑N.chart) :
    localPullMetric (scaleMetric N.scale N.scale_pos (localPullMetric g f hf)) Φ hΦ =
      N.normalizedMetric := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [localPullMetric_inner, scaleMetric_inner, localPullMetric_inner, N.normalized_inner]
  have hd := mfderiv_comp x ((hf (Φ x)).mdifferentiableAt (by simp))
    ((hΦ x).mdifferentiableAt (by simp))
  have hx : f (Φ x) = N.chart x := congrFun hcomp x
  have hdv : mfderiv ThreeModel ThreeModel f (Φ x) (mfderiv NeckCylinderModel ThreeModel Φ x v) =
      mfderiv NeckCylinderModel ThreeModel N.chart x v := by
    rw [← ContinuousLinearMap.comp_apply, ← hd, hcomp]
    rfl
  have hdw : mfderiv ThreeModel ThreeModel f (Φ x) (mfderiv NeckCylinderModel ThreeModel Φ x w) =
      mfderiv NeckCylinderModel ThreeModel N.chart x w := by
    rw [← ContinuousLinearMap.comp_apply, ← hd, hcomp]
    rfl
  congr 1
  exact congrArg₂ (fun V W => g.inner (f (Φ x)) V W) hdv hdw |>.trans (by rw [hx])

end NormalizedNeck

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/NormalizedLift.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoricalNeckIncomingAdapter.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u

private local instance survivor_domain_sigmaCompact (H : ObservedHistory.{u})
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) :
    SigmaCompactSpace (H.backwardSurvivorDomain first last hle) := by
  exact isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel
      (H.backwardSurvivorDomain first last hle).isOpen)

private local instance incoming_domain_sigmaCompact (H : ObservedHistory.{u})
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) {s : ℝ}
    (G : (H.stage last).IncomingSlab (H.time last) s) :
    SigmaCompactSpace (H.backwardSurvivorIncomingDomain first last hle G) := by
  exact isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel
      (H.backwardSurvivorIncomingDomain first last hle G).isOpen)

private local instance incoming_footprint_sigmaCompact (H : ObservedHistory.{u})
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) {s : ℝ}
    (G : (H.stage last).IncomingSlab (H.time last) s) (K : Set G.terminalRegularOpen) :
    SigmaCompactSpace (H.backwardSurvivorIncomingFootprint first last hle G K) := by
  exact isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel
      (H.backwardSurvivorIncomingFootprint first last hle G K).isOpen)

private theorem incoming_footprint_point_smoothEmbedding
    {H : ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
    {s : ℝ} {G : (H.stage last).IncomingSlab (H.time last) s}
    {K : Set G.terminalRegularOpen}
    (htrace : ∀ x ∈ K, Nonempty (BackwardPointTrace H first last hle x.val))
    {L : G.TerminalLimitMetric} {δ : ℝ} {k : ℕ} (N : NormalizedNeck L.metric δ k)
    (hinside : range N.chart ⊆ interior K) :
    IsSmoothEmbedding NeckCylinderModel ThreeModel ∞
      (fun x : neckBuffer δ =>
        H.backwardSurvivorIncomingFootprintPoint first last hle G K htrace (N.chart x)
          (hinside (mem_range_self x))) := by
  apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen
    NeckCylinderModel ThreeModel
    (H.backwardSurvivorIncomingFootprint first last hle G K)
  apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen
    NeckCylinderModel ThreeModel
    (H.backwardSurvivorIncomingDomain first last hle G)
  apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen
    NeckCylinderModel ThreeModel (H.backwardSurvivorDomain first last hle)
  apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_fromOpen
    NeckCylinderModel ThreeModel G.terminalRegularOpen
  exact N.chart_smooth

theorem exists_historical_pullback_solution_from_incoming_slab
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (hinit : G.flow.base.metric (H.time last) = H.initialMetric last)
    {δ : ℝ} {k : ℕ} (N : NormalizedNeck L.metric δ k)
    (K : Set G.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (BackwardPointTrace H first last hle x.val))
    (hinside : range N.chart ⊆ interior K)
    {θ : ℝ} (hθ : 0 ≤ θ) (hstart : H.time first ≤ s - θ / N.scale) :
    ∃ (Φ : neckBuffer δ → H.backwardSurvivorIncomingFootprint first last hle G K)
      (hΦ : IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ Φ)
      (gflow : ℝ → SmoothRiemannianMetric ThreeModel
        (H.backwardSurvivorIncomingFootprint first last hle G K))
      (S : SolutionOn (I := NeckCylinderModel)
        (M := neckBuffer δ) (RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ))),
      H.backwardSurvivorIncomingFootprintMap first last hle G K ∘ Φ = N.chart ∧
      IsSolutionOn S ∧ S.base.metric 0 = N.normalizedMetric ∧
      (∀ t, S.base.metric t = localPullMetric
        (scaleMetric N.scale N.scale_pos (gflow (s + t / N.scale))) Φ hΦ) ∧
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          gflow t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
            (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
              (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
      ∀ t ∈ Icc (H.time last) s,
        gflow t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
          (H.backwardSurvivorIncomingFootprint first last hle G K) := by
  obtain ⟨gflow, hslabs, hlast, hterminal, hjoint, hsol⟩ :=
    H.exists_backwardSurvivorIncomingFootprint_isSolutionOn first last hle G L hinit K
  let Φ : neckBuffer δ → H.backwardSurvivorIncomingFootprint first last hle G K := fun x =>
    H.backwardSurvivorIncomingFootprintPoint first last hle G K htrace (N.chart x)
      (hinside (mem_range_self x))
  have hΦs : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞ Φ := by
    exact incoming_footprint_point_smoothEmbedding htrace N hinside
  have hΦ : IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ Φ := fun x =>
    Perelman.KappaSolutions.immersionAt_isLocalDiffeomorphAt_of_finrank_eq
      (by simp [ThreeSpace, Module.finrank_prod]) (hΦs.isImmersion.isImmersionAt x)
  have hmap : H.backwardSurvivorIncomingFootprintMap first last hle G K ∘ Φ = N.chart := by
    funext x
    exact H.backwardSurvivorIncomingFootprintMap_point first last hle G K htrace (N.chart x)
      (hinside (mem_range_self x))
  let D := RealTimeInterval.closed (H.time first) s
    ((H.time_strictMono.monotone hle).trans G.lt.le)
  let T : SolutionOn (I := ThreeModel)
      (M := H.backwardSurvivorIncomingFootprint first last hle G K) D := { base.metric := gflow }
  let U := T.parabolicClosedWindow s N.scale θ N.scale_pos hθ
  have hU : IsSolutionOn U := isSolutionOn_parabolicClosedWindow T hsol N.scale_pos hθ
    (fun t ht => ⟨hstart.trans ht.1, ht.2⟩)
    (fun t ht => ⟨hstart.trans_lt ht.1, ht.2⟩)
  let S := U.localPullback Φ hΦ
  refine ⟨Φ, hΦ, gflow, S, hmap, hU.localPullback Φ hΦ, ?_, ?_, hslabs, hlast⟩
  · change localPullMetric (scaleMetric N.scale N.scale_pos
      (gflow (s + 0 / N.scale))) Φ hΦ = N.normalizedMetric
    rw [zero_div, add_zero]
    calc
      localPullMetric (scaleMetric N.scale N.scale_pos (gflow s)) Φ hΦ =
          localPullMetric (scaleMetric N.scale N.scale_pos
            (localPullMetric L.metric
              (H.backwardSurvivorIncomingFootprintMap first last hle G K)
              (H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first last hle G K))) Φ hΦ := by
        rw [hterminal]
      _ = N.normalizedMetric := by
        let f : H.backwardSurvivorIncomingFootprint first last hle G K → G.terminalRegularOpen :=
          H.backwardSurvivorIncomingFootprintMap first last hle G K
        have hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f :=
          H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first last hle G K
        have hmapf : f ∘ Φ = N.chart := by simpa only [f] using hmap
        exact N.pullback_normalizedMetric f hf Φ hΦ hmapf
  · intro t
    rfl

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

open scoped NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u

attribute [local instance] survivor_domain_sigmaCompact incoming_domain_sigmaCompact
  incoming_footprint_sigmaCompact

theorem exists_historical_pullback_solution_from_incoming_slab_with_scalar_bounds
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (hinit : G.flow.base.metric (H.time last) = H.initialMetric last)
    {δ : ℝ} {k : ℕ} (N : NormalizedNeck L.metric δ k)
    (K : Set G.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (BackwardPointTrace H first last hle x.val))
    (hinside : range N.chart ⊆ interior K)
    {θ : ℝ} (hθ : 0 ≤ θ) (hstart : H.time first ≤ s - θ / N.scale)
    {q : ℝ} {C : ℝ≥0}
    (hbound : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q < (H.event j).incoming.flow.scalar t x →
        |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
          C * (H.event j).incoming.flow.scalar t x ^ 2)
    (hfinal : ∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
      q < G.flow.scalar t x →
      |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2)
    {phi : ℝ → ℝ} (hphi : Continuous phi)
    (hpinch : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) phi)
    (hpinchFinal : Perelman.PhiAlmostNonnegative G.flow (Ico (H.time last) s) phi) :
    ∃ (Φ : neckBuffer δ → H.backwardSurvivorIncomingFootprint first last hle G K)
      (hΦ : IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ Φ)
      (gflow : ℝ → SmoothRiemannianMetric ThreeModel
        (H.backwardSurvivorIncomingFootprint first last hle G K))
      (S : SolutionOn (I := NeckCylinderModel)
        (M := neckBuffer δ) (RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ))),
      H.backwardSurvivorIncomingFootprintMap first last hle G K ∘ Φ = N.chart ∧
      IsSolutionOn S ∧ S.base.metric 0 = N.normalizedMetric ∧
      (∀ t, S.base.metric t = localPullMetric
        (scaleMetric N.scale N.scale_pos (gflow (s + t / N.scale))) Φ hΦ) ∧
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          gflow t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
            (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
              (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
      (∀ t ∈ Icc (H.time last) s,
        gflow t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
          (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
      (∀ v ∈ Ioo (-θ) 0, ∀ x : neckBuffer δ, q / N.scale < S.scalar v x →
        |derivWithin (fun w => S.scalar w x) (Iic v) v| ≤ C * S.scalar v x ^ 2) ∧
      Perelman.PhiAlmostNonnegative S (Icc (-θ) 0)
        (Perelman.rescalePinchingFunction N.scale phi) := by
  obtain ⟨F, hF, gflow, S, hmap, hS, hzero, hmetric, hslabs, hlast⟩ :=
    H.exists_historical_pullback_solution_from_incoming_slab first last hle G L hinit
      N K htrace hinside hθ hstart
  refine ⟨F, hF, gflow, S, hmap, hS, hzero, hmetric, hslabs, hlast, ?_, ?_⟩
  · intro v hv x hhigh
    exact H.abs_derivWithin_scalar_parabolic_backwardSurvivorIncomingFootprint_le
      first last hle G L K gflow hslabs hlast F hF S N.scale_pos (fun t _ => hmetric t)
      hS Ioo_subset_Icc_self hstart hbound hfinal hv x hhigh
  · exact H.phiAlmostNonnegative_parabolic_backwardSurvivorIncomingFootprint_localPullback
      first last hle G L K gflow hslabs hlast hphi hpinch hpinchFinal N.scale_pos hstart
      F hF S (fun t _ => hmetric t)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistoricalNeckIncomingAdapter.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/NeckTimeJetConvergence.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

private local instance : Fact (Module.finrank ℝ ThreeSpace = 2 + 1) := ⟨by simp [ThreeSpace]⟩

private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) :=
  ⟨by simp⟩

private theorem shrinkingCylinderMetric_isSolutionOn_neckBuffer_closed
    (δ a : ℝ) (ha : a ≤ 0) :
    IsSolutionOn ({ base.metric := fun t =>
      (PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) t).restrictOpen (neckBuffer δ) } :
      SolutionOn (I := NeckCylinderModel) (M := neckBuffer δ)
        (RealTimeInterval.closed a 0 ha)) := by
  let : SigmaCompactSpace (neckBuffer δ) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen NeckCylinderModel
      (neckBuffer δ).isOpen)
  have hcyl := PDE.RicciFlow.shrinkingCylinderMetric_isSolutionOn_interval
    (E := ThreeSpace) (by linarith : a < 1) (le_refl (1 : ℝ))
  have htime := isSolutionOn_timeRestrict
    (D' := RealTimeInterval.closed a 0 ha) hcyl
    (fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
    (fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
  exact isSolutionOn_restrictOpen _ htime (neckBuffer δ)

theorem exists_neckBuffer_metric_difference_time_jets_on_Icc_of_spatial_convergence
    {δ a c : ℝ} {D : RealTimeInterval} (hac : a < c) (hc0 : c < 0)
    (S : ℕ → SolutionOn (I := NeckCylinderModel) (M := neckBuffer δ) D)
    (hS : ∀ n, IsSolutionOn (S n))
    (hcarrier : Icc a 0 ⊆ D.carrier) (hregular : Ioo a 0 ⊆ D.regular)
    (hconv : ∀ K : Set (neckBuffer δ), IsCompact K → ∀ r : ℕ,
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c 0,
        metricDerivNormSupOn K r ((S n).base.metric t)
          ((PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) t).restrictOpen (neckBuffer δ))
          (roundCylinderMetric.restrictOpen (neckBuffer δ)) < ε) :
    ∃ Z : ℕ → ℕ → ℝ → Tensor0SField (I := NeckCylinderModel) (M := neckBuffer δ) ∞ 2,
      (∀ n q t, t ∈ Icc c 0 → ∀ x,
        Z n q t x = iteratedDerivWithin q
          (fun s => metricTensorField ((S n).base.metric s) x -
            metricTensorField
              ((PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) s).restrictOpen
                (neckBuffer δ)) x) (Icc c 0) t) ∧
      (∀ n q t, t ∈ Icc c 0 → ∀ x,
        HasDerivWithinAt (fun s => Z n q s x) (Z n (q + 1) t x) (Icc c 0) t) ∧
      ∀ K : Set (neckBuffer δ), IsCompact K → ∀ k : ℕ, ∀ η : ℝ, 0 < η →
        ∃ N : ℕ, ∀ n ≥ N, ∀ r q : ℕ, r + 2 * q ≤ k →
          ∀ t ∈ Icc c 0, ∀ x ∈ K,
            tensor02CovDerivNormWith r (Z n q t)
              ((PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) t).restrictOpen
                (neckBuffer δ))
              ((PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) t).restrictOpen
                (neckBuffer δ)) x ≤ η := by
  classical
  let : SigmaCompactSpace (neckBuffer δ) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen NeckCylinderModel
      (neckBuffer δ).isOpen)
  have ha0 : a ≤ 0 := hac.le.trans hc0.le
  let D₀ := RealTimeInterval.closed a 0 ha0
  let U : ℕ → SolutionOn (I := NeckCylinderModel) (M := neckBuffer δ) D₀ :=
    fun n => (S n).timeRestrict D₀
  have hU (n : ℕ) : IsSolutionOn (U n) :=
    isSolutionOn_timeRestrict (hS n) hcarrier hregular
  let C : SolutionOn (I := NeckCylinderModel) (M := neckBuffer δ) D₀ :=
    { base.metric := fun t =>
        (PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) t).restrictOpen (neckBuffer δ) }
  have hC : IsSolutionOn C := shrinkingCylinderMetric_isSolutionOn_neckBuffer_closed δ a ha0
  choose B hBzero hB using (fun n =>
    Perelman.KappaSolutions.exists_ordinary_metric_time_jets_on_closed_interval
      (U n) (hU n) hac hc0 rfl Subset.rfl)
  obtain ⟨A, hAzero, hA⟩ :=
    Perelman.KappaSolutions.exists_ordinary_metric_time_jets_on_closed_interval
      C hC hac hc0 rfl Subset.rfl
  let Z : ℕ → ℕ → ℝ → Tensor0SField (I := NeckCylinderModel) (M := neckBuffer δ) ∞ 2 :=
    fun n q t => B n q t - A q t
  have hZ (n q : ℕ) (t : ℝ) (ht : t ∈ Icc c 0) (x : neckBuffer δ) :
      HasDerivWithinAt (fun s => Z n q s x) (Z n (q + 1) t x) (Icc c 0) t :=
    (hB n q t ht x).2.sub (hA q t ht x).2
  refine ⟨Z, ?_, hZ, ?_⟩
  · intro n q t ht x
    apply (DifferentialGeometry.Analysis.iteratedDerivWithin_eq_of_hasDerivWithinAt
      (uniqueDiffOn_Icc hc0) _ (fun q t => Z n q t x)
      (fun q t ht => hZ n q t ht x) ?_ q ht).symm
    intro s _hs
    change _ = B n 0 s x - A 0 s x
    rw [hBzero, hAzero]
    rfl
  · intro K hK k η hη
    have hbound (r q : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c 0, ∀ x ∈ K,
        tensor02CovDerivNormWith r (Z n q t) (C.base.metric t) (C.base.metric t) x ≤ η :=
      Perelman.KappaSolutions.metric_time_jet_errors_uniform_on_compacts_of_closed_interval
        U hU C hC hac hc0 rfl Subset.rfl
        (roundCylinderMetric.restrictOpen (neckBuffer δ)) hconv B A hBzero hAzero
        (fun n q t ht x => (hB n q t ht x).2) (fun q t ht x => (hA q t ht x).2)
        hK r q η hη
    choose N hN using hbound
    refine ⟨(Finset.range (k + 1)).sup (fun r =>
      (Finset.range (k + 1)).sup (N r)), ?_⟩
    intro n hn r q hrq t ht x hx
    apply hN r q n ?_ t ht x hx
    refine le_trans ?_ hn
    exact le_trans
      (Finset.le_sup (f := N r) (Finset.mem_range.mpr (by omega)))
      (Finset.le_sup (f := fun r => (Finset.range (k + 1)).sup (N r))
        (Finset.mem_range.mpr (by omega)))

theorem exists_neckBuffer_metric_difference_time_jets_of_spatial_convergence
    {δ a : ℝ} {D : RealTimeInterval} (ha : a < -1)
    (S : ℕ → SolutionOn (I := NeckCylinderModel) (M := neckBuffer δ) D)
    (hS : ∀ n, IsSolutionOn (S n))
    (hcarrier : Icc a 0 ⊆ D.carrier) (hregular : Ioo a 0 ⊆ D.regular)
    (hconv : ∀ K : Set (neckBuffer δ), IsCompact K → ∀ r : ℕ,
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (-1 : ℝ) 0,
        metricDerivNormSupOn K r ((S n).base.metric t)
          ((PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) t).restrictOpen (neckBuffer δ))
          (roundCylinderMetric.restrictOpen (neckBuffer δ)) < ε) :
    ∃ Z : ℕ → ℕ → ℝ → Tensor0SField (I := NeckCylinderModel) (M := neckBuffer δ) ∞ 2,
      (∀ n q t, t ∈ Icc (-1 : ℝ) 0 → ∀ x,
        Z n q t x = iteratedDerivWithin q
          (fun s => metricTensorField ((S n).base.metric s) x -
            metricTensorField
              ((PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) s).restrictOpen
                (neckBuffer δ)) x) (Icc (-1 : ℝ) 0) t) ∧
      (∀ n q t, t ∈ Icc (-1 : ℝ) 0 → ∀ x,
        HasDerivWithinAt (fun s => Z n q s x) (Z n (q + 1) t x) (Icc (-1 : ℝ) 0) t) ∧
      ∀ K : Set (neckBuffer δ), IsCompact K → ∀ k : ℕ, ∀ η : ℝ, 0 < η →
        ∃ N : ℕ, ∀ n ≥ N, ∀ r q : ℕ, r + 2 * q ≤ k →
          ∀ t ∈ Icc (-1 : ℝ) 0, ∀ x ∈ K,
            tensor02CovDerivNormWith r (Z n q t)
              ((PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) t).restrictOpen
                (neckBuffer δ))
              ((PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) t).restrictOpen
                (neckBuffer δ)) x ≤ η := by
  exact exists_neckBuffer_metric_difference_time_jets_on_Icc_of_spatial_convergence
    ha (by norm_num) S hS hcarrier hregular hconv

theorem eventually_exists_neck_time_difference_jets_on_Icc_of_spatial_convergence
    {δ a c : ℝ} {D : RealTimeInterval} (hδ : 0 < δ) (hac : a < c) (hc0 : c < 0) (k : ℕ)
    (S : ℕ → SolutionOn (I := NeckCylinderModel) (M := neckBuffer δ) D)
    (hS : ∀ n, IsSolutionOn (S n))
    (hcarrier : Icc a 0 ⊆ D.carrier) (hregular : Ioo a 0 ⊆ D.regular)
    (hconv : ∀ K : Set (neckBuffer δ), IsCompact K → ∀ r : ℕ,
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c 0,
        metricDerivNormSupOn K r ((S n).base.metric t)
          ((PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) t).restrictOpen (neckBuffer δ))
          (roundCylinderMetric.restrictOpen (neckBuffer δ)) < ε) :
    ∀ᶠ n in atTop,
      ∃ Z : (b : ℕ) → Icc c 0 →
        Tensor0SField (I := NeckCylinderModel) (M := neckBuffer δ) ∞ 2,
        (∀ b v x, Z b v x = iteratedDerivWithin b (fun t =>
          metricTensorField ((S n).base.metric t) x -
            metricTensorField ((shrinkingCylinderMetric
              ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen
                (neckBuffer δ)) x) (Icc c 0) v.1) ∧
        ∃ η : ℝ, η < δ ∧ ∀ r q : ℕ, r + 2 * q ≤ k →
          ∀ v : Icc c 0, ∀ x ∈ neckClosedTest δ,
            let g := (shrinkingCylinderMetric
              ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (neckBuffer δ)
            Real.sqrt (normSq0S g x (r + 2)
              (cylinderTensorCovDeriv g (Z q v) r x)) ≤ η := by
  obtain ⟨Z, hZ, _, hbound⟩ :=
    exists_neckBuffer_metric_difference_time_jets_on_Icc_of_spatial_convergence
      hac hc0 S hS hcarrier hregular hconv
  obtain ⟨N, hN⟩ := hbound (neckClosedTest δ) (isCompact_neckClosedTest δ) k (δ / 2)
    (half_pos hδ)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine ⟨fun b v => Z n b v.1, ?_, δ / 2, half_lt_self hδ, ?_⟩
  · intro b v x
    rw [hZ n b v.1 v.2 x]
    apply iteratedDerivWithin_congr _ v.2
    intro t ht
    simp only [shrinkingCylinderMetric_eq_flow, min_eq_left ht.2]
  · intro r q hrq v x hx
    have hh := hN n hn r q hrq v.1 v.2 x hx
    simp only [cylinderTensorCovDeriv_eq_tensor02CovDeriv]
    change tensor02CovDerivNormWith r (Z n q v.1)
      ((shrinkingCylinderMetric ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (neckBuffer δ))
      ((shrinkingCylinderMetric ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen
        (neckBuffer δ)) x ≤ δ / 2
    simpa only [shrinkingCylinderMetric_eq_flow] using hh

theorem eventually_exists_neck_time_difference_jets_of_spatial_convergence
    {δ a : ℝ} {D : RealTimeInterval} (hδ : 0 < δ) (ha : a < -1) (k : ℕ)
    (S : ℕ → SolutionOn (I := NeckCylinderModel) (M := neckBuffer δ) D)
    (hS : ∀ n, IsSolutionOn (S n))
    (hcarrier : Icc a 0 ⊆ D.carrier) (hregular : Ioo a 0 ⊆ D.regular)
    (hconv : ∀ K : Set (neckBuffer δ), IsCompact K → ∀ r : ℕ,
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (-1 : ℝ) 0,
        metricDerivNormSupOn K r ((S n).base.metric t)
          ((PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) t).restrictOpen (neckBuffer δ))
          (roundCylinderMetric.restrictOpen (neckBuffer δ)) < ε) :
    ∀ᶠ n in atTop,
      ∃ Z : (b : ℕ) → Icc (-1 : ℝ) 0 →
        Tensor0SField (I := NeckCylinderModel) (M := neckBuffer δ) ∞ 2,
        (∀ b v x, Z b v x = iteratedDerivWithin b (fun t =>
          metricTensorField ((S n).base.metric t) x -
            metricTensorField ((shrinkingCylinderMetric
              ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen
                (neckBuffer δ)) x) (Icc (-1 : ℝ) 0) v.1) ∧
        ∃ η : ℝ, η < δ ∧ ∀ r q : ℕ, r + 2 * q ≤ k →
          ∀ v : Icc (-1 : ℝ) 0, ∀ x ∈ neckClosedTest δ,
            let g := (shrinkingCylinderMetric
              ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (neckBuffer δ)
            Real.sqrt (normSq0S g x (r + 2)
              (cylinderTensorCovDeriv g (Z q v) r x)) ≤ η := by
  exact eventually_exists_neck_time_difference_jets_on_Icc_of_spatial_convergence
    hδ ha (by norm_num) k S hS hcarrier hregular hconv

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/NeckTimeJetConvergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ProspectiveNeckConvergence.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter Bundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

private local instance terminal_regular_sigmaCompact (H : ObservedHistory.{u}) (last : Fin (H.eventCount + 1))
    {s : ℝ} (J : (H.stage last).IncomingSlab (H.time last) s) :
    SigmaCompactSpace J.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel J.terminalRegularOpen.isOpen)

section
variable {H : ObservedHistory.{u}} {first : Fin (H.eventCount + 1)}
  {last : Fin (H.eventCount + 1)} {hle : first ≤ last}
  {s : ℝ} {J : (H.stage last).IncomingSlab (H.time last) s} {L : J.TerminalLimitMetric}

private theorem prospective_historical_normalized_pullback_overlap
    {δ₀ δ₁ δ₂ : ℝ} {k : ℕ} (N : NormalizedNeck L.metric δ₀ k)
    (hδ₁ : δ₀ ≤ δ₁) (hδ₂ : δ₀ ≤ δ₂) (hδ₁' : δ₁ < 1) (hδ₂' : δ₂ < 1)
    (K₁ K₂ : Set J.terminalRegularOpen)
    (Φ₁ : neckBuffer δ₁ → H.backwardSurvivorIncomingFootprint first last hle J K₁)
    (Φ₂ : neckBuffer δ₂ → H.backwardSurvivorIncomingFootprint first last hle J K₂)
    (hΦ₁ : IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ Φ₁)
    (hΦ₂ : IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ Φ₂)
    (hmap₁ : H.backwardSurvivorIncomingFootprintMap first last hle J K₁ ∘ Φ₁ = ⇑(N.monoDelta hδ₁ hδ₁').chart)
    (hmap₂ : H.backwardSurvivorIncomingFootprintMap first last hle J K₂ ∘ Φ₂ = ⇑(N.monoDelta hδ₂ hδ₂').chart)
    (G₁ : ℝ → SmoothRiemannianMetric ThreeModel (H.backwardSurvivorIncomingFootprint first last hle J K₁))
    (G₂ : ℝ → SmoothRiemannianMetric ThreeModel (H.backwardSurvivorIncomingFootprint first last hle J K₂))
    (hslabs₁ : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        G₁ t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle J)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last hle J K₁))
    (hslabs₂ : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        G₂ t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle J)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last hle J K₂))
    (hlast₁ : ∀ t ∈ Icc (H.time last) (s), G₁ t =
      (H.backwardSurvivorIncomingMetric first last hle J L t).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle J K₁))
    (hlast₂ : ∀ t ∈ Icc (H.time last) (s), G₂ t =
      (H.backwardSurvivorIncomingMetric first last hle J L t).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle J K₂))
    {t : ℝ} (ht : t ∈ Icc (H.time first) (s)) :
    (localPullMetric (scaleMetric N.scale N.scale_pos (G₁ t)) Φ₁ hΦ₁).restrictOpenOfSubset
        (inf_le_left : neckBuffer δ₁ ⊓ neckBuffer δ₂ ≤ neckBuffer δ₁) =
      (localPullMetric (scaleMetric N.scale N.scale_pos (G₂ t)) Φ₂ hΦ₂).restrictOpenOfSubset
        (inf_le_right : neckBuffer δ₁ ⊓ neckBuffer δ₂ ≤ neckBuffer δ₂) := by
  let U := neckBuffer δ₁ ⊓ neckBuffer δ₂
  let ι₁ : U → neckBuffer δ₁ := TopologicalSpace.Opens.inclusion inf_le_left
  let ι₂ : U → neckBuffer δ₂ := TopologicalSpace.Opens.inclusion inf_le_right
  have hι₁ : IsLocalDiffeomorph NeckCylinderModel NeckCylinderModel ∞ ι₁ :=
    fun x => DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict
      (fun y : U => (inf_le_left : U ≤ neckBuffer δ₁) y.property)
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val U x)
  have hι₂ : IsLocalDiffeomorph NeckCylinderModel NeckCylinderModel ∞ ι₂ :=
    fun x => DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict
      (fun y : U => (inf_le_right : U ≤ neckBuffer δ₂) y.property)
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val U x)
  have hcomp : H.backwardSurvivorIncomingFootprintMap first last hle J K₁ ∘ (Φ₁ ∘ ι₁) =
      H.backwardSurvivorIncomingFootprintMap first last hle J K₂ ∘ (Φ₂ ∘ ι₂) := by
    funext x
    have h₁ := congrFun hmap₁ (ι₁ x)
    have h₂ := congrFun hmap₂ (ι₂ x)
    exact h₁.trans h₂.symm
  have heq := H.localPullMetric_backwardSurvivorIncomingFootprint_eq K₁ K₂ G₁ G₂
    hslabs₁ hslabs₂ hlast₁ hlast₂ (Φ₁ ∘ ι₁) (Φ₂ ∘ ι₂)
    (DifferentialGeometry.isLocalDiffeomorph_comp hΦ₁ hι₁)
    (DifferentialGeometry.isLocalDiffeomorph_comp hΦ₂ hι₂) hcomp ht
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hh := congrArg (fun g => g.inner x v w) heq
  have hd₁ (v : TangentSpace NeckCylinderModel x) :
      mfderiv NeckCylinderModel ThreeModel (Φ₁ ∘ ι₁) x v =
        mfderiv NeckCylinderModel ThreeModel Φ₁ (ι₁ x) v := by
    rw [mfderiv_comp_apply x (hΦ₁.contMDiff.mdifferentiableAt (by decide))
      (hι₁.contMDiff.mdifferentiableAt (by decide))]
    change (mfderiv NeckCylinderModel ThreeModel Φ₁ (ι₁ x))
      ((mfderiv NeckCylinderModel NeckCylinderModel
        (TopologicalSpace.Opens.inclusion inf_le_left : U → neckBuffer δ₁) x) v) = _
    rw [DifferentialGeometry.mfderiv_opens_incl]
    rfl
  have hd₂ (v : TangentSpace NeckCylinderModel x) :
      mfderiv NeckCylinderModel ThreeModel (Φ₂ ∘ ι₂) x v =
        mfderiv NeckCylinderModel ThreeModel Φ₂ (ι₂ x) v := by
    rw [mfderiv_comp_apply x (hΦ₂.contMDiff.mdifferentiableAt (by decide))
      (hι₂.contMDiff.mdifferentiableAt (by decide))]
    change (mfderiv NeckCylinderModel ThreeModel Φ₂ (ι₂ x))
      ((mfderiv NeckCylinderModel NeckCylinderModel
        (TopologicalSpace.Opens.inclusion inf_le_right : U → neckBuffer δ₂) x) v) = _
    rw [DifferentialGeometry.mfderiv_opens_incl]
    rfl
  simp only [localPullMetric_inner, hd₁, hd₂] at hh
  change N.scale * _ = N.scale * _
  exact congrArg (N.scale * ·) hh


end

variable (H : ℕ → ObservedHistory.{u}) (last : ∀ i, Fin ((H i).eventCount + 1))
  (first : ∀ i, Fin ((H i).eventCount + 1)) (hle : ∀ i, first i ≤ last i)
  (s : ℕ → ℝ)
  (J : ∀ i, ((H i).stage (last i)).IncomingSlab ((H i).time (last i)) (s i))
  (L : ∀ i, (J i).TerminalLimitMetric)
  (hinit : ∀ i, (J i).flow.base.metric ((H i).time (last i)) = (H i).initialMetric (last i))
  (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (hδ1 : ∀ n, δ n < 1)
  (hδlim : Tendsto δ atTop (𝓝 0))
  (eps : ℕ → ℝ) (order : ℕ → ℕ)
  (O : ∀ i, NormalizedNeck (L i).metric (eps i) (order i))
  (heps : Tendsto eps atTop (𝓝 0)) (horder : Tendsto order atTop atTop)
  (offset : ℕ → ℕ) (hoffset : offset 0 = 0)
  (hprecision : ∀ n j, eps (j + offset n) ≤ δ n)
  {k : ℕ} (hk : ∀ i, k ≤ order i)
  (N : ∀ i, NormalizedNeck (L i).metric (δ 0) k)
  (hN : ∀ i, N i = ((O i).monoDelta
    (by simpa only [hoffset, Nat.add_zero] using hprecision 0 i) (hδ1 0)).lowerOrder (hk i))
  (Footprint : ∀ n j, Set (J (j + offset n)).terminalRegularOpen)
  (htrace : ∀ n j x, x ∈ Footprint n j → Nonempty (BackwardPointTrace
    (H (j + offset n)) (first (j + offset n)) (last (j + offset n))
    (hle (j + offset n)) x.val))
  (hinside : ∀ n j, range ((O (j + offset n)).monoDelta (hprecision n j) (hδ1 n)).chart ⊆
    interior (Footprint n j))
  (hstart2 : ∀ i, (H i).time (first i) ≤ s i - 2 / (O i).scale)
  (C : ℝ≥0) (qPhysical : ℕ → ℝ)
  (hq : ∀ᶠ i in atTop, qPhysical i / (O i).scale ≤ 1)
  (hscale : Tendsto (fun i => (O i).scale) atTop atTop)
  (hderivative : ∀ i (j : Fin (H i).eventCount), first i ≤ j.castSucc → j.succ ≤ last i →
    ∀ x : ((H i).stage j.castSucc).Carrier,
    ∀ t ∈ Ioo ((H i).time j.castSucc) ((H i).time j.succ),
      qPhysical i < ((H i).event j).incoming.flow.scalar t x →
      |derivWithin (fun v => ((H i).event j).incoming.flow.scalar v x) (Iic t) t| ≤
        C * ((H i).event j).incoming.flow.scalar t x ^ 2)
  (hfinal : ∀ i x, ∀ t ∈ Ioo ((H i).time (last i)) (s i),
    qPhysical i < (J i).flow.scalar t x →
    |derivWithin (fun v => (J i).flow.scalar v x) (Iic t) t| ≤ C * (J i).flow.scalar t x ^ 2)
  {phi : ℝ → ℝ} (hphi : Perelman.AdmissiblePinchingFunction phi)
  (hpinching : ∀ i (j : Fin (H i).eventCount), first i ≤ j.castSucc → j.succ ≤ last i →
    Perelman.PhiAlmostNonnegative ((H i).event j).incoming.flow
      (Ico ((H i).time j.castSucc) ((H i).time j.succ)) phi)
  (hpinchFinal : ∀ i, Perelman.PhiAlmostNonnegative (J i).flow
    (Ico ((H i).time (last i)) (s i)) phi)

include heps horder hprecision hN htrace hinside hstart2 hinit hderivative hfinal hphi hpinching hpinchFinal in
private theorem exists_same_chart_prospective_historical_rows_from_survivor_footprints :
    ∃ (K : ∀ i, Set (J i).terminalRegularOpen)
      (Phi : ∀ i, neckBuffer (δ 0) → (H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i))
      (hPhi : ∀ i, IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ (Phi i))
      (G : ∀ i, ℝ → SmoothRiemannianMetric ThreeModel
        ((H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i)))
      (S : ∀ n, ℕ → SolutionOn (I := NeckCylinderModel) (M := neckBuffer (δ n))
        (RealTimeInterval.closed (-2) 0 (by norm_num))),
      (∀ i, (H i).backwardSurvivorIncomingFootprintMap (first i) (last i) (hle i) (J i) (K i) ∘ Phi i =
        (N i).chart) ∧
      (∀ n i, IsSolutionOn (S n i)) ∧
      (∀ i, (S 0 i).base.metric 0 = (N i).normalizedMetric) ∧
      (∀ i t, (S 0 i).base.metric t = localPullMetric
        (scaleMetric (N i).scale (N i).scale_pos
          (G i (s i + t / (N i).scale))) (Phi i) (hPhi i)) ∧
      (∀ i (j : Fin (H i).eventCount) (hf : first i ≤ j.castSucc)
        (hl : j.succ ≤ (last i)),
        ∀ t ∈ Icc ((H i).time j.castSucc) ((H i).time j.succ),
          G i t = (((H i).backwardSurvivorSlabMetric (first i) (last i)
            (hle i) j hf hl t).restrictOpen
            ((H i).backwardSurvivorIncomingDomain (first i) (last i) (hle i) (J i))).restrictOpen
              ((H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i))) ∧
      (∀ i t, t ∈ Icc ((H i).time (last i)) (s i) →
        G i t = ((H i).backwardSurvivorIncomingMetric (first i) (last i) (hle i) (J i) (L i) t).restrictOpen
          ((H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i))) ∧
      (∀ i, (H i).time (first i) ≤ s i - (N i).scale⁻¹) ∧
      (∀ n, MetricCInfConvergenceOnCompacts
        (fun i => (S n i).base.metric 0)
        (roundCylinderMetric.restrictOpen (neckBuffer (δ n)))
        (roundCylinderMetric.restrictOpen (neckBuffer (δ n)))) ∧
      (∀ n m t, t ∈ Icc (-2 : ℝ) 0 →
        (fun i => ((S n (i - offset n)).base.metric t).restrictOpenOfSubset
          (inf_le_left : neckBuffer (δ n) ⊓ neckBuffer (δ m) ≤ neckBuffer (δ n))) =ᶠ[atTop]
        (fun i => ((S m (i - offset m)).base.metric t).restrictOpenOfSubset
          (inf_le_right : neckBuffer (δ n) ⊓ neckBuffer (δ m) ≤ neckBuffer (δ m)))) ∧
      (∀ n, ∀ A : Set (neckBuffer (δ n)), IsCompact A → ∀ᶠ i in atTop,
        ∀ x ∈ A, ∀ t ∈ Ioo (-2 : ℝ) 0,
          qPhysical (i + offset n) / (O (i + offset n)).scale < (S n i).scalar t x →
          |derivWithin (fun s => (S n i).scalar s x) (Iic t) t| ≤
            C * (S n i).scalar t x ^ 2) ∧
      (∀ n, ∀ᶠ i in atTop, Perelman.PhiAlmostNonnegative (S n i)
        (Icc (-2 : ℝ) 0) (Perelman.rescalePinchingFunction (N (i + offset n)).scale phi)) := by
  classical
  obtain ⟨tail, rfl⟩ : ∃ tail : ℕ → ℕ, offset = fun n => Nat.casesOn n 0 tail := by
    refine ⟨fun n => offset (n + 1), funext ?_⟩
    intro n
    cases n with
    | zero => exact hoffset
    | succ n => rfl
  let offset : ℕ → ℕ := fun n => Nat.casesOn n 0 tail
  have hrow (n j : ℕ) := (H (j + offset n)).exists_historical_pullback_solution_from_incoming_slab_with_scalar_bounds
    (first (j + offset n)) (last (j + offset n)) (hle (j + offset n))
    (J (j + offset n)) (L (j + offset n)) (hinit (j + offset n))
    ((O (j + offset n)).monoDelta (hprecision n j) (hδ1 n))
    (Footprint n j) (htrace n j) (hinside n j) (by norm_num : (0 : ℝ) ≤ 2)
    (hstart2 (j + offset n)) (hderivative (j + offset n)) (hfinal (j + offset n))
    hphi.contDiff.continuous (hpinching (j + offset n)) (hpinchFinal (j + offset n))
  choose F hF GG SS hmap hS hzero hmetric hslabs hlast hderiv hpinch using hrow
  have hNscale (i : ℕ) : (N i).scale = (O i).scale := by rw [hN]; rfl
  have hNchart (i : ℕ) : (N i).chart =
      ((O i).monoDelta (by simpa only [hoffset,Nat.add_zero] using hprecision 0 i) (hδ1 0)).chart := by
    rw [hN]
    rfl
  have hNmetric (i : ℕ) : (N i).normalizedMetric =
      ((O i).monoDelta (by simpa only [hoffset,Nat.add_zero] using hprecision 0 i) (hδ1 0)).normalizedMetric := by
    rw [hN]
    rfl
  let K : ∀ i, Set (J i).terminalRegularOpen := fun i => Footprint 0 i
  let F0 : ∀ i, neckBuffer (δ 0) → (H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i) := fun i => F 0 i
  have hF0 : ∀ i, IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ (F0 i) := fun i => hF 0 i
  let G0 : ∀ i, ℝ → SmoothRiemannianMetric ThreeModel
      ((H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i)) := fun i => GG 0 i
  refine ⟨K,F0,hF0,G0,SS,?_,hS,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [hNchart]
    exact hmap 0 i
  · intro i
    rw [hNmetric]
    exact hzero 0 i
  · intro i t
    rw [hN]
    exact hmetric 0 i t
  · intro i j hf hl t ht
    exact hslabs 0 i j hf hl t ht
  · intro i t ht
    exact hlast 0 i t ht
  · intro i
    rw [hNscale,inv_eq_one_div]
    have hleDiv : 1 / (O i).scale ≤ 2 / (O i).scale :=
      div_le_div_of_nonneg_right (by norm_num) (O i).scale_pos.le
    exact (hstart2 i).trans (sub_le_sub_left hleDiv _)
  · intro n A hA
    have htail : Tendsto (fun j : ℕ => j + offset n) atTop atTop := tendsto_add_atTop_nat _
    have hc := NormalizedNeck.metricCInfConvergenceOn_restrict_of_precision_tendsto_zero
      (fun j => O (j + offset n)) (hprecision n) (heps.comp htail) (horder.comp htail) A
    intro p eta heta
    obtain ⟨j0,hj0⟩ := hc p eta heta
    refine ⟨j0,fun j hj => ?_⟩
    change metricDerivNormSupOn A p ((SS n j).base.metric 0) _ _ < eta
    rw [hzero n j]
    exact hj0 j hj
  · intro n m t ht
    filter_upwards [eventually_ge_atTop (max (offset n) (offset m))] with j hj
    have hjn : offset n ≤ j := (le_max_left _ _).trans hj
    have hjm : offset m ≤ j := (le_max_right _ _).trans hj
    have hn : j - offset n + offset n = j := Nat.sub_add_cancel hjn
    have hm : j - offset m + offset m = j := Nat.sub_add_cancel hjm
    rw [hmetric n (j - offset n) t, hmetric m (j - offset m) t]
    let jn := j - offset n
    let jm := j - offset m
    have htime : s j + t / (O j).scale ∈
        Icc ((H j).time (first j)) (s j) := by
      have hlo : -2 / (O j).scale ≤ t / (O j).scale :=
        div_le_div_of_nonneg_right ht.1 (O j).scale_pos.le
      have hhi : t / (O j).scale ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht.2 (O j).scale_pos.le
      have hstart := hstart2 j
      rw [neg_div] at hlo
      constructor <;> linarith
    have hrowsame : ∀ (an am : ℕ) (hpn : eps an ≤ δ n) (hpm : eps am ≤ δ m),
        an = j → am = j →
        ∀ (Kn : Set (J an).terminalRegularOpen)
          (Km : Set (J am).terminalRegularOpen)
          (Fn : neckBuffer (δ n) → (H an).backwardSurvivorIncomingFootprint (first an) (last an) (hle an) (J an) Kn)
          (Fm : neckBuffer (δ m) → (H am).backwardSurvivorIncomingFootprint (first am) (last am) (hle am) (J am) Km)
          (hFn : IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ Fn)
          (hFm : IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ Fm)
          (Gn : ℝ → SmoothRiemannianMetric ThreeModel
            ((H an).backwardSurvivorIncomingFootprint (first an) (last an) (hle an) (J an) Kn))
          (Gm : ℝ → SmoothRiemannianMetric ThreeModel
            ((H am).backwardSurvivorIncomingFootprint (first am) (last am) (hle am) (J am) Km)),
          ((H an).backwardSurvivorIncomingFootprintMap (first an) (last an) (hle an) (J an) Kn ∘ Fn =
            ⇑((O an).monoDelta hpn (hδ1 n)).chart) →
          ((H am).backwardSurvivorIncomingFootprintMap (first am) (last am) (hle am) (J am) Km ∘ Fm =
            ⇑((O am).monoDelta hpm (hδ1 m)).chart) →
          (∀ (r : Fin (H an).eventCount) (hf : first an ≤ r.castSucc)
            (hl : r.succ ≤ (last an)), ∀ u ∈ Icc ((H an).time r.castSucc) ((H an).time r.succ),
              Gn u = (((H an).backwardSurvivorSlabMetric (first an) (last an)
                (hle an) r hf hl u).restrictOpen ((H an).backwardSurvivorIncomingDomain (first an) (last an) (hle an) (J an))).restrictOpen
                  ((H an).backwardSurvivorIncomingFootprint (first an) (last an) (hle an) (J an) Kn)) →
          (∀ (r : Fin (H am).eventCount) (hf : first am ≤ r.castSucc)
            (hl : r.succ ≤ (last am)), ∀ u ∈ Icc ((H am).time r.castSucc) ((H am).time r.succ),
              Gm u = (((H am).backwardSurvivorSlabMetric (first am) (last am)
                (hle am) r hf hl u).restrictOpen ((H am).backwardSurvivorIncomingDomain (first am) (last am) (hle am) (J am))).restrictOpen
                  ((H am).backwardSurvivorIncomingFootprint (first am) (last am) (hle am) (J am) Km)) →
          (∀ u ∈ Icc ((H an).time (last an)) (s an),
            Gn u = ((H an).backwardSurvivorIncomingMetric (first an) (last an) (hle an) (J an) (L an) u).restrictOpen
              ((H an).backwardSurvivorIncomingFootprint (first an) (last an) (hle an) (J an) Kn)) →
          (∀ u ∈ Icc ((H am).time (last am)) (s am),
            Gm u = ((H am).backwardSurvivorIncomingMetric (first am) (last am) (hle am) (J am) (L am) u).restrictOpen
              ((H am).backwardSurvivorIncomingFootprint (first am) (last am) (hle am) (J am) Km)) →
          (localPullMetric (scaleMetric (O an).scale (O an).scale_pos
              (Gn (s an + t / (O an).scale))) Fn hFn).restrictOpenOfSubset
                (inf_le_left : neckBuffer (δ n) ⊓ neckBuffer (δ m) ≤ neckBuffer (δ n)) =
            (localPullMetric (scaleMetric (O am).scale (O am).scale_pos
              (Gm (s am + t / (O am).scale))) Fm hFm).restrictOpenOfSubset
                (inf_le_right : neckBuffer (δ n) ⊓ neckBuffer (δ m) ≤ neckBuffer (δ m)) := by
      intro an am hpn hpm han ham
      subst an
      subst am
      intro Kn Km Fn Fm hFn hFm Gn Gm hmapn hmapm hslabn hslabm hlastn hlastm
      exact prospective_historical_normalized_pullback_overlap (O j) hpn hpm (hδ1 n) (hδ1 m)
        Kn Km Fn Fm hFn hFm hmapn hmapm Gn Gm hslabn hslabm hlastn hlastm htime
    exact hrowsame (jn + offset n) (jm + offset m) (hprecision n jn) (hprecision m jm)
      hn hm (Footprint n jn) (Footprint m jm) (F n jn) (F m jm) (hF n jn) (hF m jm)
      (GG n jn) (GG m jm) (hmap n jn) (hmap m jm) (hslabs n jn) (hslabs m jm)
      (hlast n jn) (hlast m jm)
  · intro n A hA
    exact Eventually.of_forall fun j x hx t ht hh => hderiv n j t ht x hh
  · intro n
    apply Eventually.of_forall
    intro j
    rw [hNscale]
    exact hpinch n j


include hδ hδlim heps horder hprecision hN htrace hinside hstart2 hinit hderivative hfinal
  hphi hpinching hpinchFinal hq hscale in
private theorem exists_subsequence_prospective_historical_neck_recognition :
    ∃ (K : ∀ i, Set (J i).terminalRegularOpen)
      (Phi : ∀ i, neckBuffer (δ 0) → (H i).backwardSurvivorIncomingFootprint
        (first i) (last i) (hle i) (J i) (K i))
      (hPhi : ∀ i, IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ (Phi i))
      (G : ∀ i, ℝ → SmoothRiemannianMetric ThreeModel
        ((H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i)))
      (S : ℕ → SolutionOn (I := NeckCylinderModel) (M := neckBuffer (δ 0))
        (RealTimeInterval.closed (-2) 0 (by norm_num)))
      (rho : ℕ → ℕ),
      StrictMono rho ∧
      (∀ i, (H i).backwardSurvivorIncomingFootprintMap
        (first i) (last i) (hle i) (J i) (K i) ∘ Phi i = (N i).chart) ∧
      (∀ i, IsSolutionOn (S i)) ∧
      (∀ i, (S i).base.metric 0 = (N i).normalizedMetric) ∧
      (∀ i t, (S i).base.metric t = localPullMetric
        (scaleMetric (N i).scale (N i).scale_pos (G i (s i + t / (N i).scale)))
        (Phi i) (hPhi i)) ∧
      (∀ i (j : Fin (H i).eventCount) (hf : first i ≤ j.castSucc) (hl : j.succ ≤ last i),
        ∀ t ∈ Icc ((H i).time j.castSucc) ((H i).time j.succ),
          G i t = (((H i).backwardSurvivorSlabMetric (first i) (last i)
            (hle i) j hf hl t).restrictOpen
            ((H i).backwardSurvivorIncomingDomain (first i) (last i) (hle i) (J i))).restrictOpen
              ((H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i))) ∧
      (∀ i t, t ∈ Icc ((H i).time (last i)) (s i) →
        G i t = ((H i).backwardSurvivorIncomingMetric
          (first i) (last i) (hle i) (J i) (L i) t).restrictOpen
          ((H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i))) ∧
      (∀ A : Set (neckBuffer (δ 0)), IsCompact A → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
        ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-(3 / 2 : ℝ)) 0,
          metricDerivNormSupOn A p ((S (rho i)).base.metric t)
            ((PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) t).restrictOpen
              (neckBuffer (δ 0))) (roundCylinderMetric.restrictOpen (neckBuffer (δ 0))) < η) ∧
      ∀ᶠ i in atTop,
        ∃ Z : (b : ℕ) → Icc (-1 : ℝ) 0 →
          Tensor0SField (I := NeckCylinderModel) (M := neckBuffer (δ 0)) ∞ 2,
          (∀ b v x, Z b v x = iteratedDerivWithin b (fun t =>
            metricTensorField ((S (rho i)).base.metric t) x -
              metricTensorField ((shrinkingCylinderMetric
                ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen
                  (neckBuffer (δ 0))) x) (Icc (-1 : ℝ) 0) v.1) ∧
          ∃ η : ℝ, η < δ 0 ∧ ∀ r q : ℕ, r + 2 * q ≤ k →
            ∀ v : Icc (-1 : ℝ) 0, ∀ x ∈ neckClosedTest (δ 0),
              let g := (shrinkingCylinderMetric
                ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (neckBuffer (δ 0))
              Real.sqrt (normSq0S g x (r + 2)
                (cylinderTensorCovDeriv g (Z q v) r x)) ≤ η := by
  obtain ⟨K,Phi,hPhi,G,S,hmap,hS,hzero,hmetric,hslabs,hlast,hstart,hterminal,hcompat,hderiv,hpinch⟩ :=
    exists_same_chart_prospective_historical_rows_from_survivor_footprints H last first hle s J L
      hinit δ hδ1 eps order O heps horder offset hoffset hprecision hk N hN Footprint htrace
      hinside hstart2 C qPhysical hderivative hfinal hphi hpinching hpinchFinal
  have hNscale (i : ℕ) : (N i).scale = (O i).scale := by rw [hN]; rfl
  have hscaleN : Tendsto (fun i => (N i).scale) atTop atTop := by
    simpa only [hNscale] using hscale
  obtain ⟨rho,hrho,hconv⟩ :=
    exists_subsequence_converges_to_shrinkingCylinder_on_subinterval_of_scalar_deriv_bound
      hδ hδlim S hS (by norm_num : (0 : ℝ) < 3 / 2)
      (by norm_num : (3 / 2 : ℝ) < 2) Subset.rfl Subset.rfl hterminal offset hcompat
      C (fun i => qPhysical i / (O i).scale) (fun i => (N i).scale) hq
      (fun i => (N i).scale_pos) hscaleN hderiv hphi hpinch
  have hc : ∀ A : Set (neckBuffer (δ 0)), IsCompact A → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-(3 / 2 : ℝ)) 0,
        metricDerivNormSupOn A p ((S 0 (rho i)).base.metric t)
          ((PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) t).restrictOpen
            (neckBuffer (δ 0))) (roundCylinderMetric.restrictOpen (neckBuffer (δ 0))) < η := by
    simpa only [hoffset, Nat.sub_zero] using hconv 0
  refine ⟨K,Phi,hPhi,G,S 0,rho,hrho,hmap,hS 0,hzero,hmetric,hslabs,hlast,hc,?_⟩
  apply eventually_exists_neck_time_difference_jets_of_spatial_convergence
    (hδ 0) (by norm_num : (-2 : ℝ) < -1) k (fun i => S 0 (rho i))
    (fun i => hS 0 (rho i)) Subset.rfl Subset.rfl
  intro A hA r eta heta
  obtain ⟨j,hj⟩ := hc A hA r eta heta
  refine ⟨j,fun i hi t ht => hj i hi t ⟨?_,ht.2⟩⟩
  linarith [ht.1]

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] terminal_regular_sigmaCompact

theorem exists_prospective_neck_convergence_of_growing_source_traces
    (H : ℕ → ObservedHistory.{u}) (last : ∀ i, Fin ((H i).eventCount + 1))
  (first : ∀ i, Fin ((H i).eventCount + 1)) (hle : ∀ i, first i ≤ last i)
  (s : ℕ → ℝ)
  (J : ∀ i, ((H i).stage (last i)).IncomingSlab ((H i).time (last i)) (s i))
  (L : ∀ i, (J i).TerminalLimitMetric)
  (hinit : ∀ i, (J i).flow.base.metric ((H i).time (last i)) = (H i).initialMetric (last i))
  {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
  (eps : ℕ → ℝ) (order : ℕ → ℕ)
  (O : ∀ i, NormalizedNeck (L i).metric (eps i) (order i))
  (heps : Tendsto eps atTop (𝓝 0)) (horder : Tendsto order atTop atTop)
  (hprecision0 : ∀ i, eps i ≤ δ)
  {k : ℕ} (hk : ∀ i, k ≤ order i)
  (N : ∀ i, NormalizedNeck (L i).metric δ k)
  (hN : ∀ i, N i = ((O i).monoDelta
    (hprecision0 i) hδ1).lowerOrder (hk i))
  (radius : ℕ → ℝ) (hradius : Tendsto radius atTop atTop)
  (hfit0 : ∀ i, δ⁻¹ + 1 ≤ radius i)
  (htrace : ∀ i x, x ∈ (O i).chart '' {z | -(radius i) ≤ z.val.2 ∧ z.val.2 ≤ radius i} →
    Nonempty (BackwardPointTrace (H i) (first i) (last i) (hle i) x.val))
  (hstart2 : ∀ i, (H i).time (first i) ≤ s i - 2 / (O i).scale)
  (C : ℝ≥0) (q : ℝ)
  (hscale : Tendsto (fun i => (O i).scale) atTop atTop)
  (hderivative : ∀ i (j : Fin (H i).eventCount), first i ≤ j.castSucc → j.succ ≤ last i →
    ∀ x : ((H i).stage j.castSucc).Carrier,
    ∀ t ∈ Ioo ((H i).time j.castSucc) ((H i).time j.succ),
      q < ((H i).event j).incoming.flow.scalar t x →
      |derivWithin (fun v => ((H i).event j).incoming.flow.scalar v x) (Iic t) t| ≤
        C * ((H i).event j).incoming.flow.scalar t x ^ 2)
  (hfinal : ∀ i x, ∀ t ∈ Ioo ((H i).time (last i)) (s i),
    q < (J i).flow.scalar t x →
    |derivWithin (fun v => (J i).flow.scalar v x) (Iic t) t| ≤ C * (J i).flow.scalar t x ^ 2)
  {phi : ℝ → ℝ} (hphi : Perelman.AdmissiblePinchingFunction phi)
  (hpinching : ∀ i (j : Fin (H i).eventCount), first i ≤ j.castSucc → j.succ ≤ last i →
    Perelman.PhiAlmostNonnegative ((H i).event j).incoming.flow
      (Ico ((H i).time j.castSucc) ((H i).time j.succ)) phi)
  (hpinchFinal : ∀ i, Perelman.PhiAlmostNonnegative (J i).flow
    (Ico ((H i).time (last i)) (s i)) phi) :
    ∃ (K : ∀ i, Set (J i).terminalRegularOpen)
      (Phi : ∀ i, neckBuffer δ → (H i).backwardSurvivorIncomingFootprint
        (first i) (last i) (hle i) (J i) (K i))
      (hPhi : ∀ i, IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ (Phi i))
      (G : ∀ i, ℝ → SmoothRiemannianMetric ThreeModel
        ((H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i)))
      (S : ℕ → SolutionOn (I := NeckCylinderModel) (M := neckBuffer δ)
        (RealTimeInterval.closed (-2) 0 (by norm_num)))
      (rho : ℕ → ℕ),
      StrictMono rho ∧
      (∀ i, (H i).backwardSurvivorIncomingFootprintMap
        (first i) (last i) (hle i) (J i) (K i) ∘ Phi i = (N i).chart) ∧
      (∀ i, IsSolutionOn (S i)) ∧
      (∀ i, (S i).base.metric 0 = (N i).normalizedMetric) ∧
      (∀ i t, (S i).base.metric t = localPullMetric
        (scaleMetric (N i).scale (N i).scale_pos (G i (s i + t / (N i).scale)))
        (Phi i) (hPhi i)) ∧
      (∀ i (j : Fin (H i).eventCount) (hf : first i ≤ j.castSucc) (hl : j.succ ≤ last i),
        ∀ t ∈ Icc ((H i).time j.castSucc) ((H i).time j.succ),
          G i t = (((H i).backwardSurvivorSlabMetric (first i) (last i)
            (hle i) j hf hl t).restrictOpen
            ((H i).backwardSurvivorIncomingDomain (first i) (last i) (hle i) (J i))).restrictOpen
              ((H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i))) ∧
      (∀ i t, t ∈ Icc ((H i).time (last i)) (s i) →
        G i t = ((H i).backwardSurvivorIncomingMetric
          (first i) (last i) (hle i) (J i) (L i) t).restrictOpen
          ((H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i))) ∧
      (∀ A : Set (neckBuffer δ), IsCompact A → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
        ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-(3 / 2 : ℝ)) 0,
          metricDerivNormSupOn A p ((S (rho i)).base.metric t)
            ((PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) t).restrictOpen
              (neckBuffer δ)) (roundCylinderMetric.restrictOpen (neckBuffer δ)) < η) ∧
      ∀ᶠ i in atTop,
        ∃ Z : (b : ℕ) → Icc (-1 : ℝ) 0 →
          Tensor0SField (I := NeckCylinderModel) (M := neckBuffer δ) ∞ 2,
          (∀ b v x, Z b v x = iteratedDerivWithin b (fun t =>
            metricTensorField ((S (rho i)).base.metric t) x -
              metricTensorField ((shrinkingCylinderMetric
                ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen
                  (neckBuffer δ)) x) (Icc (-1 : ℝ) 0) v.1) ∧
          ∃ η : ℝ, η < δ ∧ ∀ r q : ℕ, r + 2 * q ≤ k →
            ∀ v : Icc (-1 : ℝ) 0, ∀ x ∈ neckClosedTest δ,
              let g := (shrinkingCylinderMetric
                ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (neckBuffer δ)
              Real.sqrt (normSq0S g x (r + 2)
                (cylinderTensorCovDeriv g (Z q v) r x)) ≤ η := by
  let d : ℕ → ℝ := fun n => Nat.casesOn n δ (fun m => δ / ((m : ℝ) + 2))
  have hd : ∀ n, 0 < d n := by
    intro n
    cases n with
    | zero => exact hδ
    | succ n => dsimp [d]; positivity
  have hd1 : ∀ n, d n < 1 := by
    intro n
    cases n with
    | zero => exact hδ1
    | succ n =>
      dsimp [d]
      apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 2)).2
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hdlim : Tendsto d atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ))
    apply (hh.const_div_atTop δ).congr'
    apply Eventually.of_forall
    intro n
    cases n with
    | zero => simp [d]
    | succ n => dsimp [d]; congr 1; push_cast; ring
  have htail (n : ℕ) : ∃ m : ℕ, ∀ j, m ≤ j → eps j ≤ d n ∧ (d n)⁻¹ + 1 ≤ radius j := by
    have hp : ∀ᶠ j in atTop, eps j ≤ d n :=
      (heps.eventually (Iio_mem_nhds (hd n))).mono fun j hj => hj.le
    have hr : ∀ᶠ j in atTop, (d n)⁻¹ + 1 ≤ radius j :=
      hradius.eventually (eventually_ge_atTop _)
    exact eventually_atTop.1 (hp.and hr)
  choose tail htail using htail
  let offset : ℕ → ℕ := fun n => Nat.casesOn n 0 (fun m => tail (m+1))
  have hoffset : offset 0 = 0 := rfl
  have hprecision : ∀ n j, eps (j + offset n) ≤ d n := by
    intro n j
    cases n with
    | zero => simpa [offset, d] using hprecision0 j
    | succ n => exact (htail (n+1) (j + offset (n+1)) (by dsimp [offset]; omega)).1
  have hfit : ∀ n j, (d n)⁻¹ + 1 ≤ radius (j + offset n) := by
    intro n j
    cases n with
    | zero => simpa [offset, d] using hfit0 j
    | succ n => exact (htail (n+1) (j + offset (n+1)) (by dsimp [offset]; omega)).2
  let K : ∀ n j, Set (J (j + offset n)).terminalRegularOpen :=
    fun n j => (O (j + offset n)).chart ''
      {z | -(radius (j + offset n)) ≤ z.val.2 ∧ z.val.2 ≤ radius (j + offset n)}
  have hinside : ∀ n j, range ((O (j + offset n)).monoDelta (hprecision n j) (hd1 n)).chart ⊆
      interior (K n j) := by
    intro n j x hx
    obtain ⟨z, rfl⟩ := hx
    dsimp [K]
    rw [(O (j + offset n)).interior_image_closedSlab]
    refine ⟨TopologicalSpace.Opens.inclusion
      (neckBuffer_le_of_le (O (j + offset n)).delta_pos (hprecision n j)) z, ?_, rfl⟩
    constructor <;> dsimp <;> linarith [z.property.1, z.property.2, hfit n j]
  have hqevent : ∀ᶠ i in atTop, q / (O i).scale ≤ 1 := by
    filter_upwards [hscale.eventually (eventually_gt_atTop q)] with i hi
    exact (div_le_iff₀ (O i).scale_pos).2 (by linarith)
  exact exists_subsequence_prospective_historical_neck_recognition H last first hle s J L hinit
    d hd hd1 hdlim eps order O heps horder offset hoffset hprecision hk N hN K
    (fun n j => htrace (j + offset n)) hinside hstart2 C (fun _ => q) hqevent hscale
    hderivative hfinal hphi hpinching hpinchFinal

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ProspectiveNeckConvergence.lean ======
