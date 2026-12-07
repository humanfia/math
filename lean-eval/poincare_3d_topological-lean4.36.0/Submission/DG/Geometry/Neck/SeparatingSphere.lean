-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Busemann/Ray/RemoteLevel.lean, DifferentialGeometry/Geometry/Neck/UnboundedComponent.lean, DifferentialGeometry/Geometry/Neck/SeparatingSphere.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Comparison.Soul.SoulConvexCore
import Submission.DG.Geometry.Curvature.Nonnegative
import Batteries.Tactic.OpenPrivate
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckOutwardAngle
import Submission.DG.Geometry.Comparison.Busemann.Ray.CalibratedCoray
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckCoreSize
import Submission.DG.Topology.Manifold.LocallyPathConnected
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialNeckWitnessConversion
import Submission.DG.Geometry.Comparison.Soul.SoulRetraction
import Submission.DG.Bundle.FiberBundleHausdorff

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Busemann/Ray/RemoteLevel.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem exists_radius_busemann_ray_gt (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Riemannian.IsMetricNorm g)
    (hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature g)
    (p : M) (A : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : M, R < dist p x →
      ∃ c : ℝ≥0 → M, Isometry c ∧ c 0 = p ∧ A < busemann c x := by
  obtain ⟨R, hR, hbound⟩ :=
    (isCompact_rayBusemannSublevel g hEnorm hsec p A).isBounded.subset_closedBall_lt 0 p
  refine ⟨R, hR, ?_⟩
  intro x hx
  have hnot : x ∉ rayBusemannSublevel p A := by
    intro hmem
    have hdist := hbound hmem
    rw [Metric.mem_closedBall, dist_comm] at hdist
    exact hx.not_ge hdist
  change ¬ (∀ c : ℝ≥0 → M, Isometry c → c 0 = p → busemann c x ≤ A) at hnot
  push Not at hnot
  exact hnot

end DifferentialGeometry.Geometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Busemann/Ray/RemoteLevel.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/UnboundedComponent.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Topology
open scoped Manifold ContDiff Topology NNReal

open private side_data_of_oriented
  from Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckOutwardAngle
open private spatialNeckLineHomeomorph spatialNeckLine_center spatialNeckLine_negative_iff
  spatialNeckLine_positive_iff
  from Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckTopology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [RiemannianBundle (fun q : N => TangentSpace I q)]
  [IsContinuousRiemannianBundle E (fun q : N => TangentSpace I q)]
  [IsRiemannianManifold I N]
  {X : Type*} [MetricSpace X]

namespace SpatialNeckSideData

variable {h : SmoothRiemannianMetric I N} {mark : SpatialNeckSphere}
  {x : N} {epsilon : ℝ} {W : SpatialNeckWitness h mark x epsilon}

theorem exists_separated_dist_gt_of_reference_ray
    (D : SpatialNeckSideData W) (hEnorm : IsMetricNorm h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature h)
    (e : N ≃ₜ X) (A : ℝ)
    (herror : ∀ q r : N, |dist q r - dist (e q) (e r)| ≤ A)
    (c : ℝ≥0 → X) (hc : Isometry c) (p : N)
    (hlevel : busemann c (e p) + 2 * A < busemann c (e x))
    (hp : p ∉ W.core) (R : ℝ) :
    ∃ z : N, R < dist (e p) (e z) ∧
      z ∉ connectedComponentIn W.centralSphereᶜ p := by
  have hgap := spatialNeckControlEpsilon_inverse_gap W.epsilon_pos hsmall
  have hzero : |(0 : ℝ)| < epsilon⁻¹ + 1 := by
    rw [abs_zero]
    linarith [Real.pi_pos]
  have hs : |5 * Real.pi| < epsilon⁻¹ + 1 := by
    rw [abs_of_pos (by positivity : 0 < 5 * Real.pi)]
    linarith [Real.pi_pos]
  have hrad (t : ℝ≥0) : dist (c t) (c 0) = (t : ℝ) := by
    rw [hc.dist_eq]
    change |(t : ℝ) - 0| = (t : ℝ)
    rw [sub_zero, abs_of_nonneg t.coe_nonneg]
  have hescape : Tendsto c atTop (cocompact X) := by
    apply tendsto_cocompact_of_tendsto_dist_comp_atTop (c 0)
    simpa only [hrad, id_eq] using
      (NNReal.tendsto_coe_atTop.mpr (tendsto_id : Tendsto (fun t : ℝ≥0 => t) atTop atTop))
  have hupper (s : ℝ) (hs : |s| < epsilon⁻¹ + 1) :
      ∀ᶠ t in atTop, e.symm (c t) ∈ D.upper s := by
    have hcompact : IsCompact (e '' closure (D.lower s)) :=
      ((D.slice_spec s hs).2.2.2.2.2.2.1).image e.continuous
    filter_upwards [hescape.eventually hcompact.compl_mem_cocompact] with t ht
    have hnot : e.symm (c t) ∉ closure (D.lower s) := by
      intro hh
      exact ht ⟨e.symm (c t), hh, e.apply_symm_apply _⟩
    simpa only [D.closure_lower_eq_compl_upper s hs, mem_compl_iff, not_not] using hnot
  have hnotS : p ∉ W.centralSphere := fun hpS => hp (W.centralSphere_subset_core hpS)
  have hcases : p ∈ D.lower 0 ∪ D.upper 0 := by
    rw [(D.slice_spec 0 hzero).2.2.2.2.2.1]
    exact hnotS
  have hplower : p ∈ D.lower 0 := by
    rcases hcases with hlower | houter
    · exact hlower
    have hnotlower : p ∉ closure (D.lower 0) := by
      rw [D.closure_lower_eq_compl_upper 0 hzero]
      exact fun hn => hn houter
    have hnotband : p ∉ closure (D.lower (5 * Real.pi)) := by
      rw [(D.ordered_band 0 (5 * Real.pi) hzero hs (by positivity)).2.1]
      rintro (hh | ⟨z, hz, heq⟩)
      · exact hnotlower hh
      · apply hp
        refine ⟨z, ?_, heq⟩
        change -epsilon⁻¹ ≤ z.val.2 ∧ z.val.2 ≤ epsilon⁻¹
        constructor <;> linarith [hz.1, hz.2, Real.pi_pos]
    have hpout : p ∈ D.upper (5 * Real.pi) := by
      simpa only [D.closure_lower_eq_compl_upper (5 * Real.pi) hs,
        mem_compl_iff, not_not] using hnotband
    have hevent : ∀ᶠ t in atTop,
        busemannApprox c t (e x) - busemannApprox c t (e p) ≤
          2 * A - dist x p / 4 := by
      filter_upwards [hupper (5 * Real.pi) hs,
        eventually_ge_atTop ((2 * dist x p + A + dist (e x) (c 0)).toNNReal)] with t ht htime
      have htimeReal : 2 * dist x p + A + dist (e x) (c 0) ≤ (t : ℝ) :=
        (Real.le_coe_toNNReal _).trans (by exact_mod_cast htime)
      have htri := dist_triangle (c t) (e x) (c 0)
      rw [hrad, dist_comm (c t) (e x)] at htri
      have hxerr := abs_le.mp (herror x (e.symm (c t)))
      have hperr := abs_le.mp (herror p (e.symm (c t)))
      simp only [e.apply_symm_apply] at hxerr hperr
      have hlarge : 2 * dist x p ≤ dist x (e.symm (c t)) := by
        linarith [hxerr.1]
      have hloss := D.outward_distance_loss hEnorm hsmall hsec ht hpout hlarge
      rw [dist_comm (e.symm (c t)) p] at hloss
      dsimp only [busemannApprox]
      linarith [hxerr.2, hperr.1]
    have hlimit := le_of_tendsto ((tendsto_busemannApprox hc (e x)).sub
      (tendsto_busemannApprox hc (e p))) hevent
    exfalso
    linarith [dist_nonneg (x := x) (y := p)]
  have hfar : ∀ᶠ t in atTop, R < dist (e p) (c t) := by
    filter_upwards [eventually_gt_atTop ((R + dist (e p) (c 0)).toNNReal)] with t ht
    have htimeReal : R + dist (e p) (c 0) < (t : ℝ) :=
      (Real.le_coe_toNNReal _).trans_lt (by exact_mod_cast ht)
    have htri := dist_triangle (c t) (e p) (c 0)
    rw [hrad, dist_comm (c t) (e p)] at htri
    linarith
  obtain ⟨t, ht, hdist⟩ := ((hupper 0 hzero).and hfar).exists
  refine ⟨e.symm (c t), by simpa only [e.apply_symm_apply] using hdist, ?_⟩
  intro hcomp
  obtain ⟨_hL, _hU, hLopen, hUopen, hdisj, hcover, _hLc, _hUc, _hLcl,
    _hLint, _hLfront, _hUfront⟩ := D.slice_spec 0 hzero
  change D.lower 0 ∪ D.upper 0 = W.centralSphereᶜ at hcover
  have hsub : connectedComponentIn W.centralSphereᶜ p ⊆ D.lower 0 :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union
      hLopen hUopen hdisj (by rw [hcover]; exact connectedComponentIn_subset _ _)
      ⟨p, mem_connectedComponentIn hnotS, hplower⟩
  exact Set.disjoint_left.mp hdisj (hsub hcomp) ht

end SpatialNeckSideData

namespace SpatialNeckWitness

theorem exists_separated_dist_gt_of_reference_ray [NoncompactSpace N] [ProperSpace X]
    {h : SmoothRiemannianMetric I N} {mark : SpatialNeckSphere}
    {x : N} {epsilon : ℝ} (W : SpatialNeckWitness h mark x epsilon)
    (hEnorm : IsMetricNorm h) (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature h)
    (e : N ≃ₜ X) (A : ℝ)
    (herror : ∀ q r : N, |dist q r - dist (e q) (e r)| ≤ A)
    (c : ℝ≥0 → X) (hc : Isometry c) (p : N)
    (hlevel : busemann c (e p) + 2 * A < busemann c (e x))
    (hfar : spatialNeckCoreRadiusConstant epsilon /
      Real.sqrt (DifferentialGeometry.Geometry.Curvature.metricScalarAt h x) + A < dist (e p) (e x))
    (ρ : C(N, N)) (hρ : ContinuousMap.Homotopic ρ (ContinuousMap.id N))
    (havoid : Disjoint (range ρ) W.centralSphere) (R : ℝ) :
    ∃ z : N, R < dist (e p) (e z) ∧
      z ∉ connectedComponentIn W.centralSphereᶜ p := by
  let _ : LocallyPathConnectedSpace N :=
    DifferentialGeometry.Topology.Manifold.locallyPathConnectedSpace_of_modelWithCorners I
  let _ : ConnectedSpace SpatialNeckSphere := Subtype.connectedSpace
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
      (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num : (0 : ℝ) ≤ 1))
  have hp : p ∉ W.core := by
    intro hp
    have hbound := W.core_dist_le hEnorm hsmall hp
    have herr := (abs_le.mp (herror x p)).1
    rw [dist_comm (e x) (e p)] at herr
    linarith
  let eta := spatialNeckLineHomeomorph epsilon W.epsilon_pos
  let phi : SpatialNeckCylinder → N := W.embedding ∘ eta
  have hphi : _root_.Topology.IsOpenEmbedding phi :=
    W.embedding_isOpenEmbedding.comp eta.isOpenEmbedding
  have hcenter : range (fun y => phi (y, 0)) = W.centralSphere := by
    rw [W.centralSphere_eq_range]
    congr 1
    funext y
    change W.embedding (eta (y, 0)) = W.centralMap y
    rw [spatialNeckLine_center]
    rfl
  have havoidPhi : Disjoint (range ρ) (range (fun y => phi (y, 0))) := by
    rwa [hcenter]
  obtain ⟨B, U, hB, hU, hBop, hUop, hBU, hcover, hBfr, hUfr,
    _hBcl, _hUcl, _hcomponents, hn, hpos⟩ :=
    bicollar_complement_components_of_homotopic_disjoint phi hphi ρ hρ havoidPhi
  rw [hcenter] at hcover hBfr hUfr
  have hnegative : ∀ z : spatialNeckBuffer epsilon, z.val.2 < 0 → W.embedding z ∈ B := by
    intro z hz
    have hsz : (eta (eta.symm z)).val.2 < 0 := by rw [eta.apply_symm_apply]; exact hz
    have ht : (eta.symm z).2 < 0 :=
      (spatialNeckLine_negative_iff epsilon W.epsilon_pos (eta.symm z)).mp hsz
    have hmem := hn (eta.symm z).1 (eta.symm z).2 ht
    change W.embedding (eta (eta.symm z)) ∈ B at hmem
    rwa [eta.apply_symm_apply] at hmem
  have hpositive : ∀ z : spatialNeckBuffer epsilon, 0 < z.val.2 → W.embedding z ∈ U := by
    intro z hz
    have hsz : 0 < (eta (eta.symm z)).val.2 := by rw [eta.apply_symm_apply]; exact hz
    have ht : 0 < (eta.symm z).2 :=
      (spatialNeckLine_positive_iff epsilon W.epsilon_pos (eta.symm z)).mp hsz
    have hmem := hpos (eta.symm z).1 (eta.symm z).2 ht
    change W.embedding (eta (eta.symm z)) ∈ U at hmem
    rwa [eta.apply_symm_apply] at hmem
  by_cases hBc : IsCompact (closure B)
  · obtain ⟨D⟩ := side_data_of_oriented W ρ hρ havoid B hB hBop hBc hBfr hnegative
    exact D.exists_separated_dist_gt_of_reference_ray
      hEnorm hsmall hsec e A herror c hc p hlevel hp R
  by_cases hUc : IsCompact (closure U)
  · have havoid' : Disjoint (range ρ) W.reflect.centralSphere := by
      simpa only [W.reflect_centralSphere] using havoid
    have hUfr' : frontier U = W.reflect.centralSphere := by
      simpa only [W.reflect_centralSphere] using hUfr
    have hnegative' : ∀ z : spatialNeckBuffer epsilon,
        z.val.2 < 0 → W.reflect.embedding z ∈ U := by
      intro z hz
      rw [W.reflect_embedding]
      apply hpositive
      rw [spatialNeckReflection_val]
      exact neg_pos.mpr hz
    obtain ⟨D⟩ := side_data_of_oriented W.reflect ρ hρ havoid' U hU hUop hUc hUfr' hnegative'
    have hp' : p ∉ W.reflect.core := by simpa only [W.reflect_core] using hp
    obtain ⟨z, hzfar, hzcomp⟩ := D.exists_separated_dist_gt_of_reference_ray
      hEnorm hsmall hsec e A herror c hc p hlevel hp' R
    exact ⟨z, hzfar, by simpa only [W.reflect_centralSphere] using hzcomp⟩
  have hfarIn (V : Set N) (hV : ¬ IsCompact (closure V)) :
      ∃ z ∈ V, R < dist (e p) (e z) := by
    by_contra! hbounded
    have hsub : V ⊆ e ⁻¹' Metric.closedBall (e p) R := by
      intro z hz
      rw [mem_preimage, Metric.mem_closedBall, dist_comm]
      exact hbounded z hz
    have hcompact : IsCompact (e ⁻¹' Metric.closedBall (e p) R) :=
      e.isCompact_preimage.mpr (isCompact_closedBall _ _)
    exact hV (hcompact.of_isClosed_subset isClosed_closure
      (closure_minimal hsub hcompact.isClosed))
  have hpavoid : p ∉ W.centralSphere := fun hpS => hp (W.centralSphere_subset_core hpS)
  have hpcases : p ∈ B ∪ U := by rw [hcover]; exact hpavoid
  rcases hpcases with hpB | hpU
  · obtain ⟨z, hzU, hzfar⟩ := hfarIn U hUc
    refine ⟨z, hzfar, ?_⟩
    intro hzcomp
    have hsub : connectedComponentIn W.centralSphereᶜ p ⊆ B :=
      isPreconnected_connectedComponentIn.subset_left_of_subset_union hBop hUop hBU
        (by rw [hcover]; exact connectedComponentIn_subset _ _)
        ⟨p, mem_connectedComponentIn hpavoid, hpB⟩
    exact Set.disjoint_left.mp hBU (hsub hzcomp) hzU
  · obtain ⟨z, hzB, hzfar⟩ := hfarIn B hBc
    refine ⟨z, hzfar, ?_⟩
    intro hzcomp
    have hsub : connectedComponentIn W.centralSphereᶜ p ⊆ U :=
      isPreconnected_connectedComponentIn.subset_left_of_subset_union hUop hBop hBU.symm
        (by rw [union_comm, hcover]; exact connectedComponentIn_subset _ _)
        ⟨p, mem_connectedComponentIn hpavoid, hpU⟩
    exact Set.disjoint_left.mp hBU hzB (hsub hzcomp)

end SpatialNeckWitness

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/UnboundedComponent.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/SeparatingSphere.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Topology
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem exists_far_spatialNeck_unbounded_separated_component_of_nonnegative
    : ∃ eta0 : ℝ, 0 < eta0 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
        [ConnectedSpace M] [NoncompactSpace M],
      ∀ (g0 : SmoothRiemannianMetric I3 M), RiemannianMetricComplete g0 →
      DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature g0 →
      ∀ (p : M) (A : ℝ), 0 ≤ A →
      ∃ D0 C0 : ℝ, 0 < D0 ∧ 0 < C0 ∧
      ∀ (g : SmoothRiemannianMetric I3 M), RiemannianMetricComplete g →
        DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature g →
        ∀ (eta : ℝ) (x : M) (nk : SpatialNeck g eta x), eta ≤ eta0 →
          (∀ q r : M, |metricDistance g q r - metricDistance g0 q r| ≤ A) →
          D0 < metricDistance g0 p x → C0 < metricScalarAt g x →
          ∀ R : ℝ, ∃ z : M, R < metricDistance g0 p z ∧
            z ∉ connectedComponentIn (nk.map '' (univ ×ˢ ({0} : Set ℝ)))ᶜ p := by
  let epsilon := spatialNeckControlEpsilon
  have hepsilon : 0 < epsilon := spatialNeckControlEpsilon_pos
  obtain ⟨eta0, heta0, hconvert⟩ := exists_spatialNeckWitness_of_spatialNeck hepsilon
  refine ⟨eta0, heta0, ?_⟩
  intro M _ _ _ _ _ _ _ g0 hcomplete0 hsec0 p A hA
  let _ : IsManifold I3 1 M := IsManifold.of_le (n := ∞) (by decide)
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I3 M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun z : M => TangentSpace I3 z) := ⟨g0.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle ThreeSpace (fun z : M => TangentSpace I3 z) :=
    ⟨⟨g0.inner, g0.contMDiff.continuous, by intro z v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I3 M
  let _ : CompleteSpace M := hcomplete0.complete
  have hEnorm0 : IsMetricNorm g0 := fun z v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm g0 z v
  let _ : MetricSpace M := riemMetricSpace (I := I3) (M := M)
  let _ : ProperSpace M := properSpace_riemMetric hcomplete0.complete g0 hEnorm0
  let _ : IsRiemannianManifold I3 M := ⟨fun z w => by
    rw [edist_dist, riemMetric_dist_eq (I := I3)]
    exact ENNReal.ofReal_toReal (Exponential.riemannianEDist_ne_top (I := I3) z w)⟩
  have hdist0 (z w : M) : dist z w = metricDistance g0 z w := by
    rw [riemMetric_dist_eq (I := I3), ← riemannianEDistOf_eq_riemannianEDist g0 hEnorm0]
    rfl
  obtain ⟨S, _hSne, hScompact, _hconv, _hboundary, ρ, hrange, hρ, _hfix⟩ :=
    exists_soul_homotopic_retraction g0 hEnorm0 hsec0
  obtain ⟨Rs, hRs, hSbound⟩ := hScompact.isBounded.subset_closedBall_lt 0 p
  obtain ⟨Rr, hRr, hrays⟩ := exists_radius_busemann_ray_gt g0 hEnorm0 hsec0 p (2 * A + 1)
  let K := spatialNeckCoreRadiusConstant epsilon
  have hK : 0 < K := spatialNeckCoreRadiusConstant_pos epsilon
  let X := ULift.{0} M
  let refMetric : MetricSpace X :=
    (Homeomorph.ulift : X ≃ₜ M).isEmbedding.comapMetricSpace ULift.down
  let _ : MetricSpace X := refMetric
  let _ : PseudoMetricSpace X := refMetric.toPseudoMetricSpace
  let _ : Dist X := refMetric.toPseudoMetricSpace.toDist
  let e : M ≃ₜ X := Homeomorph.ulift.symm
  have heiso : Isometry e := by
    apply Isometry.of_dist_eq
    intro q r
    rfl
  let _ : ProperSpace X := heiso.antilipschitzWith.properSpace e.continuous e.surjective
  have href (q r : M) : dist (e q) (e r) = metricDistance g0 q r := hdist0 q r
  refine ⟨Rs + Rr + A + K + 1, 1, by positivity, zero_lt_one, ?_⟩
  intro g hg hsec eta x nk heta herror hfar hQ R
  obtain ⟨W, hW⟩ := hconvert M g hg x eta heta nk
  have hsphere : W.centralSphere = nk.map '' (univ ×ˢ ({0} : Set ℝ)) := by
    rw [W.centralSphere_eq_range]
    have hcenter (y : SpatialNeckSphere) : W.centralMap y = nk.map (y, 0) := by
      unfold SpatialNeckWitness.centralMap
      rw [hW]
      exact congrArg nk.map (cylinderAxialScale_central (Real.sqrt 2) (by positivity) y)
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(y, 0), ⟨mem_univ _, rfl⟩, (hcenter y).symm⟩
    · rintro ⟨⟨y, t⟩, ⟨_, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      subst t
      exact ⟨y, hcenter y⟩
  have hfarRef : Rr < dist p x := by rw [hdist0]; linarith
  obtain ⟨c0, hc0, hcstart, hclevel⟩ := hrays x hfarRef
  let c : ℝ≥0 → X := e ∘ c0
  have hc : Isometry c := heiso.comp hc0
  have hbuse (q : M) : busemann c (e q) = busemann c0 q := by
    unfold busemann busemannApprox
    rfl
  have hlevel : busemann c (e p) + 2 * A < busemann c (e x) := by
    rw [hbuse, hbuse, ← hcstart, busemann_ray hc0 0]
    change (0 : ℝ) + 2 * A < busemann c0 x
    linarith
  have hSref (q : M) (hq : q ∈ S) : dist (e p) (e q) ≤ Rs := by
    have hh := hSbound hq
    simpa only [Metric.mem_closedBall, dist_comm, heiso.dist_eq] using hh
  let _ : RiemannianBundle (fun z : M => TangentSpace I3 z) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle ThreeSpace (fun z : M => TangentSpace I3 z) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro z v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I3 M
  have hEnorm : IsMetricNorm g := fun z v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm g z v
  let _ : MetricSpace M := riemMetricSpace (I := I3) (M := M)
  let _ : PseudoMetricSpace X := refMetric.toPseudoMetricSpace
  let _ : Dist X := refMetric.toPseudoMetricSpace.toDist
  let _ : IsRiemannianManifold I3 M := ⟨fun z w => by
    rw [edist_dist, riemMetric_dist_eq (I := I3)]
    exact ENNReal.ofReal_toReal (Exponential.riemannianEDist_ne_top (I := I3) z w)⟩
  have hdist (z w : M) : dist z w = metricDistance g z w := by
    rw [riemMetric_dist_eq (I := I3), ← riemannianEDistOf_eq_riemannianEDist g hEnorm]
    rfl
  have herr (q r : M) : |dist q r - dist (e q) (e r)| ≤ A := by
    rw [hdist, href]
    exact herror q r
  have hsqrt : 1 ≤ Real.sqrt (metricScalarAt g x) := Real.le_sqrt_of_sq_le (by linarith)
  have hkradius : K / Real.sqrt (metricScalarAt g x) ≤ K := div_le_self hK.le hsqrt
  have havoid : Disjoint (range ρ) W.centralSphere := by
    rw [hrange]
    apply Set.disjoint_left.mpr
    intro q hqS hqneck
    have hcore := W.core_dist_le hEnorm le_rfl (W.centralSphere_subset_core hqneck)
    have hnear : dist (e x) (e q) ≤ K + A := by
      have hh := (abs_le.mp (herr x q)).1
      linarith
    have htri := dist_triangle (e p) (e q) (e x)
    rw [dist_comm (e q) (e x), href p x] at htri
    linarith [hSref q hqS]
  have hfarCore : K / Real.sqrt (metricScalarAt g x) + A < dist (e p) (e x) := by
    rw [href]
    linarith
  obtain ⟨z, hzfar, hzcomp⟩ := W.exists_separated_dist_gt_of_reference_ray
    hEnorm le_rfl hsec e A herr c hc p hlevel hfarCore ρ hρ havoid R
  refine ⟨z, ?_, ?_⟩
  · simpa only [href] using hzfar
  · simpa only [hsphere] using hzcomp

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/SeparatingSphere.lean ======
