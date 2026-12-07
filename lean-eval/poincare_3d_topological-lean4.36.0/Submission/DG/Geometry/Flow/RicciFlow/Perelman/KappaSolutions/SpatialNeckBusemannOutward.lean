-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckSideDistance.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckBusemannInward.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckBusemannOutward.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckOutwardAngle
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckBandBounds
import Mathlib.Topology.MetricSpace.Bounded
import Submission.DG.Geometry.Comparison.Busemann.Ray.CalibratedCoray

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckSideDistance.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff _root_.Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance sideDistanceC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun q : N => TangentSpace I q)]
  [IsContinuousRiemannianBundle E (fun q : N => TangentSpace I q)]
  [IsRiemannianManifold I N]

namespace SpatialNeckSideData

variable {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
  {p : N} {epsilon : ℝ} {W : SpatialNeckWitness h yStar p epsilon}
  (D : SpatialNeckSideData W)

theorem exists_slice_distance_add (hEnorm : IsMetricNorm (I := I) h)
    (s : ℝ) (hs : |s| < epsilon⁻¹ + 1)
    {x y : N} (hx : x ∈ D.lower s) (hy : y ∈ D.upper s) :
    ∃ z ∈ W.embedding '' {q : spatialNeckBuffer epsilon | q.val.2 = s},
      dist x z + dist z y = dist x y := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [W.dimension_three]; norm_num⟩
  have hdist (a b : N) : riemannianEDistOf (I := I) h a b = edist a b :=
    (riemannianEDistOf_eq_riemannianEDist h hEnorm a b).trans
      (IsRiemannianManifold.out (I := I) a b).symm
  have hfin : riemannianEDistOf (I := I) h x y ≠ ⊤ := by
    rw [hdist]
    exact edist_ne_top x y
  obtain ⟨γ, hγ, hγ0, hγ1, hlength⟩ :=
    completeMetric_exists_minimizing_curve h W.complete x y hfin
  have hleft : γ 0 ∈ D.lower s := by rw [hγ0]; exact hx
  have hright : γ 1 ∈ D.upper s := by rw [hγ1]; exact hy
  obtain ⟨u, hu, hslice⟩ := D.continuous_curve_crosses_slice s hs zero_le_one
    hγ.continuousOn hleft hright
  have hl := edistOf_le_metricPathELength h hu.1
    (hγ.mono (Icc_subset_Icc le_rfl hu.2))
  have hr := edistOf_le_metricPathELength h hu.2
    (hγ.mono (Icc_subset_Icc hu.1 le_rfl))
  have hadd : metricPathELength (I := I) h γ 0 u +
      metricPathELength (I := I) h γ u 1 = metricPathELength (I := I) h γ 0 1 := by
    let _ : RiemannianBundle (fun q : N => TangentSpace I q) := ⟨h.toRiemannianMetric⟩
    exact Manifold.pathELength_add hu.1 hu.2
  have hsum := (add_le_add hl hr).trans_eq (hadd.trans hlength)
  rw [hγ0, hγ1, hdist, hdist, hdist] at hsum
  have hreal := ENNReal.toReal_mono (edist_ne_top x y) hsum
  rw [ENNReal.toReal_add (edist_ne_top x (γ u)) (edist_ne_top (γ u) y),
    ← dist_edist, ← dist_edist, ← dist_edist] at hreal
  exact ⟨γ u, hslice, le_antisymm hreal (dist_triangle x (γ u) y)⟩

theorem inward_center_distance_lower (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    {q : N} (hq : q ∈ D.lower (-(5 * Real.pi)))
    (z : spatialNeckBuffer epsilon) (hz : z.val.2 = 0) :
    11 / 12 * spatialNeckScale h p * (5 * Real.pi) ≤ dist q (W.embedding z) := by
  have hgap := spatialNeckControlEpsilon_inverse_gap W.epsilon_pos hsmall
  have hslice : |-(5 * Real.pi)| < epsilon⁻¹ + 1 := by
    rw [abs_neg, abs_of_pos (by positivity : 0 < 5 * Real.pi)]
    linarith [Real.pi_pos]
  have hzupper : W.embedding z ∈ D.upper (-(5 * Real.pi)) := by
    apply D.positive _ hslice z
    rw [hz]
    linarith [Real.pi_pos]
  obtain ⟨w, ⟨v, hv, rfl⟩, hadd⟩ := D.exists_slice_distance_add hEnorm
    (-(5 * Real.pi)) hslice hq hzupper
  have hvband : |v.val.2| ≤ 5 * Real.pi := by
    rw [hv, abs_neg, abs_of_pos (by positivity : 0 < 5 * Real.pi)]
  have hzband : |z.val.2| ≤ 5 * Real.pi := by
    rw [hz, abs_zero]
    positivity
  have hedist := W.band_axial_edist_lower hsmall v z hvband hzband
  rw [hz, hv, sub_neg_eq_add, zero_add,
    abs_of_pos (by positivity : 0 < 5 * Real.pi),
    riemannianEDistOf_eq_riemannianEDist h hEnorm,
    ← IsRiemannianManifold.out (I := I), edist_dist] at hedist
  have hlower := (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hedist
  linarith [dist_nonneg (x := q) (y := W.embedding v)]

end SpatialNeckSideData

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckSideDistance.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckBusemannInward.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Topology
open scoped Manifold ContDiff _root_.Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

namespace SpatialNeckSideData

variable {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
  {p : N} {epsilon : ℝ} {W : SpatialNeckWitness h yStar p epsilon}
  (D : SpatialNeckSideData W)

theorem ray_eventually_upper {c : ℝ≥0 → N} (hc : Isometry c)
    (s : ℝ) (hs : |s| < epsilon⁻¹ + 1) :
    ∀ᶠ t in atTop, c t ∈ D.upper s := by
  have hrad (t : ℝ≥0) : dist (c t) (c 0) = (t : ℝ) := by
    rw [hc.dist_eq]
    change |(t : ℝ) - 0| = (t : ℝ)
    rw [sub_zero, abs_of_nonneg t.coe_nonneg]
  have hescape : Tendsto c atTop (cocompact N) := by
    apply tendsto_cocompact_of_tendsto_dist_comp_atTop (c 0)
    simpa only [hrad, id_eq] using
      (NNReal.tendsto_coe_atTop.mpr (tendsto_id : Tendsto (fun t : ℝ≥0 => t) atTop atTop))
  have hcompact : IsCompact (closure (D.lower s)) := (D.slice_spec s hs).2.2.2.2.2.2.1
  filter_upwards [hescape.eventually hcompact.compl_mem_cocompact] with t ht
  simpa only [D.closure_lower_eq_compl_upper s hs, mem_compl_iff, not_not] using ht

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section CompatibleMetric

variable [I.Boundaryless]
  [RiemannianBundle (fun q : N => TangentSpace I q)]
  [IsContinuousRiemannianBundle E (fun q : N => TangentSpace I q)]
  [IsRiemannianManifold I N]

private local instance inwardBusemannC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

omit [I.Boundaryless] in
private theorem central_dist_upper (W : SpatialNeckWitness h yStar p epsilon)
    (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (z : spatialNeckBuffer epsilon) (hz : z.val.2 = 0) :
    dist p (W.embedding z) ≤ 13 / 12 * spatialNeckScale h p * Real.pi := by
  let x := spatialNeckCentralPoint epsilon W.epsilon_pos yStar
  have hxcore : x ∈ spatialNeckClosedCore epsilon :=
    spatialNeckCentralDomain_subset_core epsilon W.epsilon_pos rfl
  have hzcore : z ∈ spatialNeckClosedCore epsilon :=
    spatialNeckCentralDomain_subset_core epsilon W.epsilon_pos hz
  have hedist := W.slice_edist_upper hsmall x z hxcore hzcore hz
  change riemannianEDistOf (I := I) h
    (W.embedding (spatialNeckCentralPoint epsilon W.epsilon_pos yStar)) (W.embedding z) ≤ _ at hedist
  rw [W.marked, riemannianEDistOf_eq_riemannianEDist h hEnorm,
    ← IsRiemannianManifold.out (I := I)] at hedist
  have hscale := spatialNeckScale_pos h p W.scalar_pos
  exact (edist_le_ofReal (by positivity : 0 ≤ 13 / 12 * spatialNeckScale h p * Real.pi)).mp hedist

theorem busemann_inward_le (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    {c : ℝ≥0 → N} (hc : Isometry c) {q : N}
    (hq : q ∈ D.lower (-(5 * Real.pi))) :
    busemann c q ≤ busemann c p - 7 / 2 * Real.pi * spatialNeckScale h p := by
  have hgap := spatialNeckControlEpsilon_inverse_gap W.epsilon_pos hsmall
  have hzero : |(0 : ℝ)| < epsilon⁻¹ + 1 := by
    rw [abs_zero]
    linarith [Real.pi_pos]
  have hneg : |-(5 * Real.pi)| < epsilon⁻¹ + 1 := by
    rw [abs_neg, abs_of_pos (by positivity : 0 < 5 * Real.pi)]
    linarith [Real.pi_pos]
  have hqzero : q ∈ D.lower 0 :=
    (D.ordered_band (-(5 * Real.pi)) 0 hneg hzero (by linarith [Real.pi_pos])).1
      (subset_closure hq)
  have hevent : ∀ᶠ t in atTop,
      busemannApprox c t q - busemannApprox c t p ≤
        -(7 / 2 * Real.pi * spatialNeckScale h p) := by
    filter_upwards [D.ray_eventually_upper hc 0 hzero] with t ht
    obtain ⟨z, ⟨w, hw, rfl⟩, hadd⟩ := D.exists_slice_distance_add hEnorm 0 hzero hqzero ht
    have hlower := D.inward_center_distance_lower hEnorm hsmall hq w hw
    have hupper := central_dist_upper W hEnorm hsmall w hw
    have htriangle := dist_triangle p (W.embedding w) (c t)
    dsimp only [busemannApprox]
    nlinarith
  have hlimit := le_of_tendsto ((tendsto_busemannApprox hc q).sub
    (tendsto_busemannApprox hc p)) hevent
  linarith


theorem busemann_inward_lt (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    {c : ℝ≥0 → N} (hc : Isometry c) {q : N}
    (hq : q ∈ D.lower (-(5 * Real.pi))) : busemann c q < busemann c p := by
  have hbound := D.busemann_inward_le hEnorm hsmall hc hq
  have hscale := spatialNeckScale_pos h p W.scalar_pos
  have hpositive : 0 < 7 / 2 * Real.pi * spatialNeckScale h p := by positivity
  linarith

end CompatibleMetric

end SpatialNeckSideData

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckBusemannInward.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckBusemannOutward.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Topology
open scoped Manifold ContDiff _root_.Topology ENNReal NNReal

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

private local instance outwardBusemannC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

namespace SpatialNeckSideData

variable {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
  {p : N} {epsilon : ℝ} {W : SpatialNeckWitness h yStar p epsilon}
  (D : SpatialNeckSideData W)

theorem busemann_outward_ge (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature (I := I) h)
    {c : ℝ≥0 → N} (hc : Isometry c) {q : N}
    (hq : q ∈ D.upper (5 * Real.pi)) :
    busemann c p + dist p q / 4 ≤ busemann c q := by
  have hgap := spatialNeckControlEpsilon_inverse_gap W.epsilon_pos hsmall
  have hs : |5 * Real.pi| < epsilon⁻¹ + 1 := by
    rw [abs_of_pos (by positivity : 0 < 5 * Real.pi)]
    linarith [Real.pi_pos]
  have hevent : ∀ᶠ t in atTop,
      busemannApprox c t p - busemannApprox c t q ≤ -(dist p q / 4) := by
    filter_upwards [D.ray_eventually_upper hc (5 * Real.pi) hs,
      eventually_ge_atTop ((2 * dist p q + dist (c 0) p).toNNReal)] with t ht htime
    have htimeReal : 2 * dist p q + dist (c 0) p ≤ (t : ℝ) := by
      have hcast : (((2 * dist p q + dist (c 0) p).toNNReal : ℝ≥0) : ℝ) ≤ (t : ℝ) := by
        exact_mod_cast htime
      simpa only [Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * dist p q + dist (c 0) p)] using hcast
    have hrad : dist (c 0) (c t) = (t : ℝ) := by
      rw [hc.dist_eq]
      change |0 - (t : ℝ)| = (t : ℝ)
      rw [zero_sub, abs_neg, abs_of_nonneg t.coe_nonneg]
    have htriangle := dist_triangle (c 0) p (c t)
    rw [hrad] at htriangle
    have hlarge : 2 * dist p q ≤ dist p (c t) := by linarith
    have hloss := D.outward_distance_loss hEnorm hsmall hsec ht hq hlarge
    rw [dist_comm (c t) q] at hloss
    dsimp only [busemannApprox]
    linarith
  have hlimit := le_of_tendsto ((tendsto_busemannApprox hc p).sub
    (tendsto_busemannApprox hc q)) hevent
  linarith

theorem busemann_outward_lt (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature (I := I) h)
    {c : ℝ≥0 → N} (hc : Isometry c) {q : N}
    (hq : q ∈ D.upper (5 * Real.pi)) : busemann c p < busemann c q := by
  have hgap := spatialNeckControlEpsilon_inverse_gap W.epsilon_pos hsmall
  have hs : |5 * Real.pi| < epsilon⁻¹ + 1 := by
    rw [abs_of_pos (by positivity : 0 < 5 * Real.pi)]
    linarith [Real.pi_pos]
  have hp := D.marked_mem_lower (5 * Real.pi) hs (by positivity)
  have hdisjoint := (D.slice_spec (5 * Real.pi) hs).2.2.2.2.1
  have hpq : p ≠ q := by
    intro heq
    have hqlower : q ∈ D.lower (5 * Real.pi) :=
      (congrArg (fun z : N => z ∈ D.lower (5 * Real.pi)) heq).mp hp
    exact Set.disjoint_left.mp hdisjoint hqlower hq
  have hdist : 0 < dist p q := dist_pos.mpr hpq
  have hbound := D.busemann_outward_ge hEnorm hsmall hsec hc hq
  linarith

end SpatialNeckSideData

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckBusemannOutward.lean ======
