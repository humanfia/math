-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornSectionOrder.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornCollarRadius.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornInteriorSpheres.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornInteriorMinimizers.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornIntrinsicRays.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CollarNoReturn.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornDeepMinimizers.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornRadialNeighborhood
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CylinderBallCapture
import Submission.DG.Geometry.Metric.Distance.Completion
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornAnnulusCompactness
import Submission.DG.Geometry.Metric.Distance.CompactMinimizer
import Mathlib.Analysis.SpecificLimits.Basic
import Submission.DG.Topology.MetricSpace.GeodesicCompactness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CollarMetricControl

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornSectionOrder.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Manifold Set
open DifferentialGeometry.Geometry.Curvature
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]

local instance : Fact (Module.finrank ℝ ThreeSpace = 2 + 1) := ⟨by simp [ThreeSpace]⟩
local instance : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
  (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
    (by simp [ThreeSpace] : 1 < Module.finrank ℝ ThreeSpace)) (0 : ThreeSpace)
    (by norm_num : (0 : ℝ) ≤ 1))

private theorem height_map (T : GlobalNeckTube W) (p : Sphere 2)
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) : T.height (T.map (p, q)) = q := by
  change (T.map.invFun (T.map (p, q))).2 = q
  rw [T.map.left_inv' (by rw [T.source_eq]; exact ⟨mem_univ _, hq⟩)]

private theorem isConnected_upper_side (T : GlobalNeckTube W)
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) : IsConnected {x : W | q ≤ T.height x} := by
  have himage : T.map '' (univ ×ˢ Ico q 1) = {x : W | q ≤ T.height x} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change q ≤ T.height (T.map (y.1, y.2))
      rw [height_map T y.1 ⟨hq.1.trans_le hy.2.1, hy.2.2⟩]
      exact hy.2.1
    · intro hx
      refine ⟨T.map.symm x, ⟨mem_univ _, hx, (T.height_mem x).2⟩, ?_⟩
      exact T.map.right_inv' (by rw [T.target_eq]; trivial)
  rw [← himage]
  apply ((_root_.isConnected_univ : IsConnected (univ : Set (Sphere 2))).prod
    (isConnected_Ico hq.2)).image
  apply T.map.contMDiffOn_toFun.continuousOn.mono
  intro y hy
  rw [T.source_eq]
  exact ⟨hy.1, hq.1.trans_le hy.2.1, hy.2.2⟩

private theorem not_isCompact_upper_half (T : GlobalNeckTube W) :
    ¬ IsCompact {x : W | (1 / 2 : ℝ) ≤ T.height x} := by
  classical
  intro hcompact
  let p : Sphere 2 := Classical.choice inferInstance
  have hne : ({x : W | (1 / 2 : ℝ) ≤ T.height x} : Set W).Nonempty := by
    refine ⟨T.map (p, 1 / 2), ?_⟩
    change (1 / 2 : ℝ) ≤ T.height (T.map (p, 1 / 2))
    rw [height_map T p (by norm_num)]
  obtain ⟨x, _hx, hmax⟩ := hcompact.exists_isMaxOn hne T.continuous_height.continuousOn
  let q : ℝ := (T.height x + 1) / 2
  have hq : q ∈ Ioo (0 : ℝ) 1 := by
    have h := T.height_mem x
    dsimp [q]
    constructor <;> linarith [h.1, h.2]
  have hy : (1 / 2 : ℝ) ≤ T.height (T.map (p, q)) := by
    rw [height_map T p hq]
    have h := (T.height_mem x).1
    dsimp [q]
    linarith
  have hle : T.height (T.map (p, q)) ≤ T.height x := hmax hy
  rw [height_map T p hq] at hle
  have h := (T.height_mem x).2
  dsimp [q] at hle
  linarith

variable [IsManifold I3 ∞ W]

theorem GlobalNeckCrossSection.outer_side_of_center_in_subend
    (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g)
    {F : PartialDiffeomorph IC I3 Cylinder W ∞}
    (G : GlobalNeckCrossSection F H.subend H.axial.point H.axial.length)
    (i : ℕ) (hcenter : ∀ p : Sphere 2, F (p, 0) ∈ H.subend i) :
    ∀ x : W, x ∉ H.subend i → (1 / 2 : ℝ) < G.tube.height x := by
  let S : Set W := {x | H.cutHeight i ≤ H.tube.height x}
  have hS : IsConnected S := isConnected_upper_side H.tube (H.cut_height_mem i)
  have hne (x : W) (hx : x ∈ S) : G.tube.height x ≠ (1 / 2 : ℝ) := by
    intro heq
    obtain ⟨y, hy, hyx⟩ := (G.tube.mem_sectionSet_iff (by norm_num) x).mpr heq
    have hyq : y.2 = (1 / 2 : ℝ) := hy.2
    have hp : F (y.1, 0) = x := by
      rw [← G.center_eq, ← hyq]
      exact hyx
    have hbelow := hcenter y.1
    rw [hp, H.subend_eq i] at hbelow
    change H.tube.height x < H.cutHeight i at hbelow
    change H.cutHeight i ≤ H.tube.height x at hx
    exact (not_lt_of_ge hx) hbelow
  rcases hS.isPreconnected.mapsTo_Ioi_or_Iio G.tube.continuous_height.continuousOn hne with
    houter | hinner
  · intro x hx
    apply houter
    change H.cutHeight i ≤ H.tube.height x
    simpa only [H.subend_eq i, mem_ofPred_eq, not_lt] using hx
  · obtain ⟨j, hj⟩ := G.deep_side
    have hcompact : IsCompact {x : W | (1 / 2 : ℝ) ≤ G.tube.height x} := by
      apply (H.tube.isCompact_slab (H.cut_height_mem j).1 (H.cut_height_mem i).2).of_isClosed_subset
        (isClosed_le continuous_const G.tube.continuous_height)
      intro x hx
      have hxj : H.cutHeight j ≤ H.tube.height x := by
        apply le_of_not_gt
        intro hlt
        have hmem : x ∈ H.subend j := by rwa [H.subend_eq j]
        exact (not_lt_of_ge hx) (hj x hmem)
      have hxi : H.tube.height x < H.cutHeight i := by
        apply lt_of_not_ge
        intro hge
        have hnegative : G.tube.height x < (1 / 2 : ℝ) := hinner hge
        exact (not_lt_of_ge (show (1 / 2 : ℝ) ≤ G.tube.height x from hx)) hnegative
      refine ⟨H.tube.map.symm x, ⟨mem_univ _, hxj, hxi.le⟩, ?_⟩
      exact H.tube.map.right_inv' (by rw [H.tube.target_eq]; trivial)
    exact (not_isCompact_upper_half G.tube hcompact).elim

theorem finiteHorn_exists_inner_collar
    (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g) (x y : W)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ (w : W) (C : CylinderReference) (F : PartialDiffeomorph IC I3 Cylinder W ∞)
      (p : Sphere 2) (G : GlobalNeckCrossSection F H.subend H.axial.point H.axial.length),
      F (p, 0) = w ∧ univ ×ˢ Icc (-H.collarDepth) H.collarDepth ⊆ F.source ∧
      ∃ hQ : 0 < metricScalarAt g w,
        Nonempty (MetricComparisonOn (fun _ => C.metric 0)
          (fun _ => scaleMetric (metricScalarAt g w) hQ g) F
          (univ ×ˢ Icc (-H.collarDepth) H.collarDepth) {0}
          (⌈H.neckPrecision⁻¹⌉₊) H.neckPrecision) ∧
        (∀ q : Sphere 2, dist (F (q, 0) : UniformSpace.Completion W) H.endpoint < eta) ∧
        (1 / 2 : ℝ) < G.tube.height x ∧ (1 / 2 : ℝ) < G.tube.height y := by
  have hheight : 0 < min (H.tube.height x) (H.tube.height y) :=
    lt_min (H.tube.height_mem x).1 (H.tube.height_mem y).1
  obtain ⟨i, hi⟩ := ((tendsto_order.1 H.cut_height_zero).2 _ hheight).exists
  have hxi : x ∉ H.subend i := by
    rw [H.subend_eq i, mem_ofPred_eq, not_lt]
    exact (hi.trans_le (min_le_left _ _)).le
  have hyi : y ∉ H.subend i := by
    rw [H.subend_eq i, mem_ofPred_eq, not_lt]
    exact (hi.trans_le (min_le_right _ _)).le
  obtain ⟨delta, hdelta, hball⟩ := finiteHorn_ball_subset_subend g H i
  let e : ℝ := min eta delta
  have he : 0 < e := lt_min heta hdelta
  obtain ⟨D, hD, hshortcuts⟩ := exists_uniform_transverse_shortcuts (M := W)
  obtain ⟨j, hj⟩ := H.cylindrical_tail
  obtain ⟨k, hk⟩ := finiteHorn_subend_radial_small g H (half_pos he)
  obtain ⟨l, hl⟩ := H.curvature_diverges ((2 * D / e) ^ 2 + 1)
  have hmono : Antitone H.subend := antitone_nat_of_succ_le H.nested
  obtain ⟨w, hw⟩ := (H.connected_subend (max j (max k l))).nonempty
  have hwj := hmono (le_max_left j (max k l)) hw
  have hwk := hmono ((le_max_left k l).trans (le_max_right j (max k l))) hw
  have hwl := hmono ((le_max_right k l).trans (le_max_right j (max k l))) hw
  obtain ⟨C, F, p, hcenter, ⟨G⟩, hsource, hQ, ⟨cmp⟩⟩ := hj w hwj
  have hlarge := hl w hwl
  have hsqrt : 2 * D / e < Real.sqrt (metricScalarAt g w) := by
    have hsq := Real.sq_sqrt hQ.le
    have hnonneg : 0 ≤ 2 * D / e := by positivity
    nlinarith [Real.sqrt_nonneg (metricScalarAt g w)]
  have hshort : D / Real.sqrt (metricScalarAt g w) < e / 2 := by
    apply (div_lt_iff₀ (Real.sqrt_pos.mpr hQ)).mpr
    have hmul := (div_lt_iff₀ he).mp hsqrt
    nlinarith
  have hlevel : ∀ q : Sphere 2, (q, (0 : ℝ)) ∈
      (univ ×ˢ Icc (-H.collarDepth) H.collarDepth : Set Cylinder) := by
    intro q
    exact ⟨mem_univ _, by constructor <;> linarith [H.collar_depth_pos]⟩
  have hcentral (q : Sphere 2) :
      dist (F (q, 0) : UniformSpace.Completion W) H.endpoint < e := by
    obtain ⟨gamma, hstart, hend, hsmooth, _hmem, hlength⟩ :=
      hshortcuts C (fun _ => C.metric 0)
        (fun _ => scaleMetric (metricScalarAt g w) hQ g) F
        (univ ×ˢ Icc (-H.collarDepth) H.collarDepth) {0}
        (⌈H.neckPrecision⁻¹⌉₊) H.neckPrecision 0 cmp rfl H.neck_precision_pos.le
        (by linarith [H.neck_precision_small]) (by simp) hsource hlevel q p
    have hdist := (edistOf_le_metricPathELength (scaleMetric (metricScalarAt g w) hQ g)
      (by norm_num : (0 : ℝ) ≤ 1) hsmooth).trans hlength
    rw [hstart, hend, hcenter, edistOf_scale, H.edist_eq_ofReal_dist,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hdist
    have hreal := (ENNReal.ofReal_le_ofReal_iff hD.le).mp hdist
    have hnear : dist (F (q, 0)) w < e / 2 := by
      apply lt_of_le_of_lt _ hshort
      apply (le_div_iff₀ (Real.sqrt_pos.mpr hQ)).mpr
      nlinarith
    have hwnear := hk w hwk
    have htri := dist_triangle (F (q, 0) : UniformSpace.Completion W)
      (w : UniformSpace.Completion W) H.endpoint
    rw [UniformSpace.Completion.dist_eq] at htri
    linarith
  have hinside (q : Sphere 2) : F (q, 0) ∈ H.subend i :=
    hball _ ((hcentral q).trans_le (min_le_right _ _))
  refine ⟨w, C, F, p, G, hcenter, hsource, hQ, ⟨cmp⟩, ?_, ?_, ?_⟩
  · intro q
    exact (hcentral q).trans_le (min_le_left _ _)
  · exact G.outer_side_of_center_in_subend g H i hinside x hxi
  · exact G.outer_side_of_center_in_subend g H i hinside y hyi

theorem GlobalNeckCrossSection.endRay_meets_center
    (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g)
    {F : PartialDiffeomorph IC I3 Cylinder W ∞}
    (G : GlobalNeckCrossSection F H.subend H.axial.point H.axial.length)
    (a : EndRay H.endpoint) (houter : (1 / 2 : ℝ) < G.tube.height (a.point a.length)) :
    ∃ s ∈ Ioc (0 : ℝ) a.length, ∃ p : Sphere 2, F (p, 0) = a.point s := by
  obtain ⟨j, hj⟩ := G.deep_side
  obtain ⟨delta, hdelta, hball⟩ := finiteHorn_ball_subset_subend g H j
  let s₀ : ℝ := min delta a.length / 2
  have hs₀ : 0 < s₀ := half_pos (lt_min hdelta a.length_pos)
  have hslen : s₀ ≤ a.length := by
    have h := min_le_right delta a.length
    dsimp [s₀]
    linarith [a.length_pos]
  have hsdelta : s₀ < delta := by
    have h := min_le_left delta a.length
    dsimp [s₀]
    linarith
  have hstart : G.tube.height (a.point s₀) < (1 / 2 : ℝ) := by
    apply hj
    apply hball
    rw [a.radial s₀ ⟨hs₀, hslen⟩]
    exact hsdelta
  have hLip : LipschitzOnWith 1 a.point (Ioc (0 : ℝ) a.length) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    simpa only [a.minimizing s hs t ht, NNReal.coe_one, one_mul, Real.dist_eq] using
      (le_rfl : |s - t| ≤ |s - t|)
  have hcont : ContinuousOn (G.tube.height ∘ a.point) (Icc s₀ a.length) :=
    G.tube.continuous_height.comp_continuousOn
      (hLip.continuousOn.mono (fun s hs => ⟨hs₀.trans_le hs.1, hs.2⟩))
  obtain ⟨s, hs, hheight⟩ := intermediate_value_Icc hslen hcont ⟨hstart.le, houter.le⟩
  change G.tube.height (a.point s) = (1 / 2 : ℝ) at hheight
  obtain ⟨y, hy, hys⟩ := (G.tube.mem_sectionSet_iff (by norm_num) (a.point s)).mpr hheight
  have hyq : y.2 = (1 / 2 : ℝ) := hy.2
  refine ⟨s, ⟨hs₀.trans_le hs.1, hs.2⟩, y.1, ?_⟩
  rw [← G.center_eq, ← hyq]
  exact hys

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornSectionOrder.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornCollarRadius.lean ======
section


set_option autoImplicit false
noncomputable section
open Manifold Set
open DifferentialGeometry.Geometry.Curvature
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold I3 ∞ W]

private theorem radius_le_endpoint_dist_of_isCompact_closedBall
    (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g) (x : W) {R : ℝ}
    (hK : IsCompact (Metric.closedBall x R)) :
    R ≤ dist (x : UniformSpace.Completion W) H.endpoint := by
  by_contra hnot
  have hR : dist (x : UniformSpace.Completion W) H.endpoint < R := lt_of_not_ge hnot
  have hgap : 0 < R - dist (x : UniformSpace.Completion W) H.endpoint := sub_pos.mpr hR
  have hclosed : IsClosed ((fun y : W => (y : UniformSpace.Completion W)) '' Metric.closedBall x R) :=
    (hK.image (UniformSpace.Completion.continuous_coe W)).isClosed
  have he : H.endpoint ∈ closure
      ((fun y : W => (y : UniformSpace.Completion W)) '' Metric.closedBall x R) := by
    apply Metric.mem_closure_iff.mpr
    intro eta heta
    obtain ⟨y, hy⟩ := (UniformSpace.Completion.denseRange_coe (α := W)).exists_dist_lt
      H.endpoint (lt_min heta hgap)
    have hygap : dist (y : UniformSpace.Completion W) H.endpoint <
        R - dist (x : UniformSpace.Completion W) H.endpoint := by
      rw [dist_comm]
      exact hy.trans_le (min_le_right _ _)
    have hyball : y ∈ Metric.closedBall x R := by
      change dist y x ≤ R
      have htri := dist_triangle (y : UniformSpace.Completion W) H.endpoint
        (x : UniformSpace.Completion W)
      rw [UniformSpace.Completion.dist_eq, dist_comm H.endpoint] at htri
      linarith
    exact ⟨(y : UniformSpace.Completion W), ⟨y, hyball, rfl⟩,
      hy.trans_le (min_le_left _ _)⟩
  rw [hclosed.closure_eq] at he
  obtain ⟨y, _hy, heq⟩ := he
  exact H.endpoint_missing y heq

theorem collar_endpoint_distance_lower_bound
    (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g)
    {Q : ℝ} (hQ : 0 < Q) (C : CylinderReference)
    (F : PartialDiffeomorph IC I3 Cylinder W ∞)
    {U : Set Cylinder} {times : Set ℝ} {order : ℕ} {eps R : ℝ}
    (cmp : MetricComparisonOn (fun _ => C.metric 0)
      (fun _ => scaleMetric Q hQ g) F U times order eps)
    (heps : eps ≤ 1 / 2) (hzero : 0 ∈ times) (hR : 0 < R)
    (hsource : U ⊆ F.source) (hslab : univ ×ˢ Icc (-R) R ⊆ U)
    (p : Sphere 2) :
    R / 4 ≤ Real.sqrt Q * dist (F (p, 0) : UniformSpace.Completion W) H.endpoint := by
  have hsqrt : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hcompact := collar_isCompact_closedBall C (fun _ => scaleMetric Q hQ g) F
    cmp rfl heps hzero hR (r := R / 4) (by linarith) hsource hslab p
  have hset : Metric.closedBall (F (p, 0)) (R / 4 / Real.sqrt Q) =
      riemannianClosedBallOf (scaleMetric Q hQ g) (F (p, 0)) (R / 4) := by
    ext y
    change dist y (F (p, 0)) ≤ R / 4 / Real.sqrt Q ↔
      riemannianEDistOf (scaleMetric Q hQ g) (F (p, 0)) y ≤ ENNReal.ofReal (R / 4)
    rw [edistOf_scale, H.edist_eq_ofReal_dist,
      ← ENNReal.ofReal_mul hsqrt.le, ENNReal.ofReal_le_ofReal_iff (by positivity),
      le_div_iff₀ hsqrt, dist_comm y (F (p, 0)), mul_comm (dist (F (p, 0)) y)]
  have hactual : IsCompact (Metric.closedBall (F (p, 0)) (R / 4 / Real.sqrt Q)) := by
    rw [hset]
    exact hcompact
  have hdist := radius_le_endpoint_dist_of_isCompact_closedBall g H (F (p, 0)) hactual
  simpa only [mul_comm] using (div_le_iff₀ hsqrt).mp hdist

theorem finiteHorn_scalar_radius_lower_bound
    (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g) :
    ∃ i, ∀ x ∈ H.subend i,
      H.collarDepth ^ 2 / 16 ≤
        metricScalarAt g x * dist (x : UniformSpace.Completion W) H.endpoint ^ 2 := by
  obtain ⟨i, htail⟩ := H.cylindrical_tail
  refine ⟨i, ?_⟩
  intro x hx
  obtain ⟨C, F, p, hcenter, _hsection, hsource, hQ, ⟨cmp⟩⟩ := htail x hx
  have hbound := collar_endpoint_distance_lower_bound g H hQ C F cmp
    (by linarith [H.neck_precision_small]) (by simp) H.collar_depth_pos
    hsource (fun _ hy => hy) p
  rw [hcenter] at hbound
  have hnonneg : 0 ≤ Real.sqrt (metricScalarAt g x) *
      dist (x : UniformSpace.Completion W) H.endpoint + H.collarDepth / 4 := by
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
      (div_nonneg H.collar_depth_pos.le (by norm_num))
  have hsq : (H.collarDepth / 4) ^ 2 ≤
      (Real.sqrt (metricScalarAt g x) * dist (x : UniformSpace.Completion W) H.endpoint) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hbound) hnonneg]
  rw [mul_pow, Real.sq_sqrt hQ.le] at hsq
  nlinarith

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornCollarRadius.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornInteriorSpheres.lean ======
section


set_option autoImplicit false
noncomputable section
open Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold I3 ∞ W]

theorem finiteHorn_exists_sphere_point_near_endpoint (g : SmoothRiemannianMetric I3 W)
    (H : FiniteHorn g) (x : W) {rho : ℝ} (hrho : 0 ≤ rho)
    (hr : rho < dist (x : UniformSpace.Completion W) H.endpoint) :
    ∃ y : W, dist x y = rho ∧
      dist (y : UniformSpace.Completion W) H.endpoint <
        2 * (dist (x : UniformSpace.Completion W) H.endpoint - rho) := by
  exact Geometry.exists_sphere_point_near_completion_point g
    (fun x y => (edist_dist x y).trans (edist_eq_ofReal_dist g H x y).symm)
    H.endpoint x hrho hr

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornInteriorSpheres.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornInteriorMinimizers.lean ======
section


set_option autoImplicit false
noncomputable section
open Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold I3 ∞ W]

theorem finiteHorn_isCompact_subradial_closedBall (g : SmoothRiemannianMetric I3 W)
    (H : FiniteHorn g) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : W,
      dist (x : UniformSpace.Completion W) H.endpoint < d →
      ∀ R : ℝ, R < dist (x : UniformSpace.Completion W) H.endpoint →
        IsCompact (Metric.closedBall x R) := by
  obtain ⟨delta, hdelta, htail⟩ := finiteHorn_ball_subset_subend g H 0
  refine ⟨delta / 4, by positivity, ?_⟩
  intro x hx R hR
  have ha : 0 < dist (x : UniformSpace.Completion W) H.endpoint - R := sub_pos.mpr hR
  apply (finiteHorn_isCompact_radial_annulus g H 0 ha).of_isClosed_subset
    Metric.isClosed_closedBall
  intro y hy
  have hyx : dist y x ≤ R := hy
  have hxy : dist x y ≤ R := by simpa only [dist_comm] using hyx
  have hupper : dist (y : UniformSpace.Completion W) H.endpoint < delta := by
    have htri := dist_triangle (y : UniformSpace.Completion W)
      (x : UniformSpace.Completion W) H.endpoint
    rw [UniformSpace.Completion.dist_eq] at htri
    linarith
  refine ⟨subset_closure ⟨y, htail y hupper, rfl⟩, ?_⟩
  have htri := dist_triangle (x : UniformSpace.Completion W)
    (y : UniformSpace.Completion W) H.endpoint
  rw [UniformSpace.Completion.dist_eq] at htri
  linarith

variable [SigmaCompactSpace W]

theorem finiteHorn_exists_subradial_minimizer (g : SmoothRiemannianMetric I3 W)
    (H : FiniteHorn g) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : W,
      dist (x : UniformSpace.Completion W) H.endpoint < d →
      ∀ y : W, dist x y < dist (x : UniformSpace.Completion W) H.endpoint →
      ∃ R : ℝ, dist x y < R ∧ R < dist (x : UniformSpace.Completion W) H.endpoint ∧
        IsCompact (Metric.closedBall x R) ∧
        ∃ gamma : ℝ → W, gamma 0 = x ∧ gamma 1 = y ∧
          ContMDiff 𝓘(ℝ, ℝ) I3 ∞ gamma ∧
          (∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ Metric.closedBall x R) ∧
          metricPathELength g gamma 0 1 = ENNReal.ofReal (dist x y) ∧
          ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
            metricPathELength g gamma a b =
              ENNReal.ofReal (b - a) * ENNReal.ofReal (dist x y) := by
  obtain ⟨d, hd, hcpt⟩ := finiteHorn_isCompact_subradial_closedBall g H
  refine ⟨d, hd, ?_⟩
  intro x hx y hxy
  let R : ℝ := (dist x y + dist (x : UniformSpace.Completion W) H.endpoint) / 2
  have hxyR : dist x y < R := by dsimp [R]; linarith
  have hR : R < dist (x : UniformSpace.Completion W) H.endpoint := by dsimp [R]; linarith
  have hK := hcpt x hx R hR
  obtain ⟨gamma, hstart, hend, hsmooth, hmem, hlength, hsub, _, _⟩ :=
    Geometry.exists_smooth_geodesic_minimizer_of_isCompact_closedBall g
      (fun x y => (edist_dist x y).trans (edist_eq_ofReal_dist g H x y).symm) hK hxyR
  exact ⟨R, hxyR, hR, hK, gamma, hstart, hend, hsmooth, hmem, hlength, hsub⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornInteriorMinimizers.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornIntrinsicRays.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold I3 ∞ W]

theorem lipschitzOnWith_of_subinterval_lengths
    (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g)
    {gamma : ℝ → W} (hsmooth : ContMDiff 𝓘(ℝ, ℝ) I3 ∞ gamma)
    {rho : ℝ} (hrho : 0 ≤ rho) {L : ℝ≥0} (hL : rho ≤ L)
    (hsub : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      metricPathELength g gamma a b = ENNReal.ofReal (b - a) * ENNReal.ofReal rho) :
    LipschitzOnWith L gamma (Icc (0 : ℝ) 1) := by
  exact Geometry.lipschitzOnWith_of_subinterval_lengths g
    (fun x y => (edist_dist x y).trans (edist_eq_ofReal_dist g H x y).symm)
    (hsmooth.of_le (by decide)).contMDiffOn hrho hL hsub

variable [SigmaCompactSpace W]

private theorem finiteHorn_exists_completion_segment
    (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : W,
      dist (x : UniformSpace.Completion W) H.endpoint < d →
      ∃ f : Icc (0 : ℝ) 1 → UniformSpace.Completion W,
        f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = H.endpoint ∧
        (∀ s, f s ∈ closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend 0)) ∧
        ∀ s t, dist (f s) (f t) =
          dist (x : UniformSpace.Completion W) H.endpoint * dist s t := by
  classical
  let : IsManifold I3 1 W := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : T2Space (TangentBundle I3 W) := inferInstance
  obtain ⟨d, hd, hmin⟩ := finiteHorn_exists_subradial_minimizer g H
  obtain ⟨delta, hdelta, htail⟩ := finiteHorn_ball_subset_subend g H 0
  refine ⟨min d (delta / 4), lt_min hd (by positivity), ?_⟩
  intro x hx
  let r : ℝ := dist (x : UniformSpace.Completion W) H.endpoint
  have hr : 0 < r := dist_pos.mpr (H.endpoint_missing x)
  have hrd : r < d := hx.trans_le (min_le_left _ _)
  have hrdelta : r < delta / 4 := hx.trans_le (min_le_right _ _)
  let rho (n : ℕ) : ℝ := r * (n : ℝ) / ((n : ℝ) + 1)
  have hrho (n : ℕ) : 0 ≤ rho n := by positivity
  have hrhol (n : ℕ) : rho n < r := by
    have hden : 0 < (n : ℝ) + 1 := by positivity
    exact (div_lt_iff₀ hden).mpr (by nlinarith)
  have hrhot : Tendsto rho atTop (𝓝 r) := by
    simpa only [rho, mul_div_assoc, mul_one] using
      (tendsto_natCast_div_add_atTop (1 : ℝ)).const_mul r
  have hspheres (n : ℕ) : ∃ y : W, dist x y = rho n ∧
      dist (y : UniformSpace.Completion W) H.endpoint < 2 * (r - rho n) :=
    finiteHorn_exists_sphere_point_near_endpoint g H x (hrho n) (hrhol n)
  choose y hyDist hyEnd using hspheres
  have hcurves (n : ℕ) := hmin x hrd (y n) (by rw [hyDist n]; exact hrhol n)
  choose R hRl hRh hRc gamma hg0 hg1 hgSmooth hgMem hgLength hgSub using hcurves
  let L : ℝ≥0 := ⟨r, hr.le⟩
  have hLip (n : ℕ) : LipschitzOnWith L (gamma n) (Icc (0 : ℝ) 1) := by
    apply lipschitzOnWith_of_subinterval_lengths (L := L) g H
      (hgSmooth n) (hrho n) (hrhol n).le
    intro a ha b hb
    simpa only [hyDist n] using hgSub n a ha b hb
  let c (n : ℕ) (s : ℝ) : UniformSpace.Completion W := gamma n s
  let K : Set (UniformSpace.Completion W) :=
    closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend 0)
  have hK : IsCompact K := finiteHorn_isCompact_closure_subend g H 0
  have hc (n : ℕ) : ContinuousOn (c n) (Icc (0 : ℝ) 1) :=
    ((UniformSpace.Completion.continuous_coe W).comp (hgSmooth n).continuous).continuousOn
  have hcK (n : ℕ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : c n s ∈ K := by
    have hball : dist (gamma n s) x ≤ R n := hgMem n s hs
    have hnear : dist (gamma n s : UniformSpace.Completion W) H.endpoint < delta := by
      have htri := dist_triangle (gamma n s : UniformSpace.Completion W)
        (x : UniformSpace.Completion W) H.endpoint
      rw [UniformSpace.Completion.dist_eq] at htri
      change dist (gamma n s : UniformSpace.Completion W) H.endpoint ≤ dist (gamma n s) x + r at htri
      have hR : R n < r := hRh n
      linarith
    exact subset_closure ⟨gamma n s, htail _ hnear, rfl⟩
  have hcLip (n : ℕ) : LipschitzOnWith L (c n) (Icc (0 : ℝ) 1) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro a ha b hb
    simpa only [c, UniformSpace.Completion.dist_eq] using
      (lipschitzOnWith_iff_dist_le_mul.mp (hLip n)) a ha b hb
  have hc0 : Tendsto (fun n => c n 0) atTop (𝓝 (x : UniformSpace.Completion W)) := by
    simpa only [c, hg0] using (tendsto_const_nhds (x := (x : UniformSpace.Completion W)))
  have hyT : Tendsto (fun n => (y n : UniformSpace.Completion W)) atTop (𝓝 H.endpoint) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hgap : Tendsto (fun n => 2 * (r - rho n)) atTop (𝓝 (0 : ℝ)) := by
      simpa using ((tendsto_const_nhds (x := r)).sub hrhot).const_mul 2
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hyEnd n).le) hgap
  have hc1 : Tendsto (fun n => c n 1) atTop (𝓝 H.endpoint) := by
    simpa only [c, hg1] using hyT
  obtain ⟨f, _hf, hf0, hf1, hfK, hfDist⟩ :=
    Metric.exists_metric_segment_of_compact_lipschitz_curves hK
      (L := L) (p := (x : UniformSpace.Completion W)) (q := H.endpoint) rfl
      c hc hcK hcLip hc0 hc1
  exact ⟨f, hf0, hf1, hfK, hfDist⟩

omit [SigmaCompactSpace W] in
private theorem endRay_of_completion_segment
    (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g) (x : W)
    (f : Icc (0 : ℝ) 1 → UniformSpace.Completion W)
    (hf0 : f ⟨0, by norm_num⟩ = x) (hf1 : f ⟨1, by norm_num⟩ = H.endpoint)
    (hfK : ∀ s, f s ∈ closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend 0))
    (hfDist : ∀ s t, dist (f s) (f t) =
      dist (x : UniformSpace.Completion W) H.endpoint * dist s t) :
    ∃ a : EndRay H.endpoint, a.point a.length = x := by
  classical
  let r : ℝ := dist (x : UniformSpace.Completion W) H.endpoint
  have hr : 0 < r := dist_pos.mpr (H.endpoint_missing x)
  let tau (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) r) : Icc (0 : ℝ) 1 :=
    ⟨1 - s / r, by
      constructor
      · exact sub_nonneg.mpr ((div_le_one hr).mpr hs.2)
      · exact sub_le_self _ (div_nonneg hs.1.le hr.le)⟩
  have htau (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) r) :
      dist (f (tau s hs)) H.endpoint = s := by
    have h := hfDist (tau s hs) ⟨1, by norm_num⟩
    rw [hf1] at h
    change dist (f (tau s hs)) H.endpoint = r * |(1 - s / r) - 1| at h
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (div_nonneg hs.1.le hr.le)] at h
    simpa only [mul_div_cancel₀ _ hr.ne'] using h
  have hrealized (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) r) :
      ∃ z : W, (z : UniformSpace.Completion W) = f (tau s hs) := by
    apply finiteHorn_mem_range_of_mem_closure_subend g H 0 (hfK (tau s hs))
    intro heq
    have hd := htau s hs
    rw [heq, dist_self] at hd
    exact hs.1.ne' hd.symm
  let point (s : ℝ) : W := if hs : s ∈ Ioc (0 : ℝ) r then
      Classical.choose (hrealized s hs) else x
  have hpoint (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) r) :
      (point s : UniformSpace.Completion W) = f (tau s hs) := by
    dsimp only [point]
    rw [dite_eq_left hs]
    exact Classical.choose_spec (hrealized s hs)
  let a : EndRay H.endpoint := {
    length := r
    length_pos := hr
    point := point
    radial := by
      intro s hs
      rw [hpoint s hs]
      exact htau s hs
    minimizing := by
      intro s hs t ht
      calc
        dist (point s) (point t) =
            dist (point s : UniformSpace.Completion W) (point t : UniformSpace.Completion W) := by
              rw [UniformSpace.Completion.dist_eq]
        _ = dist (f (tau s hs)) (f (tau t ht)) := by rw [hpoint s hs, hpoint t ht]
        _ = r * |(1 - s / r) - (1 - t / r)| := hfDist _ _
        _ = |s - t| := by
          have heq : (1 - s / r) - (1 - t / r) = -(s - t) / r := by ring
          rw [heq, abs_div, abs_neg, abs_of_pos hr]
          exact mul_div_cancel₀ _ hr.ne'
  }
  refine ⟨a, ?_⟩
  have hrmem : r ∈ Ioc (0 : ℝ) r := ⟨hr, le_rfl⟩
  have htauEnd : tau r hrmem = ⟨0, by norm_num⟩ := by
    apply Subtype.ext
    simp [tau, hr.ne']
  have heq : (point r : UniformSpace.Completion W) = x := by
    rw [hpoint r hrmem, htauEnd, hf0]
  change point r = x
  exact (UniformSpace.Completion.coe_injective W) heq

theorem finiteHorn_exists_intrinsic_endRay_near_endpoint
    (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : W,
      dist (x : UniformSpace.Completion W) H.endpoint < d →
      ∃ a : EndRay H.endpoint, a.point a.length = x := by
  obtain ⟨d, hd, hsegment⟩ := finiteHorn_exists_completion_segment g H
  refine ⟨d, hd, ?_⟩
  intro x hx
  obtain ⟨f, hf0, hf1, hfK, hfDist⟩ := hsegment x hx
  exact endRay_of_completion_segment g H x f hf0 hf1 hfK hfDist

theorem finiteHorn_intrinsic_rays (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g) :
    ∃ i, ∀ x ∈ H.subend i, ∃ a : EndRay H.endpoint, a.point a.length = x := by
  obtain ⟨d, hd, hrays⟩ := finiteHorn_exists_intrinsic_endRay_near_endpoint g H
  obtain ⟨i, hi⟩ := finiteHorn_subend_radial_small g H hd
  exact ⟨i, fun x hx => hrays x (hi x hx)⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornIntrinsicRays.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CollarNoReturn.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem metricPathELength_add (g : SmoothRiemannianMetric I3 M)
    (gamma : ℝ → M) {a s b : ℝ} (has : a ≤ s) (hsb : s ≤ b) :
    metricPathELength g gamma a s + metricPathELength g gamma s b =
      metricPathELength g gamma a b := by
  let : RiemannianBundle (fun x : M => TangentSpace I3 x) := ⟨g.toRiemannianMetric⟩
  exact Manifold.pathELength_add has hsb


theorem collar_return_length_lower (C : CylinderReference)
    (g : ℝ → SmoothRiemannianMetric I3 M) (F : PartialDiffeomorph IC I3 Cylinder M ∞)
    {U : Set Cylinder} {times : Set ℝ} {order : ℕ} {eps : ℝ}
    {h : ℝ → SmoothRiemannianMetric IC Cylinder}
    (cmp : MetricComparisonOn h g F U times order eps) (hmetric : h 0 = C.metric 0)
    (heps : 0 ≤ eps) (heps1 : eps ≤ 1) (hzero : 0 ∈ times)
    (hsource : U ⊆ F.source) {gamma : ℝ → Cylinder}
    (hgamma : ContMDiffOn 𝓘(ℝ, ℝ) IC 1 gamma (Icc (0 : ℝ) 1))
    (hU : ∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ U)
    (hstart : (gamma 0).2 = 0) (hend : (gamma 1).2 = 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (2 * Real.sqrt (1 - eps) * |(gamma s).2|) ≤
      metricPathELength (g 0) ((F : Cylinder → M) ∘ gamma) 0 1 := by
  have hleft := collar_crossing_length_lower C g F cmp hmetric heps heps1 hzero hsource hs.1
    (hgamma.mono (Icc_subset_Icc le_rfl hs.2))
    (fun t ht => hU t ⟨ht.1, ht.2.trans hs.2⟩)
  have hright := collar_crossing_length_lower C g F cmp hmetric heps heps1 hzero hsource hs.2
    (hgamma.mono (Icc_subset_Icc hs.1 le_rfl))
    (fun t ht => hU t ⟨hs.1.trans ht.1, ht.2⟩)
  simp only [hstart, zero_sub, abs_neg] at hleft
  simp only [hend, sub_zero] at hright
  calc
    _ = ENNReal.ofReal (Real.sqrt (1 - eps) * |(gamma s).2|) +
        ENNReal.ofReal (Real.sqrt (1 - eps) * |(gamma s).2|) := by
      rw [← ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))]
      congr 1
      ring
    _ ≤ _ := add_le_add hleft hright
    _ = _ := metricPathELength_add (g 0) _ hs.1 hs.2

theorem exists_fixed_collar_shortening_constants :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (C : CylinderReference) (h : ℝ → SmoothRiemannianMetric IC Cylinder)
      (g : ℝ → SmoothRiemannianMetric I3 M)
      (F : PartialDiffeomorph IC I3 Cylinder M ∞)
      (U : Set Cylinder) (times : Set ℝ) (order : ℕ) (eps : ℝ),
      MetricComparisonOn h g F U times order eps → h 0 = C.metric 0 →
      0 ≤ eps → eps ≤ 1 / 2 → 0 ∈ times → U ⊆ F.source →
      (∀ y : Sphere 2, (y, 0) ∈ U) → ∀ (gamma : ℝ → Cylinder),
      ContMDiffOn 𝓘(ℝ, ℝ) IC 1 gamma (Icc (0 : ℝ) 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ U) →
      (gamma 0).2 = 0 → (gamma 1).2 = 0 →
      (∃ s ∈ Icc (0 : ℝ) 1, H₀ ≤ |(gamma s).2|) →
      ∃ shortcut : ℝ → M,
        shortcut 0 = F (gamma 0) ∧ shortcut 1 = F (gamma 1) ∧
        ContMDiffOn 𝓘(ℝ, ℝ) I3 1 shortcut (Icc (0 : ℝ) 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, shortcut s ∈ F '' (univ ×ˢ ({0} : Set ℝ))) ∧
        metricPathELength (g 0) shortcut 0 1 + ENNReal.ofReal (1 / 2 : ℝ) <
          metricPathELength (g 0) ((F : Cylinder → M) ∘ gamma) 0 1 := by
  obtain ⟨D, hD, hshortcuts⟩ := exists_uniform_transverse_shortcuts (M := M)
  refine ⟨D + 1, by linarith, ?_⟩
  intro C h g F U times order eps cmp hmetric heps hepsHalf hzero hsource hlevel
    gamma hgamma hU hstart hend hvisit
  obtain ⟨s, hs, hdepth⟩ := hvisit
  have heps1 : eps ≤ 1 := by linarith
  obtain ⟨shortcut, hx, hy, hC, hS, hlength⟩ :=
    hshortcuts C h g F U times order eps 0 cmp hmetric heps heps1 hzero hsource hlevel
      (gamma 0).1 (gamma 1).1
  have h₀ : ((gamma 0).1, (0 : ℝ)) = gamma 0 := Prod.ext rfl hstart.symm
  have h₁ : ((gamma 1).1, (0 : ℝ)) = gamma 1 := Prod.ext rfl hend.symm
  refine ⟨shortcut, h₀ ▸ hx, h₁ ▸ hy, hC, hS, ?_⟩
  have hc : (1 / 2 : ℝ) ≤ Real.sqrt (1 - eps) := by
    have hsq := Real.sq_sqrt (by linarith : 0 ≤ 1 - eps)
    nlinarith [Real.sqrt_nonneg (1 - eps)]
  have hcost : D + 1 ≤ 2 * Real.sqrt (1 - eps) * |(gamma s).2| := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (abs_nonneg (gamma s).2)]
  calc
    _ ≤ ENNReal.ofReal D + ENNReal.ofReal (1 / 2 : ℝ) := add_le_add hlength le_rfl
    _ = ENNReal.ofReal (D + 1 / 2) := (ENNReal.ofReal_add hD.le (by norm_num)).symm
    _ < ENNReal.ofReal (D + 1) := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    _ ≤ ENNReal.ofReal (2 * Real.sqrt (1 - eps) * |(gamma s).2|) :=
      ENNReal.ofReal_le_ofReal hcost
    _ ≤ _ := collar_return_length_lower C g F cmp hmetric heps heps1 hzero hsource hgamma hU hstart hend hs

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CollarNoReturn.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornDeepMinimizers.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Manifold Set
open DifferentialGeometry.Geometry.Curvature
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold I3 ∞ W]

omit [MetricSpace W] [ChartedSpace ThreeSpace W] [IsManifold I3 ∞ W] in
theorem exists_no_endpoint_shortcut_depth_uniform_in_manifold :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (W : Type u) [MetricSpace W] [ChartedSpace ThreeSpace W]
      [IsManifold I3 ∞ W], ∀ (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g),
      H₀ ≤ H.collarDepth → ∀ a b : EndRay H.endpoint,
        dist (a.point a.length) (b.point b.length) < a.length + b.length := by
  obtain ⟨D, hD, hshortcuts⟩ := exists_transverse_shortcuts_uniform_in_manifold.{u}
  refine ⟨4 * (D + 1), by positivity, ?_⟩
  intro W _ _ _ g H hdepth a b
  obtain ⟨w, C, F, p, G, _hcenter, hsource, hQ, ⟨cmp⟩, _hnear, haout, hbout⟩ :=
    finiteHorn_exists_inner_collar g H (a.point a.length) (b.point b.length)
      (eta := 1) (by norm_num)
  obtain ⟨s, hs, q, hq⟩ := G.endRay_meets_center g H a haout
  obtain ⟨t, ht, r, hr⟩ := G.endRay_meets_center g H b hbout
  have hlevel : ∀ z : Sphere 2, (z, (0 : ℝ)) ∈
      (univ ×ˢ Icc (-H.collarDepth) H.collarDepth : Set Cylinder) := by
    intro z
    exact ⟨mem_univ _, by constructor <;> linarith [H.collar_depth_pos]⟩
  obtain ⟨gamma, hstart, hend, hsmooth, _hmem, hlength⟩ :=
    hshortcuts W C (fun _ => C.metric 0)
      (fun _ => scaleMetric (metricScalarAt g w) hQ g) F
      (univ ×ˢ Icc (-H.collarDepth) H.collarDepth) {0}
      (⌈H.neckPrecision⁻¹⌉₊) H.neckPrecision 0 cmp rfl H.neck_precision_pos.le
      (by linarith [H.neck_precision_small]) (by simp) hsource hlevel q r
  have hdist := (edistOf_le_metricPathELength (scaleMetric (metricScalarAt g w) hQ g)
    (by norm_num : (0 : ℝ) ≤ 1) hsmooth).trans hlength
  rw [hstart, hend, edistOf_scale, H.edist_eq_ofReal_dist,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hdist
  have hreal := (ENNReal.ofReal_le_ofReal_iff hD.le).mp hdist
  have hsbound := collar_endpoint_distance_lower_bound g H hQ C F cmp
    (by linarith [H.neck_precision_small]) (by simp) H.collar_depth_pos
    hsource (fun _ hz => hz) q
  have htbound := collar_endpoint_distance_lower_bound g H hQ C F cmp
    (by linarith [H.neck_precision_small]) (by simp) H.collar_depth_pos
    hsource (fun _ hz => hz) r
  rw [hq, a.radial s hs] at hsbound
  rw [hr, b.radial t ht] at htbound
  have hsave : dist (F (q, 0)) (F (r, 0)) < s + t := by
    have hsqrt := Real.sqrt_pos.mpr hQ
    apply (mul_lt_mul_iff_right₀ hsqrt).mp
    nlinarith
  have hleft : dist (a.point a.length) (F (q, 0)) = a.length - s := by
    rw [hq, a.minimizing a.length ⟨a.length_pos, le_rfl⟩ s hs,
      abs_of_nonneg (sub_nonneg.mpr hs.2)]
  have hright : dist (F (r, 0)) (b.point b.length) = b.length - t := by
    rw [hr, b.minimizing t ht b.length ⟨b.length_pos, le_rfl⟩,
      abs_of_nonpos (sub_nonpos.mpr ht.2)]
    ring
  have htri₁ := dist_triangle (a.point a.length) (F (q, 0)) (b.point b.length)
  have htri₂ := dist_triangle (F (q, 0)) (F (r, 0)) (b.point b.length)
  rw [hleft] at htri₁
  rw [hright] at htri₂
  linarith

theorem exists_finiteHorn_no_endpoint_shortcut_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g),
      H₀ ≤ H.collarDepth → ∀ a b : EndRay H.endpoint,
        dist (a.point a.length) (b.point b.length) < a.length + b.length := by
  obtain ⟨H₀, hH₀, hsave⟩ := exists_no_endpoint_shortcut_depth_uniform_in_manifold
  exact ⟨H₀, hH₀, hsave W⟩

variable [SigmaCompactSpace W]

theorem exists_finiteHorn_deep_minimizer_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g),
      H₀ ≤ H.collarDepth → ∀ i : ℕ, ∃ j : ℕ, closure (H.subend j) ⊆ H.subend i ∧
        ∀ x ∈ H.subend j, ∀ y ∈ H.subend j,
        ∃ gamma : ℝ → W, gamma 0 = x ∧ gamma 1 = y ∧
          ContMDiff 𝓘(ℝ, ℝ) I3 ∞ gamma ∧
          (∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ H.subend i) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            dist (gamma s) (gamma t) = |s - t| * dist x y := by
  obtain ⟨H₀, hH₀, hsave⟩ := exists_finiteHorn_no_endpoint_shortcut_depth (W := W)
  refine ⟨H₀, hH₀, ?_⟩
  intro g H hdepth i
  let : IsManifold I3 1 W := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : T2Space (TangentBundle I3 W) := inferInstance
  obtain ⟨d, hd, hrays⟩ := finiteHorn_exists_intrinsic_endRay_near_endpoint g H
  obtain ⟨delta, hdelta, hball⟩ := finiteHorn_ball_subset_subend g H i
  obtain ⟨j, hj⟩ := finiteHorn_subend_radial_small g H (lt_min hd (by positivity : 0 < delta / 8))
  obtain ⟨k, hk⟩ := ((tendsto_order.1 H.cut_height_zero).2 _ (H.cut_height_mem i).1).exists
  have hkbuffer : closure (H.subend k) ⊆ H.subend i := by
    have hclosed : IsClosed {z : W | H.tube.height z ≤ H.cutHeight k} :=
      isClosed_le H.tube.continuous_height continuous_const
    have hsub : H.subend k ⊆ {z : W | H.tube.height z ≤ H.cutHeight k} := by
      intro z hz
      rw [H.subend_eq k] at hz
      change H.tube.height z < H.cutHeight k at hz
      exact hz.le
    intro z hz
    rw [H.subend_eq i]
    exact (closure_minimal hsub hclosed hz).trans_lt hk
  have hmono : Antitone H.subend := antitone_nat_of_succ_le H.nested
  refine ⟨max j k, (closure_mono (hmono (le_max_right j k))).trans hkbuffer, ?_⟩
  intro x hx y hy
  replace hx := hmono (le_max_left j k) hx
  replace hy := hmono (le_max_left j k) hy
  have hxd := (hj x hx).trans_le (min_le_left _ _)
  have hyd := (hj y hy).trans_le (min_le_left _ _)
  have hxdelta : dist (x : UniformSpace.Completion W) H.endpoint < delta / 8 :=
    (hj x hx).trans_le (min_le_right _ _)
  have hydelta : dist (y : UniformSpace.Completion W) H.endpoint < delta / 8 :=
    (hj y hy).trans_le (min_le_right _ _)
  obtain ⟨a, ha⟩ := hrays x hxd
  obtain ⟨b, hb⟩ := hrays y hyd
  have haRad := a.radial a.length ⟨a.length_pos, le_rfl⟩
  have hbRad := b.radial b.length ⟨b.length_pos, le_rfl⟩
  rw [ha] at haRad
  rw [hb] at hbRad
  have hstrict := hsave g H hdepth a b
  rw [ha, hb, ← haRad, ← hbRad] at hstrict
  let rx : ℝ := dist (x : UniformSpace.Completion W) H.endpoint
  let ry : ℝ := dist (y : UniformSpace.Completion W) H.endpoint
  change dist x y < rx + ry at hstrict
  let eta : ℝ := (rx + ry - dist x y) / 2
  have heta : 0 < eta := half_pos (sub_pos.mpr hstrict)
  let low : ℝ := (rx + ry - dist x y - eta) / 2
  have hlow : 0 < low := by dsimp [low, eta]; linarith
  let K : Set W := {z | (z : UniformSpace.Completion W) ∈
    closure ((fun w : W => (w : UniformSpace.Completion W)) '' H.subend i) ∧
    low ≤ dist (z : UniformSpace.Completion W) H.endpoint}
  have hK : IsCompact K := finiteHorn_isCompact_radial_annulus g H i hlow
  have hfinite : riemannianEDistOf g x y ≠ ⊤ := by
    rw [H.edist_eq_ofReal_dist]
    exact ENNReal.ofReal_ne_top
  have htrap : ∀ gamma : ℝ → W,
      ContMDiffOn 𝓘(ℝ, ℝ) I3 1 gamma (Icc (0 : ℝ) 1) → gamma 0 = x → gamma 1 = y →
      metricPathELength g gamma 0 1 ≤ riemannianEDistOf g x y + ENNReal.ofReal eta →
      ∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ K := by
    intro gamma hsmooth hstart hend hnear s hs
    have hleft := edistOf_le_metricPathELength g hs.1
      (hsmooth.mono (Icc_subset_Icc le_rfl hs.2))
    have hright := edistOf_le_metricPathELength g hs.2
      (hsmooth.mono (Icc_subset_Icc hs.1 le_rfl))
    rw [hstart, H.edist_eq_ofReal_dist] at hleft
    rw [hend, H.edist_eq_ofReal_dist] at hright
    have hsum := ((add_le_add hleft hright).trans_eq
      (metricPathELength_add g gamma hs.1 hs.2)).trans hnear
    rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg, H.edist_eq_ofReal_dist,
      ← ENNReal.ofReal_add dist_nonneg heta.le] at hsum
    have hlength : dist x (gamma s) + dist (gamma s) y ≤ dist x y + eta :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum
    have htriX := dist_triangle (x : UniformSpace.Completion W)
      (gamma s : UniformSpace.Completion W) H.endpoint
    have htriY := dist_triangle (y : UniformSpace.Completion W)
      (gamma s : UniformSpace.Completion W) H.endpoint
    have htriOut := dist_triangle (gamma s : UniformSpace.Completion W)
      (x : UniformSpace.Completion W) H.endpoint
    rw [UniformSpace.Completion.dist_eq] at htriX htriY htriOut
    rw [dist_comm y (gamma s)] at htriY
    rw [dist_comm (gamma s) x] at htriOut
    change rx ≤ dist x (gamma s) + dist (gamma s : UniformSpace.Completion W) H.endpoint at htriX
    change ry ≤ dist (gamma s) y + dist (gamma s : UniformSpace.Completion W) H.endpoint at htriY
    change dist (gamma s : UniformSpace.Completion W) H.endpoint ≤ dist x (gamma s) + rx at htriOut
    have hradlow : low ≤ dist (gamma s : UniformSpace.Completion W) H.endpoint := by
      dsimp [low]
      linarith
    have hradup : dist (gamma s : UniformSpace.Completion W) H.endpoint < delta := by
      change rx < delta / 8 at hxdelta
      change ry < delta / 8 at hydelta
      dsimp [eta] at hlength
      linarith [dist_nonneg (x := gamma s) (y := y)]
    exact ⟨subset_closure ⟨gamma s, hball _ hradup, rfl⟩, hradlow⟩
  obtain ⟨gamma, hstart, hend, hsmooth, _hmem, _hlength, hsub⟩ :=
    Geometry.exists_smooth_minimizer_with_subinterval_lengths g hK heta hfinite htrap
  let L : ℝ≥0 := ⟨dist x y, dist_nonneg⟩
  have hLip : LipschitzOnWith L gamma (Icc (0 : ℝ) 1) := by
    apply lipschitzOnWith_of_subinterval_lengths (L := L) g H
      hsmooth dist_nonneg le_rfl
    intro s hs t ht
    simpa only [H.edist_eq_ofReal_dist] using hsub s hs t ht
  have hfLip : LipschitzWith L (fun s : Icc (0 : ℝ) 1 => gamma s) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    exact (lipschitzOnWith_iff_dist_le_mul.mp hLip) s s.property t t.property
  have hmetric : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (gamma s) (gamma t) = |s - t| * dist x y := by
    have hfull : dist (gamma 0) (gamma 1) = L := by rw [hstart, hend]; rfl
    have heq := Metric.dist_eq_mul_of_lipschitz_interval
      (fun s : Icc (0 : ℝ) 1 => gamma s) hfLip hfull
    intro s hs t ht
    have h := heq ⟨s, hs⟩ ⟨t, ht⟩
    change dist (gamma s) (gamma t) = dist x y * |s - t| at h
    simpa only [mul_comm] using h
  refine ⟨gamma, hstart, hend, hsmooth, ?_, hmetric⟩
  intro s hs
  apply hball
  have hdist : dist (gamma s) x ≤ dist x y := by
    have h := hmetric s hs 0 (by norm_num)
    rw [hstart, sub_zero, abs_of_nonneg hs.1] at h
    rw [h]
    exact mul_le_of_le_one_left dist_nonneg hs.2
  have htri := dist_triangle (gamma s : UniformSpace.Completion W)
    (x : UniformSpace.Completion W) H.endpoint
  rw [UniformSpace.Completion.dist_eq] at htri
  change rx < delta / 8 at hxdelta
  change ry < delta / 8 at hydelta
  change dist (gamma s : UniformSpace.Completion W) H.endpoint ≤ dist (gamma s) x + rx at htri
  linarith


omit [SigmaCompactSpace W] in
theorem finiteHorn_deep_minimizers_of_endRay_dist_lt_sum
    (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g)
    (hsave : ∀ a b : EndRay H.endpoint,
      dist (a.point a.length) (b.point b.length) < a.length + b.length) :
    ∀ i : ℕ, ∃ j : ℕ, closure (H.subend j) ⊆ H.subend i ∧
        ∀ x ∈ H.subend j, ∀ y ∈ H.subend j,
        ∃ gamma : ℝ → W, gamma 0 = x ∧ gamma 1 = y ∧
          ContMDiff 𝓘(ℝ, ℝ) I3 ∞ gamma ∧
          (∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ H.subend i) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            dist (gamma s) (gamma t) = |s - t| * dist x y := by
  let : LocallyCompactSpace H.tube.map.source := H.tube.map.open_source.locallyCompactSpace
  have hsource : IsSigmaCompact H.tube.map.source :=
    isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have himage := hsource.image_of_continuousOn H.tube.map.contMDiffOn_toFun.continuousOn
  rw [H.tube.map.toPartialEquiv.image_source_eq_target, H.tube.target_eq] at himage
  let : SigmaCompactSpace W := isSigmaCompact_univ_iff.mp himage
  intro i
  let : IsManifold I3 1 W := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : T2Space (TangentBundle I3 W) := inferInstance
  obtain ⟨d, hd, hrays⟩ := finiteHorn_exists_intrinsic_endRay_near_endpoint g H
  obtain ⟨delta, hdelta, hball⟩ := finiteHorn_ball_subset_subend g H i
  obtain ⟨j, hj⟩ := finiteHorn_subend_radial_small g H (lt_min hd (by positivity : 0 < delta / 8))
  obtain ⟨k, hk⟩ := ((tendsto_order.1 H.cut_height_zero).2 _ (H.cut_height_mem i).1).exists
  have hkbuffer : closure (H.subend k) ⊆ H.subend i := by
    have hclosed : IsClosed {z : W | H.tube.height z ≤ H.cutHeight k} :=
      isClosed_le H.tube.continuous_height continuous_const
    have hsub : H.subend k ⊆ {z : W | H.tube.height z ≤ H.cutHeight k} := by
      intro z hz
      rw [H.subend_eq k] at hz
      change H.tube.height z < H.cutHeight k at hz
      exact hz.le
    intro z hz
    rw [H.subend_eq i]
    exact (closure_minimal hsub hclosed hz).trans_lt hk
  have hmono : Antitone H.subend := antitone_nat_of_succ_le H.nested
  refine ⟨max j k, (closure_mono (hmono (le_max_right j k))).trans hkbuffer, ?_⟩
  intro x hx y hy
  replace hx := hmono (le_max_left j k) hx
  replace hy := hmono (le_max_left j k) hy
  have hxd := (hj x hx).trans_le (min_le_left _ _)
  have hyd := (hj y hy).trans_le (min_le_left _ _)
  have hxdelta : dist (x : UniformSpace.Completion W) H.endpoint < delta / 8 :=
    (hj x hx).trans_le (min_le_right _ _)
  have hydelta : dist (y : UniformSpace.Completion W) H.endpoint < delta / 8 :=
    (hj y hy).trans_le (min_le_right _ _)
  obtain ⟨a, ha⟩ := hrays x hxd
  obtain ⟨b, hb⟩ := hrays y hyd
  have haRad := a.radial a.length ⟨a.length_pos, le_rfl⟩
  have hbRad := b.radial b.length ⟨b.length_pos, le_rfl⟩
  rw [ha] at haRad
  rw [hb] at hbRad
  have hstrict := hsave a b
  rw [ha, hb, ← haRad, ← hbRad] at hstrict
  let rx : ℝ := dist (x : UniformSpace.Completion W) H.endpoint
  let ry : ℝ := dist (y : UniformSpace.Completion W) H.endpoint
  change dist x y < rx + ry at hstrict
  let eta : ℝ := (rx + ry - dist x y) / 2
  have heta : 0 < eta := half_pos (sub_pos.mpr hstrict)
  let low : ℝ := (rx + ry - dist x y - eta) / 2
  have hlow : 0 < low := by dsimp [low, eta]; linarith
  let K : Set W := {z | (z : UniformSpace.Completion W) ∈
    closure ((fun w : W => (w : UniformSpace.Completion W)) '' H.subend i) ∧
    low ≤ dist (z : UniformSpace.Completion W) H.endpoint}
  have hK : IsCompact K := finiteHorn_isCompact_radial_annulus g H i hlow
  have hfinite : riemannianEDistOf g x y ≠ ⊤ := by
    rw [H.edist_eq_ofReal_dist]
    exact ENNReal.ofReal_ne_top
  have htrap : ∀ gamma : ℝ → W,
      ContMDiffOn 𝓘(ℝ, ℝ) I3 1 gamma (Icc (0 : ℝ) 1) → gamma 0 = x → gamma 1 = y →
      metricPathELength g gamma 0 1 ≤ riemannianEDistOf g x y + ENNReal.ofReal eta →
      ∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ K := by
    intro gamma hsmooth hstart hend hnear s hs
    have hleft := edistOf_le_metricPathELength g hs.1
      (hsmooth.mono (Icc_subset_Icc le_rfl hs.2))
    have hright := edistOf_le_metricPathELength g hs.2
      (hsmooth.mono (Icc_subset_Icc hs.1 le_rfl))
    rw [hstart, H.edist_eq_ofReal_dist] at hleft
    rw [hend, H.edist_eq_ofReal_dist] at hright
    have hsum := ((add_le_add hleft hright).trans_eq
      (metricPathELength_add g gamma hs.1 hs.2)).trans hnear
    rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg, H.edist_eq_ofReal_dist,
      ← ENNReal.ofReal_add dist_nonneg heta.le] at hsum
    have hlength : dist x (gamma s) + dist (gamma s) y ≤ dist x y + eta :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum
    have htriX := dist_triangle (x : UniformSpace.Completion W)
      (gamma s : UniformSpace.Completion W) H.endpoint
    have htriY := dist_triangle (y : UniformSpace.Completion W)
      (gamma s : UniformSpace.Completion W) H.endpoint
    have htriOut := dist_triangle (gamma s : UniformSpace.Completion W)
      (x : UniformSpace.Completion W) H.endpoint
    rw [UniformSpace.Completion.dist_eq] at htriX htriY htriOut
    rw [dist_comm y (gamma s)] at htriY
    rw [dist_comm (gamma s) x] at htriOut
    change rx ≤ dist x (gamma s) + dist (gamma s : UniformSpace.Completion W) H.endpoint at htriX
    change ry ≤ dist (gamma s) y + dist (gamma s : UniformSpace.Completion W) H.endpoint at htriY
    change dist (gamma s : UniformSpace.Completion W) H.endpoint ≤ dist x (gamma s) + rx at htriOut
    have hradlow : low ≤ dist (gamma s : UniformSpace.Completion W) H.endpoint := by
      dsimp [low]
      linarith
    have hradup : dist (gamma s : UniformSpace.Completion W) H.endpoint < delta := by
      change rx < delta / 8 at hxdelta
      change ry < delta / 8 at hydelta
      dsimp [eta] at hlength
      linarith [dist_nonneg (x := gamma s) (y := y)]
    exact ⟨subset_closure ⟨gamma s, hball _ hradup, rfl⟩, hradlow⟩
  obtain ⟨gamma, hstart, hend, hsmooth, _hmem, _hlength, hsub⟩ :=
    Geometry.exists_smooth_minimizer_with_subinterval_lengths g hK heta hfinite htrap
  let L : ℝ≥0 := ⟨dist x y, dist_nonneg⟩
  have hLip : LipschitzOnWith L gamma (Icc (0 : ℝ) 1) := by
    apply lipschitzOnWith_of_subinterval_lengths (L := L) g H
      hsmooth dist_nonneg le_rfl
    intro s hs t ht
    simpa only [H.edist_eq_ofReal_dist] using hsub s hs t ht
  have hfLip : LipschitzWith L (fun s : Icc (0 : ℝ) 1 => gamma s) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    exact (lipschitzOnWith_iff_dist_le_mul.mp hLip) s s.property t t.property
  have hmetric : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (gamma s) (gamma t) = |s - t| * dist x y := by
    have hfull : dist (gamma 0) (gamma 1) = L := by rw [hstart, hend]; rfl
    have heq := Metric.dist_eq_mul_of_lipschitz_interval
      (fun s : Icc (0 : ℝ) 1 => gamma s) hfLip hfull
    intro s hs t ht
    have h := heq ⟨s, hs⟩ ⟨t, ht⟩
    change dist (gamma s) (gamma t) = dist x y * |s - t| at h
    simpa only [mul_comm] using h
  refine ⟨gamma, hstart, hend, hsmooth, ?_, hmetric⟩
  intro s hs
  apply hball
  have hdist : dist (gamma s) x ≤ dist x y := by
    have h := hmetric s hs 0 (by norm_num)
    rw [hstart, sub_zero, abs_of_nonneg hs.1] at h
    rw [h]
    exact mul_le_of_le_one_left dist_nonneg hs.2
  have htri := dist_triangle (gamma s : UniformSpace.Completion W)
    (x : UniformSpace.Completion W) H.endpoint
  rw [UniformSpace.Completion.dist_eq] at htri
  change rx < delta / 8 at hxdelta
  change ry < delta / 8 at hydelta
  change dist (gamma s : UniformSpace.Completion W) H.endpoint ≤ dist (gamma s) x + rx at htri
  linarith


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornDeepMinimizers.lean ======
