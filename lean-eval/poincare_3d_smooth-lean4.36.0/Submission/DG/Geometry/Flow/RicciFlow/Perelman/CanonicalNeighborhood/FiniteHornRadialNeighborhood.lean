-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornTransverseControl.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornEndpoint.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornRadialNeighborhood.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CollarMetricControl
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornDefs
import Mathlib.Topology.MetricSpace.Thickening

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornTransverseControl.lean ======
section


set_option autoImplicit false
noncomputable section
open Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold I3 ∞ W]

theorem exists_finiteHorn_transverse_axis_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g),
      ∃ i, ∀ x ∈ H.subend i, 0 < metricScalarAt g x ∧
        ∃ s ∈ Ioc (0 : ℝ) H.axial.length,
          dist x (H.axial.point s) ≤ D / Real.sqrt (metricScalarAt g x) := by
  obtain ⟨D, hD, hshortcuts⟩ := exists_uniform_transverse_shortcuts (M := W)
  refine ⟨D, hD, ?_⟩
  intro g H
  obtain ⟨i, htail⟩ := H.cylindrical_tail
  refine ⟨i, ?_⟩
  intro x hx
  obtain ⟨C, F, p, hcenter, ⟨G⟩, hsource, hQ, ⟨cmp⟩⟩ := htail x hx
  obtain ⟨q, haxis⟩ := G.axis_crosses
  have hlevel : ∀ y : Sphere 2, (y, (0 : ℝ)) ∈
      univ ×ˢ Icc (-H.collarDepth) H.collarDepth := by
    intro y
    exact ⟨mem_univ _, by constructor <;> linarith [H.collar_depth_pos]⟩
  obtain ⟨gamma, hstart, hend, hsmooth, _hmem, hlength⟩ :=
    hshortcuts C (fun _ => C.metric 0)
      (fun _ => scaleMetric (metricScalarAt g x) hQ g) F
      (univ ×ˢ Icc (-H.collarDepth) H.collarDepth) {0}
      (⌈H.neckPrecision⁻¹⌉₊) H.neckPrecision 0 cmp rfl H.neck_precision_pos.le
      (by linarith [H.neck_precision_small]) (by simp) hsource hlevel p q
  have hdist := (edistOf_le_metricPathELength
    (scaleMetric (metricScalarAt g x) hQ g) (by norm_num : (0 : ℝ) ≤ 1) hsmooth).trans hlength
  rw [hstart, hend, hcenter, haxis, edistOf_scale] at hdist
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal hD.le] at hreal
  change Real.sqrt (metricScalarAt g x) * metricDistance g x (H.axial.point G.crossingParameter) ≤ D at hreal
  rw [← H.intrinsic] at hreal
  refine ⟨hQ, G.crossingParameter, G.crossing_mem, ?_⟩
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hQ)).mpr
  nlinarith

theorem finiteHorn_subend_near_axis (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ i, ∀ x ∈ H.subend i, ∃ s ∈ Ioc (0 : ℝ) H.axial.length,
      dist x (H.axial.point s) < eta := by
  obtain ⟨D, hD, hbound⟩ := exists_finiteHorn_transverse_axis_bound (W := W)
  obtain ⟨i, hi⟩ := hbound g H
  obtain ⟨j, hj⟩ := H.curvature_diverges ((D / eta) ^ 2 + 1)
  have hmono : Antitone H.subend := antitone_nat_of_succ_le H.nested
  refine ⟨max i j, ?_⟩
  intro x hx
  obtain ⟨hQ, s, hs, hdist⟩ := hi x (hmono (le_max_left i j) hx)
  have hlarge := hj x (hmono (le_max_right i j) hx)
  have hsqrt : D / eta < Real.sqrt (metricScalarAt g x) := by
    have hsq := Real.sq_sqrt hQ.le
    have hnonneg : 0 ≤ D / eta := (div_pos hD heta).le
    nlinarith [Real.sqrt_nonneg (metricScalarAt g x)]
  refine ⟨s, hs, hdist.trans_lt ?_⟩
  apply (div_lt_iff₀ (Real.sqrt_pos.mpr hQ)).mpr
  have hmul := (div_lt_iff₀ heta).mp hsqrt
  nlinarith

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornTransverseControl.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornEndpoint.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Manifold Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold I3 ∞ W]

omit [ChartedSpace ThreeSpace W] [IsManifold I3 ∞ W] in
private theorem endRay_continuousOn {E : UniformSpace.Completion W} (a : EndRay E) :
    ContinuousOn a.point (Ioc (0 : ℝ) a.length) := by
  have hlip : LipschitzOnWith 1 a.point (Ioc (0 : ℝ) a.length) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    simpa only [a.minimizing s hs t ht, NNReal.coe_one, one_mul, Real.dist_eq]
      using (le_rfl : |s - t| ≤ |s - t|)
  exact hlip.continuousOn

theorem finiteHorn_subend_separated_from_compact (g : SmoothRiemannianMetric I3 W)
    (H : FiniteHorn g) {K : Set W} (hK : IsCompact K) :
    ∃ i, ∃ delta : ℝ, 0 < delta ∧
      ∀ x ∈ H.subend i, ∀ y ∈ K, delta ≤ dist x y := by
  by_cases hne : K.Nonempty
  · obtain ⟨y₀, _hy₀, hmin⟩ := hK.exists_isMinOn hne H.tube.continuous_height.continuousOn
    have hypos : 0 < H.tube.height y₀ := (H.tube.height_mem y₀).1
    let U : Set W := {x | H.tube.height y₀ / 2 < H.tube.height x}
    have hUopen : IsOpen U := isOpen_lt continuous_const H.tube.continuous_height
    have hKU : K ⊆ U := by
      intro y hy
      have hlow : H.tube.height y₀ ≤ H.tube.height y := hmin hy
      change H.tube.height y₀ / 2 < H.tube.height y
      linarith
    obtain ⟨delta, hdelta, hthick⟩ := hK.exists_thickening_subset_open hUopen hKU
    obtain ⟨i, hi⟩ := ((tendsto_order.mp H.cut_height_zero).2
      (H.tube.height y₀ / 2) (by positivity)).exists
    refine ⟨i, delta, hdelta, ?_⟩
    intro x hx y hy
    apply le_of_not_gt
    intro hdist
    have hxU : x ∈ U := hthick (Metric.mem_thickening_iff.mpr ⟨y, hy, hdist⟩)
    rw [H.subend_eq i] at hx
    change H.tube.height x < H.cutHeight i at hx
    change H.tube.height y₀ / 2 < H.tube.height x at hxU
    linarith
  · refine ⟨0, 1, by norm_num, ?_⟩
    intro _x _hx y hy
    exact (hne ⟨y, hy⟩).elim

theorem finiteHorn_subend_radial_small (g : SmoothRiemannianMetric I3 W)
    (H : FiniteHorn g) {eta : ℝ} (heta : 0 < eta) :
    ∃ i, ∀ x ∈ H.subend i, dist (x : UniformSpace.Completion W) H.endpoint < eta := by
  let r : ℝ := min (eta / 2) (H.axial.length / 2)
  have hr : 0 < r := lt_min (half_pos heta) (half_pos H.axial.length_pos)
  let K : Set W := H.axial.point '' Icc r H.axial.length
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn
    ((endRay_continuousOn H.axial).mono (fun s hs => ⟨hr.trans_le hs.1, hs.2⟩))
  obtain ⟨i, delta, hdelta, hseparate⟩ := finiteHorn_subend_separated_from_compact g H hK
  obtain ⟨j, hnear⟩ := finiteHorn_subend_near_axis g H
    (lt_min (half_pos heta) hdelta)
  have hmono : Antitone H.subend := antitone_nat_of_succ_le H.nested
  refine ⟨max i j, ?_⟩
  intro x hx
  obtain ⟨s, hs, hxs⟩ := hnear x (hmono (le_max_right i j) hx)
  have hsr : s < r := by
    by_contra hnot
    have hyK : H.axial.point s ∈ K := ⟨s, ⟨le_of_not_gt hnot, hs.2⟩, rfl⟩
    have hlow := hseparate x (hmono (le_max_left i j) hx) _ hyK
    exact (not_lt_of_ge hlow) (hxs.trans_le (min_le_right _ _))
  calc
    dist (x : UniformSpace.Completion W) H.endpoint ≤
        dist (x : UniformSpace.Completion W) (H.axial.point s : UniformSpace.Completion W) +
          dist (H.axial.point s : UniformSpace.Completion W) H.endpoint := dist_triangle _ _ _
    _ = dist x (H.axial.point s) + s := by
      rw [UniformSpace.Completion.dist_eq, H.axial.radial s hs]
    _ < eta := by
      have hxhalf := hxs.trans_le (min_le_left _ _)
      have hrhalf : r ≤ eta / 2 := min_le_left _ _
      linarith

theorem finiteHorn_endpoint_mem_closure_subend (g : SmoothRiemannianMetric I3 W)
    (H : FiniteHorn g) (i : ℕ) :
    H.endpoint ∈ closure ((fun x : W => (x : UniformSpace.Completion W)) '' H.subend i) := by
  obtain ⟨d, hd, hdL, htail⟩ := H.cofinal_axial i
  apply Metric.mem_closure_iff.mpr
  intro eta heta
  let s : ℝ := min d eta / 2
  have hs : 0 < s := half_pos (lt_min hd heta)
  have hsd : s ≤ d := by
    have h := min_le_left d eta
    dsimp [s]
    linarith
  have hseta : s < eta := by
    have h := min_le_right d eta
    dsimp [s]
    linarith
  refine ⟨(H.axial.point s : UniformSpace.Completion W),
    ⟨H.axial.point s, htail s ⟨hs, hsd⟩, rfl⟩, ?_⟩
  rw [dist_comm, H.axial.radial s ⟨hs, hsd.trans hdL⟩]
  exact hseta

theorem finiteHorn_unique_endpoint (g : SmoothRiemannianMetric I3 W) (H : FiniteHorn g) :
    (⋂ i, closure ((fun x : W => (x : UniformSpace.Completion W)) '' H.subend i)) =
      {H.endpoint} := by
  ext z
  constructor
  · intro hz
    apply mem_singleton_iff.mpr
    by_contra hne
    have hpos : 0 < dist z H.endpoint := dist_pos.mpr hne
    obtain ⟨i, hi⟩ := finiteHorn_subend_radial_small g H (half_pos hpos)
    have hsub : (fun x : W => (x : UniformSpace.Completion W)) '' H.subend i ⊆
        Metric.closedBall H.endpoint (dist z H.endpoint / 2) := by
      rintro _ ⟨x, hx, rfl⟩
      exact (hi x hx).le
    have hclosed := closure_minimal hsub Metric.isClosed_closedBall
    have hzdist : dist z H.endpoint ≤ dist z H.endpoint / 2 :=
      hclosed (mem_iInter.mp hz i)
    linarith
  · intro hz
    rcases mem_singleton_iff.mp hz with rfl
    exact mem_iInter.mpr (finiteHorn_endpoint_mem_closure_subend g H)

theorem finiteHorn_isCompact_closure_subend (g : SmoothRiemannianMetric I3 W)
    (H : FiniteHorn g) (i : ℕ) :
    IsCompact (closure ((fun x : W => (x : UniformSpace.Completion W)) '' H.subend i)) := by
  have htb : TotallyBounded ((fun x : W => (x : UniformSpace.Completion W)) '' H.subend i) := by
    apply Metric.totallyBounded_iff.mpr
    intro eta heta
    obtain ⟨j, hsmall⟩ := finiteHorn_subend_radial_small g H heta
    let K : Set W := H.tube.map '' (univ ×ˢ Icc (H.cutHeight j) (H.cutHeight i))
    have hK : IsCompact K := H.tube.isCompact_slab (H.cut_height_mem j).1 (H.cut_height_mem i).2
    have hKC : IsCompact ((fun x : W => (x : UniformSpace.Completion W)) '' K) :=
      hK.image (UniformSpace.Completion.continuous_coe W)
    obtain ⟨T, hT, hcover⟩ := Metric.totallyBounded_iff.mp hKC.totallyBounded eta heta
    refine ⟨insert H.endpoint T, hT.insert _, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxj : x ∈ H.subend j
    · exact mem_iUnion.mpr ⟨H.endpoint,
        mem_iUnion.mpr ⟨mem_insert H.endpoint T, hsmall x hxj⟩⟩
    · have hxK : x ∈ K := by
        have hxlow : H.cutHeight j ≤ H.tube.height x := by
          apply le_of_not_gt
          intro hlt
          apply hxj
          rw [H.subend_eq j]
          exact hlt
        have hxhigh : H.tube.height x ≤ H.cutHeight i := by
          rw [H.subend_eq i] at hx
          exact hx.le
        refine ⟨H.tube.map.symm x, ⟨mem_univ _, hxlow, hxhigh⟩, ?_⟩
        exact H.tube.map.right_inv' (by rw [H.tube.target_eq]; trivial)
      obtain ⟨y, hy⟩ := mem_iUnion.mp (hcover ⟨x, hxK, rfl⟩)
      obtain ⟨hyT, hxy⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨mem_insert_of_mem _ hyT, hxy⟩⟩
  exact isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure, isClosed_closure.isComplete⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornEndpoint.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornRadialNeighborhood.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold I3 ∞ W]

local instance : Fact (Module.finrank ℝ ThreeSpace = 2 + 1) := ⟨by simp [ThreeSpace]⟩

omit [IsManifold I3 ∞ W] in
theorem GlobalNeckTube.isConnected_univ (T : GlobalNeckTube W) :
    IsConnected (univ : Set W) := by
  let : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simp [ThreeSpace] : 1 < Module.finrank ℝ ThreeSpace)) (0 : ThreeSpace)
      (by norm_num : (0 : ℝ) ≤ 1))
  have hsource : IsConnected T.map.source := by
    rw [T.source_eq]
    exact (_root_.isConnected_univ : IsConnected (univ : Set (Sphere 2))).prod
      (isConnected_Ioo (by norm_num : (0 : ℝ) < 1))
  have himage := hsource.image T.map T.map.contMDiffOn_toFun.continuousOn
  simpa only [T.map.toPartialEquiv.image_source_eq_target, T.target_eq] using himage

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem edist_eq_ofReal_dist (g : SmoothRiemannianMetric I3 W)
    (H : FiniteHorn g) (x y : W) :
    riemannianEDistOf g x y = ENNReal.ofReal (dist x y) := by
  let : ConnectedSpace W := connectedSpace_iff_univ.mpr H.tube.isConnected_univ
  let : RiemannianBundle (fun z : W => TangentSpace I3 z) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ThreeSpace (fun z : W => TangentSpace I3 z) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro z v w; rfl⟩⟩
  have hfinite : riemannianEDistOf g x y ≠ ⊤ :=
    Geometry.Riemannian.Exponential.riemannianEDist_ne_top (I := I3) x y
  rw [H.intrinsic, metricDistance, ENNReal.ofReal_toReal hfinite]

theorem finiteHorn_ball_subset_subend (g : SmoothRiemannianMetric I3 W)
    (H : FiniteHorn g) (i : ℕ) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ x : W,
      dist (x : UniformSpace.Completion W) H.endpoint < delta → x ∈ H.subend i := by
  let q := H.cutHeight i
  have hq : q ∈ Ioo (0 : ℝ) 1 := H.cut_height_mem i
  let S := H.tube.sectionSet q
  have hS : IsCompact S := by
    simpa only [S, GlobalNeckTube.sectionSet, Icc_self] using
      H.tube.isCompact_slab hq.1 hq.2
  have hne : S.Nonempty := by
    let p := (H.tube.map.symm (H.axial.point H.axial.length)).1
    exact ⟨H.tube.map (p, q), ⟨(p, q), ⟨mem_univ _, rfl⟩, rfl⟩⟩
  have hc : Continuous (fun z : W => dist (z : UniformSpace.Completion W) H.endpoint) :=
    (UniformSpace.Completion.continuous_coe W).dist continuous_const
  obtain ⟨z₀, _hz₀, hmin⟩ := hS.exists_isMinOn hne hc.continuousOn
  let m := dist (z₀ : UniformSpace.Completion W) H.endpoint
  have hm : 0 < m := dist_pos.mpr (H.endpoint_missing z₀)
  obtain ⟨d, hd, hdL, htail⟩ := H.cofinal_axial i
  let s : ℝ := min d (m / 4) / 2
  have hs : 0 < s := half_pos (lt_min hd (by positivity))
  have hsd : s ≤ d := by
    have h := min_le_left d (m / 4)
    dsimp [s]
    linarith
  have hsm : s < m / 4 := by
    have h := min_le_right d (m / 4)
    dsimp [s]
    linarith
  have hsL : s ∈ Ioc (0 : ℝ) H.axial.length := ⟨hs, hsd.trans hdL⟩
  have hstart : H.tube.height (H.axial.point s) < q := by
    have h := htail s ⟨hs, hsd⟩
    rwa [H.subend_eq i] at h
  refine ⟨m / 4, by positivity, ?_⟩
  intro x hx
  by_contra hnot
  have hend : q ≤ H.tube.height x := by
    apply le_of_not_gt
    intro hlt
    apply hnot
    rw [H.subend_eq i]
    exact hlt
  have hax : dist (H.axial.point s) x < m / 2 := by
    calc
      _ = dist (H.axial.point s : UniformSpace.Completion W)
          (x : UniformSpace.Completion W) := by rw [UniformSpace.Completion.dist_eq]
      _ ≤ dist (H.axial.point s : UniformSpace.Completion W) H.endpoint +
          dist H.endpoint (x : UniformSpace.Completion W) := dist_triangle _ _ _
      _ = s + dist (x : UniformSpace.Completion W) H.endpoint := by
        rw [H.axial.radial s hsL, dist_comm H.endpoint]
      _ < m / 2 := by linarith
  have hedist : riemannianEDistOf g (H.axial.point s) x < ENNReal.ofReal (m / 2) := by
    rw [H.edist_eq_ofReal_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hax
  obtain ⟨gamma, hg0, hg1, hgsmooth, hlength⟩ := exists_lt_of_edistOf_lt g hedist
  have hh : ContinuousOn (H.tube.height ∘ gamma) (Icc (0 : ℝ) 1) :=
    H.tube.continuous_height.comp_continuousOn hgsmooth.continuousOn
  obtain ⟨t, ht, hheight⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hh
    (show q ∈ Icc ((H.tube.height ∘ gamma) 0) ((H.tube.height ∘ gamma) 1) by
      simpa only [Function.comp_apply, hg0, hg1, mem_Icc] using And.intro hstart.le hend)
  have hsection : gamma t ∈ S := (H.tube.mem_sectionSet_iff hq (gamma t)).mpr hheight
  have hprefix := edistOf_le_metricPathELength g ht.1
    (hgsmooth.mono (Icc_subset_Icc le_rfl ht.2))
  have hlenprefix := metricPathELength_mono g gamma (a := 0) (b := t)
    (a' := 0) (b' := 1) le_rfl ht.2
  have hshort := (hprefix.trans hlenprefix).trans_lt hlength
  rw [hg0, H.edist_eq_ofReal_dist] at hshort
  have hreal : dist (H.axial.point s) (gamma t) < m / 2 :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hshort
  have hlower : m ≤ dist (gamma t : UniformSpace.Completion W) H.endpoint := hmin hsection
  have hupper : dist (gamma t : UniformSpace.Completion W) H.endpoint < m := by
    calc
      _ ≤ dist (gamma t : UniformSpace.Completion W)
            (H.axial.point s : UniformSpace.Completion W) +
          dist (H.axial.point s : UniformSpace.Completion W) H.endpoint := dist_triangle _ _ _
      _ = dist (H.axial.point s) (gamma t) + s := by
        rw [UniformSpace.Completion.dist_eq, H.axial.radial s hsL, dist_comm (gamma t)]
      _ < m := by linarith
  exact (not_lt_of_ge hlower) hupper

theorem finiteHorn_eventually_mem_subend (g : SmoothRiemannianMetric I3 W)
    (H : FiniteHorn g) {w : ℕ → W}
    (hw : Tendsto (fun n => (w n : UniformSpace.Completion W)) atTop (𝓝 H.endpoint))
    (i : ℕ) : ∀ᶠ n in atTop, w n ∈ H.subend i := by
  obtain ⟨delta, hdelta, hball⟩ := finiteHorn_ball_subset_subend g H i
  have hnear := hw.eventually (Metric.ball_mem_nhds H.endpoint hdelta)
  exact hnear.mono (fun n hn => hball (w n) hn)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/FiniteHornRadialNeighborhood.lean ======
