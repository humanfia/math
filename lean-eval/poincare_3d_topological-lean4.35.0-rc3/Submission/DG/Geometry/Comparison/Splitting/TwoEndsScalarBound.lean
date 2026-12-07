-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Ends/EscapingComponent.lean, DifferentialGeometry/Topology/Ends/ProperMaps.lean, DifferentialGeometry/Geometry/Comparison/Splitting/TwoEndsMetricLine.lean, DifferentialGeometry/Topology/Ends/ProductLineEnds.lean, DifferentialGeometry/Geometry/Comparison/Splitting/TwoEndsScalarBound.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Submission.DG.Topology.Ends.FiniteEnds
import Mathlib.Topology.Connected.TotallyDisconnected
import Submission.DG.Geometry.Comparison.Busemann.Ray.CalibratedCoray
import Submission.DG.Geometry.Comparison.HopfRinow.Proper
import Submission.DG.Bundle.FiberBundleHausdorff
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Submission.DG.Geometry.Comparison.Busemann.Ray.BusemannSmooth
import Submission.DG.Geometry.Comparison.Splitting.AffineFlowIsometry
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Pullback

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Ends/EscapingComponent.lean ======
section


set_option autoImplicit false

open Set Filter Metric
open scoped Topology

namespace DifferentialGeometry.Geometry.Topology

variable {X : Type*} [MetricSpace X] [ProperSpace X]

theorem exists_infDist_gt_of_not_isCompact_closure {K U : Set X}
    (hK : IsCompact K) (hKne : K.Nonempty) (hU : ¬ IsCompact (closure U)) (R : ℝ) :
    ∃ x ∈ U, R < infDist x K := by
  classical
  by_contra hnone
  have hsub : U ⊆ cthickening R K := by
    intro x hx
    have hbound : infDist x K ≤ R := le_of_not_gt (fun h => hnone ⟨x, hx, h⟩)
    obtain ⟨y, hy, hdist⟩ := hK.exists_infDist_eq_dist hKne x
    exact mem_cthickening_of_dist_le x y R K hy (hdist ▸ hbound)
  exact hU (hK.cthickening.of_isClosed_subset isClosed_closure
    (closure_minimal hsub isClosed_cthickening))

theorem exists_tendsto_infDist_atTop_of_not_isCompact_closure {K U : Set X}
    (hK : IsCompact K) (hKne : K.Nonempty) (hU : ¬ IsCompact (closure U)) :
    ∃ x : ℕ → X, (∀ n, x n ∈ U) ∧ (∀ n : ℕ, (n : ℝ) < infDist (x n) K) ∧
      Tendsto (fun n => infDist (x n) K) atTop atTop := by
  classical
  choose x hx hdist using fun n : ℕ =>
    exists_infDist_gt_of_not_isCompact_closure hK hKne hU (n : ℝ)
  refine ⟨x, hx, hdist, tendsto_atTop.2 fun R => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop N] with n hn
  have hcast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  exact (hN.trans_le hcast).le.trans (hdist n).le

end DifferentialGeometry.Geometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Ends/EscapingComponent.lean ======

-- ====== begin DifferentialGeometry/Topology/Ends/ProperMaps.lean ======
section


set_option autoImplicit false

open Set

namespace DifferentialGeometry.Geometry.Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem not_isCompact_closure_of_range_proper_map
    [NoncompactSpace Y] {f : Y → X} (hf : IsProperMap f)
    {S : Set X} (hS : range f ⊆ S) : ¬ IsCompact (closure S) := by
  intro hcompact
  have hpre : f ⁻¹' closure S = univ := by
    apply eq_univ_of_forall
    intro y
    exact subset_closure (hS (mem_range_self y))
  exact noncompact_univ Y (hpre ▸ hf.isCompact_preimage hcompact)

theorem hasAtLeastEnds_of_proper_maps
    {k : ℕ} [PreconnectedSpace Y] [NoncompactSpace Y]
    (K : Set X) (hK : IsCompact K) (f : Fin k → Y → X)
    (hf : ∀ i, IsProperMap (f i)) (p : Fin k → Y)
    (havoid : ∀ i y, f i y ∉ K)
    (hdistinct : Function.Injective (fun i => connectedComponentIn Kᶜ (f i (p i)))) :
    HasAtLeastEnds X k := by
  refine ⟨K, hK, fun i => f i (p i), fun i => havoid i (p i), hdistinct, ?_⟩
  intro i
  apply not_isCompact_closure_of_range_proper_map (hf i)
  exact (isPreconnected_range (hf i).continuous).subset_connectedComponentIn
    (mem_range_self (p i)) (by rintro _ ⟨y, rfl⟩; exact havoid i y)

theorem hasAtLeastEnds_two_of_proper_maps_into_separated_sets
    [PreconnectedSpace Y] [NoncompactSpace Y]
    {K B E : Set X} (hK : IsCompact K) (hB : IsOpen B) (hE : IsOpen E)
    (hdisjoint : Disjoint B E) (hcover : B ∪ E = Kᶜ)
    (f g : Y → X) (hf : IsProperMap f) (hg : IsProperMap g) (p q : Y)
    (hfst : range f ⊆ B) (hsnd : range g ⊆ E) :
    HasAtLeastEnds X 2 := by
  have hBK : B ⊆ Kᶜ := by rw [← hcover]; exact subset_union_left
  have hEK : E ⊆ Kᶜ := by rw [← hcover]; exact subset_union_right
  have hp : f p ∈ B := hfst (mem_range_self p)
  have hq : g q ∈ E := hsnd (mem_range_self q)
  have hcompE : connectedComponentIn Kᶜ (g q) ⊆ E :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hE hB hdisjoint.symm
      (((union_comm E B).trans hcover).symm ▸ connectedComponentIn_subset Kᶜ (g q))
      ⟨g q, mem_connectedComponentIn (hEK hq), hq⟩
  have hne : connectedComponentIn Kᶜ (f p) ≠ connectedComponentIn Kᶜ (g q) := by
    intro heq
    exact disjoint_left.mp hdisjoint hp
      (hcompE (heq ▸ mem_connectedComponentIn (hBK hp)))
  let a : Fin 2 → Y → X := fun i => if i = 0 then f else g
  let b : Fin 2 → Y := fun i => if i = 0 then p else q
  refine hasAtLeastEnds_of_proper_maps K hK a ?_ b ?_ ?_
  · intro i
    by_cases hi : i = 0
    · simpa only [a, hi, ite_true] using hf
    · simpa only [a, hi, ite_false] using hg
  · intro i y
    by_cases hi : i = 0
    · simpa only [a, hi, ite_true, mem_compl_iff] using hBK (hfst (mem_range_self y))
    · simpa only [a, hi, ite_false, mem_compl_iff] using hEK (hsnd (mem_range_self y))
  · intro i j hij
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · exact hi.trans hj.symm
      · exact (hne (by simpa only [a, b, hi, hj, ite_true, ite_false] using hij)).elim
    · by_cases hj : j = 0
      · exact (hne (by simpa only [a, b, hi, hj, ite_true, ite_false] using hij.symm)).elim
      · exact (Fin.eq_one_of_ne_zero i hi).trans (Fin.eq_one_of_ne_zero j hj).symm

end DifferentialGeometry.Geometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Ends/ProperMaps.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Splitting/TwoEndsMetricLine.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter Metric Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow

namespace DifferentialGeometry.Geometry.Topology

private theorem exists_isometry_of_two_ends_of_segments
    {X : Type*} [MetricSpace X] [ProperSpace X] [ConnectedSpace X]
    (hsegments : ∀ p q : X, p ≠ q → ∃ f : ℝ → X,
      LipschitzWith 1 f ∧ f 0 = p ∧ f (dist p q) = q)
    (hends : HasAtLeastEnds X 2) : ∃ gamma : ℝ → X, Isometry gamma := by
  classical
  obtain ⟨K, hK, x, _, hinj, hnc⟩ := hends
  have hne : connectedComponentIn Kᶜ (x 0) ≠ connectedComponentIn Kᶜ (x 1) :=
    fun h => (by norm_num : (0 : Fin 2) ≠ 1) (hinj h)
  have hKne : K.Nonempty := by
    by_contra hnone
    have hKe : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hnone
    have hcc (y : X) : connectedComponentIn Kᶜ y = univ := by
      rw [hKe, compl_empty]
      exact isPreconnected_univ.connectedComponentIn trivial
    exact hne ((hcc (x 0)).trans (hcc (x 1)).symm)
  choose p hp hpFar using fun n : ℕ =>
    exists_infDist_gt_of_not_isCompact_closure hK hKne (hnc 0) (n : ℝ)
  choose q hq hqFar using fun n : ℕ =>
    exists_infDist_gt_of_not_isCompact_closure hK hKne (hnc 1) (n : ℝ)
  have hpq (n : ℕ) : p n ≠ q n := by
    intro heq
    apply hne
    have hleft := connectedComponentIn_eq (hp n)
    have hright := connectedComponentIn_eq (hq n)
    rw [heq] at hleft
    exact hleft.trans hright.symm
  choose g hLip hstart hend using fun n => hsegments (p n) (q n) (hpq n)
  let d : ℕ → ℝ := fun n => dist (p n) (q n)
  have hfull (n : ℕ) : dist (g n 0) (g n (d n)) = d n - 0 := by
    rw [hstart n, hend n, sub_zero]
  have hcross (n : ℕ) : ∃ c ∈ Icc (0 : ℝ) (d n), g n c ∈ K := by
    by_contra hnone
    have hsub : g n '' Icc (0 : ℝ) (d n) ⊆ Kᶜ := by
      rintro y ⟨t, ht, rfl⟩ hy
      exact hnone ⟨t, ht, hy⟩
    have hconn : IsPreconnected (g n '' Icc (0 : ℝ) (d n)) :=
      isPreconnected_Icc.image (g n) (hLip n).continuous.continuousOn
    have hpImage : p n ∈ g n '' Icc (0 : ℝ) (d n) :=
      ⟨0, ⟨le_rfl, dist_nonneg⟩, hstart n⟩
    have hqImage : q n ∈ g n '' Icc (0 : ℝ) (d n) :=
      ⟨d n, ⟨dist_nonneg, le_rfl⟩, hend n⟩
    have hqComp := hconn.subset_connectedComponentIn hpImage hsub hqImage
    exact hne ((connectedComponentIn_eq (hp n)).trans
      ((connectedComponentIn_eq hqComp).trans (connectedComponentIn_eq (hq n)).symm))
  choose c hc hcK using hcross
  have hleft (n : ℕ) : (n : ℝ) < c n := by
    have hdist : dist (p n) (g n (c n)) = c n := by
      have h := dist_eq_sub_of_lipschitzWith_one_of_endpoints (hLip n)
        (a := 0) (s := 0) (t := c n) (b := d n) le_rfl (hc n).1 (hc n).2 (hfull n)
      simpa only [hstart n, sub_zero] using h
    have hbound := infDist_le_dist_of_mem (x := p n) (hcK n)
    rw [hdist] at hbound
    exact (hpFar n).trans_le hbound
  have hright (n : ℕ) : (n : ℝ) < d n - c n := by
    have hdist : dist (q n) (g n (c n)) = d n - c n := by
      have h := dist_eq_sub_of_lipschitzWith_one_of_endpoints (hLip n)
        (a := 0) (s := c n) (t := d n) (b := d n) (hc n).1 (hc n).2 le_rfl (hfull n)
      rw [hend n] at h
      exact (dist_comm _ _).trans h
    have hbound := infDist_le_dist_of_mem (x := q n) (hcK n)
    rw [hdist] at hbound
    exact (hqFar n).trans_le hbound
  have hdiv (w : ℕ → ℝ) (hw : ∀ n : ℕ, (n : ℝ) < w n) : Tendsto w atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro R
    obtain ⟨N, hN⟩ := exists_nat_gt R
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    exact (hN.trans_le hcast).le.trans (hw n).le
  let f : ℕ → ℝ → X := fun n t => g n (t + c n)
  have hshift (n : ℕ) : LipschitzWith 1 (f n) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    have hdist : dist (s + c n) (t + c n) = dist s t := by simp [Real.dist_eq]
    simpa only [f, hdist] using (hLip n).dist_le_mul (s + c n) (t + c n)
  have hmarked (n : ℕ) : f n 0 ∈ K := by simpa only [f, zero_add] using hcK n
  have hends (n : ℕ) : dist (f n (-c n)) (f n (d n - c n)) = c n + (d n - c n) := by
    dsimp only [f]
    rw [neg_add_cancel, sub_add_cancel, hstart n, hend n]
    dsimp only [d]
    ring
  obtain ⟨gamma, hgamma, _⟩ := exists_isometry_of_two_sided_minimizing_segments
    f hshift hK hmarked c (fun n => d n - c n) (hdiv c hleft)
      (hdiv (fun n => d n - c n) hright) hends
  exact ⟨gamma, hgamma⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem exists_riemannian_metric_line_of_two_ends (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g) (hends : HasAtLeastEnds M 2) :
    ∃ gamma : ℝ → M, ∀ s t : ℝ,
      riemannianEDistOf (I := I) g (gamma s) (gamma t) = ENNReal.ofReal |s - t| := by
  classical
  by_cases hz : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hz
    let : Subsingleton H := I.injective.subsingleton
    let : DiscreteTopology H := inferInstance
    let : DiscreteTopology M := ChartedSpace.discreteTopology H M
    let : Subsingleton M := subsingleton_of_preconnected_totallyDisconnected
    exact (not_hasAtLeastEnds_of_compact (X := M) (by decide : 0 < 2) hends).elim
  · let : NeZero (Module.finrank ℝ E) := ⟨hz⟩
    let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : T3Space M := inferInstance
    let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    let : CompleteSpace M := hcomplete.complete
    have hEnorm : IsMetricNorm (I := I) (M := M) g := fun x v =>
      tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
    let : MetricSpace M := riemMetricSpace (I := I) (M := M)
    let : ProperSpace M := properSpace_riemMetric (I := I) hcomplete.complete g hEnorm
    have hdist (p q : M) : dist p q = (riemannianEDist I p q).toReal :=
      riemMetric_dist_eq (I := I) p q
    have hsegments (p q : M) (hpq : p ≠ q) : ∃ f : ℝ → M,
        LipschitzWith 1 f ∧ f 0 = p ∧ f (dist p q) = q := by
      obtain ⟨v, hv, hlen⟩ := minExp_of_ne_top (I := I) g hEnorm p q
        (riemannianEDist_ne_top (I := I) p q)
      let d : ℝ := dist p q
      have hd : 0 < d := dist_pos.mpr hpq
      let u : TangentSpace I p := d⁻¹ • v
      have hsq : g.inner p v v = d ^ 2 := by
        rw [← Real.sq_sqrt (gInner_self_nonneg (I := I) g p v), hlen, ← hdist p q]
      have hu : g.inner p u u = 1 := by
        dsimp only [u]
        rw [gInner_smul_self (I := I) g p d⁻¹ v, hsq, ← mul_pow,
          inv_mul_cancel₀ hd.ne', one_pow]
      have hsmul : d • u = v := by
        dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
      let f : ℝ → M := intrinsicGeodesic (I := I) g hEnorm p u
      have hbound (s t : ℝ) (hst : s ≤ t) : dist (f s) (f t) ≤ t - s := by
        have h := intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm p u hst
        rw [hu, Real.sqrt_one, one_mul] at h
        have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
        rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hst)] at hr
        simpa only [hdist] using hr
      refine ⟨f, ?_, intrinsicGeodesic_zero (I := I) g hEnorm p u, ?_⟩
      · apply LipschitzWith.of_dist_le_mul
        intro s t
        rcases le_total s t with hst | hts
        · simpa only [NNReal.coe_one, one_mul, Real.dist_eq,
            abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] using hbound s t hst
        · simpa only [NNReal.coe_one, one_mul, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr hts), dist_comm] using hbound t s hts
      · calc
          _ = expMapIntrinsic (I := I) g hEnorm p (d • u) := by
            rw [expMapIntrinsic_def]
            exact (intrinsicGeodesic_smul (I := I) g hEnorm p u d).symm
          _ = q := by rw [hsmul, hv]
    obtain ⟨gamma, hgamma⟩ := exists_isometry_of_two_ends_of_segments hsegments hends
    refine ⟨gamma, fun s t => ?_⟩
    rw [riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm]
    calc
      _ = ENNReal.ofReal (riemannianEDist I (gamma s) (gamma t)).toReal :=
        (ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := I) (gamma s) (gamma t))).symm
      _ = ENNReal.ofReal |s - t| := by rw [← hdist, hgamma.dist_eq, Real.dist_eq]

end DifferentialGeometry.Geometry.Topology

end

set_option autoImplicit false
noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] [NoncompactSpace Y]

theorem exists_riemannian_metric_line_of_proper_maps_into_separated_sets
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete (I := I) g)
    {K A B : Set M} (hK : IsCompact K) (hA : IsOpen A) (hB : IsOpen B)
    (hdisjoint : Disjoint A B) (hcover : A ∪ B = Kᶜ)
    (f₀ f₁ : Y → M) (hf₀ : IsProperMap f₀) (hf₁ : IsProperMap f₁) (p₀ p₁ : Y)
    (h₀ : range f₀ ⊆ A) (h₁ : range f₁ ⊆ B) :
    ∃ gamma : ℝ → M, ∀ s t : ℝ,
      riemannianEDistOf (I := I) g (gamma s) (gamma t) = ENNReal.ofReal |s - t| := by
  exact exists_riemannian_metric_line_of_two_ends g hcomplete
    (hasAtLeastEnds_two_of_proper_maps_into_separated_sets hK hA hB hdisjoint hcover
      f₀ f₁ hf₀ hf₁ p₀ p₁ h₀ h₁)

end DifferentialGeometry.Geometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Splitting/TwoEndsMetricLine.lean ======

-- ====== begin DifferentialGeometry/Topology/Ends/ProductLineEnds.lean ======
section


set_option autoImplicit false

open Set Function

namespace DifferentialGeometry.Geometry.Topology

variable {X : Type*} [TopologicalSpace X]

theorem exists_compact_box_of_isCompact {C : Set (X × ℝ)} (hC : IsCompact C) :
    ∃ K : Set X, IsCompact K ∧ ∃ R : ℝ, 0 < R ∧ C ⊆ K ×ˢ Icc (-R) R := by
  obtain ⟨R, hR, hbound⟩ := (hC.image continuous_snd).isBounded.subset_closedBall_lt 0 0
  refine ⟨Prod.fst '' C, hC.image continuous_fst, R, hR, ?_⟩
  intro q hq
  refine ⟨mem_image_of_mem _ hq, ?_⟩
  have h := hbound (mem_image_of_mem Prod.snd hq)
  simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le, mem_Icc] using h

theorem isConnected_compl_prod_Icc [ConnectedSpace X] {K : Set X} {z : X}
    (hz : z ∉ K) (R : ℝ) : IsConnected (K ×ˢ Icc (-R) R)ᶜ := by
  refine ⟨⟨(z, R + 1), fun h => hz h.1⟩, isPreconnected_of_forall (z, R + 1) ?_⟩
  intro q hq
  by_cases hqK : q.1 ∈ K
  · let A : Set (X × ℝ) := univ ×ˢ {q.2}
    let B : Set (X × ℝ) := {z} ×ˢ univ
    have hA : IsPreconnected A := isPreconnected_univ.prod isPreconnected_singleton
    have hB : IsPreconnected B := isPreconnected_singleton.prod isPreconnected_univ
    refine ⟨A ∪ B, ?_, Or.inr ⟨rfl, trivial⟩, Or.inl ⟨trivial, rfl⟩,
      hA.union (z, q.2) ⟨trivial, rfl⟩ ⟨rfl, trivial⟩ hB⟩
    intro w hw hbox
    rcases hw with hw | hw
    · exact hq ⟨hqK, hw.2 ▸ hbox.2⟩
    · exact hz (hw.1 ▸ hbox.1)
  · let A : Set (X × ℝ) := {q.1} ×ˢ univ
    let B : Set (X × ℝ) := univ ×ˢ {R + 1}
    have hA : IsPreconnected A := isPreconnected_singleton.prod isPreconnected_univ
    have hB : IsPreconnected B := isPreconnected_univ.prod isPreconnected_singleton
    refine ⟨A ∪ B, ?_, Or.inr ⟨trivial, rfl⟩, Or.inl ⟨rfl, trivial⟩,
      hA.union (q.1, R + 1) ⟨rfl, trivial⟩ ⟨trivial, rfl⟩ hB⟩
    intro w hw hbox
    rcases hw with hw | hw
    · exact hqK (hw.1 ▸ hbox.1)
    · have h : R + 1 ≤ R := hw.2 ▸ hbox.2.2
      linarith

private theorem noncompact_component_meets_compl [T2Space X]
    {C B : Set X} (hB : IsCompact B) (x : X)
    (hnc : ¬ IsCompact (closure (connectedComponentIn Cᶜ x))) :
    (connectedComponentIn Cᶜ x ∩ Bᶜ).Nonempty := by
  by_contra hnone
  have hsub : connectedComponentIn Cᶜ x ⊆ B := by
    intro y hy
    by_contra hyB
    exact hnone ⟨y, hy, hyB⟩
  exact hnc (hB.of_isClosed_subset isClosed_closure (closure_minimal hsub hB.isClosed))

private theorem component_eq_of_common_preconnected {C A : Set X}
    (hA : IsPreconnected A) (hAC : A ⊆ Cᶜ) {x y : X}
    (hx : (connectedComponentIn Cᶜ x ∩ A).Nonempty)
    (hy : (connectedComponentIn Cᶜ y ∩ A).Nonempty) :
    connectedComponentIn Cᶜ x = connectedComponentIn Cᶜ y := by
  obtain ⟨a, ha, haA⟩ := hx
  obtain ⟨b, hb, hbA⟩ := hy
  have hab := hA.subset_connectedComponentIn haA hAC hbA
  exact (connectedComponentIn_eq ha).trans
    ((connectedComponentIn_eq hab).trans (connectedComponentIn_eq hb).symm)

private theorem not_isCompact_closure_of_unbounded_snd_above {A : Set (X × ℝ)}
    (hA : ∀ R : ℝ, ∃ q ∈ A, R < q.2) : ¬ IsCompact (closure A) := by
  intro h
  obtain ⟨R, hR⟩ := (h.image continuous_snd).bddAbove
  obtain ⟨q, hq, hqR⟩ := hA R
  exact hqR.not_ge (hR (mem_image_of_mem _ (subset_closure hq)))

private theorem not_isCompact_closure_of_unbounded_snd_below {A : Set (X × ℝ)}
    (hA : ∀ R : ℝ, ∃ q ∈ A, q.2 < R) : ¬ IsCompact (closure A) := by
  intro h
  obtain ⟨R, hR⟩ := (h.image continuous_snd).bddBelow
  obtain ⟨q, hq, hqR⟩ := hA R
  exact hqR.not_ge (hR (mem_image_of_mem _ (subset_closure hq)))

theorem hasExactlyEnds_prod_real_of_noncompact [T2Space X] [ConnectedSpace X]
    (hX : ¬ CompactSpace X) : HasExactlyEnds (X × ℝ) 1 := by
  classical
  obtain ⟨z⟩ := (inferInstance : Nonempty X)
  constructor
  · refine ⟨∅, isCompact_empty, fun _ => (z, 0), by simp,
      fun i j _ => Subsingleton.elim i j, ?_⟩
    intro i
    have hc : connectedComponentIn (∅ : Set (X × ℝ))ᶜ (z, 0) = univ := by
      rw [compl_empty]
      exact isPreconnected_univ.connectedComponentIn trivial
    rw [hc]
    exact not_isCompact_closure_of_unbounded_snd_above fun R =>
      ⟨(z, R + 1), trivial, by dsimp; linarith⟩
  · rintro ⟨C, hC, x, _, hinj, hnc⟩
    obtain ⟨K, hK, R, _, hbox⟩ := exists_compact_box_of_isCompact hC
    obtain ⟨w, hw⟩ : ∃ w : X, w ∉ K := by
      by_contra hnone
      have hKu : K = univ := eq_univ_of_forall fun w => by
        by_contra hw
        exact hnone ⟨w, hw⟩
      exact hX (isCompact_univ_iff.mp (hKu ▸ hK))
    have hB : IsCompact (K ×ˢ Icc (-R) R) := hK.prod isCompact_Icc
    have hO := isConnected_compl_prod_Icc hw R
    have hsub : (K ×ˢ Icc (-R) R)ᶜ ⊆ Cᶜ := compl_subset_compl.mpr hbox
    have heq := component_eq_of_common_preconnected hO.isPreconnected hsub
      (noncompact_component_meets_compl hB (x 0) (hnc 0))
      (noncompact_component_meets_compl hB (x 1) (hnc 1))
    have h01 := hinj heq
    norm_num at h01

theorem hasAtMostTwoEnds_prod_real_of_compact [T2Space X] [ConnectedSpace X]
    [CompactSpace X] : HasAtMostTwoEnds (X × ℝ) := by
  classical
  rintro ⟨C, hC, x, _, hinj, hnc⟩
  obtain ⟨K, _, R, _, hbox⟩ := exists_compact_box_of_isCompact hC
  have hslab : C ⊆ (univ : Set X) ×ˢ Icc (-R) R :=
    fun q hq => ⟨trivial, (hbox hq).2⟩
  have hB : IsCompact ((univ : Set X) ×ˢ Icc (-R) R) :=
    isCompact_univ.prod isCompact_Icc
  let U : Fin 2 → Set (X × ℝ) := fun i =>
    univ ×ˢ (if i = 0 then Ioi R else Iio (-R))
  have hUconn (i : Fin 2) : IsPreconnected (U i) := by
    by_cases hi : i = 0
    · simpa only [U, hi, ite_true] using isPreconnected_univ.prod (isPreconnected_Ioi (a := R))
    · simpa only [U, hi, ite_false] using isPreconnected_univ.prod (isPreconnected_Iio (a := -R))
  have hUsub (i : Fin 2) : U i ⊆ Cᶜ := by
    intro q hq hqC
    have hbound := (hslab hqC).2
    by_cases hi : i = 0
    · have hlt : R < q.2 := by simpa only [U, hi, ite_true, mem_Ioi] using hq.2
      exact hlt.not_ge hbound.2
    · have hlt : q.2 < -R := by simpa only [U, hi, ite_false, mem_Iio] using hq.2
      exact hlt.not_ge hbound.1
  have hmeet (i : Fin 3) : ∃ b : Fin 2, (connectedComponentIn Cᶜ (x i) ∩ U b).Nonempty := by
    obtain ⟨q, hq, hout⟩ := noncompact_component_meets_compl hB (x i) (hnc i)
    rcases lt_or_ge q.2 (-R) with hlow | hlow
    · refine ⟨1, q, hq, ?_⟩
      change q ∈ (univ : Set X) ×ˢ Iio (-R)
      exact ⟨trivial, hlow⟩
    · have hhigh : R < q.2 := lt_of_not_ge fun h => hout ⟨trivial, hlow, h⟩
      refine ⟨0, q, hq, ?_⟩
      change q ∈ (univ : Set X) ×ˢ Ioi R
      exact ⟨trivial, hhigh⟩
  choose b hb using hmeet
  have hbinj : Injective b := by
    intro i j hij
    apply hinj
    apply component_eq_of_common_preconnected (hUconn (b i)) (hUsub (b i)) (hb i)
    rw [hij]
    exact hb j
  have hcard := Fintype.card_le_of_injective b hbinj
  norm_num at hcard

private theorem product_zero_component_pos [ConnectedSpace X] (z : X) {t : ℝ} (ht : 0 < t) :
    connectedComponentIn ((univ : Set X) ×ˢ ({0} : Set ℝ))ᶜ (z, t) = univ ×ˢ Ioi 0 := by
  have hbase : (z, t) ∈ ((univ : Set X) ×ˢ ({0} : Set ℝ))ᶜ :=
    fun h => ht.ne' h.2
  have hzero : ∀ q ∈ connectedComponentIn ((univ : Set X) ×ˢ ({0} : Set ℝ))ᶜ (z, t),
      q.2 ≠ 0 := by
    intro q hq heq
    exact connectedComponentIn_subset _ _ hq ⟨trivial, heq⟩
  apply Subset.antisymm
  · intro q hq
    refine ⟨trivial, ?_⟩
    exact isPreconnected_connectedComponentIn.lt_of_ne continuous_snd.continuousOn hzero
      ⟨(z, t), mem_connectedComponentIn hbase, ht⟩ hq
  · apply (isPreconnected_univ.prod (isPreconnected_Ioi (a := (0 : ℝ)))).subset_connectedComponentIn
      (x := (z, t)) ⟨trivial, ht⟩
    intro q hq hC
    exact hq.2.ne' hC.2

private theorem product_zero_component_neg [ConnectedSpace X] (z : X) {t : ℝ} (ht : t < 0) :
    connectedComponentIn ((univ : Set X) ×ˢ ({0} : Set ℝ))ᶜ (z, t) = univ ×ˢ Iio 0 := by
  have hbase : (z, t) ∈ ((univ : Set X) ×ˢ ({0} : Set ℝ))ᶜ :=
    fun h => ht.ne h.2
  have hzero : ∀ q ∈ connectedComponentIn ((univ : Set X) ×ˢ ({0} : Set ℝ))ᶜ (z, t),
      q.2 ≠ 0 := by
    intro q hq heq
    exact connectedComponentIn_subset _ _ hq ⟨trivial, heq⟩
  apply Subset.antisymm
  · intro q hq
    refine ⟨trivial, ?_⟩
    exact isPreconnected_connectedComponentIn.gt_of_ne continuous_snd.continuousOn hzero
      ⟨(z, t), mem_connectedComponentIn hbase, ht⟩ hq
  · apply (isPreconnected_univ.prod (isPreconnected_Iio (a := (0 : ℝ)))).subset_connectedComponentIn
      (x := (z, t)) ⟨trivial, ht⟩
    intro q hq hC
    exact hq.2.ne hC.2

theorem hasExactlyEnds_prod_real_of_compact [T2Space X] [ConnectedSpace X]
    [CompactSpace X] : HasExactlyEnds (X × ℝ) 2 := by
  classical
  refine ⟨?_, hasAtMostTwoEnds_prod_real_of_compact⟩
  obtain ⟨z⟩ := (inferInstance : Nonempty X)
  let C : Set (X × ℝ) := univ ×ˢ {0}
  let x : Fin 2 → X × ℝ := fun i => if i = 0 then (z, 1) else (z, -1)
  have hC : IsCompact C := isCompact_univ.prod isCompact_singleton
  have hc (i : Fin 2) : connectedComponentIn Cᶜ (x i) =
      if i = 0 then univ ×ˢ Ioi 0 else univ ×ˢ Iio 0 := by
    by_cases hi : i = 0
    · simp only [x, hi, ite_true]
      exact product_zero_component_pos z (by norm_num)
    · simp only [x, hi, ite_false]
      exact product_zero_component_neg z (by norm_num)
  refine ⟨C, hC, x, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0 <;> simp [C, x, hi]
  · intro i j hij
    by_contra hne
    fin_cases i <;> fin_cases j
    · exact hne rfl
    · change connectedComponentIn Cᶜ (x 0) = connectedComponentIn Cᶜ (x 1) at hij
      rw [hc 0, hc 1] at hij
      have hmem : (z, (1 : ℝ)) ∈ (univ : Set X) ×ˢ Ioi 0 := ⟨trivial, by norm_num⟩
      have heq : (univ : Set X) ×ˢ Ioi (0 : ℝ) = univ ×ˢ Iio 0 := by simpa using hij
      rw [heq] at hmem
      norm_num at hmem
    · change connectedComponentIn Cᶜ (x 1) = connectedComponentIn Cᶜ (x 0) at hij
      rw [hc 1, hc 0] at hij
      have hmem : (z, (1 : ℝ)) ∈ (univ : Set X) ×ˢ Ioi 0 := ⟨trivial, by norm_num⟩
      have heq : (univ : Set X) ×ˢ Ioi (0 : ℝ) = univ ×ˢ Iio 0 := by simpa using hij.symm
      rw [heq] at hmem
      norm_num at hmem
    · exact hne rfl
  · intro i
    rw [hc i]
    by_cases hi : i = 0
    · rw [ite_eq_left hi]
      apply not_isCompact_closure_of_unbounded_snd_above
      intro R
      exact ⟨(z, max R 0 + 1), ⟨trivial, by change 0 < max R 0 + 1; linarith [le_max_right R 0]⟩,
        by dsimp; linarith [le_max_left R 0]⟩
    · rw [ite_eq_right hi]
      apply not_isCompact_closure_of_unbounded_snd_below
      intro R
      exact ⟨(z, min R 0 - 1), ⟨trivial, by change min R 0 - 1 < 0; linarith [min_le_right R 0]⟩,
        by dsimp; linarith [min_le_left R 0]⟩

end DifferentialGeometry.Geometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Ends/ProductLineEnds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Splitting/TwoEndsScalarBound.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology NNReal ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.HopfRinow

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem exists_metricScalarAt_le_of_nonnegative_ricci_of_two_ends
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hRic : ∀ y : M, ∀ w : TangentSpace I y, 0 ≤ ricciTensor (I := I) g y w w)
    (hends : HasAtLeastEnds M 2) :
    ∃ C : ℝ, ∀ x : M, metricScalarAt (I := I) g x ≤ C := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  by_cases hz : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hz
    let : Subsingleton H := I.injective.subsingleton
    let : DiscreteTopology H := inferInstance
    let : DiscreteTopology M := ChartedSpace.discreteTopology H M
    let : Subsingleton M := subsingleton_of_preconnected_totallyDisconnected
    exact (not_hasAtLeastEnds_of_compact (X := M) (by decide : 0 < 2) hends).elim
  · let : NeZero (Module.finrank ℝ E) := ⟨hz⟩
    let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : T3Space M := inferInstance
    let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    let : CompleteSpace M := hcomplete.complete
    have hEnorm : IsMetricNorm (I := I) (M := M) g := fun x v =>
      tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
    let : MetricSpace M := riemMetricSpace (I := I) (M := M)
    let : ProperSpace M := properSpace_riemMetric (I := I) hcomplete.complete g hEnorm
    obtain ⟨gamma, hgamma⟩ := exists_riemannian_metric_line_of_two_ends g hcomplete hends
    have hiso : Isometry gamma := by
      apply Isometry.of_dist_eq
      intro s t
      rw [riemMetric_dist_eq (I := I),
        ← riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm, hgamma,
        ENNReal.toReal_ofReal (abs_nonneg _), Real.dist_eq]
    let b := busemann (fun t : ℝ≥0 => gamma t)
    have hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b := busemann_contMDiff g hEnorm hRic hiso
    have hunit (p : M) :
        g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1 :=
      (opposite_busemann_gradient_unit g hEnorm hRic hiso p).1
    have hH (p : M) : hessFun (I := I) g b p = 0 :=
      busemann_hessian_eq_zero g hEnorm hRic hiso p
    let N := {p : M // b p = 0}
    let : ConnectedSpace N := affineFunctionZeroLevel_connectedSpace g hEnorm hb hunit hH
    let e : (N × ℝ) ≃ₜ M := affineFunctionZeroLevelHomeomorph g hEnorm hb hunit hH
    by_cases hcompact : CompactSpace N
    · let : CompactSpace N := hcompact
      have hscalarInv (p : M) (t : ℝ) :
          metricScalarAt (I := I) g p =
            metricScalarAt (I := I) g (affineGradientFlow (I := I) g hEnorm b p t) := by
        let Φ := affineGradientFlowDiffeomorph (I := I) g hEnorm hb hunit hH t
        have hmetric : Diffeomorph.pullbackMetric (I := I) g Φ = g := by
          apply SmoothRiemannianMetric.ext_inner
          intro q v w
          rw [Diffeomorph.pullbackMetric_inner]
          exact affineGradientFlow_preserves_metric (I := I) g hEnorm hb hunit hH q v w t
        have hs := DifferentialGeometry.CheegerGromovCompactness.metricScalarAt_pullback
          (I := I) g Φ p
        rw [hmetric] at hs
        exact hs
      let f : N → ℝ := fun p => metricScalarAt (I := I) g p.1
      have hf : Continuous f :=
        (metricScalar_smooth (I := I) (M := M) g).continuous.comp continuous_subtype_val
      obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
      refine ⟨A, ?_⟩
      intro x
      let p : N := ⟨affineGradientFlow (I := I) g hEnorm b x (-b x), by
        rw [affineFunction_flow_eq_add (I := I) g hEnorm hb hunit hH, add_neg_cancel]⟩
      have hscalar : metricScalarAt (I := I) g x = metricScalarAt (I := I) g p.1 :=
        hscalarInv x (-b x)
      calc
        metricScalarAt (I := I) g x = metricScalarAt (I := I) g p.1 := hscalar
        _ ≤ |metricScalarAt (I := I) g p.1| := le_abs_self _
        _ ≤ A := by
          simpa only [f, Real.norm_eq_abs] using hA p (mem_univ p)
    · have hone := hasExactlyEnds_prod_real_of_noncompact hcompact
      exact (hone.2 ((hasAtLeastEnds_homeomorph_iff e 2).mpr hends)).elim

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Splitting/TwoEndsScalarBound.lean ======
