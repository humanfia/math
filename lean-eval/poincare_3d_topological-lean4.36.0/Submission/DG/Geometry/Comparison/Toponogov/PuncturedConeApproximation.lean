-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Convex/Closure.lean, DifferentialGeometry/Topology/MetricSpace/TotallyBounded.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/AngleKernelCompactness.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/Completion.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/RadialDistance.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/RadialNets.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/RadialConeApproximation.lean, DifferentialGeometry/Geometry/Comparison/Toponogov/PuncturedConeApproximation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Tactic.Linarith
import Submission.DG.Geometry.Comparison.Toponogov.AngleKernel
import Submission.DG.Geometry.Geodesic.EquationGerm
import Submission.DG.Geometry.Geodesic.Minimizing.MetricSegmentRegularity
import Submission.DG.Geometry.Comparison.Toponogov.LimitingRadialAngle
import Submission.DG.Geometry.Metric.Distance.Completion
import Submission.DG.Geometry.Comparison.Toponogov.SquaredDistanceDefectConvexity
import Submission.DG.Geometry.Curve.Reparametrization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Submission.DG.Geometry.Metric.ConeDistance

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Convex/Closure.lean ======
section


set_option autoImplicit false
open Set

variable {𝕜 E F : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousConstSMul 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F] [PartialOrder F] [TopologicalSpace F]
  [OrderClosedTopology F] [ContinuousAdd F] [ContinuousConstSMul 𝕜 F]

theorem ConvexOn.closure_of_continuousOn {s : Set E} {f : E → F}
    (hf : ConvexOn 𝕜 s f) (hc : ContinuousOn f (closure s)) :
    ConvexOn 𝕜 (closure s) f := by
  have hs : Convex 𝕜 (closure s) := by
    intro x hx y hy a b ha hb hab
    exact map_mem_closure₂ (f := fun u v : E => a • u + b • v) ((continuous_fst.const_smul a).add
      (continuous_snd.const_smul b)) hx hy (fun u hu v hv => hf.1 hu hv ha hb hab)
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  have hleft : ContinuousOn (fun w : E × E => f (a • w.1 + b • w.2)) (closure (s ×ˢ s)) :=
    hc.comp ((continuous_fst.const_smul a).add (continuous_snd.const_smul b)).continuousOn
      (by intro w hw; rw [closure_prod_eq] at hw; exact hs hw.1 hw.2 ha hb hab)
  have hfst : ContinuousOn (fun w : E × E => f w.1) (closure (s ×ˢ s)) :=
    hc.comp continuous_fst.continuousOn
      (by intro w hw; rw [closure_prod_eq] at hw; exact hw.1)
  have hsnd : ContinuousOn (fun w : E × E => f w.2) (closure (s ×ˢ s)) :=
    hc.comp continuous_snd.continuousOn
      (by intro w hw; rw [closure_prod_eq] at hw; exact hw.2)
  exact le_on_closure (s := s ×ˢ s) (fun w hw => hf.2 hw.1 hw.2 ha hb hab)
    hleft ((hfst.const_smul a).add (hsnd.const_smul b))
    (show (x, y) ∈ closure (s ×ˢ s) by rw [closure_prod_eq]; exact ⟨hx, hy⟩)
end
-- ====== end DifferentialGeometry/Analysis/Convex/Closure.lean ======

-- ====== begin DifferentialGeometry/Topology/MetricSpace/TotallyBounded.lean ======
section


set_option autoImplicit false
open Set

namespace Metric

variable {X : Type*} [PseudoMetricSpace X] {s : Set X}

theorem totallyBounded_of_finset_card_le
    (h : ∀ eps > 0, ∃ N : ℕ, ∀ A : Finset X,
      (A : Set X) ⊆ s → (A : Set X).Pairwise (fun x y => eps ≤ dist x y) → A.card ≤ N) :
    TotallyBounded s := by
  classical
  rw [totallyBounded_iff]
  intro eps heps
  obtain ⟨N, hN⟩ := h eps heps
  by_contra hcover
  have hchoose (A : Finset X) : ∃ x ∈ s, ∀ y ∈ A, eps ≤ dist x y := by
    have hnot : ¬ s ⊆ ⋃ y ∈ (A : Set X), ball y eps :=
      fun hh => hcover ⟨A, A.finite_toSet, hh⟩
    simp only [subset_def, mem_iUnion, mem_ball, not_forall,
      not_exists, not_lt] at hnot
    obtain ⟨x, hx, hxy⟩ := hnot
    exact ⟨x, hx, fun y hy => hxy y hy⟩
  have hsets : ∀ n : ℕ, ∃ A : Finset X, (A : Set X) ⊆ s ∧ A.card = n ∧
      (A : Set X).Pairwise (fun x y => eps ≤ dist x y) := by
    intro n
    induction n with
    | zero =>
      exact ⟨∅, by simpa only [Finset.coe_empty] using (empty_subset s), rfl,
        by simpa only [Finset.coe_empty] using (pairwise_empty (fun x y : X => eps ≤ dist x y))⟩
    | succ n ih =>
      obtain ⟨A, hAs, hcard, hpair⟩ := ih
      obtain ⟨x, hxs, hx⟩ := hchoose A
      have hxA : x ∉ A := by
        intro hxA
        have hh := hx x hxA
        rw [dist_self] at hh
        exact (not_le.mpr heps) hh
      refine ⟨insert x A, ?_, by simp only [Finset.card_insert_of_notMem hxA, hcard], ?_⟩
      · simpa only [Finset.coe_insert] using insert_subset hxs hAs
      · rw [Finset.coe_insert]
        exact Set.pairwise_insert.mpr ⟨hpair, fun y hy _ => ⟨hx y hy,
          by rw [dist_comm]; exact hx y hy⟩⟩
  obtain ⟨A, hAs, hcard, hpair⟩ := hsets (N + 1)
  have hle := hN A hAs hpair
  rw [hcard] at hle
  exact Nat.not_succ_le_self N hle


theorem totallyBounded_univ_iff_finset_net {α : Type*} [PseudoMetricSpace α] :
    TotallyBounded (univ : Set α) ↔
      ∀ ε > 0, ∃ t : Finset α, ∀ x : α, ∃ y ∈ t, dist x y < ε := by
  constructor
  · intro h ε hε
    obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp h (ε / 2) (half_pos hε)
    refine ⟨ht.toFinset, fun x => ?_⟩
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hcov (mem_univ x))
    obtain ⟨hyt, hxy⟩ := mem_iUnion.mp hy
    exact ⟨y, ht.mem_toFinset.mpr hyt, by
      rw [Metric.mem_ball] at hxy
      linarith⟩
  · intro h
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨t, ht⟩ := h ε hε
    refine ⟨(t : Set α), t.finite_toSet, fun x _ => ?_⟩
    obtain ⟨y, hyt, hxy⟩ := ht x
    exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨by simpa using hyt,
      by rw [Metric.mem_ball]; exact hxy⟩⟩

theorem compactSpace_completion_of_totallyBounded {α : Type*} [PseudoMetricSpace α]
    (h : TotallyBounded (univ : Set α)) :
    CompactSpace (UniformSpace.Completion α) := by
  have htb : TotallyBounded (univ : Set (UniformSpace.Completion α)) := by
    rw [Metric.totallyBounded_iff] at h ⊢
    intro ε hε
    obtain ⟨t, ht, hcov⟩ := h (ε / 2) (half_pos hε)
    refine ⟨(fun x : α => (x : UniformSpace.Completion α)) '' t, ht.image _, ?_⟩
    intro z _
    obtain ⟨x, hx⟩ :=
      (UniformSpace.Completion.denseRange_coe (α := α)).exists_dist_lt z (half_pos hε)
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hcov (mem_univ x))
    obtain ⟨hyt, hxy⟩ := mem_iUnion.mp hy
    refine mem_iUnion.mpr ⟨(y : UniformSpace.Completion α), mem_iUnion.mpr
      ⟨⟨y, hyt, rfl⟩, ?_⟩⟩
    rw [Metric.mem_ball] at hxy ⊢
    have htri := dist_triangle z (x : UniformSpace.Completion α)
      (y : UniformSpace.Completion α)
    rw [UniformSpace.Completion.dist_eq] at htri
    linarith
  exact isCompact_univ_iff.mp
    (isCompact_iff_totallyBounded_isComplete.mpr ⟨htb, isComplete_univ⟩)

end Metric
end
-- ====== end DifferentialGeometry/Topology/MetricSpace/TotallyBounded.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/AngleKernelCompactness.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology

namespace DifferentialGeometry.Toponogov

variable {ι : Type*}

theorem AngleKernel.totallyBounded_iff_finset_angle_net (K : AngleKernel ι) :
    let _ := K.metricSpace
    TotallyBounded (univ : Set (Quotient K.setoid)) ↔
      ∀ eps > 0, ∃ A : Finset ι, ∀ i, ∃ a ∈ A, K.angle a i < eps := by
  classical
  let _ := K.metricSpace
  change TotallyBounded (univ : Set (Quotient K.setoid)) ↔ _
  rw [Metric.totallyBounded_univ_iff_finset_net]
  choose rep hrep using K.classOf_surjective
  constructor
  · intro h eps heps
    obtain ⟨S, hS⟩ := h eps heps
    refine ⟨S.image rep, fun i => ?_⟩
    obtain ⟨q, hq, hd⟩ := hS (K.classOf i)
    refine ⟨rep q, Finset.mem_image.mpr ⟨q, hq, rfl⟩, ?_⟩
    have heq : K.angle (rep q) i = Dist.dist q (K.classOf i) := by
      change K.dist (K.classOf (rep q)) (K.classOf i) = _
      rw [hrep]
      rfl
    rw [heq, _root_.dist_comm]
    exact hd
  · intro h eps heps
    obtain ⟨A, hA⟩ := h eps heps
    refine ⟨A.image K.classOf, fun q => ?_⟩
    obtain ⟨i, rfl⟩ := K.classOf_surjective q
    obtain ⟨a, ha, hd⟩ := hA i
    refine ⟨K.classOf a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, ?_⟩
    rw [_root_.dist_comm]
    exact hd

end DifferentialGeometry.Toponogov
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/AngleKernelCompactness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/Completion.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Toponogov
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem smooth_geodesic_rescale
    (g : SmoothRiemannianMetric I M) (gamma : ℝ → M)
    (hsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma)
    (hgeo : IsGeodesicOn g gamma (Icc (0 : ℝ) 1))
    {L : ℝ} (hL : 0 < L)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      g.inner (gamma t) (mfderiv 𝓘(ℝ, ℝ) I gamma t 1)
        (mfderiv 𝓘(ℝ, ℝ) I gamma t 1) = L ^ 2) :
    let eta : ℝ → M := fun t => gamma (L⁻¹ * t + 0)
    ContMDiff 𝓘(ℝ, ℝ) I ∞ eta ∧ IsGeodesicOn g eta (Icc 0 L) ∧
      ∀ t ∈ Icc 0 L, g.inner (eta t) (mfderiv 𝓘(ℝ, ℝ) I eta t 1)
        (mfderiv 𝓘(ℝ, ℝ) I eta t 1) = 1 := by
  have harg {t : ℝ} (ht : t ∈ Icc 0 L) : L⁻¹ * t + 0 ∈ Icc (0 : ℝ) 1 := by
    rw [add_zero, inv_mul_eq_div]
    exact ⟨div_nonneg ht.1 hL.le, (div_le_one hL).mpr ht.2⟩
  refine ⟨hsmooth.comp ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff,
    fun t ht => isGeodesicOn_comp_affine (c := L⁻¹) (d := 0) hgeo t (harg ht), ?_⟩
  intro t ht
  have hd := mfderiv_comp_affine_apply_one t L⁻¹ 0
    (hsmooth.mdifferentiable (by decide)).mdifferentiableAt
  have hd' : mfderiv 𝓘(ℝ, ℝ) I (fun u => gamma (L⁻¹ * u + 0)) t 1 =
      L⁻¹ • mfderiv 𝓘(ℝ, ℝ) I gamma (L⁻¹ * t + 0) 1 := hd
  change g.inner (gamma (L⁻¹ * t + 0))
    (mfderiv 𝓘(ℝ, ℝ) I (fun u => gamma (L⁻¹ * u + 0)) t 1)
    (mfderiv 𝓘(ℝ, ℝ) I (fun u => gamma (L⁻¹ * u + 0)) t 1) = 1
  rw [hd', gInner_smul_self, hspeed _ (harg ht), ← mul_pow, inv_mul_cancel₀ hL.ne', one_pow]

private theorem unitSpeedGeodesicOn_Ioo_of_smooth_geodesic [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {beta : ℝ → M} {L : ℝ}
    (hsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ beta)
    (hgeo : IsGeodesicOn g beta (Icc 0 L))
    (hunit : ∀ t ∈ Icc 0 L, g.inner (beta t) (mfderiv 𝓘(ℝ, ℝ) I beta t 1)
      (mfderiv 𝓘(ℝ, ℝ) I beta t 1) = 1) :
    UnitSpeedGeodesicOn g beta (Ioo 0 L) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ⟨hsmooth.continuous.continuousOn, hsmooth.contMDiffOn, ?_,
    fun t ht => hunit t ⟨ht.1.le, ht.2.le⟩⟩
  intro t ht
  have h := isGeodesicAt_of_isGeodesicOn g (Icc_mem_nhds ht.1 ht.2) hgeo
    hsmooth.continuous.continuousOn
  simpa only [sub_self, add_comm] using isGeodesicAt_comp_add h t

private theorem nonempty_connector_of_constant_speed_geodesic
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {p q : M} (gamma : ℝ → M) (hstart : gamma 0 = p) (hend : gamma 1 = q)
    (hsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma)
    (hgeo : IsGeodesicOn g gamma (Icc (0 : ℝ) 1))
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      g.inner (gamma t) (mfderiv 𝓘(ℝ, ℝ) I gamma t 1)
        (mfderiv 𝓘(ℝ, ℝ) I gamma t 1) = dist p q ^ 2) :
    Nonempty (RealizedMinimizingConnector g p q) := by
  by_cases heq : p = q
  · rcases heq with rfl
    refine ⟨⟨fun _ => p, 0, le_rfl, rfl, rfl, contMDiffOn_const,
      (isGeodesic_const g p).isGeodesicOn _, ?_, ?_⟩⟩
    · intro t ht
      exact False.elim (lt_asymm ht.1 ht.2)
    · rw [riemannianEDistOf_self, ENNReal.ofReal_zero]
  let L := dist p q
  have hL : 0 < L := dist_pos.mpr heq
  let eta (t : ℝ) := gamma (L⁻¹ * t + 0)
  obtain ⟨heta, hge, hue⟩ := smooth_geodesic_rescale g gamma hsmooth hgeo hL hspeed
  refine ⟨⟨eta, L, hL.le, ?_, ?_, (heta.of_le (by decide)).contMDiffOn,
    hge, fun t ht => hue t ⟨ht.1.le, ht.2.le⟩, ?_⟩⟩
  · simpa only [eta, mul_zero, add_zero] using hstart
  · simpa only [eta, inv_mul_cancel₀ hL.ne', add_zero] using hend
  · exact (hmetric p q).symm.trans (edist_dist p q)

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]

theorem nonempty_realizedMinimizingConnector_of_completion_point_avoidance
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {z : UniformSpace.Completion M} (hz : z ∉ range (fun x : M => (x : UniformSpace.Completion M)))
    {r : ℝ} (hcompact : IsCompact (Metric.closedBall z r))
    (hcover : Metric.closedBall z r ⊆ insert z (range (fun x : M => (x : UniformSpace.Completion M))))
    (havoid : ∀ (beta : ℝ → UniformSpace.Completion M) (u v w : ℝ), u < v → v < w →
      (∀ s ∈ Icc u w, ∀ t ∈ Icc u w, dist (beta s) (beta t) = |s - t|) → beta v ≠ z)
    {p q : M} (hp : dist (p : UniformSpace.Completion M) z < r / 3)
    (hq : dist (q : UniformSpace.Completion M) z < r / 3) :
    Nonempty (RealizedMinimizingConnector g p q) := by
  obtain ⟨gamma, hstart, hend, hsmooth, _, _, _, hgeo, hspeed⟩ :=
    exists_smooth_geodesic_minimizer_of_completion_point_avoidance
      g hmetric hz hcompact hcover havoid hp hq
  exact nonempty_connector_of_constant_speed_geodesic g hmetric gamma hstart hend hsmooth hgeo hspeed

theorem convexOn_squared_distance_defect_of_completion_point_avoidance
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (hsec : HasNonnegativeSectionalCurvature g)
    {z : UniformSpace.Completion M} (hz : z ∉ range (fun x : M => (x : UniformSpace.Completion M)))
    {r : ℝ} (hcompact : IsCompact (Metric.closedBall z r))
    (hcover : Metric.closedBall z r ⊆ insert z (range (fun x : M => (x : UniformSpace.Completion M))))
    (havoid : ∀ (beta : ℝ → UniformSpace.Completion M) (u v w : ℝ), u < v → v < w →
      (∀ s ∈ Icc u w, ∀ t ∈ Icc u w, dist (beta s) (beta t) = |s - t|) → beta v ≠ z)
    {p : M} (hp : dist (p : UniformSpace.Completion M) z < r / 3)
    {beta : ℝ → M} {J : Set ℝ} (hJ : Convex ℝ J)
    (hbeta : UnitSpeedGeodesicOn g beta J)
    (hsmall : ∀ t ∈ J, dist (beta t : UniformSpace.Completion M) z < r / 3) :
    ConvexOn ℝ J (fun t => t ^ 2 - dist p (beta t) ^ 2) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hconnectors : RealizedConnectors g p beta J := fun t ht =>
    nonempty_realizedMinimizingConnector_of_completion_point_avoidance
      g hmetric hz hcompact hcover havoid hp (hsmall t ht)
  have hdist (x y : M) : riemannianDistance g x y = dist x y := by
    unfold riemannianDistance
    rw [← hmetric, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have h := squaredDistanceDefect_convexOn_of_realizedConnectors g hsec p beta J hJ hbeta hconnectors
  change ConvexOn ℝ J (fun t => t ^ 2 - riemannianDistance g p (beta t) ^ 2) at h
  simpa only [hdist] using h

theorem convexOn_squared_distance_defect_at_missing_completion_point
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (hsec : HasNonnegativeSectionalCurvature g)
    {z : UniformSpace.Completion M} (hz : z ∉ range (fun x : M => (x : UniformSpace.Completion M)))
    {r : ℝ} (hr : 0 < r) (hcompact : IsCompact (Metric.closedBall z r))
    (hcover : Metric.closedBall z r ⊆ insert z (range (fun x : M => (x : UniformSpace.Completion M))))
    (havoid : ∀ (beta : ℝ → UniformSpace.Completion M) (u v w : ℝ), u < v → v < w →
      (∀ s ∈ Icc u w, ∀ t ∈ Icc u w, dist (beta s) (beta t) = |s - t|) → beta v ≠ z)
    {beta : ℝ → M} {J : Set ℝ} (hJ : Convex ℝ J)
    (hbeta : UnitSpeedGeodesicOn g beta J)
    (hsmall : ∀ t ∈ J, dist (beta t : UniformSpace.Completion M) z < r / 3) :
    ConvexOn ℝ J (fun t => t ^ 2 - dist z (beta t : UniformSpace.Completion M) ^ 2) := by
  let l : Filter M := comap (fun p : M => (p : UniformSpace.Completion M)) (𝓝 z)
  let _ : l.NeBot := UniformSpace.Completion.isDenseInducing_coe.comap_nhds_neBot z
  have hpT : Tendsto (fun p : M => (p : UniformSpace.Completion M)) l (𝓝 z) := tendsto_comap
  have hnear : ∀ᶠ p : M in l, dist (p : UniformSpace.Completion M) z < r / 3 := by
    have h := (hpT.dist (tendsto_const_nhds (x := z))).eventually
      (gt_mem_nhds (show dist z z < r / 3 by rw [dist_self]; positivity))
    exact h
  have hF (t : ℝ) : Tendsto (fun p : M => t ^ 2 - dist p (beta t) ^ 2) l
      (𝓝 (t ^ 2 - dist z (beta t : UniformSpace.Completion M) ^ 2)) := by
    have hd := hpT.dist (tendsto_const_nhds (x := (beta t : UniformSpace.Completion M)))
    simpa only [UniformSpace.Completion.dist_eq] using tendsto_const_nhds.sub (hd.pow 2)
  refine ⟨hJ, ?_⟩
  intro s hs t ht a b ha hb hab
  simp only [smul_eq_mul]
  apply le_of_tendsto_of_tendsto (hF (a * s + b * t))
    (((hF s).const_mul a).add ((hF t).const_mul b))
  filter_upwards [hnear] with p hp
  have hconv := convexOn_squared_distance_defect_of_completion_point_avoidance
    g hmetric hsec hz hcompact hcover havoid hp hJ hbeta hsmall
  exact hconv.2 hs ht ha hb hab

theorem dist_sq_ge_interpolation_at_missing_completion_point
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (hsec : HasNonnegativeSectionalCurvature g)
    {z : UniformSpace.Completion M} (hz : z ∉ range (fun x : M => (x : UniformSpace.Completion M)))
    {r : ℝ} (hr : 0 < r) (hcompact : IsCompact (Metric.closedBall z r))
    (hcover : Metric.closedBall z r ⊆ insert z (range (fun x : M => (x : UniformSpace.Completion M))))
    (havoid : ∀ (beta : ℝ → UniformSpace.Completion M) (u v w : ℝ), u < v → v < w →
      (∀ s ∈ Icc u w, ∀ t ∈ Icc u w, dist (beta s) (beta t) = |s - t|) → beta v ≠ z)
    {beta : ℝ → M} {L : ℝ} (hL : 0 ≤ L)
    (hbeta : UnitSpeedGeodesicOn g beta (Icc 0 L))
    (hsmall : ∀ t ∈ Icc 0 L, dist (beta t : UniformSpace.Completion M) z < r / 3)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (1 - u) * dist z (beta 0 : UniformSpace.Completion M) ^ 2 +
      u * dist z (beta L : UniformSpace.Completion M) ^ 2 - u * (1 - u) * L ^ 2 ≤
        dist z (beta (u * L) : UniformSpace.Completion M) ^ 2 := by
  have hconv := convexOn_squared_distance_defect_at_missing_completion_point
    g hmetric hsec hz hr hcompact hcover havoid (convex_Icc 0 L) hbeta hsmall
  have h := hconv.2 (show (0 : ℝ) ∈ Icc 0 L from ⟨le_rfl, hL⟩)
    (show L ∈ Icc 0 L from ⟨hL, le_rfl⟩)
    (sub_nonneg.mpr hu.2) hu.1 (show 1 - u + u = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  nlinarith only [h]

theorem exists_minimizing_geodesic_with_completion_comparison
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (hsec : HasNonnegativeSectionalCurvature g)
    {z : UniformSpace.Completion M} (hz : z ∉ range (fun x : M => (x : UniformSpace.Completion M)))
    {r : ℝ} (hcompact : IsCompact (Metric.closedBall z r))
    (hcover : Metric.closedBall z r ⊆ insert z (range (fun x : M => (x : UniformSpace.Completion M))))
    (havoid : ∀ (beta : ℝ → UniformSpace.Completion M) (u v w : ℝ), u < v → v < w →
      (∀ s ∈ Icc u w, ∀ t ∈ Icc u w, dist (beta s) (beta t) = |s - t|) → beta v ≠ z)
    {p q : M} (hpq : p ≠ q)
    (hp : dist (p : UniformSpace.Completion M) z < r / 10)
    (hq : dist (q : UniformSpace.Completion M) z < r / 10) :
    ∃ beta : ℝ → M, beta 0 = p ∧ beta (dist p q) = q ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ beta ∧
      UnitSpeedGeodesicOn g beta (Ioo 0 (dist p q)) ∧
      (∀ s ∈ Icc 0 (dist p q), ∀ t ∈ Icc 0 (dist p q), dist (beta s) (beta t) = |s - t|) ∧
      (∀ t ∈ Icc 0 (dist p q), dist (beta t : UniformSpace.Completion M) z < r / 3) ∧
      ConvexOn ℝ (Icc 0 (dist p q))
        (fun t => t ^ 2 - dist z (beta t : UniformSpace.Completion M) ^ 2) := by
  have hr : 0 < r := by linarith only [hp, dist_nonneg (x := (p : UniformSpace.Completion M)) (y := z)]
  obtain ⟨gamma, hstart, hend, hsmooth, _, _, hsub, hgeo, hspeed⟩ :=
    exists_smooth_geodesic_minimizer_of_completion_point_avoidance g hmetric hz hcompact hcover havoid (p := p) (q := q)
      (by linarith only [hp, hr]) (by linarith only [hq, hr])
  let L := dist p q
  have hL : 0 < L := dist_pos.mpr hpq
  let Lnn : ℝ≥0 := ⟨L, hL.le⟩
  have hLip : LipschitzOnWith Lnn gamma (Icc (0 : ℝ) 1) :=
    lipschitzOnWith_of_subinterval_lengths g hmetric
      (hsmooth.of_le (by decide)).contMDiffOn dist_nonneg le_rfl hsub
  have hfLip : LipschitzWith Lnn (fun t : Icc (0 : ℝ) 1 => gamma t) :=
    LipschitzWith.of_dist_le_mul (fun t u => hLip.dist_le_mul t t.property u u.property)
  have hnorm := Metric.dist_eq_mul_of_lipschitz_interval
    (fun t : Icc (0 : ℝ) 1 => gamma t) hfLip
    (show dist (gamma 0) (gamma 1) = Lnn by rw [hstart, hend]; rfl)
  have hsmallGamma (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (gamma t : UniformSpace.Completion M) z < r / 3 := by
    have hb := hLip.dist_le_mul t ht 0 (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    rw [hstart, Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at hb
    change dist (gamma t) p ≤ L * t at hb
    have hb' := hb.trans (mul_le_of_le_one_right hL.le ht.2)
    have htri := dist_triangle (gamma t : UniformSpace.Completion M) (p : UniformSpace.Completion M) z
    rw [UniformSpace.Completion.dist_eq] at htri
    have hpqBound := dist_triangle (p : UniformSpace.Completion M) z (q : UniformSpace.Completion M)
    rw [UniformSpace.Completion.dist_eq, dist_comm z] at hpqBound
    change L ≤ dist (p : UniformSpace.Completion M) z + dist (q : UniformSpace.Completion M) z at hpqBound
    linarith only [htri, hb', hpqBound, hp, hq, hr]
  let beta (t : ℝ) := gamma (L⁻¹ * t + 0)
  obtain ⟨hsmoothBeta, hgeoBeta, hunitBeta⟩ := smooth_geodesic_rescale g gamma hsmooth hgeo hL hspeed
  have harg {t : ℝ} (ht : t ∈ Icc 0 L) : L⁻¹ * t + 0 ∈ Icc (0 : ℝ) 1 := by
    rw [add_zero, inv_mul_eq_div]
    exact ⟨div_nonneg ht.1 hL.le, (div_le_one hL).mpr ht.2⟩
  have hsmallBeta (t : ℝ) (ht : t ∈ Icc 0 L) :
      dist (beta t : UniformSpace.Completion M) z < r / 3 := hsmallGamma _ (harg ht)
  have hunit : UnitSpeedGeodesicOn g beta (Ioo 0 L) :=
    unitSpeedGeodesicOn_Ioo_of_smooth_geodesic g hsmoothBeta hgeoBeta hunitBeta
  have hconv := convexOn_squared_distance_defect_at_missing_completion_point
    g hmetric hsec hz hr hcompact hcover havoid (convex_Ioo 0 L) hunit
    (fun t ht => hsmallBeta t ⟨ht.1.le, ht.2.le⟩)
  have hcont : Continuous (fun t => t ^ 2 - dist z (beta t : UniformSpace.Completion M) ^ 2) :=
    (continuous_id.fun_pow 2).sub ((continuous_const.dist
      ((UniformSpace.Completion.continuous_coe M).comp hsmoothBeta.continuous)).pow 2)
  have hclosed := hconv.closure_of_continuousOn hcont.continuousOn
  rw [closure_Ioo hL.ne] at hclosed
  refine ⟨beta, ?_, ?_, hsmoothBeta, hunit, ?_, hsmallBeta, hclosed⟩
  · simpa only [beta, mul_zero, add_zero] using hstart
  · change gamma (L⁻¹ * L + 0) = q
    simpa only [inv_mul_cancel₀ hL.ne', add_zero] using hend
  · intro t ht u hu
    have hd := hnorm ⟨L⁻¹ * t + 0, harg ht⟩ ⟨L⁻¹ * u + 0, harg hu⟩
    change dist (beta t) (beta u) = L * |(L⁻¹ * t + 0) - (L⁻¹ * u + 0)| at hd
    rw [add_zero, add_zero, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hL),
      ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at hd
    exact hd

private theorem unitSpeedGeodesicOn_of_dist_eq
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {beta : ℝ → M} {J : Set ℝ} (hJ : IsOpen J)
    (hdist : ∀ s ∈ J, ∀ t ∈ J, dist (beta s) (beta t) = |s - t|) :
    UnitSpeedGeodesicOn g beta J := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hpoint (t : ℝ) (ht : t ∈ J) :
      ContMDiffAt 𝓘(ℝ, ℝ) I ∞ beta t ∧ HasGeodesicEquationAt g beta t ∧
      g.inner (beta t) (mfderiv 𝓘(ℝ, ℝ) I beta t 1) (mfderiv 𝓘(ℝ, ℝ) I beta t 1) = 1 := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds ht)
    have hmem (s : ℝ) (hs : s ∈ Icc (-(r / 2)) (r / 2)) : t + s ∈ J := by
      apply hball
      change |t + s - t| < r
      rw [add_sub_cancel_left]
      exact (abs_le.mpr hs).trans_lt (half_lt_self hr)
    apply contMDiffAt_and_geodesicEquationAt_of_metric_segment g hmetric beta t (half_pos hr)
    intro s hs v hv
    rw [hdist _ (hmem s hs) _ (hmem v hv)]
    congr 1
    ring
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ beta J :=
    fun t ht => (hpoint t ht).1.contMDiffWithinAt
  have hgeo : IsGeodesicOn g beta J := fun t ht => (hpoint t ht).2.1
  refine ⟨hsmooth.continuousOn, hsmooth.mono interior_subset, ?_, fun t ht => (hpoint t ht).2.2⟩
  intro t ht
  have h := isGeodesicAt_of_isGeodesicOn g (hJ.mem_nhds ht) hgeo hsmooth.continuousOn
  simpa only [sub_self, add_comm] using isGeodesicAt_comp_add h t

private theorem convexOn_squared_distance_defect_along_completion_segment_regular_center
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (hsec : HasNonnegativeSectionalCurvature g)
    {z : UniformSpace.Completion M} (hz : z ∉ range (fun x : M => (x : UniformSpace.Completion M)))
    {r : ℝ} (hcompact : IsCompact (Metric.closedBall z r))
    (hcover : Metric.closedBall z r ⊆ insert z (range (fun x : M => (x : UniformSpace.Completion M))))
    (havoid : ∀ (beta : ℝ → UniformSpace.Completion M) (u v w : ℝ), u < v → v < w →
      (∀ s ∈ Icc u w, ∀ t ∈ Icc u w, dist (beta s) (beta t) = |s - t|) → beta v ≠ z)
    {p : M} (hp : dist (p : UniformSpace.Completion M) z < r / 3)
    {gamma : ℝ → UniformSpace.Completion M} {L : ℝ} (hL : 0 < L) (hLr : L < r / 3)
    (hzero : gamma 0 = z)
    (hdist : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (gamma s) (gamma t) = |s - t|) :
    ConvexOn ℝ (Icc 0 L) (fun t => t ^ 2 - dist (p : UniformSpace.Completion M) (gamma t) ^ 2) := by
  classical
  have hrad (t : ℝ) (ht : t ∈ Icc 0 L) : dist (gamma t) z = t := by
    simpa only [hzero, sub_zero, abs_of_nonneg ht.1] using hdist t ht 0 ⟨le_rfl, hL.le⟩
  have hregular (t : ℝ) (ht : t ∈ Ioc 0 L) : ∃ x : M, (x : UniformSpace.Completion M) = gamma t := by
    have hball : gamma t ∈ Metric.closedBall z r := by
      change dist (gamma t) z ≤ r
      rw [hrad t ⟨ht.1.le, ht.2⟩]
      linarith only [ht.2, hLr, hL]
    rcases hcover hball with heq | hreg
    · have h := hrad t ⟨ht.1.le, ht.2⟩
      rw [heq, dist_self] at h
      exact False.elim (ht.1.ne' h.symm)
    · exact hreg
  let beta (t : ℝ) : M := if ht : t ∈ Ioc 0 L then (hregular t ht).choose else p
  have hbeta (t : ℝ) (ht : t ∈ Ioc 0 L) : (beta t : UniformSpace.Completion M) = gamma t := by
    dsimp only [beta]
    rw [dite_eq_left ht]
    exact (hregular t ht).choose_spec
  have hunit : UnitSpeedGeodesicOn g beta (Ioo 0 L) := by
    apply unitSpeedGeodesicOn_of_dist_eq g hmetric isOpen_Ioo
    intro s hs t ht
    rw [← UniformSpace.Completion.dist_eq, hbeta s ⟨hs.1, hs.2.le⟩, hbeta t ⟨ht.1, ht.2.le⟩]
    exact hdist s ⟨hs.1.le, hs.2.le⟩ t ⟨ht.1.le, ht.2.le⟩
  have hsmall (t : ℝ) (ht : t ∈ Ioo 0 L) : dist (beta t : UniformSpace.Completion M) z < r / 3 := by
    rw [hbeta t ⟨ht.1, ht.2.le⟩, hrad t ⟨ht.1.le, ht.2.le⟩]
    exact ht.2.trans hLr
  have hconv := convexOn_squared_distance_defect_of_completion_point_avoidance
    g hmetric hsec hz hcompact hcover havoid hp (convex_Ioo 0 L) hunit hsmall
  have hconv' : ConvexOn ℝ (Ioo 0 L)
      (fun t => t ^ 2 - dist (p : UniformSpace.Completion M) (gamma t) ^ 2) := by
    apply hconv.congr
    intro t ht
    dsimp only
    rw [← hbeta t ⟨ht.1, ht.2.le⟩, UniformSpace.Completion.dist_eq]
  have hLip : LipschitzOnWith 1 gamma (Icc 0 L) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [hdist s hs t ht, Real.dist_eq, NNReal.coe_one, one_mul]
  have hcont : ContinuousOn (fun t => t ^ 2 - dist (p : UniformSpace.Completion M) (gamma t) ^ 2)
      (closure (Ioo 0 L)) := by
    rw [closure_Ioo hL.ne]
    have hd : ContinuousOn (fun t => dist (p : UniformSpace.Completion M) (gamma t)) (Icc 0 L) :=
      fun t ht => tendsto_const_nhds.dist (hLip.continuousOn t ht)
    exact (continuousOn_id.pow 2).sub (hd.pow 2)
  simpa only [closure_Ioo hL.ne] using hconv'.closure_of_continuousOn hcont

theorem convexOn_squared_distance_defect_along_completion_segment
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (hsec : HasNonnegativeSectionalCurvature g)
    {z : UniformSpace.Completion M} (hz : z ∉ range (fun x : M => (x : UniformSpace.Completion M)))
    {r : ℝ} (hcompact : IsCompact (Metric.closedBall z r))
    (hcover : Metric.closedBall z r ⊆ insert z (range (fun x : M => (x : UniformSpace.Completion M))))
    (havoid : ∀ (beta : ℝ → UniformSpace.Completion M) (u v w : ℝ), u < v → v < w →
      (∀ s ∈ Icc u w, ∀ t ∈ Icc u w, dist (beta s) (beta t) = |s - t|) → beta v ≠ z)
    {p : UniformSpace.Completion M} (hp : dist p z < r / 3)
    {gamma : ℝ → UniformSpace.Completion M} {L : ℝ} (hL : 0 < L) (hLr : L < r / 3)
    (hzero : gamma 0 = z)
    (hdist : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (gamma s) (gamma t) = |s - t|) :
    ConvexOn ℝ (Icc 0 L) (fun t => t ^ 2 - dist p (gamma t) ^ 2) := by
  by_cases hpz : p = z
  · subst p
    apply (convexOn_const (0 : ℝ) (convex_Icc 0 L)).congr
    intro t ht
    have hd := hdist 0 ⟨le_rfl, hL.le⟩ t ht
    rw [hzero, zero_sub, abs_neg, abs_of_nonneg ht.1] at hd
    dsimp only
    rw [hd, sub_self]
  · have hpball : p ∈ Metric.closedBall z r := by
      change dist p z ≤ r
      linarith only [hp, hLr, hL]
    rcases hcover hpball with heq | ⟨q, hq⟩
    · exact False.elim (hpz heq)
    · subst p
      exact convexOn_squared_distance_defect_along_completion_segment_regular_center
        g hmetric hsec hz hcompact hcover havoid hp hL hLr hzero hdist

private theorem comparisonAngle_shorten_first_of_completion_segment
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (hsec : HasNonnegativeSectionalCurvature g)
    {z : UniformSpace.Completion M} (hz : z ∉ range (fun x : M => (x : UniformSpace.Completion M)))
    {r : ℝ} (hcompact : IsCompact (Metric.closedBall z r))
    (hcover : Metric.closedBall z r ⊆ insert z (range (fun x : M => (x : UniformSpace.Completion M))))
    (havoid : ∀ (beta : ℝ → UniformSpace.Completion M) (u v w : ℝ), u < v → v < w →
      (∀ s ∈ Icc u w, ∀ t ∈ Icc u w, dist (beta s) (beta t) = |s - t|) → beta v ≠ z)
    {p : UniformSpace.Completion M} {b : ℝ} (hb : 0 < b) (hbr : b < r / 3) (hp : dist p z = b)
    {gamma : ℝ → UniformSpace.Completion M} {L : ℝ} (hL : 0 < L) (hLr : L < r / 3)
    (hzero : gamma 0 = z)
    (hdist : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (gamma s) (gamma t) = |s - t|)
    {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ L) :
    comparisonAngle a₂ b (dist (gamma a₂) p) ≤ comparisonAngle a₁ b (dist (gamma a₁) p) := by
  let F : ℝ → ℝ := fun s => s ^ 2 + b ^ 2 - dist (gamma s) p ^ 2
  have hbase := convexOn_squared_distance_defect_along_completion_segment g hmetric hsec
    hz hcompact hcover havoid (hp.trans_lt hbr) hL hLr hzero hdist
  have hF : ConvexOn ℝ (Icc 0 L) F := by
    convert! hbase.add_const (b ^ 2) using 1
    funext s
    dsimp only [F, Pi.add_apply]
    rw [dist_comm p]
    ring
  have hzeroF : F 0 = 0 := by
    dsimp only [F]
    rw [hzero, dist_comm z, hp]
    ring
  have hratio := Geometry.Comparison.Toponogov.convex_quotient_mono hF hzeroF ha₁ ha₁₂ ha₂
  have hdiv := div_le_div_of_nonneg_right hratio (by positivity : 0 ≤ 2 * b)
  dsimp only [comparisonAngle]
  apply Real.arccos_le_arccos
  convert! hdiv using 1 <;> dsimp only [F, comparisonCosine] <;> ring

theorem radialComparisonAngle_nonincreasing_of_completion_segments
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (hsec : HasNonnegativeSectionalCurvature g)
    {z : UniformSpace.Completion M} (hz : z ∉ range (fun x : M => (x : UniformSpace.Completion M)))
    {r : ℝ} (hcompact : IsCompact (Metric.closedBall z r))
    (hcover : Metric.closedBall z r ⊆ insert z (range (fun x : M => (x : UniformSpace.Completion M))))
    (havoid : ∀ (beta : ℝ → UniformSpace.Completion M) (u v w : ℝ), u < v → v < w →
      (∀ s ∈ Icc u w, ∀ t ∈ Icc u w, dist (beta s) (beta t) = |s - t|) → beta v ≠ z)
    {ι : Type*} {L : ι → ℝ} {gamma : ι → ℝ → UniformSpace.Completion M}
    (hL : ∀ i, 0 < L i) (hLr : ∀ i, L i < r / 3) (hzero : ∀ i, gamma i 0 = z)
    (hdist : ∀ i, ∀ s ∈ Icc 0 (L i), ∀ t ∈ Icc 0 (L i), dist (gamma i s) (gamma i t) = |s - t|)
    (i j : ι) :
    CoordinatewiseNonincreasingOn (L i) (L j) (radialComparisonAngle gamma i j) := by
  have hrad (k : ι) (t : ℝ) (ht : t ∈ Ioc 0 (L k)) : dist (gamma k t) z = t := by
    simpa only [hzero k, sub_zero, abs_of_pos ht.1] using
      hdist k t ⟨ht.1.le, ht.2⟩ 0 ⟨le_rfl, (hL k).le⟩
  constructor
  · intro s₁ s₂ t hs₁ hs₂ ht hs
    exact comparisonAngle_shorten_first_of_completion_segment g hmetric hsec hz hcompact hcover havoid
      ht.1 (ht.2.trans_lt (hLr j)) (hrad j t ht) (hL i) (hLr i) (hzero i) (hdist i) hs₁.1 hs hs₂.2
  · intro s t₁ t₂ hs ht₁ ht₂ ht
    have h := comparisonAngle_shorten_first_of_completion_segment g hmetric hsec hz hcompact hcover havoid
      hs.1 (hs.2.trans_lt (hLr i)) (hrad i s hs) (hL j) (hLr j) (hzero j) (hdist j) ht₁.1 ht ht₂.2
    simpa only [radialComparisonAngle, comparisonAngle_comm, dist_comm] using h


end DifferentialGeometry.Toponogov
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/Completion.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/RadialDistance.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology

namespace DifferentialGeometry.Toponogov

variable {X : Type*} [MetricSpace X] {ι : Type*} {z : X}
  {L : ι → ℝ} {gamma : ι → ℝ → X}

theorem dist_le_sqrt_limitingRadialAngle
    (hrad : IsRadialFamily z L gamma) {i j : ι} {s t : ℝ}
    (hs : s ∈ Ioc 0 (L i)) (ht : t ∈ Ioc 0 (L j)) :
    dist (gamma i s) (gamma j t) ≤
      Real.sqrt (s ^ 2 + t ^ 2 - 2 * s * t * Real.cos (limitingRadialAngle L gamma i j)) := by
  have hsides := radialComparisonAngle_sideInequalities hrad hs ht
  have hangle : radialComparisonAngle gamma i j s t ≤ limitingRadialAngle L gamma i j :=
    le_csSup (positiveRectangleValues_radial_bddAbove L gamma i j) ⟨s, hs, t, ht, rfl⟩
  have hsq := sq_le_cos_of_comparisonAngle_le hs.1 ht.1 hsides.1 hsides.2
    (limitingRadialAngle_mem_Icc gamma (hs.1.trans_le hs.2) (ht.1.trans_le ht.2)).2 hangle
  simpa only [Real.sqrt_sq dist_nonneg] using Real.sqrt_le_sqrt hsq

private theorem tendsto_mul_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℝ => s * a) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Tendsto (fun s : ℝ => s * a) (𝓝 (0 : ℝ)) (𝓝 (0 * a)) :=
      (continuous_id.mul_const a).continuousAt
    simpa only [zero_mul] using h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_pos hs ha

theorem tendsto_rescaled_radial_distance
    (hrad : IsRadialFamily z L gamma) {i j : ι}
    (hLi : 0 < L i) (hLj : 0 < L j)
    (hmono : CoordinatewiseNonincreasingOn (L i) (L j) (radialComparisonAngle gamma i j))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun rho : ℝ => dist (gamma i (rho * a)) (gamma j (rho * b)) / rho)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt (a ^ 2 + b ^ 2 - 2 * a * b * Real.cos (limitingRadialAngle L gamma i j)))) := by
  have harg : Tendsto (fun rho : ℝ => (rho * a, rho * b))
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
    (tendsto_mul_nhdsGT_zero ha).prodMk (tendsto_mul_nhdsGT_zero hb)
  have hangle := (tendsto_limitingRadialAngle gamma hLi hLj hmono).comp harg
  have hmodel : Tendsto (fun rho : ℝ => Real.sqrt
      (a ^ 2 + b ^ 2 - 2 * a * b * Real.cos (radialComparisonAngle gamma i j (rho * a) (rho * b))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt (a ^ 2 + b ^ 2 - 2 * a * b * Real.cos (limitingRadialAngle L gamma i j)))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub ((Real.continuous_cos.continuousAt.tendsto.comp hangle).const_mul (2 * a * b)))
  apply hmodel.congr'
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_mul_nhdsGT_zero ha).eventually (Ioc_mem_nhdsGT hLi),
    (tendsto_mul_nhdsGT_zero hb).eventually (Ioc_mem_nhdsGT hLj)] with rho hrho hsa htb
  have hr : 0 < rho := hrho
  have hsides := radialComparisonAngle_sideInequalities hrad hsa htb
  have hc := cos_comparisonAngle hsa.1 htb.1 hsides.1 hsides.2
  change Real.cos (radialComparisonAngle gamma i j (rho * a) (rho * b)) =
    ((rho * a) ^ 2 + (rho * b) ^ 2 - dist (gamma i (rho * a)) (gamma j (rho * b)) ^ 2) /
      (2 * (rho * a) * (rho * b)) at hc
  have heq : a ^ 2 + b ^ 2 - 2 * a * b *
      Real.cos (radialComparisonAngle gamma i j (rho * a) (rho * b)) =
      (dist (gamma i (rho * a)) (gamma j (rho * b)) / rho) ^ 2 := by
    rw [hc]
    field_simp [ha.ne', hb.ne', hr.ne']
    ring
  rw [heq, Real.sqrt_sq (div_nonneg dist_nonneg hr.le)]

private theorem min_mul_div_le_of_comparisonAngle_le
    {L a b d D : ℝ} (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 ≤ d) (hdL : d ≤ L + L) (hD : |a - b| ≤ D) (hDab : D ≤ a + b)
    (hangle : comparisonAngle L L d ≤ comparisonAngle a b D) :
    min a b * (d / L) ≤ D := by
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (comparisonAngle_mem_Icc L L d).1 (comparisonAngle_mem_Icc a b D).2 hangle
  rw [cos_comparisonAngle hL hL (by simpa using hd) hdL,
    cos_comparisonAngle ha hb hD hDab, comparisonCosine, comparisonCosine,
    div_le_div_iff₀ (by positivity : 0 < 2 * a * b) (by positivity : 0 < 2 * L * L)] at hcos
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hD
  have hm : 0 ≤ min a b := (lt_min ha hb).le
  have hmin : (min a b) ^ 2 ≤ a * b := by
    rw [pow_two]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hm ha.le
  have hmul := mul_le_mul_of_nonneg_left hmin (sq_nonneg d)
  have hsq : (min a b * d) ^ 2 ≤ (D * L) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (a - b)) (sq_nonneg L)]
  have hle := (sq_le_sq₀ (mul_nonneg hm hd) (mul_nonneg hD0 hL.le)).mp hsq
  rw [← mul_div_assoc]
  exact (div_le_iff₀ hL).mpr hle

theorem min_mul_dist_div_le_dist_of_radialComparisonAngle_nonincreasing
    {r : ℝ} (hr : 0 < r) (hrad : IsRadialFamily z (fun _ : ι => r) gamma)
    {i j : ι}
    (hmono : CoordinatewiseNonincreasingOn r r (radialComparisonAngle gamma i j))
    {s t : ℝ} (hs : s ∈ Ioc 0 r) (ht : t ∈ Ioc 0 r) :
    min s t * (dist (gamma i r) (gamma j r) / r) ≤ dist (gamma i s) (gamma j t) := by
  have hbig := radialComparisonAngle_sideInequalities hrad
    (i := i) (j := j) (show r ∈ Ioc 0 r from ⟨hr, le_rfl⟩) ⟨hr, le_rfl⟩
  have hsmall := radialComparisonAngle_sideInequalities hrad (i := i) (j := j) hs ht
  have hangle : radialComparisonAngle gamma i j r r ≤ radialComparisonAngle gamma i j s t :=
    ((hmono.2 ⟨hr, le_rfl⟩ ht ⟨hr, le_rfl⟩ ht.2).trans
      (hmono.1 hs ⟨hr, le_rfl⟩ ht hs.2))
  exact min_mul_div_le_of_comparisonAngle_le hr hs.1 ht.1 dist_nonneg hbig.2
    hsmall.1 hsmall.2 hangle

theorem dist_le_mul_limitingRadialAngle
    (hrad : IsRadialFamily z L gamma) {i j : ι} {s : ℝ}
    (hsi : s ∈ Ioc 0 (L i)) (hsj : s ∈ Ioc 0 (L j)) :
    dist (gamma i s) (gamma j s) ≤ s * limitingRadialAngle L gamma i j := by
  let theta := limitingRadialAngle L gamma i j
  have htheta := limitingRadialAngle_mem_Icc gamma
    (hsi.1.trans_le hsi.2) (hsj.1.trans_le hsj.2)
  have hsin : 0 ≤ Real.sin (theta / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [htheta.1])
      (by linarith [htheta.2, Real.pi_pos])
  have hcos : Real.cos theta = 1 - 2 * Real.sin (theta / 2) ^ 2 := by
    rw [show theta = 2 * (theta / 2) by ring, Real.cos_two_mul_eq_one_sub]
    ring_nf
  have hsq : s ^ 2 + s ^ 2 - 2 * s * s * Real.cos theta =
      (2 * s * Real.sin (theta / 2)) ^ 2 := by rw [hcos]; ring
  have hh := dist_le_sqrt_limitingRadialAngle hrad hsi hsj
  change dist (gamma i s) (gamma j s) ≤ Real.sqrt (s ^ 2 + s ^ 2 - 2 * s * s * Real.cos theta) at hh
  rw [hsq, Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) hsi.1.le) hsin)] at hh
  have hsinle := Real.sin_le (show 0 ≤ theta / 2 by linarith [htheta.1])
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hsinle hsi.1.le])

end DifferentialGeometry.Toponogov
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/RadialDistance.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/RadialNets.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology

namespace DifferentialGeometry.Toponogov

variable {X : Type*} [MetricSpace X] {ι : Type*} {z : X}
  {L : ι → ℝ} {gamma : ι → ℝ → X}

theorem exists_finset_radial_net
    (hrad : IsRadialFamily z L gamma) (hL : ∀ i, 0 < L i)
    (K : AngleKernel ι) (hK : ∀ i j, K.angle i j = limitingRadialAngle L gamma i j)
    (htb : let _ := K.metricSpace; TotallyBounded (univ : Set (Quotient K.setoid)))
    {eps : ℝ} (heps : 0 < eps) :
    ∃ A : Finset ι, ∃ d > 0, (∀ a ∈ A, d ≤ L a) ∧
      (∀ s ∈ Ioc 0 d, ∀ i, s ≤ L i → ∃ a ∈ A,
        dist (gamma i s) (gamma a s) < eps * s) ∧
      ∀ i, ∃ a ∈ A, K.angle a i < eps := by
  obtain ⟨A, hA⟩ := (K.totallyBounded_iff_finset_angle_net.mp htb) eps heps
  have hsmall : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ a ∈ A, d ≤ L a :=
    (eventually_all_finset A).mpr (fun a _ => by
      filter_upwards [Ioc_mem_nhdsGT (hL a)] with d hd
      exact hd.2)
  have hpositive : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d, hd, hda⟩ := (hpositive.and hsmall).exists
  refine ⟨A, d, hd, hda, ?_, hA⟩
  intro s hs i hsi
  obtain ⟨a, ha, hangle⟩ := hA i
  refine ⟨a, ha, ?_⟩
  rw [dist_comm]
  have hh := dist_le_mul_limitingRadialAngle hrad
    (show s ∈ Ioc 0 (L a) from ⟨hs.1, hs.2.trans (hda a ha)⟩) ⟨hs.1, hsi⟩
  rw [← hK] at hh
  exact hh.trans_lt (by simpa only [mul_comm eps s] using mul_lt_mul_of_pos_left hangle hs.1)

theorem exists_finset_radial_annulus_net
    (hrad : IsRadialFamily z L gamma) (hL : ∀ i, 0 < L i)
    (hmin : ∀ i, ∀ s ∈ Ioc 0 (L i), ∀ t ∈ Ioc 0 (L i), dist (gamma i s) (gamma i t) = |s - t|)
    (K : AngleKernel ι) (hK : ∀ i j, K.angle i j = limitingRadialAngle L gamma i j)
    (htb : let _ := K.metricSpace; TotallyBounded (univ : Set (Quotient K.setoid)))
    {a b eps : ℝ} (ha : 0 < a) (hab : a ≤ b) (heps : 0 < eps) :
    ∃ S : Finset (ι × ℝ), (∀ p ∈ S, p.2 ∈ Icc a b) ∧
      (let _ := K.metricSpace
       ∀ r ∈ Icc a b, ∀ q : UniformSpace.Completion (Quotient K.setoid),
         ∃ p ∈ S, Metric.coneDistance (r, q) (p.2, (K.classOf p.1 : UniformSpace.Completion (Quotient K.setoid))) < eps) ∧
      ∃ d > 0, (∀ p ∈ S, d * p.2 ≤ L p.1) ∧
        ∀ rho ∈ Ioc 0 d, ∀ i, ∀ r ∈ Icc a b, rho * r ≤ L i →
          ∃ p ∈ S, dist (gamma i (rho * r)) (gamma p.1 (rho * p.2)) / rho < eps := by
  classical
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨A, d0, hd0, hAd, hA, hAngle⟩ := exists_finset_radial_net hrad hL K hK htb
    (show 0 < eps / (4 * b) by positivity)
  obtain ⟨T, hTab, hTfin, hTcover⟩ := (isCompact_Icc : IsCompact (Icc a b)).finite_cover_balls
    (show 0 < eps / 2 by positivity)
  have hTapprox (r : ℝ) (hr : r ∈ Icc a b) : ∃ t ∈ T, |r - t| < eps / 2 := by
    obtain ⟨t, ht⟩ := mem_iUnion.mp (hTcover hr)
    obtain ⟨htT, hrt⟩ := mem_iUnion.mp ht
    exact ⟨t, htT, by simpa only [Metric.mem_ball, Real.dist_eq] using hrt⟩
  let d := d0 / b
  have hd : 0 < d := div_pos hd0 hb
  have hscale {rho r : ℝ} (hrho : rho ∈ Ioc 0 d) (hr : r ∈ Icc a b) :
      rho * r ∈ Ioc 0 d0 := by
    refine ⟨mul_pos hrho.1 (ha.trans_le hr.1), ?_⟩
    calc
      rho * r ≤ rho * b := mul_le_mul_of_nonneg_left hr.2 hrho.1.le
      _ ≤ d * b := mul_le_mul_of_nonneg_right hrho.2 hb.le
      _ = d0 := div_mul_cancel₀ _ hb.ne'
  refine ⟨A ×ˢ hTfin.toFinset, ?_, ?_, d, hd, ?_, ?_⟩
  · intro p hp
    exact hTab (hTfin.mem_toFinset.mp (Finset.mem_product.mp hp).2)
  · let _ := K.metricSpace
    change ∀ r ∈ Icc a b, ∀ q : UniformSpace.Completion (Quotient K.setoid), _
    intro r hr q
    obtain ⟨v, hv⟩ := (UniformSpace.Completion.denseRange_coe (α := Quotient K.setoid)).exists_dist_lt
      q (show 0 < eps / (4 * b) by positivity)
    obtain ⟨i, rfl⟩ := K.classOf_surjective v
    obtain ⟨j, hj, hji⟩ := hAngle i
    have hij : dist (K.classOf i : UniformSpace.Completion (Quotient K.setoid))
        (K.classOf j : UniformSpace.Completion (Quotient K.setoid)) < eps / (4 * b) := by
      rw [UniformSpace.Completion.dist_eq]
      change K.angle i j < _
      rw [K.symm]
      exact hji
    have hqj : dist q (K.classOf j : UniformSpace.Completion (Quotient K.setoid)) <
        2 * (eps / (4 * b)) := by
      have hh := dist_triangle q (K.classOf i : UniformSpace.Completion (Quotient K.setoid))
        (K.classOf j : UniformSpace.Completion (Quotient K.setoid))
      linarith only [hh, hv, hij]
    obtain ⟨t, htT, hrt⟩ := hTapprox r hr
    have ht' := hTab htT
    refine ⟨(j, t), Finset.mem_product.mpr ⟨hj, hTfin.mem_toFinset.mpr htT⟩, ?_⟩
    calc
      Metric.coneDistance (r, q) (t, (K.classOf j : UniformSpace.Completion (Quotient K.setoid))) ≤
          |r - t| + b * dist q (K.classOf j : UniformSpace.Completion (Quotient K.setoid)) :=
        Metric.coneDistance_le_abs_sub_add_mul_dist ⟨ha.le.trans hr.1, hr.2⟩ ⟨ha.le.trans ht'.1, ht'.2⟩
      _ < eps / 2 + b * (2 * (eps / (4 * b))) := add_lt_add hrt (mul_lt_mul_of_pos_left hqj hb)
      _ = eps := by field_simp; ring
  · intro p hp
    obtain ⟨hi, ht⟩ := Finset.mem_product.mp hp
    have ht' := hTab (hTfin.mem_toFinset.mp ht)
    exact (hscale ⟨hd, le_rfl⟩ ht').2.trans (hAd p.1 hi)
  · intro rho hrho i r hr hri
    obtain ⟨j, hj, hnear⟩ := hA (rho * r) (hscale hrho hr) i hri
    obtain ⟨t, htT, hrt'⟩ := hTapprox r hr
    have ht' := hTab htT
    have hrd := hscale hrho hr
    have htd := hscale hrho ht'
    have hsegment : dist (gamma j (rho * r)) (gamma j (rho * t)) = rho * |r - t| := by
      rw [hmin j _ ⟨hrd.1, hrd.2.trans (hAd j hj)⟩ _ ⟨htd.1, htd.2.trans (hAd j hj)⟩,
        ← mul_sub, abs_mul, abs_of_pos hrho.1]
    refine ⟨(j, t), Finset.mem_product.mpr ⟨hj, hTfin.mem_toFinset.mpr htT⟩, ?_⟩
    apply (div_lt_iff₀ hrho.1).mpr
    have htri := dist_triangle (gamma i (rho * r)) (gamma j (rho * r)) (gamma j (rho * t))
    rw [hsegment] at htri
    have hang : eps / (4 * b) * (rho * r) ≤ eps * rho / 4 := by
      have hh := mul_le_mul_of_nonneg_left hr.2 (show 0 ≤ eps / (4 * b) * rho from mul_nonneg (div_nonneg heps.le (by positivity)) hrho.1.le)
      have heq : eps / (4 * b) * rho * b = eps * rho / 4 := by field_simp
      rw [heq] at hh
      simpa only [mul_assoc] using hh
    have hradial := mul_lt_mul_of_pos_left hrt' hrho.1
    dsimp only
    nlinarith only [htri, hnear, hang, hradial, mul_pos heps hrho.1]

end DifferentialGeometry.Toponogov
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/RadialNets.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/RadialConeApproximation.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology

namespace DifferentialGeometry.Toponogov

variable {X : Type*} [MetricSpace X] {ι : Type*} {z : X}
  {L : ι → ℝ} {gamma : ι → ℝ → X}

theorem exists_finset_radial_cone_approximation
    (hrad : IsRadialFamily z L gamma) (hL : ∀ i, 0 < L i)
    (hmin : ∀ i, ∀ s ∈ Ioc 0 (L i), ∀ t ∈ Ioc 0 (L i), dist (gamma i s) (gamma i t) = |s - t|)
    (hmono : ∀ i j, CoordinatewiseNonincreasingOn (L i) (L j) (radialComparisonAngle gamma i j))
    (K : AngleKernel ι) (hK : ∀ i j, K.angle i j = limitingRadialAngle L gamma i j)
    (htb : let _ := K.metricSpace; TotallyBounded (univ : Set (Quotient K.setoid)))
    {a b eps : ℝ} (ha : 0 < a) (hab : a ≤ b) (heps : 0 < eps)
    (P : Finset (ι × ℝ)) (hP : ∀ p ∈ P, p.2 ∈ Icc a b) :
    let _ := K.metricSpace
    ∃ S : Finset (ι × ℝ), P ⊆ S ∧ (∀ p ∈ S, p.2 ∈ Icc a b) ∧
      (∀ r ∈ Icc a b, ∀ q : UniformSpace.Completion (Quotient K.setoid),
        ∃ p ∈ S, Metric.coneDistance (r, q)
          (p.2, (K.classOf p.1 : UniformSpace.Completion (Quotient K.setoid))) < eps) ∧
      ∀ᶠ rho in 𝓝[>] (0 : ℝ),
        (∀ p ∈ S, rho * p.2 ∈ Ioc 0 (L p.1)) ∧
        (∀ i, ∀ r ∈ Icc a b, rho * r ≤ L i →
          ∃ p ∈ S, dist (gamma i (rho * r)) (gamma p.1 (rho * p.2)) / rho < eps) ∧
        (∀ p ∈ S, dist z (gamma p.1 (rho * p.2)) / rho = p.2) ∧
        ∀ p ∈ S, ∀ q ∈ S,
          |Metric.coneDistance (p.2, (K.classOf p.1 : UniformSpace.Completion (Quotient K.setoid)))
            (q.2, (K.classOf q.1 : UniformSpace.Completion (Quotient K.setoid))) -
            dist (gamma p.1 (rho * p.2)) (gamma q.1 (rho * q.2)) / rho| < eps := by
  classical
  let _ := K.metricSpace
  change ∃ S : Finset (ι × ℝ), _
  obtain ⟨S0, hS0, hcone, d, hd, hlen, hcover⟩ :=
    exists_finset_radial_annulus_net hrad hL hmin K hK htb ha hab heps
  let S := S0 ∪ P
  have hS (p : ι × ℝ) (hp : p ∈ S) : p.2 ∈ Icc a b := by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hS0 p hp
    · exact hP p hp
  have hdomain (p : ι × ℝ) (hp : p ∈ S) : ∀ᶠ rho in 𝓝[>] (0 : ℝ),
      rho * p.2 ∈ Ioc 0 (L p.1) := by
    have hp0 : 0 < p.2 := ha.trans_le (hS p hp).1
    filter_upwards [Ioc_mem_nhdsGT (div_pos (hL p.1) hp0)] with rho hrho
    exact ⟨mul_pos hrho.1 hp0, (le_div_iff₀ hp0).mp hrho.2⟩
  have hpair (p : ι × ℝ) (hp : p ∈ S) (q : ι × ℝ) (hq : q ∈ S) :
      ∀ᶠ rho in 𝓝[>] (0 : ℝ),
        |Metric.coneDistance (p.2, (K.classOf p.1 : UniformSpace.Completion (Quotient K.setoid)))
          (q.2, (K.classOf q.1 : UniformSpace.Completion (Quotient K.setoid))) -
          dist (gamma p.1 (rho * p.2)) (gamma q.1 (rho * q.2)) / rho| < eps := by
    have hlim := tendsto_rescaled_radial_distance hrad (hL p.1) (hL q.1) (hmono p.1 q.1)
      (ha.trans_le (hS p hp).1) (ha.trans_le (hS q hq).1)
    have hdist : dist (K.classOf p.1 : UniformSpace.Completion (Quotient K.setoid))
        (K.classOf q.1 : UniformSpace.Completion (Quotient K.setoid)) =
        limitingRadialAngle L gamma p.1 q.1 := by
      rw [UniformSpace.Completion.dist_eq]
      exact hK p.1 q.1
    have htheta := (limitingRadialAngle_mem_Icc gamma (hL p.1) (hL q.1)).2
    have hlim' : Tendsto (fun rho : ℝ => dist (gamma p.1 (rho * p.2))
        (gamma q.1 (rho * q.2)) / rho) (𝓝[>] (0 : ℝ))
        (𝓝 (Metric.coneDistance (p.2, (K.classOf p.1 : UniformSpace.Completion (Quotient K.setoid)))
          (q.2, (K.classOf q.1 : UniformSpace.Completion (Quotient K.setoid))))) := by
      simpa only [Metric.coneDistance, hdist, min_eq_right htheta] using hlim
    simpa only [Real.dist_eq, abs_sub_comm] using (Metric.tendsto_nhds.mp hlim') eps heps
  have hdomains := (eventually_all_finset S).mpr hdomain
  have hpairs := (eventually_all_finset S).mpr
    (fun p hp => (eventually_all_finset S).mpr (hpair p hp))
  refine ⟨S, Finset.subset_union_right, hS, ?_, ?_⟩
  · intro r hr q
    obtain ⟨p, hp, hnear⟩ := hcone r hr q
    exact ⟨p, Finset.mem_union_left P hp, hnear⟩
  · filter_upwards [Ioc_mem_nhdsGT hd, hdomains, hpairs] with rho hrho hdom hpair
    refine ⟨hdom, ?_, ?_, hpair⟩
    · intro i r hr hri
      obtain ⟨p, hp, hnear⟩ := hcover rho hrho i r hr hri
      exact ⟨p, Finset.mem_union_left P hp, hnear⟩
    · intro p hp
      rw [hrad p.1 (rho * p.2) (hdom p hp), mul_div_cancel_left₀ _ hrho.1.ne']


end DifferentialGeometry.Toponogov
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/RadialConeApproximation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Toponogov/PuncturedConeApproximation.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Toponogov
open DifferentialGeometry.Geometry

universe u

structure PuncturedConeApproximation {M : Type u} [MetricSpace M]
    (q : UniformSpace.Completion M) (r : ℝ) where
  radius_pos : 0 < r
  ray : {x : M // dist (x : UniformSpace.Completion M) q ∈ Ioo 0 (r / 3)} → C(ℝ, UniformSpace.Completion M)
  ray_start : ∀ i, ray i 0 = q
  ray_end : ∀ i, ray i (dist (i.val : UniformSpace.Completion M) q) = (i.val : UniformSpace.Completion M)
  ray_minimizing : ∀ i, ∀ s ∈ Icc 0 (dist (i.val : UniformSpace.Completion M) q),
    ∀ t ∈ Icc 0 (dist (i.val : UniformSpace.Completion M) q), dist (ray i s) (ray i t) = |s - t|
  angles : AngleKernel {x : M // dist (x : UniformSpace.Completion M) q ∈ Ioo 0 (r / 3)}
  angle_eq : ∀ i j, angles.angle i j = limitingRadialAngle
    (fun x => dist (x.val : UniformSpace.Completion M) q) (fun i => ray i) i j
  directions_totallyBounded : let _ := angles.metricSpace
    TotallyBounded (univ : Set (Quotient angles.setoid))
  approximation : let _ := angles.metricSpace
    ∀ a b eps : ℝ, 0 < a → a ≤ b → 0 < eps →
      ∀ F : Finset ({x : M // dist (x : UniformSpace.Completion M) q ∈ Ioo 0 (r / 3)} × ℝ),
      (∀ p ∈ F, p.2 ∈ Icc a b) →
      ∃ S : Finset ({x : M // dist (x : UniformSpace.Completion M) q ∈ Ioo 0 (r / 3)} × ℝ),
        F ⊆ S ∧ (∀ p ∈ S, p.2 ∈ Icc a b) ∧
        (∀ t ∈ Icc a b, ∀ z : UniformSpace.Completion (Quotient angles.setoid),
          ∃ p ∈ S, Metric.coneDistance (t, z)
            (p.2, (angles.classOf p.1 : UniformSpace.Completion (Quotient angles.setoid))) < eps) ∧
        ∀ᶠ rho in 𝓝[>] (0 : ℝ),
          (∀ p ∈ S, rho * p.2 ∈ Ioc 0 (dist (p.1.val : UniformSpace.Completion M) q)) ∧
          (∀ p ∈ S, ray p.1 (rho * p.2) ∈ range (fun x : M => (x : UniformSpace.Completion M)) ∧
            dist q (ray p.1 (rho * p.2)) / rho = p.2) ∧
          (∀ x : M, dist (x : UniformSpace.Completion M) q / rho ∈ Icc a b →
            ∃ p ∈ S, dist (x : UniformSpace.Completion M) (ray p.1 (rho * p.2)) / rho < eps) ∧
          ∀ p ∈ S, ∀ z ∈ S,
            |Metric.coneDistance (p.2, (angles.classOf p.1 : UniformSpace.Completion (Quotient angles.setoid)))
              (z.2, (angles.classOf z.1 : UniformSpace.Completion (Quotient angles.setoid))) -
              dist (ray p.1 (rho * p.2)) (ray z.1 (rho * z.2)) / rho| < eps

theorem PuncturedConeApproximation.compact_directions {M : Type u} [MetricSpace M]
    {q : UniformSpace.Completion M} {r : ℝ} (C : PuncturedConeApproximation q r) :
    let _ := C.angles.metricSpace
    CompactSpace (UniformSpace.Completion (Quotient C.angles.setoid)) := by
  let _ := C.angles.metricSpace
  exact Metric.compactSpace_completion_of_totallyBounded C.directions_totallyBounded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

private theorem exists_punctured_annulus_cone_approximation_data
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (hsec : HasNonnegativeSectionalCurvature g)
    {q : UniformSpace.Completion M}
    (hq : q ∉ range (fun x : M => (x : UniformSpace.Completion M)))
    {r : ℝ} (hr : 0 < r) (hcompact : IsCompact (Metric.closedBall q r))
    (hcover : Metric.closedBall q r ⊆ insert q (range (fun x : M => (x : UniformSpace.Completion M))))
    (havoid : ∀ (beta : ℝ → UniformSpace.Completion M) (u v w : ℝ), u < v → v < w →
      (∀ s ∈ Icc u w, ∀ t ∈ Icc u w, dist (beta s) (beta t) = |s - t|) → beta v ≠ q)
    (hdir : ∀ {ι : Type u} (L : ι → ℝ) (gamma : ι → C(ℝ, UniformSpace.Completion M)),
      (∀ i, 0 < L i) → (∀ i, L i < r / 3) → (∀ i, gamma i 0 = q) →
      (∀ i, ∀ s ∈ Icc 0 (L i), ∀ t ∈ Icc 0 (L i), dist (gamma i s) (gamma i t) = |s - t|) →
      ∃ K : AngleKernel ι, (∀ i j, K.angle i j = limitingRadialAngle L (fun i => gamma i) i j) ∧
        let _ := K.metricSpace
        TotallyBounded (univ : Set (Quotient K.setoid))) :
    let P := {x : M // dist (x : UniformSpace.Completion M) q ∈ Ioo 0 (r / 3)}
    let L (x : P) := dist (x.val : UniformSpace.Completion M) q
    ∃ gamma : P → C(ℝ, UniformSpace.Completion M),
      (∀ i, gamma i 0 = q) ∧ (∀ i, gamma i (L i) = (i.val : UniformSpace.Completion M)) ∧
      (∀ i, ∀ s ∈ Icc 0 (L i), ∀ t ∈ Icc 0 (L i), dist (gamma i s) (gamma i t) = |s - t|) ∧
      ∃ K : AngleKernel P,
        (∀ i j, K.angle i j = limitingRadialAngle L (fun i => gamma i) i j) ∧
        let _ := K.metricSpace
        TotallyBounded (univ : Set (Quotient K.setoid)) ∧
        CompactSpace (UniformSpace.Completion (Quotient K.setoid)) ∧
        ∀ a b eps : ℝ, 0 < a → a ≤ b → 0 < eps →
          ∀ F : Finset (P × ℝ), (∀ p ∈ F, p.2 ∈ Icc a b) →
          ∃ S : Finset (P × ℝ), F ⊆ S ∧ (∀ p ∈ S, p.2 ∈ Icc a b) ∧
            (∀ t ∈ Icc a b, ∀ z : UniformSpace.Completion (Quotient K.setoid),
              ∃ p ∈ S, Metric.coneDistance (t, z)
                (p.2, (K.classOf p.1 : UniformSpace.Completion (Quotient K.setoid))) < eps) ∧
            ∀ᶠ rho in 𝓝[>] (0 : ℝ),
              (∀ p ∈ S, rho * p.2 ∈ Ioc 0 (L p.1)) ∧
              (∀ p ∈ S, gamma p.1 (rho * p.2) ∈ range (fun x : M => (x : UniformSpace.Completion M)) ∧
                dist q (gamma p.1 (rho * p.2)) / rho = p.2) ∧
              (∀ x : M, dist (x : UniformSpace.Completion M) q / rho ∈ Icc a b →
                ∃ p ∈ S, dist (x : UniformSpace.Completion M) (gamma p.1 (rho * p.2)) / rho < eps) ∧
              ∀ p ∈ S, ∀ z ∈ S,
                |Metric.coneDistance (p.2, (K.classOf p.1 : UniformSpace.Completion (Quotient K.setoid)))
                  (z.2, (K.classOf z.1 : UniformSpace.Completion (Quotient K.setoid))) -
                  dist (gamma p.1 (rho * p.2)) (gamma z.1 (rho * z.2)) / rho| < eps := by
  classical
  let P := {x : M // dist (x : UniformSpace.Completion M) q ∈ Ioo 0 (r / 3)}
  let L (x : P) := dist (x.val : UniformSpace.Completion M) q
  change ∃ gamma : P → C(ℝ, UniformSpace.Completion M), _
  have hseg (x : P) := exists_radial_segment_of_punctured_compact_ball g hmetric hcompact hcover
    x.val (x.property.2.trans (by linarith))
  choose gamma hzero hend hmin using hseg
  have hL (x : P) : 0 < L x := x.property.1
  have hLr (x : P) : L x < r / 3 := x.property.2
  have hrad : IsRadialFamily q L (fun i => gamma i) := by
    intro i s hs
    simpa only [hzero, sub_zero, abs_of_pos hs.1, dist_comm q] using
      hmin i s ⟨hs.1.le, hs.2⟩ 0 ⟨le_rfl, (hL i).le⟩
  obtain ⟨K, hK, htb⟩ := hdir L gamma hL hLr hzero hmin
  let _ := K.metricSpace
  have hmono (i j : P) := radialComparisonAngle_nonincreasing_of_completion_segments
    g hmetric hsec hq hcompact hcover havoid hL hLr hzero hmin i j
  refine ⟨gamma, hzero, hend, hmin, K, hK, htb,
    Metric.compactSpace_completion_of_totallyBounded htb, ?_⟩
  intro a b eps ha hab heps F hF
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨S, hFS, hS, hcone, happrox⟩ := exists_finset_radial_cone_approximation hrad hL
    (fun i s hs t ht => hmin i s ⟨hs.1.le, hs.2⟩ t ⟨ht.1.le, ht.2⟩)
    hmono K hK htb ha hab heps F hF
  refine ⟨S, hFS, hS, hcone, ?_⟩
  filter_upwards [happrox, Ioc_mem_nhdsGT (show 0 < r / (6 * b) by positivity)] with rho happ hrho
  obtain ⟨hdom, hsource, hradial, hpair⟩ := happ
  refine ⟨hdom, ?_, ?_, hpair⟩
  · intro p hp
    refine ⟨?_, hradial p hp⟩
    have hs := hdom p hp
    have hdist : dist (gamma p.1 (rho * p.2)) q = rho * p.2 := by
      rw [dist_comm]
      exact hrad p.1 _ hs
    have hball : gamma p.1 (rho * p.2) ∈ Metric.closedBall q r := by
      rw [Metric.mem_closedBall, hdist]
      exact hs.2.trans ((hLr p.1).le.trans (by linarith))
    rcases mem_insert_iff.mp (hcover hball) with hz | hz
    · rw [hz, dist_self] at hdist
      exact False.elim (hs.1.ne hdist)
    · exact hz
  · intro x hx
    have hxpos : 0 < dist (x : UniformSpace.Completion M) q :=
      dist_pos.mpr (fun h => hq ⟨x, h⟩)
    have hxr : dist (x : UniformSpace.Completion M) q < r / 3 := by
      have hle := (div_le_iff₀ hrho.1).mp hx.2
      have hscale := mul_le_mul_of_nonneg_right hrho.2 hb.le
      have heq : r / (6 * b) * b = r / 6 := by field_simp
      rw [heq] at hscale
      linarith only [hle, hscale, hr]
    let i : P := ⟨x, hxpos, hxr⟩
    have hparam : rho * (dist (x : UniformSpace.Completion M) q / rho) = L i := by
      dsimp only [L, i]
      field_simp [hrho.1.ne']
    obtain ⟨p, hp, hnear⟩ := hsource i (dist (x : UniformSpace.Completion M) q / rho) hx hparam.le
    refine ⟨p, hp, ?_⟩
    rw [hparam, hend] at hnear
    exact hnear

theorem exists_punctured_annulus_cone_approximation
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (hsec : HasNonnegativeSectionalCurvature g)
    {q : UniformSpace.Completion M}
    (hq : q ∉ range (fun x : M => (x : UniformSpace.Completion M)))
    {r : ℝ} (hr : 0 < r) (hcompact : IsCompact (Metric.closedBall q r))
    (hcover : Metric.closedBall q r ⊆ insert q (range (fun x : M => (x : UniformSpace.Completion M))))
    (havoid : ∀ (beta : ℝ → UniformSpace.Completion M) (u v w : ℝ), u < v → v < w →
      (∀ s ∈ Icc u w, ∀ t ∈ Icc u w, dist (beta s) (beta t) = |s - t|) → beta v ≠ q)
    (hdir : ∀ {ι : Type u} (L : ι → ℝ) (gamma : ι → C(ℝ, UniformSpace.Completion M)),
      (∀ i, 0 < L i) → (∀ i, L i < r / 3) → (∀ i, gamma i 0 = q) →
      (∀ i, ∀ s ∈ Icc 0 (L i), ∀ t ∈ Icc 0 (L i), dist (gamma i s) (gamma i t) = |s - t|) →
      ∃ K : AngleKernel ι, (∀ i j, K.angle i j = limitingRadialAngle L (fun i => gamma i) i j) ∧
        let _ := K.metricSpace
        TotallyBounded (univ : Set (Quotient K.setoid))) :
    Nonempty (PuncturedConeApproximation q r) := by
  obtain ⟨gamma, hzero, hend, hmin, K, hK, htb, _, happrox⟩ :=
    exists_punctured_annulus_cone_approximation_data g hmetric hsec hq hr hcompact hcover havoid hdir
  exact ⟨{ radius_pos := hr
           ray := gamma
           ray_start := hzero
           ray_end := hend
           ray_minimizing := hmin
           angles := K
           angle_eq := hK
           directions_totallyBounded := htb
           approximation := happrox }⟩

end DifferentialGeometry.Toponogov
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Toponogov/PuncturedConeApproximation.lean ======
