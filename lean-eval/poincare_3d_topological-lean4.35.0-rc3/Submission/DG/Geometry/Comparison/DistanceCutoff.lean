-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/CompactFamily.lean, DifferentialGeometry/Geometry/Metric/Family/LocalEquivalence.lean, DifferentialGeometry/Geometry/Comparison/DistanceFamily.lean, DifferentialGeometry/Geometry/Comparison/DistanceCutoff.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Compactness.Compact
import Submission.DG.Geometry.Metric.Family.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Semicontinuity.Basic
import Submission.DG.Geometry.Comparison.Variation.ArcLengthContinuity
import Submission.DG.Geometry.Exponential.Intrinsic.Geodesic.Continuity
import Submission.DG.Geometry.Comparison.Distance.Calabi
import Submission.DG.Geometry.Exponential.DiagonalExponential.FixedBasePartialDiffeomorph
import Submission.DG.Geometry.Comparison.LocalDistanceComparison
import Submission.DG.Geometry.Comparison.HopfRinow.Proper
import Submission.DG.Topology.Order.Interval
import Submission.DG.Geometry.Operator.Gradient.LipschitzBound
import Submission.DG.Analysis.Calculus.Cutoff.Profile

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/CompactFamily.lean ======
section


open scoped Topology
open Set

namespace IsCompact

variable {T M : Type*} [TopologicalSpace T] [TopologicalSpace M]

theorem exists_compact_superset_of_eventually {K : Set T} (hK : IsCompact K)
    (B : T → Set M)
    (hB : ∀ t ∈ K, ∃ L : Set M, IsCompact L ∧
      ∀ᶠ s in 𝓝[K] t, B s ⊆ L) :
    ∃ L : Set M, IsCompact L ∧ ∀ t ∈ K, B t ⊆ L := by
  classical
  choose L hL hnear using hB
  obtain ⟨S, hS⟩ := hK.elim_nhdsWithin_subcover'
    (fun t ht => {s | B s ⊆ L t ht}) hnear
  refine ⟨⋃ t ∈ S, L t t.property, S.isCompact_biUnion (fun t _ => hL t t.property), ?_⟩
  intro t ht x hx
  rcases mem_iUnion₂.mp (hS ht) with ⟨s, hs, hst⟩
  exact mem_iUnion₂.mpr ⟨s, hs, hst hx⟩

end IsCompact
end
-- ====== end DifferentialGeometry/Topology/CompactFamily.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Family/LocalEquivalence.lean ======
section


noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem eventually_metric_comparison_on_compact
    [T2Space M] (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ}
    (hg : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 J
      (fun t x => Tensor0SBundle.metricTensorField (I := I) (g t) x))
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) {K : Set M} (hK : IsCompact K)
    {c C : ℝ} (hc : c < 1) (hC : 1 < C) :
    ∀ᶠ t in nhdsWithin t₀ J, ∀ x ∈ K, ∀ v : TangentSpace I x,
      c * (g t₀).inner x v v ≤ (g t).inner x v v ∧
        (g t).inner x v v ≤ C * (g t₀).inner x v v := by
  let U := MetricUnitTangent (I := I) (M := M) (g t₀)
  let S : Set U := {p | MetricUnitTangent.base (I := I) (M := M) p ∈ K}
  have hS : IsCompact S := metricUnitOn_compact (I := I) (g t₀) hK
  let f : J × U → ℝ := fun p => (g p.1.1).inner p.2.1.proj p.2.1.2 p.2.1.2
  have hf : Continuous f := by
    have hq := tensor0SFamily_quadCont (I := I) (M := M) hg
    have hpull : Continuous (fun p : J × U => (p.1, p.2.1)) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have hcomp := hq.comp hpull
    simpa only [f, quad02, Tensor0SBundle.metricTensorField_apply, Function.comp_def] using hcomp
  have he : ∀ᶠ t : J in nhds ⟨t₀, ht₀⟩, ∀ p ∈ S, c < f (t, p) ∧ f (t, p) < C := by
    apply hS.eventually_forall_of_forall_eventually
    intro p hp
    have hpunit : f (⟨t₀, ht₀⟩, p) = 1 := p.2
    exact (hf.continuousAt.eventually (Ioo_mem_nhds
      (by simpa only [hpunit] using hc) (by simpa only [hpunit] using hC)))
  rw [nhdsWithin_eq_map_subtype_coe ht₀]
  change ∀ᶠ t : J in nhds ⟨t₀, ht₀⟩, _
  filter_upwards [he] with t ht
  intro x hx v
  by_cases hv : v = 0
  · subst v
    simp
  have hvpos : 0 < (g t₀).inner x v v := (g t₀).pos x v hv
  let s : ℝ := Real.sqrt ((g t₀).inner x v v)
  have hspos : 0 < s := Real.sqrt_pos.mpr hvpos
  have hsne : s ≠ 0 := hspos.ne'
  have hss : s * s = (g t₀).inner x v v := by
    simpa only [s, sq] using Real.sq_sqrt hvpos.le
  have hunit : (g t₀).inner x (s⁻¹ • v) (s⁻¹ • v) = 1 := by
    rw [metric_smul2]
    field_simp [hsne]
    linarith [hss]
  let p : U := ⟨(⟨x, s⁻¹ • v⟩ : TangentBundle I M), hunit⟩
  have hpS : p ∈ S := hx
  have hbounds := ht p hpS
  have hfp : f (t, p) = s⁻¹ * s⁻¹ * (g t.1).inner x v v := by
    exact metric_smul2 (g t.1) s⁻¹ v
  rw [hfp] at hbounds
  have heq : (s⁻¹ * s⁻¹ * (g t.1).inner x v v) * (s * s) =
      (g t.1).inner x v v := by field_simp
  constructor
  · have h := mul_le_mul_of_nonneg_right hbounds.1.le (mul_self_nonneg s)
    rwa [heq, hss] at h
  · have h := mul_le_mul_of_nonneg_right hbounds.2.le (mul_self_nonneg s)
    rwa [heq, hss] at h

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Family/LocalEquivalence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/DistanceFamily.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian

open Exponential Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem continuousAt_arcLength_intrinsicGeodesic
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ E)]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g₀ : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g₀)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 J
      (fun t x => Tensor0SBundle.metricTensorField (I := I) (g t) x))
    {α β t : ℝ} (ht : t ∈ Ioo α β) (hJ : Icc α β ⊆ J)
    (x : M) (v₀ : TangentSpace I x) :
    ContinuousAt (fun p : ℝ × TangentSpace I x =>
      arcLength (I := I) (g p.1) (intrinsicGeodesic (I := I) g₀ hEnorm x p.2) 0 1)
      (t, v₀) := by
  obtain ⟨ρ, hρ, hc⟩ := intrinsicGeodesic_tangentLift_jointContinuity
    (I := I) g₀ hEnorm x v₀
  let K : Set (ℝ × TangentSpace I x) := Icc α β ×ˢ Metric.closedBall v₀ (ρ / 2)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall v₀ (ρ / 2))
  have hτ : ContinuousOn (fun p : ℝ × TangentSpace I x => p.1) K :=
    continuous_fst.continuousOn
  have hτJ : MapsTo (fun p : ℝ × TangentSpace I x => p.1) K J := fun _ hp => hJ hp.1
  have hγ : ContinuousOn (fun p : (ℝ × TangentSpace I x) × ℝ =>
      (⟨intrinsicGeodesic (I := I) g₀ hEnorm x p.1.2 p.2,
        mfderiv 𝓘(ℝ, ℝ) I (intrinsicGeodesic (I := I) g₀ hEnorm x p.1.2) p.2 (1 : ℝ)⟩ :
        TangentBundle I M)) (K ×ˢ Icc (0 : ℝ) 1) := by
    apply hc.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
    intro p hp
    exact ⟨(Metric.closedBall_subset_ball (by linarith : ρ / 2 < ρ)) hp.1.2, hp.2⟩
  have hlen := continuousOn_arcLength_of_continuous_tangentLift hK zero_le_one g hg
    (fun p : ℝ × TangentSpace I x => p.1) hτ hτJ
    (fun p => intrinsicGeodesic (I := I) g₀ hEnorm x p.2) hγ
  have hKn : K ∈ nhds (t, v₀) :=
    prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) (Metric.closedBall_mem_nhds _ (by linarith))
  exact hlen.continuousAt hKn

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem arcLength_intrinsicGeodesic
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ E)]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (x : M) (v : TangentSpace I x) :
    arcLength (I := I) g (intrinsicGeodesic (I := I) g hEnorm x v) 0 1 =
      Real.sqrt (g.inner x v v) := by
  have heq : arcLength (I := I) g (intrinsicGeodesic (I := I) g hEnorm x v) 0 1 =
      ∫ _q in (0 : ℝ)..1, Real.sqrt (g.inner x v v) := by
    apply intervalIntegral.integral_congr
    intro q _hq
    exact congrArg Real.sqrt (intrinsicGeodesic_speedSq_eq (I := I) g hEnorm x v q)
  rw [heq, intervalIntegral.integral_const]
  simp

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem exists_continuous_distance_upper_support
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ E)]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 J
      (fun t x => Tensor0SBundle.metricTensorField (I := I) (g t) x))
    {α β t : ℝ} (ht : t ∈ Ioo α β) (hJ : Icc α β ⊆ J)
    (hEnorm : IsMetricNorm (I := I) (M := M) (g t))
    (O x : M) (hfin : Manifold.riemannianEDist I O x ≠ ⊤) :
    ∃ F : ℝ × M → ℝ, ContinuousAt F (t, x) ∧
      F (t, x) = (Manifold.riemannianEDist I O x).toReal ∧
      ∀ᶠ p in nhds (t, x), riemannianEDistOf (I := I) (g p.1) O p.2 ≤ ENNReal.ofReal (F p) := by
  obtain ⟨v, hvexp, hvnorm⟩ := hopf_rinow_expMapIntrinsic_surjective_minimizing_of_ne_top
    (I := I) (g t) hEnorm O x hfin
  let B := standardDiagonalInverseBranch (I := I) (g t) hEnorm x
  let w : M → TangentSpace I x := fun y =>
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
      (B.fixedBasePartialDiffeomorph.symm y)
  have hwx : w x = 0 := by
    simp only [w, B.fixedBasePartialDiffeomorph_symm_center, map_zero]
  have hw : ContinuousAt w x :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.continuous.continuousAt.comp
      (B.fixedBasePartialDiffeomorph.symm.contMDiffOn_toFun.continuousOn.continuousAt
        (B.fixedBasePartialDiffeomorph.open_target.mem_nhds
          B.fixedBasePartialDiffeomorph_center_mem_target))
  let γ := intrinsicGeodesic (I := I) (g t) hEnorm O v
  let δ := fun y => intrinsicGeodesic (I := I) (g t) hEnorm x (w y)
  let F : ℝ × M → ℝ := fun p => arcLength (I := I) (g p.1) γ 0 1 +
    arcLength (I := I) (g p.1) (δ p.2) 0 1
  have hleft := continuousAt_arcLength_intrinsicGeodesic (I := I) (g t) hEnorm g hg ht hJ O v
  have hright := continuousAt_arcLength_intrinsicGeodesic (I := I) (g t) hEnorm g hg ht hJ x (0 : TangentSpace I x)
  have hcl : ContinuousAt (fun p : ℝ × M => arcLength (I := I) (g p.1) γ 0 1) (t, x) :=
    hleft.comp_of_eq (f := fun p : ℝ × M => (p.1, v))
      (continuousAt_fst.prodMk
        (continuousAt_const : ContinuousAt (fun _ : ℝ × M => v) (t, x))) rfl
  have hcr : ContinuousAt (fun p : ℝ × M => arcLength (I := I) (g p.1) (δ p.2) 0 1) (t, x) := by
    have hmap : ContinuousAt (fun p : ℝ × M => (p.1, w p.2)) (t, x) :=
      continuousAt_fst.prodMk (hw.comp_of_eq (f := Prod.snd) continuousAt_snd rfl)
    have hright' : ContinuousAt
      (fun p : ℝ × TangentSpace I x => arcLength (I := I) (g p.1)
        (intrinsicGeodesic (I := I) (g t) hEnorm x p.2) 0 1) (t, w x) := by
      rw [hwx]
      exact hright
    exact hright'.comp_of_eq (f := fun p : ℝ × M => (p.1, w p.2)) hmap rfl
  refine ⟨F, hcl.add hcr, ?_, ?_⟩
  · change arcLength (I := I) (g t) γ 0 1 + arcLength (I := I) (g t) (δ x) 0 1 = _
    simp only [γ, δ, arcLength_intrinsicGeodesic, hwx, map_zero,
      Real.sqrt_zero, add_zero]
    exact hvnorm
  · have hnear : ∀ᶠ p : ℝ × M in nhds (t, x),
        p.2 ∈ B.fixedBasePartialDiffeomorph.target :=
      continuousAt_snd.preimage_mem_nhds
        (B.fixedBasePartialDiffeomorph.open_target.mem_nhds
          B.fixedBasePartialDiffeomorph_center_mem_target)
    filter_upwards [hnear] with p hp
    have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) :=
      (intrinsicGeodesic_contMDiff (I := I) (g t) hEnorm O v).contMDiffOn.of_le (by simp)
    have hδ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (δ p.2) (Icc 0 1) :=
      (intrinsicGeodesic_contMDiff (I := I) (g t) hEnorm x (w p.2)).contMDiffOn.of_le (by simp)
    have hjoin : γ 1 = δ p.2 0 := by
      change expMapIntrinsic (I := I) (g t) hEnorm O v =
        intrinsicGeodesic (I := I) (g t) hEnorm x (w p.2) 0
      rw [hvexp, intrinsicGeodesic_zero]
    have hbound := DifferentialGeometry.edistOf_le_two_arcs (I := I) (g p.1)
      zero_le_one zero_le_one hγ hδ hjoin
    have hγ0 : γ 0 = O := intrinsicGeodesic_zero (I := I) (g t) hEnorm O v
    have hδ1 : δ p.2 1 = p.2 := by
      exact B.fixedBasePartialDiffeomorph.right_inv hp
    rw [hγ0, hδ1] at hbound
    have hnn (η : ℝ → M) : 0 ≤ arcLength (I := I) (g p.1) η 0 1 :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => Real.sqrt_nonneg _)
    rw [← ENNReal.ofReal_add (hnn γ) (hnn (δ p.2))] at hbound
    exact hbound

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem exists_riemannianEDistOf_upper_support_continuousAt_of_nonzero
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ E)]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 J
      (fun t x => Tensor0SBundle.metricTensorField (I := I) (g t) x))
    {t : ℝ} (ht : J ∈ nhds t)
    (hcomplete : RiemannianMetricComplete (I := I) (g t))
    (O x : M) (hfin : riemannianEDistOf (I := I) (g t) O x ≠ ⊤) :
    ∃ F : ℝ × M → ℝ, ContinuousAt F (t, x) ∧
      F (t, x) = (riemannianEDistOf (I := I) (g t) O x).toReal ∧
      ∀ᶠ p in nhds (t, x), riemannianEDistOf (I := I) (g p.1) O p.2 ≤ ENNReal.ofReal (F p) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨(g t).inner, (g t).contMDiff.continuous, by intro y v w; rfl⟩⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) (M := M) (g t) := by
    intro y w
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    congr 2
  obtain ⟨ε, hε, hεJ⟩ := Metric.mem_nhds_iff.mp ht
  have hwin : Icc (t - ε / 2) (t + ε / 2) ⊆ J := by
    intro s hs
    apply hεJ
    rw [Metric.mem_ball, Real.dist_eq]
    apply abs_lt.mpr
    constructor <;> linarith [hs.1, hs.2]
  exact exists_continuous_distance_upper_support (I := I) g hg
    (show t ∈ Ioo (t - ε / 2) (t + ε / 2) from ⟨by linarith, by linarith⟩)
    hwin hEnorm O x hfin

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_riemannianEDistOf_upper_support_continuousAt
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 J
      (fun t x => Tensor0SBundle.metricTensorField (I := I) (g t) x))
    {t : ℝ} (ht : J ∈ nhds t)
    (hcomplete : RiemannianMetricComplete (I := I) (g t))
    (O x : M) (hfin : riemannianEDistOf (I := I) (g t) O x ≠ ⊤) :
    ∃ F : ℝ × M → ℝ, ContinuousAt F (t, x) ∧
      F (t, x) = (riemannianEDistOf (I := I) (g t) O x).toReal ∧
      ∀ᶠ p in nhds (t, x), riemannianEDistOf (I := I) (g p.1) O p.2 ≤ ENNReal.ofReal (F p) := by
  by_cases hdim : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hdim
    let : Subsingleton H := I.injective.subsingleton
    let : DiscreteTopology M := ChartedSpace.discreteTopology H M
    let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    have hfin' : Manifold.riemannianEDist I O x < ⊤ := lt_top_iff_ne_top.mpr hfin
    obtain ⟨γ, hγ0, hγ1, hγ, _⟩ :=
      Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hfin' zero_lt_one
    have hOx : O = x := by
      rw [← hγ0, ← hγ1]
      exact TotallyDisconnectedSpace.eq_of_continuous γ hγ.continuous 0 1
    have hdist : Manifold.riemannianEDist I O x = 0 := by
      rw [hOx, Manifold.riemannianEDist_self]
    refine ⟨fun _ => 0, continuousAt_const, ?_, ?_⟩
    · simp [riemannianEDistOf, hdist]
    · have hnear : ∀ᶠ p : ℝ × M in nhds (t, x), p.2 = x :=
        (continuousAt_snd : ContinuousAt (fun p : ℝ × M => p.2) (t, x)).preimage_mem_nhds
          ((isOpen_discrete ({x} : Set M)).mem_nhds (mem_singleton x))
      filter_upwards [hnear] with p hp
      simp only [hp, hOx, riemannianEDistOf_self, ENNReal.ofReal_zero, le_refl]
  · let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    exact exists_riemannianEDistOf_upper_support_continuousAt_of_nonzero
      g hg ht hcomplete O x hfin

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem exists_compact_eventually_riemannianEDistOf_le_of_nonzero
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ E)]
    (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ}
    (hg : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 J
      (fun t x => Tensor0SBundle.metricTensorField (I := I) (g t) x))
    {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hcomplete : RiemannianMetricComplete (I := I) (g t₀))
    (O : M) (r : ℝ) :
    ∃ L : Set M, IsCompact L ∧ ∀ᶠ t in nhdsWithin t₀ J,
      ∀ x : M, riemannianEDistOf (I := I) (g t) O x ≤ ENNReal.ofReal r → x ∈ L := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let R : ℝ := 2 * (max r 0 + 1)
  have hrR : max r 0 < (1 / 2 : ℝ) * R := by dsimp [R]; linarith
  let K : Set M := {x : M |
      riemannianEDistOf (I := I) (g t₀) O x ≤ ENNReal.ofReal R}
  have hK : IsCompact K := RiemannianMetricComplete.closedEBall_isCompact
    (I := I) (M := M) hcomplete O R
  have hc : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
  have hc1 : (1 / 2 : ℝ) ^ 2 < (1 : ℝ) := by norm_num
  have hcomp := eventually_metric_comparison_on_compact
    (I := I) (M := M) g hg ht₀ hK hc1 (show (1 : ℝ) < 2 by norm_num)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hcomp] with t ht
  intro x hx
  have hlt : riemannianEDistOf (I := I) (g t) O x <
      ENNReal.ofReal ((1 / 2 : ℝ) * R) := by
    apply hx.trans_lt
    exact (ENNReal.ofReal_le_ofReal (le_max_left r 0)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right r 0)).2 hrR)
  have hdist := riemannianEDistOf_le_of_metric_lower_on_ball
    (I := I) (M := M) (g t₀) (g t) O x hc
    (fun y hy v => (ht y hy v).1) hlt
  have hreal : (riemannianEDistOf (I := I) (g t) O x).toReal < (1 / 2 : ℝ) * R :=
    ENNReal.toReal_lt_of_lt_ofReal hlt
  apply hdist.trans
  apply ENNReal.ofReal_le_ofReal
  exact ((div_lt_iff₀ hc).2 (by simpa only [mul_comm] using hreal)).le

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_compact_eventually_riemannianEDistOf_le
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ}
    (hg : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 J
      (fun t x => Tensor0SBundle.metricTensorField (I := I) (g t) x))
    {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hcomplete : RiemannianMetricComplete (I := I) (g t₀))
    (O : M) (r : ℝ) :
    ∃ L : Set M, IsCompact L ∧ ∀ᶠ t in nhdsWithin t₀ J,
      ∀ x : M, riemannianEDistOf (I := I) (g t) O x ≤ ENNReal.ofReal r → x ∈ L := by
  by_cases hdim : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hdim
    let : Subsingleton H := I.injective.subsingleton
    let : DiscreteTopology M := ChartedSpace.discreteTopology H M
    refine ⟨{O}, isCompact_singleton, Filter.Eventually.of_forall ?_⟩
    intro t x hx
    let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    have hfin : Manifold.riemannianEDist I O x < ⊤ := hx.trans_lt ENNReal.ofReal_lt_top
    obtain ⟨γ, hγ0, hγ1, hγ, _⟩ :=
      Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hfin zero_lt_one
    have hOx : O = x := by
      rw [← hγ0, ← hγ1]
      exact TotallyDisconnectedSpace.eq_of_continuous γ hγ.continuous 0 1
    exact hOx.symm
  · let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    exact exists_compact_eventually_riemannianEDistOf_le_of_nonzero
      g hg ht₀ hcomplete O r


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_compact_riemannianEDistOf_le_of_isCompact
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 J
      (fun t x => Tensor0SBundle.metricTensorField (I := I) (g t) x))
    {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J)
    (hcomplete : ∀ t ∈ K, RiemannianMetricComplete (I := I) (g t)) (O : M) (r : ℝ) :
    ∃ L : Set M, IsCompact L ∧ ∀ t ∈ K, ∀ x : M,
      riemannianEDistOf (I := I) (g t) O x ≤ ENNReal.ofReal r → x ∈ L := by
  apply hK.exists_compact_superset_of_eventually
    (fun t => {x : M | riemannianEDistOf (I := I) (g t) O x ≤ ENNReal.ofReal r})
  intro t ht
  obtain ⟨L, hL, hnear⟩ := exists_compact_eventually_riemannianEDistOf_le
    (I := I) (M := M) g hg (hKJ ht) (hcomplete t ht) O r
  exact ⟨L, hL, hnear.filter_mono (nhdsWithin_mono t hKJ)⟩


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem lowerSemicontinuousWithinAt_riemannianEDistOf
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 J
      (fun t x => Tensor0SBundle.metricTensorField (I := I) (g t) x))
    {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hcomplete : RiemannianMetricComplete (I := I) (g t₀)) (O x : M) :
    LowerSemicontinuousWithinAt (fun p : ℝ × M =>
      riemannianEDistOf (I := I) (g p.1) O p.2) (J ×ˢ univ) (t₀, x) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  have hgcont : Continuous (fun y => riemannianEDistOf (I := I) (g t₀) O y) := by
    let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨(g t₀).toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
      ⟨⟨(g t₀).inner, (g t₀).contMDiff.continuous, by intro y v w; rfl⟩⟩
    have hc : Continuous (fun y : M => Manifold.riemannianEDist I O y) := by
      simpa only [Manifold.riemannianEDist_comm] using
        (Exponential.continuous_riemannianEDist_to (I := I) (M := M) O)
    exact hc
  intro a ha
  obtain ⟨r, hrnn, har, hrd⟩ := ENNReal.lt_iff_exists_real_btwn.mp ha
  obtain ⟨s, hsnn, hrs, hsd⟩ := ENNReal.lt_iff_exists_real_btwn.mp hrd
  have hr : 0 < r := ENNReal.ofReal_pos.mp (bot_le.trans_lt har)
  have hrsreal : r < s := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hrnn).mp hrs
  have hs : 0 < s := hr.trans hrsreal
  let c : ℝ := r / s
  have hc : 0 < c := div_pos hr hs
  have hc1 : c < 1 := (div_lt_one hs).2 hrsreal
  have hcSq : c ^ 2 < 1 := by nlinarith
  let R : ℝ := 2 * s
  have hcR : c * R = 2 * r := by dsimp [c, R]; field_simp
  have hrR : r < c * R := by rw [hcR]; linarith
  obtain ⟨K, hK, hnearK⟩ := exists_compact_eventually_riemannianEDistOf_le
    (I := I) (M := M) g hg ht₀ hcomplete O R
  have hcover := hnearK.self_of_nhdsWithin ht₀
  have hcomp := eventually_metric_comparison_on_compact
    (I := I) (M := M) g hg ht₀ hK hcSq (show (1 : ℝ) < 2 by norm_num)
  have hfst : Tendsto (fun p : ℝ × M => p.1) (nhdsWithin (t₀, x) (J ×ˢ univ))
      (nhdsWithin t₀ J) :=
    continuousAt_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hp => hp.1)
  have hnear : ∀ᶠ p : ℝ × M in nhdsWithin (t₀, x) (J ×ˢ univ),
      ENNReal.ofReal s < riemannianEDistOf (I := I) (g t₀) O p.2 :=
    ((hgcont.comp continuous_snd).continuousAt.eventually (Ioi_mem_nhds hsd)).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hfst hcomp, hnear] with p hp hps
  apply har.trans_le
  by_contra hn
  have hdr : riemannianEDistOf (I := I) (g p.1) O p.2 < ENNReal.ofReal r :=
    lt_of_not_ge hn
  have hdR := hdr.trans ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hrnn).2 hrR)
  have hdist := riemannianEDistOf_le_of_metric_lower_on_ball
    (I := I) (M := M) (g t₀) (g p.1) O p.2 hc
    (fun y hy v => (hp y (hcover y hy) v).1) hdR
  have hdrreal : (riemannianEDistOf (I := I) (g p.1) O p.2).toReal < r :=
    ENNReal.toReal_lt_of_lt_ofReal hdr
  have hrsdiv : r / c = s := by dsimp [c]; field_simp
  have hddiv : (riemannianEDistOf (I := I) (g p.1) O p.2).toReal / c ≤ s := by
    rw [← hrsdiv]
    exact (div_le_div_of_nonneg_right hdrreal.le hc.le)
  have hle := hdist.trans (ENNReal.ofReal_le_ofReal hddiv)
  exact (not_lt_of_ge hle) hps


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem continuousAt_riemannianEDistOf
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 J
      (fun t x => Tensor0SBundle.metricTensorField (I := I) (g t) x))
    {t₀ : ℝ} (ht₀ : J ∈ nhds t₀)
    (hcomplete : RiemannianMetricComplete (I := I) (g t₀)) (O x : M) :
    ContinuousAt (fun p : ℝ × M => riemannianEDistOf (I := I) (g p.1) O p.2) (t₀, x) := by
  apply continuousAt_iff_lower_upperSemicontinuousAt.2
  constructor
  · have hlower := lowerSemicontinuousWithinAt_riemannianEDistOf
      (I := I) (M := M) g hg (mem_of_mem_nhds ht₀) hcomplete O x
    have hJn : J ×ˢ (univ : Set M) ∈ nhds (t₀, x) := prod_mem_nhds ht₀ univ_mem
    simpa only [lowerSemicontinuousWithinAt_iff, lowerSemicontinuousAt_iff,
      (nhdsWithin_eq_nhds.mpr hJn)] using hlower
  · by_cases hfin : riemannianEDistOf (I := I) (g t₀) O x = ⊤
    · intro b hb
      simp only [hfin, not_top_lt] at hb
    obtain ⟨F, hF, hFeq, hupper⟩ := exists_riemannianEDistOf_upper_support_continuousAt
      (I := I) (M := M) g hg ht₀ hcomplete O x hfin
    have hEF : ContinuousAt (fun p => ENNReal.ofReal (F p)) (t₀, x) :=
      ENNReal.continuous_ofReal.continuousAt.comp hF
    have hEFeq : ENNReal.ofReal (F (t₀, x)) = riemannianEDistOf (I := I) (g t₀) O x := by
      rw [hFeq, ENNReal.ofReal_toReal hfin]
    intro b hb
    have hnear : ∀ᶠ p in nhds (t₀, x), ENNReal.ofReal (F p) < b :=
      hEF.eventually (Iio_mem_nhds (by
        change ENNReal.ofReal (F (t₀, x)) < b
        rwa [hEFeq]))
    filter_upwards [hupper, hnear] with p hp hpF
    exact hp.trans_lt hpF


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem continuousOn_riemannianEDistOf_icc
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hg : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 (Icc a b)
      (fun t x => Tensor0SBundle.metricTensorField (I := I) (g t) x))
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (g t)) (O : M) :
    ContinuousOn (fun p : ℝ × M => riemannianEDistOf (I := I) (g p.1) O p.2)
      (Icc a b ×ˢ univ) := by
  by_cases hab : a ≤ b
  · let φ : ℝ → ℝ := fun t => (Set.projIcc a b hab t : ℝ)
    have hφ : Continuous φ := continuous_subtype_val.comp continuous_projIcc
    have hφmem : ∀ t : ℝ, φ t ∈ Icc a b := fun t => (Set.projIcc a b hab t).property
    have hφeq : ∀ t ∈ Icc a b, φ t = t := by
      intro t ht
      simp only [φ, Set.projIcc_of_mem hab ht]
    have hgφ : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 univ
        (fun t x => Tensor0SBundle.metricTensorField (I := I) (g (φ t)) x) :=
      tensor0SFamilyContinuousOnSet.comp_time hg hφ (fun t _ => hφmem t)
    have hext : Continuous (fun p : ℝ × M => riemannianEDistOf (I := I) (g (φ p.1)) O p.2) := by
      rw [continuous_iff_continuousAt]
      intro p
      exact continuousAt_riemannianEDistOf (I := I) (M := M) (fun t => g (φ t)) hgφ
        univ_mem (hcomplete (φ p.1) (hφmem p.1)) O p.2
    apply hext.continuousOn.congr
    intro p hp
    dsimp only
    rw [hφeq p.1 hp.1]
  · simp only [Icc_eq_empty_of_lt (lt_of_not_ge hab), empty_prod]
    exact continuousOn_empty _

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem continuousOn_riemannianEDistOf
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : J.OrdConnected)
    (hg : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 J
      (fun t x => Tensor0SBundle.metricTensorField (I := I) (g t) x))
    (hcomplete : ∀ t ∈ J, RiemannianMetricComplete (I := I) (g t)) (O : M) :
    ContinuousOn (fun p : ℝ × M => riemannianEDistOf (I := I) (g p.1) O p.2)
      (J ×ˢ univ) := by
  intro p hp
  obtain ⟨a, b, hpa, _, habJ, hnear⟩ := hJ.exists_Icc_subset_mem_nhdsWithin hp.1 hp.1
  have hc := continuousOn_riemannianEDistOf_icc (I := I) (M := M) g
    (hg.mono habJ) (fun t ht => hcomplete t (habJ ht)) O p ⟨hpa, mem_univ _⟩
  apply hc.mono_of_mem_nhdsWithin
  have hfst : Tendsto (fun q : ℝ × M => q.1) (nhdsWithin p (J ×ˢ univ))
      (nhdsWithin p.1 J) :=
    continuousAt_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hq => hq.1)
  filter_upwards [hfst hnear] with q hq
  exact ⟨hq, mem_univ _⟩

end DifferentialGeometry.Geometry.Riemannian
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/DistanceFamily.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/DistanceCutoff.lean ======
section


noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

theorem exists_compact_distance_cutoff_support
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 J
      (fun t x => Tensor0SBundle.metricTensorField (I := I) (g t) x))
    {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J)
    (hcomplete : ∀ t ∈ K, RiemannianMetricComplete (I := I) (g t))
    (O : M) {a : ℝ} (ha : 0 < a) :
    ∃ L : Set M, IsCompact L ∧
      ∀ t ∈ K, ∀ x ∉ L, Analysis.CutoffProfile.evalue
        (ENNReal.ofReal a * riemannianEDistOf (I := I) (g t) O x) = 0 := by
  obtain ⟨L, hL, hcover⟩ := exists_compact_riemannianEDistOf_le_of_isCompact
    (I := I) g hg hK hKJ hcomplete O (2 / a)
  refine ⟨L, hL, ?_⟩
  intro t ht x hx
  have hdist : ENNReal.ofReal (2 / a) ≤ riemannianEDistOf (I := I) (g t) O x := by
    by_contra hn
    exact hx (hcover t ht x (le_of_not_ge hn))
  apply Analysis.CutoffProfile.evalue_zero_of_ge
  have hmul := mul_le_mul_right hdist (ENNReal.ofReal a)
  rw [← ENNReal.ofReal_mul ha.le] at hmul
  have hcoef : a * (2 / a) = 2 := by field_simp
  simpa only [hcoef, ENNReal.ofReal_ofNat] using hmul

theorem continuousOn_distance_cutoff
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : J.OrdConnected)
    (hg : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 J
      (fun t x => Tensor0SBundle.metricTensorField (I := I) (g t) x))
    (hcomplete : ∀ t ∈ J, RiemannianMetricComplete (I := I) (g t))
    (O : M) (a : ℝ) :
    ContinuousOn (fun p : ℝ × M => Analysis.CutoffProfile.evalue
      (ENNReal.ofReal a * riemannianEDistOf (I := I) (g p.1) O p.2))
      (J ×ˢ (Set.univ : Set M)) := by
  have hd := continuousOn_riemannianEDistOf (I := I) g hJ hg hcomplete O
  have hmul : Continuous (fun r : ENNReal => ENNReal.ofReal a * r) :=
    ENNReal.continuous_const_mul ENNReal.ofReal_ne_top
  exact Analysis.CutoffProfile.continuous_evalue.comp_continuousOn (hmul.comp_continuousOn hd)

omit [SigmaCompactSpace M] in
open scoped Bundle ENNReal NNReal in
open Geometry.Operator in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem grad_norm_distance_cutoff_le
    (g h : SmoothRiemannianMetric I M) (hgh : ∀ x v, g.inner x v v ≤ h.inner x v v)
    (o : M) (a : ℝ≥0) (x : M) :
    Real.sqrt (h.inner x
      (gradFun h (fun y => Analysis.CutoffProfile.evalue
        ((a : ℝ≥0∞) * riemannianEDistOf g o y)) x)
      (gradFun h (fun y => Analysis.CutoffProfile.evalue
        ((a : ℝ≥0∞) * riemannianEDistOf g o y)) x)) ≤ Analysis.CutoffProfile.derivBound * a := by
  let : LocallyCompactSpace M := _root_.Manifold.locallyCompact_of_finiteDimensional I
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  have hlip := Analysis.CutoffProfile.lipschitzWith_edist a o
  apply grad_norm_le_lip_all h (L := ⟨Analysis.CutoffProfile.derivBound,
    Analysis.CutoffProfile.derivBound_nonneg⟩ * a)
  intro y z
  exact (hlip y z).trans (mul_le_mul_right (edistOf_mono g h hgh y z) _)

omit [T2Space M] [SigmaCompactSpace M] in
open scoped ENNReal NNReal in
open Geometry.Operator in
theorem support_gradFun_distance_cutoff_subset
    (g h : SmoothRiemannianMetric I M) (o : M) (a : ℝ≥0) :
    Function.support (fun x => gradFun h (fun y => Analysis.CutoffProfile.evalue
        ((a : ℝ≥0∞) * riemannianEDistOf g o y)) x) ⊆
      {x | (a : ℝ≥0∞) * riemannianEDistOf g o x ∈ Set.Ioo 1 2} := by
  intro x hx
  let f : M → ℝ := fun y => Analysis.CutoffProfile.evalue
    ((a : ℝ≥0∞) * riemannianEDistOf g o y)
  have hd : MDifferentiableAt I 𝓘(ℝ, ℝ) f x := by
    by_contra hn
    exact hx (gradFun_eq_zero_of_mfderiv_eq_zero h f (mfderiv_zero_of_not_mdifferentiableAt hn))
  constructor
  · by_contra hn
    have hf : f x = 1 := Analysis.CutoffProfile.evalue_one_of_le (le_of_not_gt hn)
    have hmax : IsLocalMax f x := Filter.Eventually.of_forall fun y => by
      rw [hf]
      exact (Analysis.CutoffProfile.evalue_mem_Icc _).2
    exact hx (gradientFun_eq_zero_of_isLocalMax h hmax hd)
  · by_contra hn
    have hf : f x = 0 := Analysis.CutoffProfile.evalue_zero_of_ge (le_of_not_gt hn)
    have hmin : IsLocalMin f x := Filter.Eventually.of_forall fun y => by
      rw [hf]
      exact (Analysis.CutoffProfile.evalue_mem_Icc _).1
    exact hx (gradientFun_eq_zero_of_isLocalMin h hmin hd)

omit [SigmaCompactSpace M] in
open scoped ENNReal NNReal in
open Geometry.Operator in
theorem abs_inner_grad_distance_cutoff_le_of_linear_growth
    (g h : SmoothRiemannianMetric I M) (hgh : ∀ x v, g.inner x v v ≤ h.inner x v v)
    (o : M) (a C : ℝ≥0) (x : M) (v : TangentSpace I x) {w : ℝ} (hw : 0 ≤ w)
    (hv : Real.sqrt (h.inner x v v) ≤ C * (1 + (riemannianEDistOf g o x).toReal) * w) :
    |h.inner x v (gradFun h (fun y => Analysis.CutoffProfile.evalue
      ((a : ℝ≥0∞) * riemannianEDistOf g o y)) x)| ≤
        Analysis.CutoffProfile.derivBound * C * (a + 2) * w := by
  let f : M → ℝ := fun y => Analysis.CutoffProfile.evalue
    ((a : ℝ≥0∞) * riemannianEDistOf g o y)
  by_cases hz : gradFun h f x = 0
  · change |h.inner x v (gradFun h f x)| ≤ _
    rw [hz, map_zero, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg Analysis.CutoffProfile.derivBound_nonneg C.coe_nonneg)
      (by positivity)) hw
  have hs := support_gradFun_distance_cutoff_subset g h o a hz
  have hr : (a : ℝ) * (riemannianEDistOf g o x).toReal < 2 := by
    have hp : (a : ℝ≥0∞) * riemannianEDistOf g o x ≠ ⊤ :=
      ne_top_of_le_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hs.2.le
    have hh := (ENNReal.toReal_lt_toReal hp (by norm_num)).mpr hs.2
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofNat] using hh
  have hc := grad_norm_distance_cutoff_le g h hgh o a x
  calc
    _ ≤ Real.sqrt (h.inner x v v) *
        Real.sqrt (h.inner x (gradFun h f x) (gradFun h f x)) :=
      abs_inner_le_sqrt_mul_sqrt h x v (gradFun h f x)
    _ ≤ (C * (1 + (riemannianEDistOf g o x).toReal) * w) *
        (Analysis.CutoffProfile.derivBound * a) :=
      mul_le_mul hv hc (Real.sqrt_nonneg _) (by positivity)
    _ = Analysis.CutoffProfile.derivBound * C *
        (a + a * (riemannianEDistOf g o x).toReal) * w := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right hr.le _) (by
        exact mul_nonneg Analysis.CutoffProfile.derivBound_nonneg C.coe_nonneg)) hw

section
open Filter
open scoped ENNReal NNReal Topology Bundle

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem hasCompactSupport_distance_cutoff
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {a : ℝ≥0} (ha : 0 < a) :
    HasCompactSupport (fun x => Analysis.CutoffProfile.evalue
      ((a : ℝ≥0∞) * riemannianEDistOf g o x)) := by
  by_cases hdim : Module.finrank ℝ E = 0
  · let _ : Subsingleton E := Module.finrank_zero_iff.mp hdim
    let _ : Subsingleton H := I.injective.subsingleton
    let _ : DiscreteTopology M := ChartedSpace.discreteTopology H M
    let _ : Bundle.RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    apply (isCompact_singleton (x := o)).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_singleton
    intro x hx
    have hfin : riemannianEDistOf g o x ≠ ⊤ := by
      intro htop
      apply hx
      apply Analysis.CutoffProfile.evalue_zero_of_ge
      rw [htop, ENNReal.mul_top (by exact_mod_cast ha.ne')]
      exact le_top
    have hfin' : _root_.Manifold.riemannianEDist I o x < ⊤ := lt_top_iff_ne_top.mpr hfin
    obtain ⟨γ, hγ0, hγ1, hγ, _⟩ :=
      _root_.Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hfin' zero_lt_one
    have hox : o = x := by
      rw [← hγ0, ← hγ1]
      exact TotallyDisconnectedSpace.eq_of_continuous γ hγ.continuous 0 1
    exact mem_singleton_iff.mpr hox.symm
  · let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    have haR : (0 : ℝ) < a := ha
    have hK := hg.closedEBall_isCompact o (2 / (a : ℝ))
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    have hd : ENNReal.ofReal (2 / (a : ℝ)) ≤ riemannianEDistOf g o x :=
      (not_le.mp hn).le
    apply hx
    apply Analysis.CutoffProfile.evalue_zero_of_ge
    have hmul := mul_le_mul_right hd (a : ℝ≥0∞)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul haR.le] at hmul
    have hcoef : (a : ℝ) * (2 / a) = 2 := by field_simp
    simpa only [hcoef, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal] using hmul

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem eventually_distance_cutoff_eq_one_on_isCompact
    [PreconnectedSpace M] (g : SmoothRiemannianMetric I M) (o : M)
    {K : Set M} (hK : IsCompact K) {ι : Type*} {l : Filter ι}
    (a : ι → ℝ≥0) (ha : Tendsto a l (𝓝 0)) :
    ∀ᶠ i in l, ∀ x ∈ K, Analysis.CutoffProfile.evalue
      ((a i : ℝ≥0∞) * riemannianEDistOf g o x) = 1 := by
  have hd : Continuous (fun x => (riemannianEDistOf g o x).toReal) :=
    continuous_iff_continuousAt.mpr fun x =>
      (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g o x)).comp
        (continuous_riemannianEDist g o).continuousAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  have haR : Tendsto (fun i => (a i : ℝ)) l (𝓝 0) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp ha
  have hab : Tendsto (fun i => (a i : ℝ) * B) l (𝓝 0) := by
    simpa only [zero_mul] using haR.mul_const B
  filter_upwards [hab.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with i hi x hx
  apply Analysis.CutoffProfile.evalue_one_of_le
  apply (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (riemannianEDistOf_ne_top g o x)) ENNReal.one_ne_top).mp
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_one]
  have hxB : (riemannianEDistOf g o x).toReal ≤ B := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using hB x hx
  exact (mul_le_mul_of_nonneg_left hxB (a i).coe_nonneg).trans hi.le

omit [I.Boundaryless] [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem edist_distance_cutoff_le
    (g : SmoothRiemannianMetric I M) (o : M) (a : ℝ≥0) (x y : M) :
    edist (Analysis.CutoffProfile.evalue ((a : ℝ≥0∞) * riemannianEDistOf g o x))
      (Analysis.CutoffProfile.evalue ((a : ℝ≥0∞) * riemannianEDistOf g o y)) ≤
      (⟨Analysis.CutoffProfile.derivBound, Analysis.CutoffProfile.derivBound_nonneg⟩ * a : ℝ≥0) *
        riemannianEDistOf g x y := by
  let : LocallyCompactSpace M := _root_.Manifold.locallyCompact_of_finiteDimensional I
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  exact Analysis.CutoffProfile.lipschitzWith_edist a o x y


end

end DifferentialGeometry.Geometry.Riemannian
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/DistanceCutoff.lean ======
