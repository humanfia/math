-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/OpenPartialHomeomorph/SegmentSide.lean, DifferentialGeometry/Topology/Connected/LastIntersection.lean, DifferentialGeometry/Geometry/Neck/SpatialLevelOverlap.lean, DifferentialGeometry/Geometry/Neck/SpatialBarrierCollar.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Connected.Basic
import Submission.DG.Geometry.Neck.SpatialOverlap
import Submission.DG.Geometry.Neck.SpatialFixedRecentering
import Mathlib.Topology.OpenPartialHomeomorph.Composition

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/OpenPartialHomeomorph/SegmentSide.lean ======
section


set_option autoImplicit false
open Set Filter
open scoped Topology

namespace OpenPartialHomeomorph

variable {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]

theorem exists_signed_germ_of_segment
    (T : OpenPartialHomeomorph (N × ℝ) M) {a b : ℝ} (hab : a < b)
    (γ : ℝ → M) (hγ : ContinuousOn γ (Icc a b))
    (htarget : ∀ t ∈ Icc a b, γ t ∈ T.target)
    (hbase : (T.symm (γ a)).2 = 0) {V : Set M}
    (htail : ∀ t ∈ Ioc a b, γ t ∈ V)
    (havoid : Disjoint V (range fun q : N => T (q,0))) :
    ∃ ν : ℝ, (ν = 1 ∨ ν = -1) ∧
      (∀ t ∈ Ioc a b, 0 < ν * (T.symm (γ t)).2) ∧
      ∀ r : ℝ, 0 < r → ∃ q : N, ∃ t ∈ Ioo (0 : ℝ) r, T (q,ν*t) ∈ V := by
  let f : ℝ → ℝ := fun t => (T.symm (γ t)).2
  have hf : ContinuousOn f (Icc a b) := continuous_snd.continuousOn.comp
    (T.continuousOn_symm.comp hγ htarget) (fun _ _ => mem_univ _)
  have hnonzero : ∀ t ∈ Ioc a b, f t ≠ 0 := by
    intro t ht heq
    apply disjoint_left.mp havoid (htail t ht)
    refine ⟨(T.symm (γ t)).1,?_⟩
    change T ((T.symm (γ t)).1,0) = γ t
    rw [← heq]
    exact T.right_inv (htarget t ⟨ht.1.le,ht.2⟩)
  have hend : f b ≠ 0 := hnonzero b ⟨hab,le_rfl⟩
  have hsign : (∀ t ∈ Ioc a b, 0 < f t) ∨ (∀ t ∈ Ioc a b, f t < 0) := by
    rcases lt_or_gt_of_ne hend with hbneg | hbpos
    · right
      intro t ht
      by_contra hn
      have hft := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm (hnonzero t ht))
      obtain ⟨c,hc,hfc⟩ := isPreconnected_Ioc.intermediate_value
        (show b ∈ Ioc a b from ⟨hab,le_rfl⟩) ht
        (hf.mono Ioc_subset_Icc_self) ⟨hbneg.le,hft.le⟩
      exact hnonzero c hc hfc
    · left
      intro t ht
      by_contra hn
      have hft := lt_of_le_of_ne (le_of_not_gt hn) (hnonzero t ht)
      obtain ⟨c,hc,hfc⟩ := isPreconnected_Ioc.intermediate_value ht
        (show b ∈ Ioc a b from ⟨hab,le_rfl⟩)
        (hf.mono Ioc_subset_Icc_self) ⟨hft.le,hbpos.le⟩
      exact hnonzero c hc hfc
  have hsmall (r : ℝ) (hr : 0 < r) : ∃ t ∈ Ioc a b, |f t| < r := by
    have hfcont := hf a ⟨le_rfl,hab.le⟩
    change Tendsto f (𝓝[Icc a b] a) (𝓝 (f a)) at hfcont
    have hfa : f a = 0 := hbase
    have hI : Ioo (-r) r ∈ 𝓝 (f a) := by rw [hfa]; exact Ioo_mem_nhds (by linarith) hr
    have hnear := hfcont hI
    have hwithin : 𝓝[>] a ≤ 𝓝[Icc a b] a := by
      apply nhdsWithin_le_of_mem
      filter_upwards [Ioo_mem_nhdsGT hab] with t ht
      exact ⟨ht.1.le,ht.2.le⟩
    have hfsmall : ∀ᶠ t in 𝓝[>] a, f t ∈ Ioo (-r) r := hwithin hnear
    obtain ⟨t,ht,hft⟩ := ((show ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b from Ioo_mem_nhdsGT hab).and hfsmall).exists
    exact ⟨t,⟨ht.1,ht.2.le⟩,abs_lt.mpr hft⟩
  rcases hsign with hsign | hsign
  · refine ⟨1,Or.inl rfl,?_,?_⟩
    · simpa only [one_mul] using hsign
    · intro r hr
      obtain ⟨t,ht,hft⟩ := hsmall r hr
      refine ⟨(T.symm (γ t)).1,f t,⟨hsign t ht,(abs_lt.mp hft).2⟩,?_⟩
      change T ((T.symm (γ t)).1,1 * (T.symm (γ t)).2) ∈ V
      rw [one_mul]
      exact (T.right_inv (htarget t ⟨ht.1.le,ht.2⟩)).symm ▸ htail t ht
  · refine ⟨-1,Or.inr rfl,?_,?_⟩
    · intro t ht
      have h := hsign t ht
      change 0 < -1 * f t
      linarith
    · intro r hr
      obtain ⟨t,ht,hft⟩ := hsmall r hr
      refine ⟨(T.symm (γ t)).1,-f t,⟨neg_pos.mpr (hsign t ht),by linarith [(abs_lt.mp hft).1]⟩,?_⟩
      change T ((T.symm (γ t)).1,-1 * -(T.symm (γ t)).2) ∈ V
      rw [neg_mul,one_mul,neg_neg]
      exact (T.right_inv (htarget t ⟨ht.1.le,ht.2⟩)).symm ▸ htail t ht

end OpenPartialHomeomorph
end
-- ====== end DifferentialGeometry/Topology/OpenPartialHomeomorph/SegmentSide.lean ======

-- ====== begin DifferentialGeometry/Topology/Connected/LastIntersection.lean ======
section


set_option autoImplicit false
open Set

namespace DifferentialGeometry.Topology

theorem exists_last_intersection_segment
    {X : Type*} [TopologicalSpace X] {F : Set X} (hF : IsClosed F)
    {a b : ℝ} (hab : a < b) (γ : ℝ → X) (hγ : ContinuousOn γ (Icc a b))
    (ha : γ a ∈ F) (hb : γ b ∉ F) :
    ∃ c ∈ Ico a b, γ c ∈ F ∧
      (∀ t ∈ Ioc c b, γ t ∉ F) ∧
      γ '' Ioc c b ⊆ connectedComponentIn Fᶜ (γ b) := by
  obtain ⟨C,hC,hpre⟩ := continuousOn_iff_isClosed.mp hγ F hF
  have hcompact : IsCompact (γ ⁻¹' F ∩ Icc a b) := by
    rw [hpre,inter_comm]
    exact isCompact_Icc.inter_right hC
  obtain ⟨c,hc,hmax⟩ := hcompact.exists_isMaxOn
    ⟨a,ha,le_rfl,hab.le⟩ continuous_id.continuousOn
  have hcb : c < b := lt_of_le_of_ne hc.2.2 (fun h => hb (h ▸ hc.1))
  have htail : ∀ t ∈ Ioc c b, γ t ∉ F := by
    intro t ht hFt
    exact (not_lt_of_ge (hmax ⟨hFt,hc.2.1.trans ht.1.le,ht.2⟩)) ht.1
  refine ⟨c,⟨hc.2.1,hcb⟩,hc.1,htail,?_⟩
  have hconnected : IsPreconnected (γ '' Ioc c b) :=
    isPreconnected_Ioc.image γ (hγ.mono (fun t ht => ⟨hc.2.1.trans ht.1.le,ht.2⟩))
  exact hconnected.subset_connectedComponentIn ⟨b,⟨hcb,le_rfl⟩,rfl⟩
    (by rintro x ⟨t,ht,rfl⟩; exact htail t ht)

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Connected/LastIntersection.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/SpatialLevelOverlap.lean ======
section


set_option autoImplicit false

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

private theorem abs_height_lt_of_scaled_difference
    {r₀ r₁ σ s₀ s₁ v E : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hsqrt : r₁ ≤ 2 * r₀) (hσ : σ = 1 ∨ σ = -1)
    (hs₀ : |s₀| ≤ 1 / 8) (hs₁ : |s₁| ≤ 1 / 8)
    (hE : 0 ≤ E) (hCeps : E ≤ 1 / 64)
    (hestq : |0 - σ * (r₁⁻¹ * v) - (r₀⁻¹ * s₀ - σ * (r₁⁻¹ * s₁))| ≤ E / r₀) :
    |v| < 1 / 2 := by
  have hscaled : |(-σ * v) - (r₁ / r₀ * s₀ - σ * s₁)| ≤ 2 * E := by
    have hh := mul_le_mul_of_nonneg_left hestq hr₁.le
    have hid : r₁ * (0 - σ * (r₁⁻¹ * v) - (r₀⁻¹ * s₀ - σ * (r₁⁻¹ * s₁))) =
        (-σ * v) - (r₁ / r₀ * s₀ - σ * s₁) := by
      field_simp
      ring
    have habsmul : |r₁ * (0 - σ * (r₁⁻¹ * v) -
        (r₀⁻¹ * s₀ - σ * (r₁⁻¹ * s₁)))| =
        r₁ * |0 - σ * (r₁⁻¹ * v) - (r₀⁻¹ * s₀ - σ * (r₁⁻¹ * s₁))| := by
      rw [abs_mul, abs_of_pos hr₁]
    rw [← habsmul, hid] at hh
    apply hh.trans
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hr₀).mpr
    nlinarith [mul_le_mul_of_nonneg_right hsqrt hE]
  have hratio_pos : 0 ≤ r₁ / r₀ := (div_pos hr₁ hr₀).le
  have hratio_le : r₁ / r₀ ≤ 2 := (div_le_iff₀ hr₀).mpr hsqrt
  have hlo := mul_le_mul_of_nonneg_left (abs_le.mp hs₀).1 hratio_pos
  have hhi := mul_le_mul_of_nonneg_left (abs_le.mp hs₀).2 hratio_pos
  have hvabs : |v| < 1 / 2 := by
    have hl := (abs_le.mp hscaled).1
    have hu := (abs_le.mp hscaled).2
    rcases hσ with rfl | rfl <;> rw [abs_lt] <;>
      constructor <;> nlinarith [(abs_le.mp hs₁).1, (abs_le.mp hs₁).2]
  exact hvabs

theorem exists_spatial_neck_level_slab_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (p₀ p₁ : M)
          (nk₀ : SpatialNeck g eps p₀) (nk₁ : SpatialNeck g eps p₁)
          (u₀ u₁ : Sphere 2) (a b s₀ s₁ : ℝ),
          |a| ≤ 3 → |b| ≤ 3 → |s₀| ≤ 1 / 8 → |s₁| ≤ 1 / 8 →
          nk₀.map (u₀, a + s₀) = nk₁.map (u₁, b + s₁) →
          (nk₀.map '' (univ ×ˢ Icc (a - 1) (a + 1)) ⊆
            nk₁.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)) ∧
          ∀ q : Sphere 2, |(nk₁.map.symm (nk₀.map (q, a))).2 - b| < 1 / 2 := by
  obtain ⟨eta₀, C, heta₀, hsmall₀, hC, hbound⟩ :=
    exists_spatial_neck_anchored_overlap_estimates.{u}
  obtain ⟨eta₁, heta₁, _, hintersection⟩ := exists_spatial_neck_intersection_tolerance.{u}
  let eta : ℝ := min (eta₀ / 13000)
    (min (eta₁ / 13000) (min (1 / 156000) (1 / (832000 * C))))
  have heta : 0 < eta := by dsimp only [eta]; positivity
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ g p₀ p₁ nk₀ nk₁ u₀ u₁ a b s₀ s₁ ha hb hs₀ hs₁ hmeet
  let alpha : ℝ := 13000 * eps
  have halpha₀ : alpha ≤ eta₀ := by
    have h := heps.trans (min_le_left _ _)
    dsimp only [alpha]
    linarith
  have halpha₁ : alpha ≤ eta₁ := by
    have h := heps.trans ((min_le_right _ _).trans (min_le_left _ _))
    dsimp only [alpha]
    linarith
  have hepssmall : eps ≤ 1 / 156000 :=
    heps.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hCeps : C * alpha ≤ 1 / 64 := by
    have h := heps.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    have hh := (le_div_iff₀ (show 0 < 832000 * C by positivity)).mp h
    dsimp only [alpha]
    nlinarith
  have hasmall : alpha < 1 / 11 := by dsimp only [alpha]; linarith
  obtain ⟨out₀, _, hm₀⟩ := nk₀.exists_at_coordinate hasmall le_rfl u₀
    (ha.trans (by norm_num))
  obtain ⟨out₁, _, hm₁⟩ := nk₁.exists_at_coordinate hasmall le_rfl u₁
    (hb.trans (by norm_num))
  have hmap₀ := nk₀.translated_map_apply u₀ out₀ hm₀
  have hmap₁ := nk₁.translated_map_apply u₁ out₁ hm₁
  have hmeet' : out₀.map (u₀, s₀) = out₁.map (u₁, s₁) := by
    rw [hmap₀, hmap₁]
    exact hmeet
  let z : M := out₀.map (u₀, s₀)
  have hz₀ : z ∈ out₀.map '' (univ ×ˢ Icc (-1 : ℝ) 1) :=
    ⟨(u₀, s₀), ⟨mem_univ _, by constructor <;> linarith [(abs_le.mp hs₀).1,
      (abs_le.mp hs₀).2]⟩, rfl⟩
  have hz₁ : z ∈ out₁.map '' (univ ×ˢ Icc (-1 : ℝ) 1) :=
    ⟨(u₁, s₁), ⟨mem_univ _, by constructor <;> linarith [(abs_le.mp hs₁).1,
      (abs_le.mp hs₁).2]⟩, hmeet'.symm⟩
  have hlen : (1 : ℝ) < alpha⁻¹ :=
    (one_lt_inv₀ out₀.eps_pos).mpr (out₀.eps_small.trans (by norm_num))
  have hunit : (univ ×ˢ Icc (-1 : ℝ) 1 : Set Cylinder) ⊆
      univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹ := by
    intro v hv
    exact ⟨hv.1, (neg_lt_neg hlen).trans_le hv.2.1, hv.2.2.trans_lt hlen⟩
  obtain ⟨_, _, _, hsub, _⟩ := hintersection alpha halpha₁ M g _ _ out₀ out₁
    ⟨z, hz₀, hz₁⟩
  obtain ⟨σ, hσ, hest⟩ := hbound alpha halpha₀ M g _ _ out₀ out₁ z hz₀ hz₁
  have hratio := out₁.scalar_ratio_of_common_point out₀ (halpha₀.trans_lt hsmall₀)
    ((image_mono hunit) hz₁) ((image_mono hunit) hz₀)
  have hQ : metricScalarAt g (nk₁.map (u₁, b)) ≤
      4 * metricScalarAt g (nk₀.map (u₀, a)) := by
    apply (div_le_iff₀ out₀.Q_pos).mp
    have hh := (abs_le.mp hratio).2
    linarith [halpha₀.trans_lt hsmall₀]
  let r₀ := Real.sqrt (metricScalarAt g (nk₀.map (u₀, a)))
  let r₁ := Real.sqrt (metricScalarAt g (nk₁.map (u₁, b)))
  have hr₀ : 0 < r₀ := Real.sqrt_pos.mpr out₀.Q_pos
  have hr₁ : 0 < r₁ := Real.sqrt_pos.mpr out₁.Q_pos
  have hsqrt : r₁ ≤ 2 * r₀ := by
    dsimp only [r₀, r₁]
    nlinarith [Real.sq_sqrt out₀.Q_pos.le, Real.sq_sqrt out₁.Q_pos.le,
      Real.sqrt_nonneg (metricScalarAt g (nk₀.map (u₀, a))),
      Real.sqrt_nonneg (metricScalarAt g (nk₁.map (u₁, b)))]
  have hax₀ (v : Cylinder) (hv : v ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹) :
      out₀.cylindricalChart.axial (out₀.map v) = r₀⁻¹ * v.2 :=
    out₀.cylindricalChart.axial_chart ⟨v, hv⟩
  have hax₁ (v : Cylinder) (hv : v ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹) :
      out₁.cylindricalChart.axial (out₁.map v) = r₁⁻¹ * v.2 :=
    out₁.cylindricalChart.axial_chart ⟨v, hv⟩
  have hzax₀ : out₀.cylindricalChart.axial z = r₀⁻¹ * s₀ :=
    hax₀ _ (hunit ⟨mem_univ _, by constructor <;> linarith [(abs_le.mp hs₀).1,
      (abs_le.mp hs₀).2]⟩)
  have hzax₁ : out₁.cylindricalChart.axial z = r₁⁻¹ * s₁ := by
    change out₁.cylindricalChart.axial (out₀.map (u₀, s₀)) = _
    rw [hmeet']
    exact hax₁ _ (hunit ⟨mem_univ _, by constructor <;> linarith [(abs_le.mp hs₁).1,
      (abs_le.mp hs₁).2]⟩)
  have hfit : 4 + alpha⁻¹ < eps⁻¹ := by
    have hap : 0 < alpha := out₀.eps_pos
    have hp : 0 < 4 + alpha⁻¹ := by positivity
    apply (lt_inv_comm₀ hp nk₀.eps_pos).mpr
    rw [inv_eq_one_div]
    apply (lt_div_iff₀ hp).mpr
    have hc : eps * alpha⁻¹ = 1 / 13000 := by
      dsimp only [alpha]
      field_simp [nk₀.eps_pos.ne']
    nlinarith
  have htranslate (v : Cylinder) (hv : v ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹) :
      (v.1, b + v.2) ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
    exact ⟨mem_univ _, by linarith [(abs_le.mp hb).1, hv.2.1],
      by linarith [(abs_le.mp hb).2, hv.2.2]⟩
  constructor
  · rintro x ⟨v, hv, rfl⟩
    have ht : (v.1, v.2 - a) ∈ univ ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨mem_univ _, by constructor <;> linarith [hv.2.1, hv.2.2]⟩
    obtain ⟨w, hw, heq⟩ := hsub (Or.inl ⟨(v.1, v.2 - a), ht, rfl⟩)
    have hwfull : w ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹ :=
      ⟨hw.1, by constructor <;> linarith [hw.2.1, hw.2.2]⟩
    refine ⟨(w.1, b + w.2), htranslate w hwfull, ?_⟩
    rw [← hmap₁, heq, hmap₀, add_sub_cancel]
  intro q
  have hq : out₀.map (q, 0) ∈ out₀.map '' (univ ×ˢ Icc (-1 : ℝ) 1) :=
    ⟨(q, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩
  obtain ⟨v, hv, heq⟩ := hsub (Or.inl hq)
  have hvfull : v ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹ :=
    ⟨hv.1, by constructor <;> linarith [hv.2.1, hv.2.2]⟩
  have hestq := (hest (out₀.map (q, 0)) (Or.inl hq)).1
  rw [hax₀ _ (hunit ⟨mem_univ _, by norm_num⟩), mul_zero,
    hzax₀, hzax₁, ← heq, hax₁ _ hvfull] at hestq
  change |0 - σ * (r₁⁻¹ * v.2) - (r₀⁻¹ * s₀ - σ * (r₁⁻¹ * s₁))| ≤
    C * alpha / r₀ at hestq
  have hvabs : |v.2| < 1 / 2 := abs_height_lt_of_scaled_difference
    hr₀ hr₁ hsqrt hσ hs₀ hs₁ (mul_nonneg hC.le out₀.eps_pos.le) hCeps hestq
  have hsource := nk₁.domain (htranslate v hvfull)
  have hmap : nk₁.map (v.1, b + v.2) = nk₀.map (q, a) := by
    rw [← hmap₁, heq, hmap₀, add_zero]
  have hinv := nk₁.map.left_inv hsource
  change nk₁.map.symm (nk₁.map (v.1, b + v.2)) = (v.1, b + v.2) at hinv
  rw [← hmap, hinv]
  simpa only [add_sub_cancel_left] using hvabs

private theorem abs_height_lt_of_small_scaled_difference
    {r₀ r₁ σ s t v E : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hsqrt : r₁ ≤ 2 * r₀) (hσ : σ = 1 ∨ σ = -1)
    (hs : |s| ≤ 1 / 100) (ht : |t| ≤ 1 / 100)
    (hE : 0 ≤ E) (hsmall : E ≤ 1 / 64)
    (hest : |r₀⁻¹ * t - σ * (r₁⁻¹ * v) - r₀⁻¹ * s| ≤ E / r₀) :
    |v| < 1 / 8 := by
  have hscaled : |r₁ / r₀ * (t - s) - σ * v| ≤ 2 * E := by
    have hh := mul_le_mul_of_nonneg_left hest hr₁.le
    have hid : r₁ * (r₀⁻¹ * t - σ * (r₁⁻¹ * v) - r₀⁻¹ * s) =
        r₁ / r₀ * (t - s) - σ * v := by
      field_simp
      ring
    have habsmul : |r₁ * (r₀⁻¹ * t - σ * (r₁⁻¹ * v) - r₀⁻¹ * s)| =
        r₁ * |r₀⁻¹ * t - σ * (r₁⁻¹ * v) - r₀⁻¹ * s| := by
      rw [abs_mul, abs_of_pos hr₁]
    rw [← habsmul, hid] at hh
    apply hh.trans
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hr₀).mpr
    nlinarith [mul_le_mul_of_nonneg_right hsqrt hE]
  have hratio_pos : 0 ≤ r₁ / r₀ := (div_pos hr₁ hr₀).le
  have hratio_le : r₁ / r₀ ≤ 2 := (div_le_iff₀ hr₀).mpr hsqrt
  have htslo : -(1 / 50 : ℝ) ≤ t - s := by
    linarith [(abs_le.mp ht).1, (abs_le.mp hs).2]
  have htshi : t - s ≤ (1 / 50 : ℝ) := by
    linarith [(abs_le.mp ht).2, (abs_le.mp hs).1]
  have hlo := mul_le_mul_of_nonneg_left htslo hratio_pos
  have hhi := mul_le_mul_of_nonneg_left htshi hratio_pos
  have hl := (abs_le.mp hscaled).1
  have hu := (abs_le.mp hscaled).2
  rcases hσ with rfl | rfl <;> rw [abs_lt] <;> constructor <;> nlinarith

theorem exists_spatial_neck_thin_level_slab_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (p₀ p₁ : M)
          (nk₀ : SpatialNeck g eps p₀) (nk₁ : SpatialNeck g eps p₁)
          (u₀ u₁ : Sphere 2) (a b s₀ : ℝ),
          |a| ≤ 3 → |b| ≤ 3 → |s₀| ≤ 1 / 100 →
          nk₀.map (u₀, a + s₀) = nk₁.map (u₁, b) →
          nk₀.map '' (univ ×ˢ Icc (a - 1 / 100) (a + 1 / 100)) ⊆
            nk₁.map '' (univ ×ˢ Ioo (b - 1 / 8) (b + 1 / 8)) := by
  obtain ⟨eta₀, C, heta₀, hsmall₀, hC, hbound⟩ :=
    exists_spatial_neck_anchored_overlap_estimates.{u}
  obtain ⟨eta₁, heta₁, _, hintersection⟩ := exists_spatial_neck_intersection_tolerance.{u}
  let eta : ℝ := min (eta₀ / 13000)
    (min (eta₁ / 13000) (min (1 / 156000) (1 / (832000 * C))))
  have heta : 0 < eta := by dsimp only [eta]; positivity
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ g p₀ p₁ nk₀ nk₁ u₀ u₁ a b s₀ ha hb hs₀ hmeet
  let alpha : ℝ := 13000 * eps
  have halpha₀ : alpha ≤ eta₀ := by
    have h := heps.trans (min_le_left _ _)
    dsimp only [alpha]
    linarith
  have halpha₁ : alpha ≤ eta₁ := by
    have h := heps.trans ((min_le_right _ _).trans (min_le_left _ _))
    dsimp only [alpha]
    linarith
  have hepssmall : eps ≤ 1 / 156000 :=
    heps.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hCeps : C * alpha ≤ 1 / 64 := by
    have h := heps.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    have hh := (le_div_iff₀ (show 0 < 832000 * C by positivity)).mp h
    dsimp only [alpha]
    nlinarith
  have hasmall : alpha < 1 / 11 := by dsimp only [alpha]; linarith
  obtain ⟨out₀, _, hm₀⟩ := nk₀.exists_at_coordinate hasmall le_rfl u₀
    (ha.trans (by norm_num))
  obtain ⟨out₁, _, hm₁⟩ := nk₁.exists_at_coordinate hasmall le_rfl u₁
    (hb.trans (by norm_num))
  have hmap₀ := nk₀.translated_map_apply u₀ out₀ hm₀
  have hmap₁ := nk₁.translated_map_apply u₁ out₁ hm₁
  have hmeet' : out₀.map (u₀, s₀) = out₁.map (u₁, 0) := by
    rw [hmap₀, hmap₁, add_zero]
    exact hmeet
  let z : M := out₀.map (u₀, s₀)
  have hz₀ : z ∈ out₀.map '' (univ ×ˢ Icc (-1 : ℝ) 1) :=
    ⟨(u₀, s₀), ⟨mem_univ _, by constructor <;> linarith [(abs_le.mp hs₀).1,
      (abs_le.mp hs₀).2]⟩, rfl⟩
  have hz₁ : z ∈ out₁.map '' (univ ×ˢ Icc (-1 : ℝ) 1) :=
    ⟨(u₁, 0), ⟨mem_univ _, by norm_num⟩, hmeet'.symm⟩
  have hlen : (1 : ℝ) < alpha⁻¹ :=
    (one_lt_inv₀ out₀.eps_pos).mpr (out₀.eps_small.trans (by norm_num))
  have hunit : (univ ×ˢ Icc (-1 : ℝ) 1 : Set Cylinder) ⊆
      univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹ := by
    intro v hv
    exact ⟨hv.1, (neg_lt_neg hlen).trans_le hv.2.1, hv.2.2.trans_lt hlen⟩
  obtain ⟨_, _, _, hsub, _⟩ := hintersection alpha halpha₁ M g _ _ out₀ out₁
    ⟨z, hz₀, hz₁⟩
  obtain ⟨σ, hσ, hest⟩ := hbound alpha halpha₀ M g _ _ out₀ out₁ z hz₀ hz₁
  have hratio := out₁.scalar_ratio_of_common_point out₀ (halpha₀.trans_lt hsmall₀)
    ((image_mono hunit) hz₁) ((image_mono hunit) hz₀)
  have hQ : metricScalarAt g (nk₁.map (u₁, b)) ≤
      4 * metricScalarAt g (nk₀.map (u₀, a)) := by
    apply (div_le_iff₀ out₀.Q_pos).mp
    have hh := (abs_le.mp hratio).2
    linarith [halpha₀.trans_lt hsmall₀]
  let r₀ := Real.sqrt (metricScalarAt g (nk₀.map (u₀, a)))
  let r₁ := Real.sqrt (metricScalarAt g (nk₁.map (u₁, b)))
  have hr₀ : 0 < r₀ := Real.sqrt_pos.mpr out₀.Q_pos
  have hr₁ : 0 < r₁ := Real.sqrt_pos.mpr out₁.Q_pos
  have hsqrt : r₁ ≤ 2 * r₀ := by
    dsimp only [r₀, r₁]
    nlinarith [Real.sq_sqrt out₀.Q_pos.le, Real.sq_sqrt out₁.Q_pos.le,
      Real.sqrt_nonneg (metricScalarAt g (nk₀.map (u₀, a))),
      Real.sqrt_nonneg (metricScalarAt g (nk₁.map (u₁, b)))]
  have hax₀ (v : Cylinder) (hv : v ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹) :
      out₀.cylindricalChart.axial (out₀.map v) = r₀⁻¹ * v.2 :=
    out₀.cylindricalChart.axial_chart ⟨v, hv⟩
  have hax₁ (v : Cylinder) (hv : v ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹) :
      out₁.cylindricalChart.axial (out₁.map v) = r₁⁻¹ * v.2 :=
    out₁.cylindricalChart.axial_chart ⟨v, hv⟩
  have hzax₀ : out₀.cylindricalChart.axial z = r₀⁻¹ * s₀ :=
    hax₀ _ (hunit ⟨mem_univ _, by constructor <;> linarith [(abs_le.mp hs₀).1,
      (abs_le.mp hs₀).2]⟩)
  have hzax₁ : out₁.cylindricalChart.axial z = 0 := by
    change out₁.cylindricalChart.axial (out₀.map (u₀, s₀)) = _
    rw [hmeet', hax₁ _ (hunit ⟨mem_univ _, by norm_num⟩), mul_zero]
  rintro x ⟨⟨q, t⟩, ht, rfl⟩
  have htoff : |t - a| ≤ 1 / 100 := by
    rw [abs_le]
    constructor <;> linarith [ht.2.1, ht.2.2]
  have hqmem : (q, t - a) ∈ univ ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨mem_univ _, by constructor <;> linarith [ht.2.1, ht.2.2]⟩
  have hq : out₀.map (q, t - a) ∈ out₀.map '' (univ ×ˢ Icc (-1 : ℝ) 1) :=
    ⟨(q, t - a), hqmem, rfl⟩
  obtain ⟨v, hv, heq⟩ := hsub (Or.inl hq)
  have hvfull : v ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹ :=
    ⟨hv.1, by constructor <;> linarith [hv.2.1, hv.2.2]⟩
  have hestq := (hest (out₀.map (q, t - a)) (Or.inl hq)).1
  rw [hax₀ _ (hunit hqmem), hzax₀, hzax₁, mul_zero, sub_zero,
    ← heq, hax₁ _ hvfull] at hestq
  change |r₀⁻¹ * (t - a) - σ * (r₁⁻¹ * v.2) - r₀⁻¹ * s₀| ≤
    C * alpha / r₀ at hestq
  have hvabs : |v.2| < 1 / 8 := abs_height_lt_of_small_scaled_difference
    hr₀ hr₁ hsqrt hσ hs₀ htoff (mul_nonneg hC.le out₀.eps_pos.le) hCeps hestq
  refine ⟨(v.1, b + v.2), ⟨mem_univ _, ?_, ?_⟩, ?_⟩
  · linarith [(abs_lt.mp hvabs).1]
  · linarith [(abs_lt.mp hvabs).2]
  · rw [← hmap₁, heq, hmap₀, add_sub_cancel]


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
-- ====== end DifferentialGeometry/Geometry/Neck/SpatialLevelOverlap.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/SpatialBarrierCollar.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u v

private theorem SpatialNeck.exists_signed_germ_of_segment
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {p : M} (nk : SpatialNeck g eps p)
    (b : ℝ) {a c : ℝ} (hac : a < c) (γ : ℝ → M) (hγ : ContinuousOn γ (Icc a c))
    (htarget : ∀ t ∈ Icc a c, γ t ∈ nk.map.target)
    (hbase : (nk.map.symm (γ a)).2 = b) {V : Set M}
    (htail : ∀ t ∈ Ioc a c, γ t ∈ V)
    (havoid : Disjoint V (range fun q : Sphere 2 => nk.map (q, b))) :
    ∃ ν : ℝ, (ν = 1 ∨ ν = -1) ∧
      (∀ t ∈ Ioc a c, 0 < ν * ((nk.map.symm (γ t)).2 - b)) ∧
      ∀ r : ℝ, 0 < r → ∃ q : Sphere 2, ∃ t ∈ Ioo (0 : ℝ) r,
        nk.map (q, b + ν * t) ∈ V := by
  let H : Cylinder ≃ₜ Cylinder :=
    { toFun := fun z => (z.1, b + z.2)
      invFun := fun z => (z.1, z.2 - b)
      left_inv := by intro z; ext <;> simp
      right_inv := by intro z; ext <;> simp
      continuous_toFun := continuous_fst.prodMk (continuous_const.add continuous_snd)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_const) }
  let T := H.transOpenPartialHomeomorph nk.map.toOpenPartialHomeomorph
  have hTtarget : T.target = nk.map.target := by ext x; simp [T]
  have hTsymm (x : M) : (T.symm x).2 = (nk.map.symm x).2 - b := rfl
  have hTvalue (q : Sphere 2) (t : ℝ) : T (q, t) = nk.map (q, b + t) := rfl
  obtain ⟨ν, hν, hsign, hgerm⟩ := T.exists_signed_germ_of_segment hac γ hγ
    (fun t ht => hTtarget.symm ▸ htarget t ht)
    (by rw [hTsymm, hbase, sub_self]) htail
    (by simpa only [hTvalue, add_zero] using havoid)
  refine ⟨ν, hν, ?_, ?_⟩
  · simpa only [hTsymm] using hsign
  · simpa only [hTvalue] using hgerm


theorem exists_spatial_neck_half_collar_cover_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (ι : Type v) (p : ι → M)
          (nk : ∀ i, SpatialNeck g eps (p i)) (a : ι → ℝ) (s : Finset ι),
          (∀ i ∈ s, |a i| ≤ 3) →
          ∀ i ∈ s, ∀ q : Sphere 2, ∀ d : ℝ, |d| < 1 / 100 →
            (nk i).map (q, a i + d) ∉ ⋃ j ∈ s, range (fun w : Sphere 2 => (nk j).map (w, a j)) →
            let V := connectedComponentIn
              (⋃ j ∈ s, range (fun w : Sphere 2 => (nk j).map (w, a j)))ᶜ
              ((nk i).map (q, a i + d))
            ∃ j ∈ s, ∃ ν : ℝ, (ν = 1 ∨ ν = -1) ∧
              (nk i).map (q, a i + d) ∈ (nk j).map ''
                {z : Cylinder | 0 < ν * (z.2 - a j) ∧ ν * (z.2 - a j) < 1 / 8} ∧
              ∀ r : ℝ, 0 < r → ∃ w : Sphere 2, ∃ t ∈ Ioo (0 : ℝ) r,
                (nk j).map (w, a j + ν * t) ∈ V := by
  obtain ⟨eta, heta, hthin⟩ := exists_spatial_neck_thin_level_slab_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ g ι p nk a s ha i hi q d hd hx V
  let B : Set M := ⋃ j ∈ s, range (fun w : Sphere 2 => (nk j).map (w, a j))
  have hlen : (4 : ℝ) < eps⁻¹ :=
    (lt_inv_comm₀ (by norm_num) (nk i).eps_pos).mpr (by linarith [(nk i).eps_small])
  have hsource (j : ι) (hj : j ∈ s) (w : Sphere 2) : (w, a j) ∈ (nk j).map.source :=
    (nk j).domain ⟨mem_univ _, by linarith [(abs_le.mp (ha j hj)).1],
      by linarith [(abs_le.mp (ha j hj)).2]⟩
  have hclosed : IsClosed B := by
    apply s.finite_toSet.isClosed_biUnion
    intro j hj
    apply (isCompact_range ?_).isClosed
    exact (nk j).map.contMDiffOn_toFun.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) (fun w => hsource j hj w)
  let γ : ℝ → M := fun t => (nk i).map (q, a i + d * t)
  have hγsource (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (q, a i + d * t) ∈ (nk i).map.source := by
    have hdabs : |d * t| < 1 / 100 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg d)).trans_lt (by simpa using hd)
    apply (nk i).domain
    refine ⟨mem_univ _, ?_, ?_⟩ <;>
      linarith [(abs_le.mp (ha i hi)).1, (abs_le.mp (ha i hi)).2,
        (abs_lt.mp hdabs).1, (abs_lt.mp hdabs).2]
  have hγ : ContinuousOn γ (Icc (0 : ℝ) 1) :=
    (nk i).map.contMDiffOn_toFun.continuousOn.comp
      (continuous_const.prodMk
        (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
      hγsource
  have hstart : γ 0 ∈ B := by
    exact mem_iUnion₂.mpr ⟨i, hi, q, by simp [γ]⟩
  have hend : γ 1 ∉ B := by simpa only [γ, mul_one] using hx
  obtain ⟨c, hc, hcB, htail, hVtail⟩ :=
    DifferentialGeometry.Topology.exists_last_intersection_segment
    hclosed zero_lt_one γ hγ hstart hend
  obtain ⟨j, hj, w, hw⟩ := mem_iUnion₂.mp hcB
  have hdc : |d * c| ≤ 1 / 100 := by
    rw [abs_mul, abs_of_nonneg hc.1]
    exact (mul_le_mul_of_nonneg_left hc.2.le (abs_nonneg d)).trans (by simpa using hd.le)
  have hmeet : (nk i).map (q, a i + d * c) = (nk j).map (w, a j) := hw.symm
  have hfull := hthin eps heps M g (p i) (p j) (nk i) (nk j) q w (a i) (a j) (d * c)
    (ha i hi) (ha j hj) hdc hmeet
  have hγthin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      γ t ∈ (nk j).map '' (univ ×ˢ Ioo (a j - 1 / 8) (a j + 1 / 8)) := by
    have hdt : |d * t| ≤ 1 / 100 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg d)).trans (by simpa using hd.le)
    apply hfull
    refine ⟨(q, a i + d * t), ⟨mem_univ _, ?_, ?_⟩, rfl⟩ <;>
      linarith [(abs_le.mp hdt).1, (abs_le.mp hdt).2]
  have hγtarget (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ (nk j).map.target := by
    obtain ⟨z, hz, hzγ⟩ := hγthin t ht
    apply hzγ ▸ (nk j).map.map_source ((nk j).domain ?_)
    exact ⟨mem_univ _, by linarith [(abs_le.mp (ha j hj)).1, hz.2.1],
      by linarith [(abs_le.mp (ha j hj)).2, hz.2.2]⟩
  have hbase : ((nk j).map.symm (γ c)).2 = a j := by
    rw [← hw]
    have hinv := (nk j).map.left_inv (hsource j hj w)
    change (nk j).map.symm ((nk j).map (w, a j)) = (w, a j) at hinv
    rw [hinv]
  have htailV (t : ℝ) (ht : t ∈ Ioc c 1) : γ t ∈ V := by
    simpa only [γ, mul_one] using hVtail ⟨t, ht, rfl⟩
  have havoidV : Disjoint V (range fun w : Sphere 2 => (nk j).map (w, a j)) := by
    rw [disjoint_left]
    intro z hz hzs
    exact connectedComponentIn_subset _ _ hz (mem_iUnion₂.mpr ⟨j, hj, hzs⟩)
  obtain ⟨ν, hν, hsign, hgerm⟩ := (nk j).exists_signed_germ_of_segment (a j) hc.2 γ
    (hγ.mono (Icc_subset_Icc hc.1 le_rfl))
    (fun t ht => hγtarget t ⟨hc.1.trans ht.1, ht.2⟩) hbase htailV havoidV
  refine ⟨j, hj, ν, hν, ?_, hgerm⟩
  have hpos := hsign 1 ⟨hc.2, le_rfl⟩
  obtain ⟨z, hz, hzγ⟩ := hγthin 1 ⟨zero_le_one, le_rfl⟩
  have hzsource : z ∈ (nk j).map.source := (nk j).domain
    ⟨mem_univ _, by linarith [(abs_le.mp (ha j hj)).1, hz.2.1],
      by linarith [(abs_le.mp (ha j hj)).2, hz.2.2]⟩
  have hinv := (nk j).map.left_inv hzsource
  change (nk j).map.symm ((nk j).map z) = z at hinv
  rw [← hzγ, hinv] at hpos
  refine ⟨z, ⟨hpos, ?_⟩, by simpa only [γ, mul_one] using hzγ⟩
  rcases hν with rfl | rfl <;> linarith [hz.2.1, hz.2.2]


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/SpatialBarrierCollar.lean ======
