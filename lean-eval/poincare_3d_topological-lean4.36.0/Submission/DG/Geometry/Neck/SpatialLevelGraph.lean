-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Neck/SpatialCommonCenterGraph.lean, DifferentialGeometry/Geometry/Neck/SpatialLevelGraph.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Neck.SpatialIsotopy
import Submission.DG.Geometry.Neck.SpatialFixedRecentering

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Neck/SpatialCommonCenterGraph.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem exists_spatial_neck_common_center_graph_tolerance :
    ∃ eta C : ℝ, 0 < eta ∧ 0 < C ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (p : M)
          (nk₀ nk₁ : SpatialNeck g eps p),
          ∃ (η : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2) (h : Sphere 2 → ℝ),
            ContMDiff I2 𝓘(ℝ) ∞ h ∧
            (∀ q, |h q| ≤ C * eps) ∧
            h nk₁.center = 0 ∧
            (∀ q, (q, h q) ∈ univ ×ˢ Ioo (-eps⁻¹ + 1) (eps⁻¹ - 1)) ∧
            ∀ q, nk₁.map (q, h q) = nk₀.map (η q, 0) := by
  obtain ⟨eta₀, C, heta₀, _, hC, hbound⟩ :=
    exists_spatial_neck_anchored_overlap_estimates.{u}
  obtain ⟨eta₁, heta₁, hgraph⟩ := exists_spatial_neck_center_graph_tolerance.{u}
  refine ⟨min eta₀ eta₁, C, lt_min heta₀ heta₁, hC, ?_⟩
  intro eps heps M _ _ _ _ g p nk₀ nk₁
  have h₀ : p ∈ nk₀.map '' (univ ×ˢ Icc (-1 : ℝ) 1) :=
    ⟨(nk₀.center, 0), ⟨mem_univ _, by norm_num⟩, nk₀.center_eq⟩
  have h₁ : p ∈ nk₁.map '' (univ ×ˢ Icc (-1 : ℝ) 1) :=
    ⟨(nk₁.center, 0), ⟨mem_univ _, by norm_num⟩, nk₁.center_eq⟩
  obtain ⟨η, h, hh, hmem, heq⟩ :=
    hgraph eps (heps.trans (min_le_right _ _)) M g p p nk₀ nk₁ ⟨p, h₀, h₁⟩
  obtain ⟨σ, hσ, hest⟩ :=
    hbound eps (heps.trans (min_le_left _ _)) M g p p nk₀ nk₁ p h₀ h₁
  have hlen : (1 : ℝ) < eps⁻¹ :=
    (one_lt_inv₀ nk₀.eps_pos).mpr (nk₀.eps_small.trans (by norm_num))
  have hzero (q : Sphere 2) : (q, (0 : ℝ)) ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ :=
    ⟨mem_univ _, by constructor <;> linarith⟩
  have hfull (q : Sphere 2) : (q, h q) ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
    have hx := hmem q
    exact ⟨hx.1, by constructor <;> linarith [hx.2.1, hx.2.2]⟩
  have hax (nk : SpatialNeck g eps p) (z : Cylinder)
      (hz : z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) :
      nk.cylindricalChart.axial (nk.map z) =
        (Real.sqrt (metricScalarAt g p))⁻¹ * z.2 :=
    nk.cylindricalChart.axial_chart ⟨z, hz⟩
  have hax₀ : nk₀.cylindricalChart.axial p = 0 := by
    simpa only [nk₀.center_eq, mul_zero] using hax nk₀ (nk₀.center, 0) (hzero _)
  have hax₁ : nk₁.cylindricalChart.axial p = 0 := by
    simpa only [nk₁.center_eq, mul_zero] using hax nk₁ (nk₁.center, 0) (hzero _)
  refine ⟨η, h, hh, ?_, ?_, hmem, heq⟩
  · intro q
    have hv := (hest (nk₀.map (η q, 0))
      (Or.inl ⟨(η q, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩)).1
    rw [hax nk₀ (η q, 0) (hzero _), mul_zero, hax₀, hax₁,
      ← heq q, hax nk₁ (q, h q) (hfull q)] at hv
    have hsign : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hpos := Real.sqrt_pos.mpr nk₀.Q_pos
    have habs : (Real.sqrt (metricScalarAt g p))⁻¹ * |h q| ≤
        C * eps / Real.sqrt (metricScalarAt g p) := by
      simpa only [Prod.snd, mul_zero, sub_zero, zero_sub, abs_neg, abs_mul,
        hsign, one_mul, abs_of_pos (inv_pos.mpr hpos)] using hv
    have hmul := mul_le_mul_of_nonneg_left habs hpos.le
    have hl : Real.sqrt (metricScalarAt g p) *
        ((Real.sqrt (metricScalarAt g p))⁻¹ * |h q|) = |h q| := by
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    have hr : Real.sqrt (metricScalarAt g p) *
        (C * eps / Real.sqrt (metricScalarAt g p)) = C * eps := by
      field_simp
    rwa [hl, hr] at hmul
  · have he := nk₁.map.injOn (nk₁.domain (hfull (η.symm nk₀.center)))
      (nk₁.domain (hzero nk₁.center))
      ((heq (η.symm nk₀.center)).trans (by rw [η.apply_symm_apply, nk₀.center_eq, nk₁.center_eq]))
    have hq := congrArg Prod.fst he
    have hh := congrArg Prod.snd he
    change η.symm nk₀.center = nk₁.center at hq
    change h (η.symm nk₀.center) = 0 at hh
    rwa [hq] at hh

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/SpatialCommonCenterGraph.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/SpatialLevelGraph.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Metric (cylinderAxialDiffeomorph)

private theorem translated_spatial_neck_map
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    {g : SmoothRiemannianMetric I3 M} {p q : M} {eps alpha a : ℝ}
    (nk : SpatialNeck g eps p) (out : SpatialNeck g alpha q)
    (hmap : out.map = partialDiffeomorphTransMixed
      (cylinderAxialDiffeomorph (I := I2) (M := Sphere 2) a 1 (by norm_num)).toPartialDiffeomorph
      nk.map) (z : Cylinder) : out.map z = nk.map (z.1, a + z.2) := by
  rw [hmap]
  change nk.map (z.1, a + 1 * z.2) = _
  rw [one_mul]

private theorem spatial_neck_map_cast
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    {g : SmoothRiemannianMetric I3 M} {p q : M} {eps : ℝ}
    (h : p = q) (nk : SpatialNeck g eps p) : (h ▸ nk).map = nk.map := by
  cases h
  rfl

universe u

theorem exists_spatial_neck_level_graph_tolerance_of_error (d : ℝ) (hd : 0 < d) :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (p₀ p₁ : M)
          (nk₀ : SpatialNeck g eps p₀) (nk₁ : SpatialNeck g eps p₁)
          (u₀ u₁ : Sphere 2) (a b : ℝ), |a| ≤ 4 → |b| ≤ 4 →
          nk₀.map (u₀, a) = nk₁.map (u₁, b) →
          ∃ (η : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2) (h : Sphere 2 → ℝ),
            ContMDiff I2 𝓘(ℝ) ∞ h ∧
            (∀ q, |h q - b| < d) ∧ h u₁ = b ∧
            (∀ q, (q, h q) ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ∧
            ∀ q, nk₁.map (q, h q) = nk₀.map (η q, a) := by
  obtain ⟨eta₀, C, heta₀, hC, hgraph⟩ := exists_spatial_neck_common_center_graph_tolerance.{u}
  let eta : ℝ := min (eta₀ / 13000)
    (min (1 / 156000) (min 1 d / (260000 * C)))
  have heta : 0 < eta := by dsimp only [eta]; positivity
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ g p₀ p₁ nk₀ nk₁ u₀ u₁ a b ha hb hmeet
  let alpha := 13000 * eps
  have halpha : alpha ≤ eta₀ := by
    have hh := heps.trans (min_le_left _ _)
    dsimp only [alpha]
    linarith
  have hasmall : alpha < 1 / 11 := by
    have hh := heps.trans ((min_le_right _ _).trans (min_le_left _ _))
    dsimp only [alpha]
    linarith
  have hbound : C * alpha < min 1 d := by
    have hh := heps.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh' := (le_div_iff₀ (show 0 < 260000 * C by positivity)).mp hh
    dsimp only [alpha]
    have hminpos : 0 < min 1 d := lt_min zero_lt_one hd
    nlinarith
  obtain ⟨out₀, hc₀, hm₀⟩ := nk₀.exists_at_coordinate
    hasmall (show 13000 * eps ≤ alpha from le_rfl) u₀ ha
  obtain ⟨out₁, hc₁, hm₁⟩ := nk₁.exists_at_coordinate
    hasmall (show 13000 * eps ≤ alpha from le_rfl) u₁ hb
  let out₀' : SpatialNeck g alpha (nk₁.map (u₁, b)) := hmeet ▸ out₀
  have hm₀' : out₀'.map = partialDiffeomorphTransMixed
      (cylinderAxialDiffeomorph (I := I2) (M := Sphere 2) a 1 (by norm_num)).toPartialDiffeomorph
      nk₀.map := by
    exact (spatial_neck_map_cast hmeet out₀).trans hm₀
  obtain ⟨η, k, hk, hkbound, hkzero, hkmem, hkeq⟩ :=
    hgraph alpha halpha M g (nk₁.map (u₁, b)) out₀' out₁
  let h : Sphere 2 → ℝ := fun q => b + k q
  have hmap₀ := translated_spatial_neck_map nk₀ out₀' hm₀'
  have hmap₁ := translated_spatial_neck_map nk₁ out₁ hm₁
  refine ⟨η, h, contMDiff_const.add hk, ?_, ?_, ?_, ?_⟩
  · intro q
    change |b + k q - b| < d
    rw [add_sub_cancel_left]
    exact (hkbound q).trans_lt (hbound.trans_le (min_le_right _ _))
  · change b + k u₁ = b
    rw [← hc₁, hkzero, add_zero]
  · intro q
    have hepssmall := heps.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hlen : (5 : ℝ) < eps⁻¹ :=
      (lt_inv_comm₀ (by norm_num) nk₀.eps_pos).mpr (by linarith)
    have hkq : |k q| < 1 :=
      (hkbound q).trans_lt (hbound.trans_le (min_le_left _ _))
    change True ∧ -eps⁻¹ < b + k q ∧ b + k q < eps⁻¹
    exact ⟨trivial, by linarith [(abs_le.mp hb).1, (abs_lt.mp hkq).1],
      by linarith [(abs_le.mp hb).2, (abs_lt.mp hkq).2]⟩
  · intro q
    have hh := hkeq q
    rw [hmap₁, hmap₀, add_zero] at hh
    exact hh

theorem exists_spatial_neck_level_graph_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (p₀ p₁ : M)
          (nk₀ : SpatialNeck g eps p₀) (nk₁ : SpatialNeck g eps p₁)
          (u₀ u₁ : Sphere 2) (a b : ℝ), |a| ≤ 4 → |b| ≤ 4 →
          nk₀.map (u₀, a) = nk₁.map (u₁, b) →
          ∃ (η : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2) (h : Sphere 2 → ℝ),
            ContMDiff I2 𝓘(ℝ) ∞ h ∧
            (∀ q, |h q - b| < 1 / 10) ∧ h u₁ = b ∧
            (∀ q, (q, h q) ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ∧
            ∀ q, nk₁.map (q, h q) = nk₀.map (η q, a) := by
  exact exists_spatial_neck_level_graph_tolerance_of_error (1 / 10) (by norm_num)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/SpatialLevelGraph.lean ======
