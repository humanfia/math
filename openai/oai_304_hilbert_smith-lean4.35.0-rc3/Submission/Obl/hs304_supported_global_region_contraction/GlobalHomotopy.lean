-- Adapted from this LOT tree, o250 session x1221, commit 0adf69f7.
-- Source: Submission/Obl/hs304_translated_region_contraction/GlobalHomotopy.lean.
import Submission.Obl.hs304_supported_global_region_contraction.GlobalCutoff
import Submission.Obl.hs304_supported_global_region_contraction.RationalRotation
import Submission.Obl.hs304_supported_global_region_contraction.TwoStageModels

set_option autoImplicit false

namespace Submission.Obl.hs304_supported_global_region_contraction

open Set TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304PoleRowInputs
open scoped InnerProductSpace

noncomputable section

variable {n k : ℕ}
  (l : Fin k → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
  (F : Finset (Finset (Fin k))) (c p : (TestSpace.sphere n).top)

/-- The global pole contraction is stopped at the antipode by the explicit cutoff. -/
def firstStageVector (t : unitInterval) (x : (TestSpace.sphere n).top) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  CenteredPole.scale (1 - min (2 * (t : ℝ)) 1 * regionCutoff l F c x) c.val x.val

theorem firstStage_denominator_pos
    (hc : ∀ t ∈ F, ∀ i ∈ t, 0 < l i c.val)
    (t : unitInterval) (x : (TestSpace.sphere n).top) :
    0 < CenteredPole.denominator
      (1 - min (2 * (t : ℝ)) 1 * regionCutoff l F c x) ⟪x.val, c.val⟫_ℝ := by
  by_cases hx : x.val = -c.val
  · rw [regionCutoff_antipode l F c hc x hx]
    norm_num [CenteredPole.denominator]
  · exact CenteredPole.denominator_pos _ _
      (CenteredPole.inner_gt_neg_one c.val x.val (sphere_norm c) (sphere_norm x) hx)
      (real_inner_le_one_of_norm_eq_one (sphere_norm x) (sphere_norm c))

theorem firstStageVector_norm
    (hc : ∀ t ∈ F, ∀ i ∈ t, 0 < l i c.val)
    (t : unitInterval) (x : (TestSpace.sphere n).top) :
    ‖firstStageVector l F c t x‖ = 1 :=
  CenteredPole.norm_scale _ _ _ (sphere_norm c) (sphere_norm x)
    (firstStage_denominator_pos l F c hc t x).ne'

theorem firstStageVector_continuous
    (hc : ∀ t ∈ F, ∀ i ∈ t, 0 < l i c.val) :
    Continuous (fun z : unitInterval × (TestSpace.sphere n).top => firstStageVector l F c z.1 z.2) := by
  have hcut : Continuous (fun z : unitInterval × (TestSpace.sphere n).top =>
      regionCutoff l F c z.2) := (regionCutoff_continuous l F c).comp continuous_snd
  apply CenteredPole.continuous_scale c.val
  · fun_prop
  · exact continuous_subtype_val.comp continuous_snd
  · intro z
    exact (firstStage_denominator_pos l F c hc z.1 z.2).ne'

/-- During the second half, the center travels to the chosen point. -/
def movingCenterVector (t : unitInterval) : EuclideanSpace ℝ (Fin (n + 1)) :=
  CenteredPole.scale (max (2 * (t : ℝ) - 1) 0) c.val p.val

theorem movingCenterVector_norm (hp : p ∈ centerChart n c) (t : unitInterval) :
    ‖movingCenterVector c p t‖ = 1 :=
  CenteredPole.norm_scale _ _ _ (sphere_norm c) (sphere_norm p)
    (CenteredPole.denominator_pos _ _ hp
      (real_inner_le_one_of_norm_eq_one (sphere_norm p) (sphere_norm c))).ne'

theorem movingCenterVector_inner (hp : p ∈ centerChart n c) (t : unitInterval) :
    -1 < ⟪movingCenterVector c p t, c.val⟫_ℝ :=
  CenteredPole.inner_scale_gt_neg_one _ _ _ (sphere_norm c) hp
    (real_inner_le_one_of_norm_eq_one (sphere_norm p) (sphere_norm c))

theorem movingCenterVector_denominator (hp : p ∈ centerChart n c) (t : unitInterval) :
    1 + ⟪c.val, movingCenterVector c p t⟫_ℝ ≠ 0 := by
  rw [real_inner_comm (movingCenterVector c p t) c.val]
  linarith [movingCenterVector_inner c p hp t]

theorem movingCenterVector_continuous (hp : p ∈ centerChart n c) :
    Continuous (movingCenterVector c p) := by
  apply CenteredPole.continuous_scale c.val
  · fun_prop
  · exact continuous_const
  · intro t
    exact (CenteredPole.denominator_pos _ _ hp
      (real_inner_le_one_of_norm_eq_one (sphere_norm p) (sphere_norm c))).ne'

/-- A genuine global homotopy, with the centered rational formula on the
positive region. The rotation moves its collapsed center to p. -/
def globalHomotopy
    (hc : ∀ t ∈ F, ∀ i ∈ t, 0 < l i c.val) (hp : p ∈ centerChart n c) :
    C(unitInterval × (TestSpace.sphere n).top, (TestSpace.sphere n).top) where
  toFun z := ⟨rationalRotation c.val (movingCenterVector c p z.1)
    (firstStageVector l F c z.1 z.2), by
      simpa only [Metric.mem_sphere, dist_zero_right] using
        (rationalRotation_norm c.val (movingCenterVector c p z.1)
          (firstStageVector l F c z.1 z.2) (sphere_norm c)
          (movingCenterVector_norm c p hp z.1) (movingCenterVector_denominator c p hp z.1)).trans
          (firstStageVector_norm l F c hc z.1 z.2)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_rationalRotation c.val
      ((movingCenterVector_continuous c p hp).comp continuous_fst)
      (firstStageVector_continuous l F c hc)
      (fun z => movingCenterVector_denominator c p hp z.1)

theorem globalHomotopy_zero
    (hc : ∀ t ∈ F, ∀ i ∈ t, 0 < l i c.val) (hp : p ∈ centerChart n c)
    (x : (TestSpace.sphere n).top) : globalHomotopy l F c p hc hp (0, x) = x := by
  apply Subtype.ext
  change rationalRotation c.val (movingCenterVector c p 0) (firstStageVector l F c 0 x) = x.val
  simp [movingCenterVector, firstStageVector, CenteredPole.scale_zero c.val p.val hp,
    CenteredPole.scale_one, rationalRotation_self c.val x.val (sphere_norm c)]

theorem globalHomotopy_twoStage
    (hF : ∀ t ∈ F, t.Nonempty) (hc : ∀ t ∈ F, ∀ i ∈ t, 0 < l i c.val)
    (hp : p ∈ centerChart n c) :
    TwoStageOn (positiveRegion n l F) c p (globalHomotopy l F c p hc hp) := by
  intro t x hx
  change rationalRotation c.val (movingCenterVector c p t) (firstStageVector l F c t x) =
    twoStageScale c.val p.val (t : ℝ) x.val
  have hcut := regionCutoff_eq_one l F c hF hc x hx
  have hxchart := positiveRegion_subset_centerChart l F c hF hc hx
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · have hm : min (2 * (t : ℝ)) 1 = 2 * (t : ℝ) := min_eq_left (by linarith)
    have hM : max (2 * (t : ℝ) - 1) 0 = 0 := max_eq_right (by linarith)
    simp only [twoStageScale, if_pos ht, movingCenterVector, firstStageVector, hm, hM,
      hcut, mul_one, CenteredPole.scale_zero c.val p.val hp]
    exact rationalRotation_self c.val _ (sphere_norm c)
  · have hm : min (2 * (t : ℝ)) 1 = 1 := min_eq_right (by linarith)
    have hM : max (2 * (t : ℝ) - 1) 0 = 2 * (t : ℝ) - 1 := max_eq_left (by linarith)
    simp only [twoStageScale, if_neg ht, firstStageVector, hm, hcut, mul_one, sub_self,
      CenteredPole.scale_zero c.val x.val hxchart]
    rw [← hM]
    exact rationalRotation_center c.val _ (sphere_norm c)
      (movingCenterVector_denominator c p hp t)

theorem globalHomotopy_one
    (hF : ∀ t ∈ F, t.Nonempty) (hc : ∀ t ∈ F, ∀ i ∈ t, 0 < l i c.val)
    (hp : p ∈ positiveRegion n l F)
    (x : (TestSpace.sphere n).top) (hx : x ∈ positiveRegion n l F) :
    globalHomotopy l F c p hc (positiveRegion_subset_centerChart l F c hF hc hp) (1, x) = p := by
  apply Subtype.ext
  have he := globalHomotopy_twoStage l F c p hF hc
    (positiveRegion_subset_centerChart l F c hF hc hp) 1 x hx
  norm_num [twoStageScale, CenteredPole.scale_one] at he
  exact he

/-- Finite unions of finite positive intersections are open on the sphere. -/
theorem positiveRegion_isOpen : IsOpen (positiveRegion n l F) := by
  have he : positiveRegion n l F =
      ⋃ t ∈ F, ⋂ i ∈ t, {x : (TestSpace.sphere n).top | 0 < l i x.val} := by
    ext x
    simp [positiveRegion]
  rw [he]
  apply isOpen_iUnion
  intro t
  apply isOpen_iUnion
  intro ht
  apply isOpen_biInter_finset
  intro i hi
  exact isOpen_lt continuous_const ((l i).continuous.comp continuous_subtype_val)

def positiveRegionOpen : Opens (TestSpace.sphere n).top :=
  ⟨positiveRegion n l F, positiveRegion_isOpen l F⟩

theorem globalHomotopy_stays
    (hF : ∀ t ∈ F, t.Nonempty) (hc : ∀ t ∈ F, ∀ i ∈ t, 0 < l i c.val)
    (hp : p ∈ positiveRegion n l F) (t : unitInterval)
    (x : (TestSpace.sphere n).top) (hx : x ∈ positiveRegion n l F) :
    globalHomotopy l F c p hc (positiveRegion_subset_centerChart l F c hF hc hp) (t, x) ∈
      positiveRegion n l F := by
  have he := globalHomotopy_twoStage l F c p hF hc
    (positiveRegion_subset_centerChart l F c hF hc hp) t x hx
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · obtain ⟨a, ha, hax⟩ := hx
    refine ⟨a, ha, fun i hi => ?_⟩
    change 0 < l i _
    rw [he, twoStageScale, if_pos ht]
    exact CenteredPole.positive_linear_scale _ _ _ (by linarith [t.property.1])
      (by linarith [t.property.1])
      (positiveRegion_subset_centerChart l F c hF hc ⟨a, ha, hax⟩)
      (real_inner_le_one_of_norm_eq_one (sphere_norm x) (sphere_norm c))
      (l i).toLinearMap (hc a ha i hi) (hax i hi)
  · obtain ⟨a, ha, hap⟩ := hp
    refine ⟨a, ha, fun i hi => ?_⟩
    change 0 < l i _
    rw [he, twoStageScale, if_neg ht]
    exact CenteredPole.positive_linear_scale _ _ _ (by linarith)
      (by linarith [t.property.2])
      (positiveRegion_subset_centerChart l F c hF hc ⟨a, ha, hap⟩)
      (real_inner_le_one_of_norm_eq_one (sphere_norm p) (sphere_norm c))
      (l i).toLinearMap (hc a ha i hi) (hap i hi)

end
end Submission.Obl.hs304_supported_global_region_contraction
