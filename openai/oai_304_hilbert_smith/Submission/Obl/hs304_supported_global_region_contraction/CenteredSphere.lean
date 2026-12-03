-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/CenteredSphere.lean. Existing attributions below are retained.
import Submission.Lib.HS304PoleRowInputs
import Submission.Obl.hs304_test_map_compactifications.Models
import Submission.Obl.hs304_supported_global_region_contraction.CenteredPoleTopology
import Submission.Obl.hs304_supported_global_region_contraction.CenteredPoleInverse

set_option autoImplicit false

namespace Submission.Obl.hs304_supported_global_region_contraction

open Set CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304PoleRowInputs
open scoped InnerProductSpace

noncomputable section

/-- The centered pole chart, in the literal sphere presentation. -/
def centerChart (n : ℕ) (c : (TestSpace.sphere n).top) : Set (TestSpace.sphere n).top :=
  {x | -1 < ⟪x.val, c.val⟫_ℝ}

theorem sphere_norm {n : ℕ} (x : (TestSpace.sphere n).top) : ‖x.val‖ = 1 :=
  by simpa only [Metric.mem_sphere, dist_zero_right] using x.property

theorem centerChart_isOpen (n : ℕ) (c : (TestSpace.sphere n).top) :
    IsOpen (centerChart n c) :=
  isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)

def centerChartTestSpace (n : ℕ) (c : (TestSpace.sphere n).top) : TestSpace :=
  Submission.Obl.hs304_test_map_compactifications.testSubspace (TestSpace.sphere n)
    (centerChart n c) (centerChart_isOpen n c).isLocallyClosed

def centerChartInclusion (n : ℕ) (c : (TestSpace.sphere n).top) :
    C((centerChartTestSpace n c).top, (TestSpace.sphere n).top) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem centerChartInclusion_isOpenEmbedding (n : ℕ) (c : (TestSpace.sphere n).top) :
    Topology.IsOpenEmbedding (centerChartInclusion n c) :=
  (centerChart_isOpen n c).isOpenEmbedding_subtypeVal

namespace CenteredPole

theorem transformedInner_add_one (b s : ℝ) (hd : denominator b s ≠ 0) :
    transformedInner b s + 1 = 2 * (1 + s) / denominator b s := by
  dsimp [transformedInner]
  field_simp [hd]
  dsimp [denominator, weight]
  ring

theorem inner_scale_gt_neg_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : ℝ) (c x : E) (hc : ‖c‖ = 1)
    (hs₀ : -1 < ⟪x, c⟫_ℝ) (hs₁ : ⟪x, c⟫_ℝ ≤ 1) :
    -1 < ⟪scale b c x, c⟫_ℝ := by
  rw [inner_scale b c x hc]
  have hd := denominator_pos b _ hs₀ hs₁
  have he := transformedInner_add_one b ⟪x, c⟫_ℝ hd.ne'
  have hp : 0 < 2 * (1 + ⟪x, c⟫_ℝ) / denominator b ⟪x, c⟫_ℝ :=
    div_pos (mul_pos (by norm_num) (by linarith)) hd
  linarith

end CenteredPole

/-- The actual centered contraction, including its constant endpoint. -/
def centerContraction (n : ℕ) (c : (TestSpace.sphere n).top) :
    ContinuousMap.Homotopy (ContinuousMap.id (centerChart n c))
      (ContinuousMap.const (centerChart n c) ⟨c, by
        change -1 < ⟪c.val, c.val⟫_ℝ
        rw [real_inner_self_eq_norm_sq, sphere_norm c]
        norm_num⟩) where
  toFun z := ⟨⟨CenteredPole.scale (1 - (z.1 : ℝ)) c.val z.2.val.val, by
    simpa only [Metric.mem_sphere, dist_zero_right] using
      CenteredPole.norm_scale _ _ _ (sphere_norm c) (sphere_norm z.2.val)
        (CenteredPole.denominator_pos _ _ z.2.property
          (real_inner_le_one_of_norm_eq_one (sphere_norm z.2.val) (sphere_norm c))).ne'⟩,
    CenteredPole.inner_scale_gt_neg_one _ _ _ (sphere_norm c) z.2.property
      (real_inner_le_one_of_norm_eq_one (sphere_norm z.2.val) (sphere_norm c))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply CenteredPole.continuous_scale c.val
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    intro z
    exact (CenteredPole.denominator_pos _ _ z.2.property
      (real_inner_le_one_of_norm_eq_one (sphere_norm z.2.val) (sphere_norm c))).ne'
  map_zero_left x := by
    apply Subtype.ext
    apply Subtype.ext
    change CenteredPole.scale (1 - (0 : ℝ)) c.val x.val.val = x.val.val
    simpa only [sub_zero] using CenteredPole.scale_one c.val x.val.val
  map_one_left x := by
    apply Subtype.ext
    apply Subtype.ext
    change CenteredPole.scale (1 - (1 : ℝ)) c.val x.val.val = c.val
    simpa only [sub_self] using CenteredPole.scale_zero c.val x.val.val x.property

def centerContractionAlong {n : ℕ} (c : (TestSpace.sphere n).top)
    {S : Type} [TopologicalSpace S] (g : C(S, centerChart n c)) :
    C(unitInterval × S, (TestSpace.sphere n).top) :=
  (centerChartInclusion n c).comp
    ((centerContraction n c).toContinuousMap.comp ((ContinuousMap.id unitInterval).prodMap g))

theorem positiveRegion_subset_centerChart {n k : ℕ}
    (l : Fin k → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (F : Finset (Finset (Fin k))) (c : (TestSpace.sphere n).top)
    (hF : ∀ t ∈ F, t.Nonempty) (hc : ∀ t ∈ F, ∀ i ∈ t, 0 < l i c.val) :
    positiveRegion n l F ⊆ centerChart n c := by
  rintro x ⟨t, ht, hx⟩
  apply CenteredPole.inner_gt_neg_one c.val x.val (sphere_norm c) (sphere_norm x)
  intro he
  obtain ⟨i, hi⟩ := hF t ht
  have ha := hx i hi
  rw [he, map_neg] at ha
  linarith [hc t ht i hi]

theorem centerContraction_preserves_positiveRegion {n k : ℕ}
    (l : Fin k → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (F : Finset (Finset (Fin k))) (c : (TestSpace.sphere n).top)
    (hc : ∀ t ∈ F, ∀ i ∈ t, 0 < l i c.val)
    (a : unitInterval) (x : centerChart n c) (hx : x.val ∈ positiveRegion n l F) :
    (centerContraction n c (a, x)).val ∈ positiveRegion n l F := by
  obtain ⟨t, ht, hx⟩ := hx
  refine ⟨t, ht, fun i hi => ?_⟩
  exact CenteredPole.positive_linear_scale _ _ _
    (by linarith [a.property.2]) (by linarith [a.property.1]) x.property
    (real_inner_le_one_of_norm_eq_one (sphere_norm x.val) (sphere_norm c))
    (l i).toLinearMap (hc t ht i hi) (hx i hi)

end
end Submission.Obl.hs304_supported_global_region_contraction
