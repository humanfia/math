-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/CenteredPoleTopology.lean. Existing attributions below are retained.
-- Adapted from this LOT tree, o194, session x1018, commit 88ce3de1.
-- Source: Submission/Obl/hs304_geometric_pole_rows/CenteredPoleTopology.lean. Existing attribution follows.
import Submission.Obl.hs304_supported_global_region_contraction.CenteredPoleContraction

set_option autoImplicit false

namespace Submission.Obl.hs304_supported_global_region_contraction.CenteredPole

open scoped InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_gt_neg_one (c x : E) (hc : ‖c‖ = 1) (hx : ‖x‖ = 1)
    (hne : x ≠ -c) : -1 < ⟪x, c⟫_ℝ := by
  have hn : ⟪x, c⟫_ℝ ≠ -1 := fun h =>
    hne ((inner_eq_neg_one_iff_of_norm_eq_one hx hc).mp h)
  exact lt_of_le_of_ne (neg_one_le_real_inner_of_norm_eq_one hx hc) (Ne.symm hn)

theorem continuous_scale {Y : Type*} [TopologicalSpace Y] (c : E)
    {b : Y → ℝ} {x : Y → E} (hb : Continuous b) (hx : Continuous x)
    (hne : ∀ y, denominator (b y) ⟪x y, c⟫_ℝ ≠ 0) :
    Continuous (fun y => scale (b y) c (x y)) := by
  have hs : Continuous (fun y => ⟪x y, c⟫_ℝ) := hx.inner continuous_const
  have hd : Continuous (fun y => denominator (b y) ⟪x y, c⟫_ℝ) := by
    unfold denominator
    fun_prop
  have hw : Continuous (fun y => weight (b y) ⟪x y, c⟫_ℝ) := by
    unfold weight
    fun_prop
  exact (hd.inv₀ hne).smul (((continuous_const.mul hb).smul hx).add
    (hw.smul continuous_const))

variable (U : Set E) (c : U) (hc : ‖c.val‖ = 1)
  (hunit : ∀ x ∈ U, ‖x‖ = 1) (hanti : -c.val ∉ U)
  (hscale : ∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ U, scale b c.val x ∈ U)

include hc hunit hanti in
private theorem region_inner (x : U) : -1 < ⟪x.val, c.val⟫_ℝ :=
  inner_gt_neg_one c.val x.val hc (hunit _ x.property) (by
    intro he
    apply hanti
    simpa only [he] using x.property)

/-- A sphere region preserved by centered rational contraction has an
actual continuous contraction, using the same formula as the graph argument. -/
def regionHomotopy :
    ContinuousMap.Homotopy (ContinuousMap.id U) (ContinuousMap.const U c) where
  toFun z := ⟨scale (1 - (z.1 : ℝ)) c.val z.2.val,
    hscale _ ⟨by linarith [z.1.property.2], by linarith [z.1.property.1]⟩ _ z.2.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_scale c.val (continuous_const.sub
      (continuous_subtype_val.comp continuous_fst))
      (continuous_subtype_val.comp continuous_snd)
    intro z
    exact (denominator_pos _ _ (region_inner U c hc hunit hanti z.2)
      (real_inner_le_one_of_norm_eq_one (hunit _ z.2.property) hc)).ne'
  map_zero_left x := by
    apply Subtype.ext
    change scale (1 - (0 : ℝ)) c.val x.val = x.val
    simpa only [sub_zero] using scale_one c.val x.val
  map_one_left x := by
    apply Subtype.ext
    change scale (1 - (1 : ℝ)) c.val x.val = c.val
    simpa only [sub_self] using
      scale_zero c.val x.val (region_inner U c hc hunit hanti x)

include hc hunit hanti hscale in
theorem region_contractible : ContractibleSpace U :=
  (contractible_iff_id_nullhomotopic U).mpr
    ⟨c, ⟨regionHomotopy U c hc hunit hanti hscale⟩⟩

end
end Submission.Obl.hs304_supported_global_region_contraction.CenteredPole
