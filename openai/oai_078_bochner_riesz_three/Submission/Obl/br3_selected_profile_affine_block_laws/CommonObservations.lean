/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CommonObservations.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o059, branch x0501, commit c62f226.
Source: Submission/Obl/br3_positive_aspect_rate_improvement/CommonObservations.lean. Written in this workspace by x0501; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.RectangleGrids
import Submission.Lib.BR3PacketFinite.CoarseLabels

/-!
The common aperture of two nearby same-time observations is an actual finite
observation of the current sample. Its angle and four spatial floor symbols
have uniformly bounded decoding lists from either original aperture.
-/

namespace Submission.Obl.br3_selected_profile_affine_block_laws.CommonObservations

open Finset MeasureTheory
open Submission.Lib.BR3Transport
open Submission.Obl.br3_fixed_shape_cap_standardization (gridIndex)
open Submission.Obl.br3_particle_predictable_angle_localization
  (angleFrame angleFrame_norm angleFrame_close angleFrame_sine
   angleMenu angleMenu_card gridIndex_mem_angleMenu)

abbrev RawLabel (C : Type*) := C × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)

variable {Ω C : Type*} [Fintype Ω] {m : ℕ}

noncomputable def raw (B s P : ℝ) (θ : Fin m → ℂ) (left : Ω → Fin m)
    (time : Ω → C) (V X : Ω → ℂ) (ω : Ω) : RawLabel C :=
  let k := gridIndex (16 * s) (θ (left ω))
  let Q := angleFrame s θ k
  (time ω, k, RectangleGrids.index B (B * s) Q (V ω), RectangleGrids.index (B * P) ((B * s) * P) Q (X ω))

noncomputable def range (B s P : ℝ) (θ : Fin m → ℂ) (left : Ω → Fin m)
    (time : Ω → C) (V X : Ω → ℂ) : Finset (RawLabel C) := by
  classical
  exact univ.image (raw B s P θ left time V X)

abbrev Label (B s P : ℝ) (θ : Fin m → ℂ) (left : Ω → Fin m)
    (time : Ω → C) (V X : Ω → ℂ) := ↥(range B s P θ left time V X)

noncomputable def obs (B s P : ℝ) (θ : Fin m → ℂ) (left : Ω → Fin m)
    (time : Ω → C) (V X : Ω → ℂ) (ω : Ω) : Label B s P θ left time V X := by
  classical
  exact ⟨raw B s P θ left time V X ω, mem_image_of_mem _ (mem_univ _)⟩

/-- The new label has exact velocity and time-scaled position rectangles.
Its sampled time is exactly the original sampled prefix. -/
theorem obs_geometry {B s P : ℝ} (hB : 0 < B) (hs : 0 < s) (hP : 0 < P)
    (θ : Fin m → ℂ) (hθ : ∀ j, ‖θ j‖ = 1) (left : Ω → Fin m)
    (time : Ω → C) (V X : Ω → ℂ) (ω : Ω) :
    let q := (obs B s P θ left time V X ω).val
    let Q := angleFrame s θ q.2.1
    q.1 = time ω ∧ ‖Q‖ = 1 ∧
      InRectangle (V ω) (RectangleGrids.origin B (B * s) Q q.2.2.1) Q B (B * s) ∧
      InRectangle (X ω) (RectangleGrids.origin (B * P) ((B * s) * P) Q q.2.2.2) Q
        (B * P) ((B * s) * P) := by
  dsimp only
  have hQ := angleFrame_norm s θ hθ (gridIndex (16 * s) (θ (left ω)))
  have hQ0 : angleFrame s θ (gridIndex (16 * s) (θ (left ω))) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hQ
    exact zero_ne_one hQ
  exact ⟨rfl, hQ, RectangleGrids.rectangle_index B (B * s) _ (V ω) hB (mul_pos hB hs) hQ0,
    RectangleGrids.rectangle_index (B * P) ((B * s) * P) _ (X ω) (mul_pos hB hP)
      (mul_pos (mul_pos hB hs) hP) hQ0⟩

noncomputable def menu (B s P : ℝ) (θ : Fin m → ℂ) (c : C) (R Z W : ℂ) :
    Finset (RawLabel C) := by
  classical
  exact (angleMenu s R).biUnion fun k =>
    ((RectangleGrids.menu 49 B (B * s) (angleFrame s θ k) Z) ×ˢ
      (RectangleGrids.menu 49 (B * P) ((B * s) * P) (angleFrame s θ k) W)).image
        (fun yz => (c, k, yz.1, yz.2))

theorem menu_card (B s P : ℝ) (θ : Fin m → ℂ) (c : C) (R Z W : ℂ) :
    (menu B s P θ c R Z W).card ≤ 242 * 101 ^ 4 := by
  classical
  calc
    _ ≤ (angleMenu s R).card * (101 ^ 4) := by
      apply card_biUnion_le_card_mul
      intro k _
      exact card_image_le.trans (by
        simp only [card_product, RectangleGrids.menu_card]
        norm_num)
    _ ≤ 242 * 101 ^ 4 := Nat.mul_le_mul_right _ (angleMenu_card s R)

omit [Fintype Ω] in
/-- Either original aperture gives a fixed finite list of possible common
labels. Only the proximity of its normal to the left normal is used. -/
theorem raw_mem_menu {B A s P : ℝ}
    (hB : 0 < B) (hs : 0 < s) (hs1 : s ≤ 1) (hP : 0 < P)
    (hA : 0 ≤ A) (hminor : A ≤ B * s)
    (θ : Fin m → ℂ) (hθ : ∀ j, ‖θ j‖ = 1) (left : Ω → Fin m)
    (time : Ω → C) (V X : Ω → ℂ) (ω : Ω)
    {R Z W : ℂ} (hR : ‖R‖ = 1)
    (hangle : |(R * star (θ (left ω))).im| ≤ 16 * s)
    (hv : InRectangle (V ω) Z R B A)
    (hx : InRectangle (X ω) W R (B * P) (A * P)) :
    raw B s P θ left time V X ω ∈ menu B s P θ (time ω) R Z W := by
  classical
  let k := gridIndex (16 * s) (θ (left ω))
  let Q := angleFrame s θ k
  have hk := gridIndex_mem_angleMenu hs hR (hθ (left ω)) hangle
  have hQ : ‖Q‖ = 1 := angleFrame_norm s θ hθ k
  have hsin : |(R * star Q).im| ≤ 48 * s :=
    angleFrame_sine hR hangle (angleFrame_close hs θ (left ω))
  have hv' := RectangleGrids.coarsen_frame hs hs1 hR hQ hsin hB.le hA hminor hv
  have hminor' : A * P ≤ (B * P) * s := by
    have h := mul_le_mul_of_nonneg_right hminor hP.le
    nlinarith only [h]
  have hx' := RectangleGrids.coarsen_frame hs hs1 hR hQ hsin (mul_pos hB hP).le
    (mul_nonneg hA hP.le) hminor' hx
  have hvel := RectangleGrids.index_mem_menu 49 hB (mul_pos hB hs) hv'
  have hpos : RectangleGrids.index (B * P) ((B * s) * P) Q (X ω) ∈
      RectangleGrids.menu 49 (B * P) ((B * s) * P) Q W := by
    apply RectangleGrids.index_mem_menu 49 (mul_pos hB hP) (mul_pos (mul_pos hB hs) hP)
    convert hx' using 1 <;> ring
  refine mem_biUnion.mpr ⟨k, hk, mem_image.mpr ⟨
    (RectangleGrids.index B (B * s) Q (V ω),
      RectangleGrids.index (B * P) ((B * s) * P) Q (X ω)),
    mem_product.mpr ⟨hvel, hpos⟩, ?_⟩⟩
  rfl

section Entropy

open Submission.Lib.BR3PacketFinite.Information

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace C] [MeasurableSingletonClass C]

/-- The bounded common-aperture list costs one absolute constant in
conditional entropy, under the actual current finite law. -/
theorem conditional_entropy_le
    {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {B A s P : ℝ} (hB : 0 < B) (hs : 0 < s) (hs1 : s ≤ 1) (hP : 0 < P)
    (hA : 0 ≤ A) (hminor : A ≤ B * s)
    (θ : Fin m → ℂ) (hθ : ∀ j, ‖θ j‖ = 1) (left : Ω → Fin m)
    (time : Ω → C) (V X : Ω → ℂ)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (label : Ω → J) (c : J → C) (R Z W : J → ℂ)
    (hR : ∀ j, ‖R j‖ = 1)
    (hcompat : ∀ ω, 0 < p ω → time ω = c (label ω) ∧
      |(R (label ω) * star (θ (left ω))).im| ≤ 16 * s ∧
      InRectangle (V ω) (Z (label ω)) (R (label ω)) B A ∧
      InRectangle (X ω) (W (label ω)) (R (label ω)) (B * P) (A * P)) :
    conditional (tableMeasure p) (obs B s P θ left time V X) label ≤
      Real.log (242 * 101 ^ 4 : ℕ) := by
  classical
  have := tableMeasure_probability p hp hp1
  obtain ⟨ω₀, _, _⟩ := (sum_pos_iff_of_nonneg (fun ω _ => hp ω)).mp
    (show 0 < ∑ ω, p ω by rw [hp1]; norm_num)
  have : Nonempty (Label B s P θ left time V X) :=
    ⟨obs B s P θ left time V X ω₀⟩
  let list (j : J) : Finset (Label B s P θ left time V X) :=
    (menu B s P θ (c j) (R j) (Z j) (W j)).subtype
      (fun q => q ∈ range B s P θ left time V X)
  have hlist (j : J) : (list j).card ≤ 242 * 101 ^ 4 := by
    rw [show list j = (menu B s P θ (c j) (R j) (Z j) (W j)).subtype
      (fun q => q ∈ range B s P θ left time V X) from rfl, card_subtype]
    exact (card_filter_le _ _).trans (menu_card B s P θ (c j) (R j) (Z j) (W j))
  apply conditional_le_log_of_ae_lists (tableMeasure p)
    (obs B s P θ left time V X) label list (by norm_num) ?_ hlist
  rw [ae_iff, tableMeasure_apply p hp]
  apply ENNReal.ofReal_eq_zero.mpr
  apply le_of_eq
  apply sum_eq_zero
  intro ω _
  split_ifs with hbad
  · by_contra hn
    have hpos : 0 < p ω := lt_of_le_of_ne (hp ω) (Ne.symm hn)
    obtain ⟨htime, hangle, hv, hx⟩ := hcompat ω hpos
    have hm := raw_mem_menu hB hs hs1 hP hA hminor θ hθ left time V X ω
      (hR (label ω)) hangle hv hx
    rw [htime] at hm
    have hgood : obs B s P θ left time V X ω ∈ list (label ω) :=
      mem_subtype.mpr hm
    exact hbad hgood
  · rfl

end Entropy

end Submission.Obl.br3_selected_profile_affine_block_laws.CommonObservations
