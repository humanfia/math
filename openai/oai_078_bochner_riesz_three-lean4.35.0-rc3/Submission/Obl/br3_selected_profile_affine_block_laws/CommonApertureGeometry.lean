/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CommonApertureGeometry.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o063, branch x0237, commit bdcfae2.
Source: Submission/Obl/br3_compact_positive_aspect_rate_improvement/CommonApertureGeometry.lean. Written in this workspace by x0237.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_particle_predictable_angle_localization.CellGeometry
import Submission.Lib.BR3PacketFinite.CoarseLabels
import Submission.Obl.br3_near_extremizer_coarse_angle_selection.PairGeometry

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Submission.Lib.BR3Transport
open Submission.Obl.br3_fixed_shape_cap_standardization
  (rescale rectangle_rescale_iff gridIndex gridIndex_mem_menu)
open Submission.Obl.br3_particle_predictable_angle_localization

/-- The existing angle/spatial cell also works for two independent root
rectangles, as required for velocity and position at the same actual time. -/
theorem angle_cell_mem_two_rectangles {n : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (θ V W : Fin n → ℂ)
    (hθ : ∀ i, ‖θ i‖ = 1) {r z w : ℂ} (hr : ‖r‖ = 1) (i : Fin n)
    (hsin : |(r * star (θ i)).im| ≤ 16 * s)
    (hv : InRectangle (V i) z r 1 s)
    (hw : InRectangle (W i) w r 1 s) :
    rowCell s θ V W i ∈ rowMenu s θ r z w := by
  classical
  have hx := gridIndex_mem_angleMenu hs hr (hθ i) hsin
  have hangle := angleFrame_sine hr hsin (angleFrame_close hs θ i)
  have hQ := angleFrame_norm s θ hθ (gridIndex (16 * s) (θ i))
  have hV := scaledStretch_rectangle_norm_le hs hs1 hQ hr hangle
    zero_le_one hs.le (by simp) hv
  have hW := scaledStretch_rectangle_norm_le hs hs1 hQ hr hangle
    zero_le_one hs.le (by simp) hw
  apply mem_biUnion.mpr
  refine ⟨_, hx, mem_image.mpr ⟨_, ?_, rfl⟩⟩
  exact mem_product.mpr ⟨gridIndex_mem_menu zero_lt_one (hV.trans (by norm_num)),
    gridIndex_mem_menu zero_lt_one (hW.trans (by norm_num))⟩

/-- Normalize the velocity and current position by their own tangent widths.
The resulting common label has the same absolute list bound at every depth. -/
noncomputable def commonApertureCell {n : ℕ} (s B P : ℝ)
    (θ V W : Fin n → ℂ) (i : Fin n) : RowCell :=
  rowCell s θ (fun k => rescale B 0 (V k)) (fun k => rescale P 0 (W k)) i

theorem commonApertureCell_mem_menu {n : ℕ} {s B P : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hB : 0 < B) (hP : 0 < P)
    (θ V W : Fin n → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    {r z w : ℂ} (hr : ‖r‖ = 1) (i : Fin n)
    (hsin : |(r * star (θ i)).im| ≤ 16 * s)
    (hv : InRectangle (V i) z r B (B * s))
    (hw : InRectangle (W i) w r P (P * s)) :
    commonApertureCell s B P θ V W i ∈
      rowMenu s θ r (rescale B 0 z) (rescale P 0 w) := by
  apply angle_cell_mem_two_rectangles hs hs1 _ _ _ hθ hr i hsin
  · apply (rectangle_rescale_iff hB 0 (V i) z r 1 s).mpr
    simpa only [mul_one] using hv
  · apply (rectangle_rescale_iff hP 0 (W i) w r 1 s).mpr
    simpa only [mul_one] using hw

/-- A cell's normalized coordinates give an actual elongated rectangle in
its original frame. -/
theorem rectangle_of_normalized_stretch {s : ℝ} {Q o v : ℂ}
    (hs : 0 < s) (hv : ‖rescale 128 0 (stretch s Q o v)‖ ≤ 2) :
    InRectangle v o Q 256 (256 * s) := by
  have hre := (Complex.abs_re_le_norm _).trans hv
  have him := (Complex.abs_im_le_norm _).trans hv
  simp only [rescale, stretch, sub_zero, Complex.smul_re, Complex.smul_im,
    compress_re, compress_im, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hs)] at hre him
  norm_num at hre him
  change (1 / 128 : ℝ) * |((v - o) * Q).re| ≤ 2 at hre
  change (1 / 128 : ℝ) * (s⁻¹ * |((v - o) * Q).im|) ≤ 2 at him
  refine ⟨by linarith only [hre], ?_⟩
  have hi : s⁻¹ * |((v - o) * Q).im| ≤ 256 := by linarith only [him]
  simpa only [mul_comm] using (inv_mul_le_iff₀ hs).mp hi

/-- Every nonempty common cell is supported on two rectangles in the same
coarse frame, with the velocity/position scale ratio preserved exactly. -/
theorem commonApertureCell_rectangles {n : ℕ} {s B P : ℝ}
    (hs : 0 < s) (hB : 0 < B) (hP : 0 < P)
    (θ V W : Fin n → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    (x : RowCell) (i : Fin n) (hi : commonApertureCell s B P θ V W i = x) :
    let Q := angleFrame s θ x.1
    InRectangle (V i) (B • cellOrigin s Q x.2.1) Q (256 * B) (256 * B * s) ∧
    InRectangle (W i) (P • cellOrigin s Q x.2.2) Q (256 * P) (256 * P * s) := by
  have hh := cell_normalized_norm hs θ
    (fun k => rescale B 0 (V k)) (fun k => rescale P 0 (W k)) hθ x i hi
  have hV := rectangle_of_normalized_stretch hs hh.1
  have hW := rectangle_of_normalized_stretch hs hh.2
  have hVB : rescale B 0 (B • cellOrigin s (angleFrame s θ x.1) x.2.1) =
      cellOrigin s (angleFrame s θ x.1) x.2.1 := by
    simp [rescale, hB.ne']
  have hWP : rescale P 0 (P • cellOrigin s (angleFrame s θ x.1) x.2.2) =
      cellOrigin s (angleFrame s θ x.1) x.2.2 := by
    simp [rescale, hP.ne']
  rw [← hVB] at hV
  rw [← hWP] at hW
  have hV' := (rectangle_rescale_iff hB 0 (V i) _ _ 256 (256 * s)).mp hV
  have hW' := (rectangle_rescale_iff hP 0 (W i) _ _ 256 (256 * s)).mp hW
  constructor
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using hV'
  · simpa only [mul_comm, mul_left_comm, mul_assoc] using hW'



/-- A fixed finite refinement removes the enlargement of a common cell. -/
noncomputable def commonApertureCoverCenter (s B : ℝ) (Q : ℂ)
    (x : ℤ × ℤ) (k : Fin 256 × Fin 256) : ℂ :=
  B • cellOrigin s Q x +
    Complex.mk ((2 * (k.1 : ℝ) + 1 - 256) * B)
      ((2 * (k.2 : ℝ) + 1 - 256) * (B * s)) / Q

/-- The finite refinement has exact requested widths at both velocity and
current position; its cardinality is independent of every input alphabet. -/
theorem commonApertureCell_cover {n : ℕ} {s B P : ℝ}
    (hs : 0 < s) (hB : 0 < B) (hP : 0 < P)
    (θ V W : Fin n → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    (x : RowCell) (i : Fin n) (hi : commonApertureCell s B P θ V W i = x) :
    let Q := angleFrame s θ x.1
    ∃ k : (Fin 256 × Fin 256) × (Fin 256 × Fin 256),
      InRectangle (V i) (commonApertureCoverCenter s B Q x.2.1 k.1) Q B (B * s) ∧
      InRectangle (W i) (commonApertureCoverCenter s P Q x.2.2 k.2) Q P (P * s) := by
  let Q := angleFrame s θ x.1
  have hQ : ‖Q‖ = 1 := angleFrame_norm s θ hθ x.1
  obtain ⟨hV, hW⟩ := commonApertureCell_rectangles hs hB hP θ V W hθ x i hi
  have hV' : InRectangle (V i) (B • cellOrigin s Q x.2.1) Q
      ((256 : ℝ) * B) ((256 : ℝ) * (B * s)) := by
    simpa only [mul_assoc] using hV
  have hW' : InRectangle (W i) (P • cellOrigin s Q x.2.2) Q
      ((256 : ℝ) * P) ((256 : ℝ) * (P * s)) := by
    simpa only [mul_assoc] using hW
  obtain ⟨kV, hkV⟩ :=
    Submission.Obl.br3_near_extremizer_coarse_angle_selection.rect_grid_cover
      hQ hB (mul_pos hB hs) (by norm_num : 0 < (256 : ℕ))
      (by norm_num : 0 < (256 : ℕ)) hV'
  obtain ⟨kW, hkW⟩ :=
    Submission.Obl.br3_near_extremizer_coarse_angle_selection.rect_grid_cover
      hQ hP (mul_pos hP hs) (by norm_num : 0 < (256 : ℕ))
      (by norm_num : 0 < (256 : ℕ)) hW'
  exact ⟨(kV, kW), hkV, hkW⟩

/-- Recoding the actual cells into any finite alphabet charges only the
absolute list entropy, even when compatibility holds just on positive mass. -/
theorem commonApertureCell_conditional_entropy {n m : ℕ} {S A : Type*}
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (μ : MeasureTheory.Measure (Fin n)) [MeasureTheory.IsProbabilityMeasure μ]
    {s B P : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hB : 0 < B) (hP : 0 < P)
    (θ V W : Fin n → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    (X : Fin n → S) (Y : Fin n → Fin m) (index : S → RowCell)
    (known : S → A) (knownY : Fin m → A)
    (hinj : Function.Injective (fun x => (known x, index x)))
    (hknown : ∀ᵐ i ∂μ, known (X i) = knownY (Y i))
    (hindex : ∀ᵐ i ∂μ, index (X i) = commonApertureCell s B P θ V W i)
    (r z w : Fin m → ℂ) (hr : ∀ j, ‖r j‖ = 1)
    (hgeom : ∀ᵐ i ∂μ, |(r (Y i) * star (θ i)).im| ≤ 16 * s ∧
      InRectangle (V i) (z (Y i)) (r (Y i)) B (B * s) ∧
      InRectangle (W i) (w (Y i)) (r (Y i)) P (P * s)) :
    Submission.Lib.BR3PacketFinite.Information.conditional μ X Y ≤ Real.log 3543122 := by
  classical
  have : Nonempty S := (MeasureTheory.nonempty_of_isProbabilityMeasure μ).map X
  let menu (j : Fin m) : Finset S :=
    ({knownY j} ×ˢ rowMenu s θ (r j) (rescale B 0 (z j)) (rescale P 0 (w j))).preimage
      (fun x => (known x, index x)) hinj.injOn
  have hcard (j : Fin m) : (menu j).card ≤ 3543122 := by
    dsimp only [menu]
    rw [card_preimage]
    apply (card_filter_le _ _).trans
    simpa only [card_product, card_singleton, one_mul] using rowMenu_card s θ (r j)
      (rescale B 0 (z j)) (rescale P 0 (w j))
  apply Submission.Lib.BR3PacketFinite.Information.conditional_le_log_of_ae_lists
    μ X Y menu (by norm_num) _ hcard
  filter_upwards [hknown, hindex, hgeom] with i hk hi hg
  apply mem_preimage.mpr
  apply mem_product.mpr
  refine ⟨mem_singleton.mpr hk, ?_⟩
  rw [hi]
  exact commonApertureCell_mem_menu hs hs1 hB hP θ V W hθ (hr _) i hg.1 hg.2.1 hg.2.2

end Submission.Obl.br3_selected_profile_affine_block_laws
