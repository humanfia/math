-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/PopulationRestoration/RectangleBounds.lean.
-- Existing source and provenance comments are retained below.
-- Adapted from this LOT tree o146, x0738 at 004053fd399b0d2830d12b4885796b81522adfa6, Submission/Obl/br3_rw_fibre_prefix_excess_gain/PopulationRestoration/RectangleBounds.lean.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration.Clouds
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration.Translations
import Submission.Lib.BR3AffineGain.SamplingCore.Geometry

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Lib.BR3AffineGain.SamplingCore

theorem dist_translate_source (x v z : Plane) : dist (x + v) z = dist x (z - v) := by
  rw [add_comm x v, dist_translated]

/-- An ordinary translate preserves the source normalized ball bounds. -/
theorem translated_nonconcentrated {δ d C : ℝ} {S : Finset Plane}
    (hS : Nonconcentrated δ d C S) (v : Plane) :
    Nonconcentrated δ d C (S.image (fun x => x + v)) := by
  classical
  intro z r hr hr1
  rw [filter_image, card_image_of_injective _ (fun x y h => add_right_cancel h),
    card_image_of_injective _ (fun x y h => add_right_cancel h)]
  simpa only [dist_translate_source] using hS (z - v) r hr hr1

/-- The per-copy rectangle cap keeps the source's absolute population factor. -/
theorem translated_rectangle_cap {δ d C : ℝ} (hδ : 0 < δ) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hC : 1 ≤ C) {S : Finset Plane} (hS : Nonconcentrated δ d C S)
    (v u₀ u₁ u₂ u₃ : Plane) :
    ((S.filter (fun x => u₀ 0 ≤ (x + v) 0 ∧ (x + v) 0 ≤ u₁ 0 ∧
      u₂ 1 ≤ (x + v) 1 ∧ (x + v) 1 ≤ u₃ 1)).card : ℝ) ≤
      (4 * C * S.card) *
        (max δ (rectangleWidth (fun x : Plane => x 0) (fun x => x 1) u₀ u₁ u₂ u₃)) ^ d := by
  classical
  let R := max δ (rectangleWidth (fun x : Plane => x 0) (fun x => x 1) u₀ u₁ u₂ u₃)
  have hR : 0 < R := hδ.trans_le (le_max_left _ _)
  have h := rectangle_trace_count_le hδ hd hC (translated_nonconcentrated hS v) u₀ u₁ u₂ u₃
  have heq : (rectangleTrace (S.image (fun x => x + v)) (fun x => x 0) (fun x => x 1)
      u₀ u₁ u₂ u₃).card = (S.filter (fun x => u₀ 0 ≤ (x + v) 0 ∧ (x + v) 0 ≤ u₁ 0 ∧
        u₂ 1 ≤ (x + v) 1 ∧ (x + v) 1 ≤ u₃ 1)).card := by
    simp only [rectangleTrace, filter_image,
      card_image_of_injective _ (fun x y h => add_right_cancel h)]
  rw [heq, card_image_of_injective _ (fun x y h => add_right_cancel h)] at h
  have h2 : (2 : ℝ) ^ d ≤ 4 := by
    calc
      _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2
      _ = 4 := by norm_num
  calc
    _ ≤ C * (2 * R) ^ d * S.card := h
    _ ≤ C * (4 * R ^ d) * S.card := by
      rw [Real.mul_rpow (by norm_num) hR.le]
      gcongr
    _ = _ := by ring

/-- A rectangle of width `R` is contained in the ball of radius `2R` about
its lower left corner. -/
theorem rectangle_subset_corner_ball (S : Finset Plane) (v u₀ u₁ u₂ u₃ : Plane)
    {R : ℝ}
    (hR : rectangleWidth (fun x : Plane => x 0) (fun x => x 1) u₀ u₁ u₂ u₃ ≤ R) :
    S.filter (fun x => u₀ 0 ≤ (x + v) 0 ∧ (x + v) 0 ≤ u₁ 0 ∧
      u₂ 1 ≤ (x + v) 1 ∧ (x + v) 1 ≤ u₃ 1) ⊆
      S.filter (fun x => dist (x + v) (WithLp.toLp 2 ![u₀ 0, u₂ 1] : Plane) ≤ 2 * R) := by
  intro x hx
  obtain ⟨hxS, h₀, h₁, h₂, h₃⟩ := mem_filter.mp hx
  have hwidth₀ : |u₁ 0 - u₀ 0| ≤ R := (le_max_left _ _).trans hR
  have hwidth₁ : |u₃ 1 - u₂ 1| ≤ R := (le_max_right _ _).trans hR
  have hdist := Submission.Lib.BR3Incidence.plane_dist_le (x + v)
    (WithLp.toLp 2 ![u₀ 0, u₂ 1])
  change dist (x + v) (WithLp.toLp 2 ![u₀ 0, u₂ 1]) ≤
    |(x + v) 0 - u₀ 0| + |(x + v) 1 - u₂ 1| at hdist
  have ha : |(x + v) 0 - u₀ 0| ≤ R := by
    rw [abs_of_nonneg (by linarith)]
    linarith [le_abs_self (u₁ 0 - u₀ 0)]
  have hb : |(x + v) 1 - u₂ 1| ≤ R := by
    rw [abs_of_nonneg (by linarith)]
    linarith [le_abs_self (u₃ 1 - u₂ 1)]
  exact mem_filter.mpr ⟨hxS, by linarith⟩

/-- Quadratic mean for arbitrary translated rectangles. -/
theorem sum_translated_rectangle_le (V S : Finset Plane) {δ : ℝ} (hδ : 0 < δ)
    (hV : ∀ z : Plane, ∀ r : ℝ, δ ≤ r →
      ((V.filter (fun v => dist v z ≤ r)).card : ℝ) ≤ 100 * r ^ 2 * V.card)
    (u₀ u₁ u₂ u₃ : Plane) :
    (∑ v ∈ V, ((S.filter (fun x => u₀ 0 ≤ (x + v) 0 ∧ (x + v) 0 ≤ u₁ 0 ∧
      u₂ 1 ≤ (x + v) 1 ∧ (x + v) 1 ≤ u₃ 1)).card : ℝ)) ≤
      400 * (max δ (rectangleWidth (fun x : Plane => x 0) (fun x => x 1)
        u₀ u₁ u₂ u₃)) ^ 2 * V.card * S.card := by
  classical
  let R := max δ (rectangleWidth (fun x : Plane => x 0) (fun x => x 1) u₀ u₁ u₂ u₃)
  have hR : 0 < R := hδ.trans_le (le_max_left _ _)
  calc
    _ ≤ ∑ v ∈ V, ((S.filter (fun x => dist (x + v)
          (WithLp.toLp 2 ![u₀ 0, u₂ 1] : Plane) ≤ 2 * R)).card : ℝ) := by
      apply sum_le_sum
      intro v _
      exact_mod_cast card_le_card (rectangle_subset_corner_ball S v u₀ u₁ u₂ u₃ (le_max_right _ _))
    _ ≤ 100 * (2 * R) ^ 2 * V.card * S.card :=
      sum_translated_ball_le V S hV (by
        have hδR : δ ≤ R := le_max_left _ _
        linarith) _
    _ = _ := by ring

/-- A fixed multiple of the mean cloud mass controls rectangles at every
dimension between zero and two, uniformly over their widths. -/
theorem translated_rectangle_mean {δ d p H : ℝ} (hδ : 0 < δ) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hp : 0 ≤ p) (V S : Finset Plane)
    (hV : ∀ z : Plane, ∀ r : ℝ, δ ≤ r →
      ((V.filter (fun v => dist v z ≤ r)).card : ℝ) ≤ 100 * r ^ 2 * V.card)
    (hH : 1600 * p * V.card * S.card ≤ H) (u₀ u₁ u₂ u₃ : Plane) :
    4 * p * (∑ v ∈ V, ((S.filter (fun x => u₀ 0 ≤ (x + v) 0 ∧ (x + v) 0 ≤ u₁ 0 ∧
      u₂ 1 ≤ (x + v) 1 ∧ (x + v) 1 ≤ u₃ 1)).card : ℝ)) ≤
      H * (max δ (rectangleWidth (fun x : Plane => x 0) (fun x => x 1) u₀ u₁ u₂ u₃)) ^ d := by
  classical
  let R := max δ (rectangleWidth (fun x : Plane => x 0) (fun x => x 1) u₀ u₁ u₂ u₃)
  have hR : 0 < R := hδ.trans_le (le_max_left _ _)
  have hH0 : 0 ≤ H := (by positivity : 0 ≤ 1600 * p * (V.card : ℝ) * S.card).trans hH
  by_cases hR1 : R ≤ 1
  · have hpow : R ^ 2 ≤ R ^ d := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hR hR1 hd2
    calc
      _ ≤ 4 * p * (400 * R ^ 2 * V.card * S.card) :=
        mul_le_mul_of_nonneg_left (sum_translated_rectangle_le V S hδ hV u₀ u₁ u₂ u₃) (by positivity)
      _ = (1600 * p * V.card * S.card) * R ^ 2 := by ring
      _ ≤ H * R ^ d := mul_le_mul hH hpow (sq_nonneg R) hH0
  · have hRpow : 1 ≤ R ^ d := Real.one_le_rpow (by linarith) hd
    have hcount : (∑ v ∈ V, ((S.filter (fun x => u₀ 0 ≤ (x + v) 0 ∧ (x + v) 0 ≤ u₁ 0 ∧
        u₂ 1 ≤ (x + v) 1 ∧ (x + v) 1 ≤ u₃ 1)).card : ℝ)) ≤ (V.card : ℝ) * S.card := by
      calc
        _ ≤ ∑ _v ∈ V, (S.card : ℝ) := sum_le_sum fun v _ => Nat.cast_le.mpr (card_filter_le _ _)
        _ = _ := by simp
    calc
      _ ≤ 4 * p * ((V.card : ℝ) * S.card) := mul_le_mul_of_nonneg_left hcount (by positivity)
      _ ≤ H := by nlinarith [mul_nonneg hp (mul_nonneg (Nat.cast_nonneg V.card) (Nat.cast_nonneg S.card))]
      _ ≤ H * R ^ d := le_mul_of_one_le_right hH0 hRpow

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration
