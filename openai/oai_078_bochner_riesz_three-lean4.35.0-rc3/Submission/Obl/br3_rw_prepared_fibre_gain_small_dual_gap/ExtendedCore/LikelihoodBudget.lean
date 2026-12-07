-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/LikelihoodBudget.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Asymptotics
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part22

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.LikelihoodBudget

open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
  (levels window_bad_le_of)
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_clustered_cover_volume_gain
  (logarithm_power_bound constant_power_bound)

/-- The dyadic robust loss and the likelihood-refinement loss are together
bounded by a positive power of the mesh. -/
theorem bad_power {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    ∃ D : ℝ, 0 < D ∧ D ≤ 1 / 2 ∧ ∀ h : ℝ, 0 < h → h ≤ D →
      (levels h : ℝ) * h ^ μ + 36 / h ^ 2 * (1 / 2 : ℝ) ^ levels h + h ^ μ
        ≤ h ^ (μ / 2) := by
  let C := 3 / Real.log 2 + 3
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨D₁, hD₁, hlog⟩ := logarithm_power_bound (M := 1) (by norm_num)
    (show 0 < μ / 4 by positivity)
  obtain ⟨D₂, hD₂, hconstant⟩ := constant_power_bound
    (show 0 < C + 36 by positivity) (show 0 < μ / 4 by positivity)
  refine ⟨min (1 / 2) (min D₁ D₂), by positivity, min_le_left _ _, ?_⟩
  intro h hh hhD
  have hhhalf : h ≤ 1 / 2 := hhD.trans (min_le_left _ _)
  have hh1 : h < 1 := by linarith
  have hlog' := hlog h hh hh1.le (hhD.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hconstant' := hconstant h hh (hhD.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hL : 0 ≤ Real.log (1 / h) := Real.log_nonneg ((one_le_div hh).mpr hh1.le)
  have hcoeff : 3 * Real.logb 2 (1 / h) + 3 ≤ C * (1 + Real.log (1 / h)) := by
    rw [Real.logb]
    dsimp [C]
    simp only [div_eq_mul_inv] at hL ⊢
    nlinarith [inv_pos.mpr hlog2]
  have hpower : h ^ (- (μ / 4)) * h ^ μ = h ^ (3 * μ / 4) := by
    rw [← Real.rpow_add hh]
    congr 1
    ring
  have htail : h ≤ h ^ (3 * μ / 4) := by
    conv_lhs => rw [← Real.rpow_one h]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh1.le (by linarith)
  calc
    _ ≤ (3 * Real.logb 2 (1 / h) + 3) * h ^ μ + 36 * h := by
      have hhbad := window_bad_le_of (μ := μ) hh hh1
      linarith
    _ ≤ (C * (1 + Real.log (1 / h))) * h ^ μ + 36 * h := by gcongr
    _ ≤ (C * h ^ (-(μ / 4))) * h ^ μ + 36 * h := by gcongr
    _ = C * h ^ (3 * μ / 4) + 36 * h := by rw [mul_assoc, hpower]
    _ ≤ (C + 36) * h ^ (3 * μ / 4) := by nlinarith
    _ ≤ h ^ (-(μ / 4)) * h ^ (3 * μ / 4) := by gcongr
    _ = h ^ (μ / 2) := by rw [← Real.rpow_add hh]; congr 1; ring

/-- A source constant measured at `ρ` can be paid at any smaller-scale
prefix `h ≤ ρ^ζ`, with the exponent chosen before the block length. -/
theorem point_cost {ρ h ζ η ν : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hh : 0 < h) (hhζ : h ≤ ρ ^ ζ) (hν : 0 ≤ ν) (hην : η ≤ ζ * ν) :
    ρ ^ (-η) ≤ h ^ (-ν) := by
  calc
    _ ≤ ρ ^ (-(ζ * ν)) :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
    _ = (ρ ^ ζ) ^ (-ν) := by rw [← Real.rpow_mul hρ.le]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hh hhζ (by linarith)

/-- All scalar conditions of the original-rate pruning hold uniformly at
small meshes. The point constant may be as large as `h^(-ν)`. -/
theorem scale_conditions {D c ηR μ ν t α α' : ℝ}
    (hD : 0 < D) (hc : 0 < c) (hηR : 0 < ηR) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hνη : μ + ν < ηR / 2) (ht2 : t ≤ 2) (hα : 0 ≤ α)
    (hα' : α + 2 * μ ≤ α') :
    ∃ H : ℝ, 0 < H ∧ H ≤ 1 / 2 ∧ ∀ h : ℝ, 0 < h → h ≤ H →
      8 * h < D ∧
      (17 : ℝ) ^ 2 * h ^ (-(ηR / 2)) ≤ (8 * h) ^ (-ηR) ∧
      4 / h ^ μ * (9 * h ^ (-ν)) ≤ h ^ (-(ηR / 2)) ∧
      4 < h ^ μ * (c * (8 * h) ^ (-t + α) / (17 : ℝ) ^ 2) * h ^ (t - α') ∧
      (levels h : ℝ) * h ^ μ + 36 / h ^ 2 * (1 / 2 : ℝ) ^ levels h + h ^ μ
        ≤ h ^ (μ / 2) := by
  obtain ⟨D₀, hD₀, hD₀half, hbad⟩ := bad_power hμ hμ1
  obtain ⟨D₁, hD₁, hthin⟩ := constant_power_bound
    (show 0 < (17 : ℝ) ^ 2 * (8 : ℝ) ^ ηR by positivity)
    (show 0 < ηR / 2 by positivity)
  obtain ⟨D₂, hD₂, hball⟩ := constant_power_bound
    (show (0 : ℝ) < 36 by norm_num) (show 0 < ηR / 2 - μ - ν by linarith)
  obtain ⟨D₃, hD₃, hgain⟩ := constant_power_bound
    (show 0 < 512 / (c / (17 : ℝ) ^ 2) by positivity) hμ
  let H := min (D / 16) (min D₀ (min D₁ (min D₂ D₃)))
  have hH : 0 < H := by dsimp [H]; positivity
  have hH₀ : H ≤ D₀ := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨H, hH, hH₀.trans hD₀half, ?_⟩
  intro h hh hhH
  have hh1 : h < 1 := lt_of_le_of_lt (hhH.trans (hH₀.trans hD₀half)) (by norm_num)
  have hhD : h ≤ D / 16 := hhH.trans (min_le_left _ _)
  have hh₀ : h ≤ D₀ := hhH.trans hH₀
  have hh₁ : h ≤ D₁ := hhH.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hh₂ : h ≤ D₂ := hhH.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hh₃ : h ≤ D₃ := hhH.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  refine ⟨by linarith, ?_, ?_, ?_, hbad h hh hh₀⟩
  · have hconst := hthin h hh hh₁
    have h8 : (8 : ℝ) ^ ηR * (8 : ℝ) ^ (-ηR) = 1 := by
      rw [← Real.rpow_add (by norm_num)]
      simp
    have hhalf : h ^ (-(ηR / 2)) * h ^ (-(ηR / 2)) = h ^ (-ηR) := by
      rw [← Real.rpow_add hh]
      congr 1
      ring
    calc
      (17 : ℝ) ^ 2 * h ^ (-(ηR / 2)) =
          ((17 : ℝ) ^ 2 * (8 : ℝ) ^ ηR) *
            ((8 : ℝ) ^ (-ηR) * h ^ (-(ηR / 2))) := by
        rw [mul_assoc, ← mul_assoc ((8 : ℝ) ^ ηR), h8, one_mul]
      _ ≤ h ^ (-(ηR / 2)) * ((8 : ℝ) ^ (-ηR) * h ^ (-(ηR / 2))) := by
        gcongr
      _ = (8 : ℝ) ^ (-ηR) * h ^ (-ηR) := by
        calc _ = (8 : ℝ) ^ (-ηR) * (h ^ (-(ηR / 2)) * h ^ (-(ηR / 2))) := by ring
             _ = _ := by rw [hhalf]
      _ = _ := (Real.mul_rpow (by norm_num) hh.le).symm
  · have hconst := hball h hh hh₂
    calc
      _ = 36 * h ^ (-μ) * h ^ (-ν) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hh.le]
        ring
      _ ≤ h ^ (-(ηR / 2 - μ - ν)) * h ^ (-μ) * h ^ (-ν) := by gcongr
      _ = _ := by
        rw [← Real.rpow_add hh, ← Real.rpow_add hh]
        congr 1
        ring
  · have hconst := hgain h hh hh₃
    have hbig : 256 / (c / (17 : ℝ) ^ 2) < h ^ (-μ) := by
      have hC : 0 < c / (17 : ℝ) ^ 2 := by positivity
      exact (div_lt_div_of_pos_right (by norm_num : (256 : ℝ) < 512) hC).trans_le hconst
    have hcard := Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.window_card_gt_of
      ht2 hα hα' (show 0 < c / (17 : ℝ) ^ 2 by positivity) hh hh1.le hbig
    convert hcard using 1 <;> ring

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.LikelihoodBudget
