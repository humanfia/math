-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralWindowNumeric.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushLineUniform

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush

open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High

/-- A fixed geometric constant, independent of all dimensions and scales. -/
noncomputable def windowLossConstant : ℝ :=
  nearTubeConst ^ 3 * arcTubeConst ^ 2 * 98 ^ 2 * 5200

theorem windowLossConstant_nonneg : 0 ≤ windowLossConstant := by
  unfold windowLossConstant
  have hn := nearTubeConst_pos.le
  positivity

/-- All fine-population powers cancel in the window coefficient. -/
theorem windowConstant_le_power {r s ε ε₀ ℓ ν L : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hL : L ≤ r ^ (-(2 * s) - ε₀)) :
    windowConstant r s ε (r ^ (-ε)) (r ^ ℓ) (r ^ (-ν)) L ≤
      windowLossConstant * r ^ (-(18 * ε + ε₀ + ℓ * s + ν)) := by
  let K := r ^ (-ε)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hq := quadConst_nonneg (s := s) (ε := ε) hr hK (Real.rpow_pos_of_pos hr ℓ)
  have hden : r ^ (-(2 * s) - ε₀) =
      r ^ (-ε₀ - 2 * ε) * (r ^ (ε - s)) ^ (2 : ℕ) := by
    rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_add hr]
    congr 1
    ring
  have hLdiv : L / (r ^ (ε - s)) ^ (2 : ℕ) ≤ r ^ (-ε₀ - 2 * ε) := by
    rw [div_le_iff₀ (by positivity)]
    exact hL.trans_eq hden
  have hc := coarse_count_coefficient_le (η := ε) (η' := ε) (ε₀ := ε₀)
    (k := ε) (ℓ := ℓ) hr hr1 hs1 hε
  have he : -3 * ε - 7 * ε - ℓ * s - ε₀ - 2 * ε = -(12 * ε + ε₀ + ℓ * s) := by ring
  rw [he] at hc
  have hbase : K ^ (4 : ℕ) * quadConst r s ε K (r ^ ℓ) *
      (L / (r ^ (ε - s)) ^ (2 : ℕ)) ≤ 5200 * r ^ (-(12 * ε + ε₀ + ℓ * s)) := by
    calc
      _ ≤ K ^ (4 : ℕ) * quadConst r s ε K (r ^ ℓ) * r ^ (-ε₀ - 2 * ε) :=
        mul_le_mul_of_nonneg_left hLdiv (mul_nonneg (pow_nonneg hK _) hq)
      _ ≤ _ := hc
  let C := nearTubeConst ^ 3 * arcTubeConst ^ 2 * (98 : ℝ) ^ 2
  have hC : 0 ≤ C := by
    dsimp [C]
    have hn := nearTubeConst_pos.le
    positivity
  have hK6 : K ^ (6 : ℕ) = r ^ (-(6 * ε)) := by
    dsimp [K]
    rw [← Real.rpow_mul_natCast hr.le]
    congr 1
    ring
  calc
    _ = C * (K ^ (4 : ℕ) * quadConst r s ε K (r ^ ℓ) *
        (L / (r ^ (ε - s)) ^ (2 : ℕ))) * r ^ (-ν) * K ^ (6 : ℕ) := by
      unfold windowConstant
      dsimp [C, K]
      ring
    _ ≤ C * (5200 * r ^ (-(12 * ε + ε₀ + ℓ * s))) * r ^ (-ν) * K ^ (6 : ℕ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase hC) (by positivity))
        (pow_nonneg hK _)
    _ = windowLossConstant *
        (r ^ (-(12 * ε + ε₀ + ℓ * s)) * r ^ (-ν) * r ^ (-(6 * ε))) := by
      rw [hK6]
      unfold windowLossConstant
      dsimp [C]
      ring
    _ = _ := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 2
      ring


/-- A sufficiently small fixed sum of losses makes the line-chart Frostman
constant an arbitrarily small fine-scale power, uniformly over large palettes. -/
theorem lineFrostmanConstant_le_power {s σ : ℝ} (hs1 : s ≤ 1) (hσ : 0 < σ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ ε ε₀ ℓ ν d L : ℝ, ∀ n : ℕ,
      0 ≤ ε → L ≤ r ^ (-(2 * s) - ε₀) → 8 / σ ≤ (n : ℝ) →
      18 * ε + ε₀ + ℓ * s + ν + 4 * d ≤ σ / 2 →
      lineFrostmanConstant r s ε (r ^ ℓ) (r ^ (-ν)) L d (palBase r n) ≤ r ^ (-σ) := by
  let C := windowLossConstant * (320 : ℝ) ^ (2 : ℕ)
  have hC : 0 ≤ C := mul_nonneg windowLossConstant_nonneg (sq_nonneg _)
  obtain ⟨r₀, hr₀, hr₀1, hconstant⟩ :=
    Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.exists_power_bound
      C (show 0 < σ / 4 by positivity)
  refine ⟨r₀, hr₀, hr₀1, ?_⟩
  intro r hr hsmall ε ε₀ ℓ ν d L n hε hL hN hloss
  have hr1 : r ≤ 1 := hsmall.trans hr₀1
  have hpal : 0 < palBase r n := palBase_pos hr
  have hnr : 0 < (n : ℝ) := (show 0 < 8 / σ by positivity).trans_le hN
  have hfrac : 2 * s / (n : ℝ) ≤ σ / 4 := by
    apply (div_le_iff₀ hnr).mpr
    have hh := (div_le_iff₀ hσ).mp hN
    nlinarith only [hh, hs1]
  have hB : (palBase r n) ^ (2 * s) ≤ r ^ (-(σ / 4)) := by
    have heq : (palBase r n) ^ (2 * s) = r ^ (-(2 * s / (n : ℝ))) := by
      unfold palBase
      rw [← Real.rpow_mul hr.le]
      congr 1
      ring
    rw [heq]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith only [hfrac])
  have h320 : (320 : ℝ) ^ (2 * s) ≤ (320 : ℝ) ^ (2 : ℕ) := by
    calc
      _ ≤ (320 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hs1])
      _ = _ := by norm_num
  have hfactor : (320 * palBase r n) ^ (2 * s) ≤ (320 : ℝ) ^ (2 : ℕ) * r ^ (-(σ / 4)) := by
    rw [Real.mul_rpow (by norm_num) (palBase_pos hr).le]
    exact mul_le_mul h320 hB (Real.rpow_nonneg (palBase_pos hr).le _) (sq_nonneg _)
  let A := 18 * ε + ε₀ + ℓ * s + ν
  have hA : A + 4 * d ≤ σ / 2 := hloss
  have hwindow := windowConstant_le_power (ℓ := ℓ) (ν := ν) hr hr1 hs1 hε hL
  have hbound : windowConstant r s ε (r ^ (-ε)) (r ^ ℓ) (r ^ (-ν)) L *
      r ^ (-(4 * d)) * (320 * palBase r n) ^ (2 * s) ≤
        C * r ^ (-(A + 4 * d)) * r ^ (-(σ / 4)) := by
    calc
      _ ≤ (windowLossConstant * r ^ (-A) * r ^ (-(4 * d))) *
          ((320 : ℝ) ^ (2 : ℕ) * r ^ (-(σ / 4))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hwindow (by positivity)) hfactor
          (by positivity) (mul_nonneg (mul_nonneg windowLossConstant_nonneg (by positivity)) (by positivity))
      _ = C * (r ^ (-A) * r ^ (-(4 * d))) * r ^ (-(σ / 4)) := by dsimp [C]; ring
      _ = _ := by rw [← Real.rpow_add hr]; congr 2; ring
  have hsmallpow : r ^ (-(A + 4 * d)) ≤ r ^ (-(σ / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith only [hA])
  have hfinal : C * r ^ (-(A + 4 * d)) * r ^ (-(σ / 4)) ≤ r ^ (-σ) := by
    calc
      _ ≤ (r ^ (-(σ / 4)) * r ^ (-(σ / 2))) * r ^ (-(σ / 4)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (hconstant r hr hsmall) hsmallpow (by positivity) (by positivity)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
  exact max_le (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (by linarith))
    (hbound.trans hfinal)

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
