import Submission.CM163S2Value
import Mathlib.Analysis.Real.Pi.Chudnovsky

set_option warningAsError false

noncomputable section

open Complex ComplexOrder
open scoped Real

namespace CM163Certificate

local notation "Jₘ" => _root_.modularJ

def cmChudnovskyTerm (n : ℕ) : ℂ :=
  ((13591409 : ℂ) / 545140134 + n) * chudnovskyFactorialRatio n /
    (-(640320 : ℂ) ^ 3) ^ n

theorem cmChudnovskyTerm_eq (n : ℕ) :
    cmChudnovskyTerm n =
      (((chudnovskyTerm n : ℚ) : ℂ) / 545140134) := by
  unfold cmChudnovskyTerm chudnovskyFactorialRatio chudnovskyTerm
  unfold chudnovskyNum chudnovskyDenom
  push_cast
  rw [neg_pow, ← pow_mul]
  have hn : (Nat.factorial n : ℂ) ≠ 0 := by
    exact_mod_cast n.factorial_ne_zero
  have h3n : (Nat.factorial (3 * n) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (3 * n)
  field_simp [hn, h3n]
  have hsign : (((-1 : ℂ) ^ n) ^ 2) = 1 := by
    rw [← pow_mul, show n * 2 = 2 * n by omega, pow_mul]
    norm_num
  rw [hsign]
  ring

theorem cmSpecializedSeries :
    Summable (fun n : ℕ => ‖cmChudnovskyTerm n‖) ∧
      1 / (2 * ((Real.pi * tau163.im : ℝ) : ℂ)) *
          Complex.sqrt (Jₘ tau163 / (Jₘ tau163 - 1)) =
        ∑' n : ℕ, cmChudnovskyTerm n := by
  rcases chudnovsky_general_level_one_identity tau163_high with
    ⟨h4, h6, hP, hJ, hJ1, hpi, hden, hsum, hid⟩
  have hJvalue : 1728 * Jₘ tau163 = -(640320 : ℂ) ^ 3 := by
    rw [← round7_modularJ_eq]
    exact classical_normalization_tau163
  constructor
  · simpa only [one_sub_s2_tau163_div_six, hJvalue,
      cmChudnovskyTerm] using hsum
  · simpa only [one_sub_s2_tau163_div_six, hJvalue,
      cmChudnovskyTerm] using hid

theorem summable_complex_chudnovskyTerm :
    Summable (fun n : ℕ => (((chudnovskyTerm n : ℚ) : ℝ) : ℂ)) := by
  have hcm : Summable cmChudnovskyTerm := cmSpecializedSeries.1.of_norm
  have hscaled := hcm.mul_left (545140134 : ℂ)
  apply hscaled.congr
  intro n
  rw [cmChudnovskyTerm_eq]
  push_cast
  field_simp

theorem summable_real_chudnovskyTerm :
    Summable (fun n : ℕ => ((chudnovskyTerm n : ℚ) : ℝ)) := by
  exact Complex.summable_ofReal.mp summable_complex_chudnovskyTerm

theorem cmSeries_eq_real_tsum :
    1 / (2 * ((Real.pi * tau163.im : ℝ) : ℂ)) *
          Complex.sqrt (Jₘ tau163 / (Jₘ tau163 - 1)) =
      (((∑' n : ℕ, ((chudnovskyTerm n : ℚ) : ℝ)) : ℝ) : ℂ) /
        545140134 := by
  calc
    _ = ∑' n : ℕ, cmChudnovskyTerm n := cmSpecializedSeries.2
    _ = ∑' n : ℕ,
        (((chudnovskyTerm n : ℚ) : ℂ) / 545140134) :=
      tsum_congr cmChudnovskyTerm_eq
    _ = (∑' n : ℕ, (((chudnovskyTerm n : ℚ) : ℝ) : ℂ)) /
        545140134 := tsum_div_const
    _ = _ := by rw [← Complex.ofReal_tsum]

def chudnovskyRpow : ℝ := (640320 : ℝ) ^ (3 / 2 : ℝ)

theorem chudnovskyRpow_pos : 0 < chudnovskyRpow := by
  unfold chudnovskyRpow
  exact Real.rpow_pos_of_pos (by norm_num) _

theorem chudnovskyRpow_ne_zero : chudnovskyRpow ≠ 0 :=
  chudnovskyRpow_pos.ne'

theorem chudnovskyRpow_sq :
    chudnovskyRpow ^ 2 = (640320 : ℝ) ^ 3 := by
  unfold chudnovskyRpow
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 640320)]
  norm_num [Real.rpow_natCast]

theorem modularJ_tau163_ratio :
    Jₘ tau163 / (Jₘ tau163 - 1) =
      (((53360 : ℝ) ^ 3 / ((53360 : ℝ) ^ 3 + 1) : ℝ) : ℂ) := by
  rw [← round7_modularJ_eq, modularJ_tau163_value]
  norm_num

theorem chudnovsky_sqrt_candidate_sq :
    (Real.sqrt 163 * chudnovskyRpow / (12 * 545140134)) ^ 2 =
      (53360 : ℝ) ^ 3 / ((53360 : ℝ) ^ 3 + 1) := by
  rw [div_pow, mul_pow, sqrt163_sq, chudnovskyRpow_sq]
  norm_num

theorem chudnovsky_real_sqrt_value :
    Real.sqrt ((53360 : ℝ) ^ 3 / ((53360 : ℝ) ^ 3 + 1)) =
      Real.sqrt 163 * chudnovskyRpow / (12 * 545140134) := by
  have hratio :
      0 ≤ (53360 : ℝ) ^ 3 / ((53360 : ℝ) ^ 3 + 1) := by
    positivity
  have hcandidate :
      0 ≤ Real.sqrt 163 * chudnovskyRpow / (12 * 545140134) := by
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) chudnovskyRpow_pos.le)
      (by norm_num)
  apply (Real.sqrt_eq_iff_eq_sq hratio hcandidate).2
  exact chudnovsky_sqrt_candidate_sq.symm

theorem chudnovsky_complex_sqrt_value :
    Complex.sqrt (Jₘ tau163 / (Jₘ tau163 - 1)) =
      ((Real.sqrt 163 * chudnovskyRpow / (12 * 545140134) : ℝ) : ℂ) := by
  rw [modularJ_tau163_ratio]
  have hnonneg :
      (0 : ℂ) ≤
        (((53360 : ℝ) ^ 3 / ((53360 : ℝ) ^ 3 + 1) : ℝ) : ℂ) :=
    (RCLike.ofReal_nonneg).2 (by
      apply div_nonneg <;> norm_num)
  rw [Complex.sqrt_of_nonneg hnonneg]
  simp only [Complex.ofReal_re]
  rw [chudnovsky_real_sqrt_value]

theorem chudnovsky_prefactor_identity :
    (((12 / chudnovskyRpow : ℝ) : ℂ) * 545140134) *
      (1 / (2 * ((Real.pi * tau163.im : ℝ) : ℂ)) *
        Complex.sqrt (Jₘ tau163 / (Jₘ tau163 - 1))) =
      (((Real.pi⁻¹ : ℝ)) : ℂ) := by
  rw [chudnovsky_complex_sqrt_value, tau163_im]
  have hs : Real.sqrt 163 ≠ 0 := sqrt163_pos.ne'
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  push_cast
  field_simp [chudnovskyRpow_ne_zero, hs, hp]

theorem complex_real_chudnovsky_tsum_value :
    (((∑' n : ℕ, ((chudnovskyTerm n : ℚ) : ℝ)) : ℝ) : ℂ) =
      545140134 *
        (1 / (2 * ((Real.pi * tau163.im : ℝ) : ℂ)) *
          Complex.sqrt (Jₘ tau163 / (Jₘ tau163 - 1))) := by
  have h := cmSeries_eq_real_tsum
  calc
    (((∑' n : ℕ, ((chudnovskyTerm n : ℚ) : ℝ)) : ℝ) : ℂ) =
        545140134 *
          ((((∑' n : ℕ, ((chudnovskyTerm n : ℚ) : ℝ)) : ℝ) : ℂ) /
            545140134) := by field_simp
    _ = _ := by rw [← h]

theorem complex_chudnovsky_tsum_value :
    (∑' n : ℕ, ((chudnovskyTerm n : ℚ) : ℂ)) =
      545140134 *
        (1 / (2 * ((Real.pi * tau163.im : ℝ) : ℂ)) *
          Complex.sqrt (Jₘ tau163 / (Jₘ tau163 - 1))) := by
  calc
    (∑' n : ℕ, ((chudnovskyTerm n : ℚ) : ℂ)) =
        ∑' n : ℕ, (((chudnovskyTerm n : ℚ) : ℝ) : ℂ) := by
      apply tsum_congr
      intro n
      norm_num
    _ = (((∑' n : ℕ, ((chudnovskyTerm n : ℚ) : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
    _ = _ := complex_real_chudnovsky_tsum_value

theorem chudnovsky_real_endgame :
    12 / chudnovskyRpow *
        (∑' n : ℕ, ((chudnovskyTerm n : ℚ) : ℝ)) =
      Real.pi⁻¹ := by
  apply Complex.ofReal_injective
  push_cast
  rw [complex_chudnovsky_tsum_value]
  push_cast
  have hpref := chudnovsky_prefactor_identity
  push_cast at hpref
  simpa only [mul_assoc] using hpref

theorem chudnovsky_formula_for_pi_inv_certificate :
    chudnovskySum = Real.pi⁻¹ := by
  unfold chudnovskySum
  change 12 / chudnovskyRpow *
      (∑' n : ℕ, ((chudnovskyTerm n : ℚ) : ℝ)) = Real.pi⁻¹
  exact chudnovsky_real_endgame

end CM163Certificate
