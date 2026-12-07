import Submission.CM163EqualJ
import Submission.InfiniteProductBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

set_option warningAsError false

noncomputable section

open Complex Function
open scoped BigOperators Real

namespace CM163Certificate

open Degree41Analytic Degree41TaylorKernel WeberSystemCertificate

def plusProduct (q : ℂ) : ℂ :=
  ∏' n : Nat, (1 + q ^ (n + 1))

theorem summable_positive_powers {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : Nat ↦ q ^ (n + 1)) := by
  simpa [pow_succ] using (summable_geometric_of_norm_lt_one hq).mul_right q

theorem multipliable_plus_terms {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun n : Nat ↦ 1 + q ^ (n + 1)) :=
  multipliable_one_add_of_summable (summable_positive_powers hq).norm

theorem etaEulerProduct_sq (q : ℂ) (hq : ‖q‖ < 1) :
    etaEulerProduct (q ^ 2) = etaEulerProduct q * plusProduct q := by
  have hminus : Multipliable (fun n : Nat ↦ 1 - q ^ (n + 1)) :=
    ModularForm.multipliable_one_sub_pow hq
  have hplus := multipliable_plus_terms hq
  calc
    etaEulerProduct (q ^ 2) =
        ∏' n : Nat, ((1 - q ^ (n + 1)) * (1 + q ^ (n + 1))) := by
      apply tprod_congr
      intro n
      rw [← pow_mul]
      ring_nf
    _ = etaEulerProduct q * plusProduct q := hminus.tprod_mul hplus

def weberF2Lead (z : UpperHalfPlane) : ℂ :=
  weberSqrtTwo * Periodic.qParam 24 (twicePoint z) /
    Periodic.qParam 24 z

theorem weberF2_eq_lead_mul_plusProduct (z : UpperHalfPlane) :
    weberF2 z = weberF2Lead z * plusProduct (Periodic.qParam 1 z) := by
  have hq : Periodic.qParam 24 z ≠ 0 := Periodic.qParam_ne_zero z
  have hp : etaEulerProduct (Periodic.qParam 1 z) ≠ 0 :=
    ModularForm.eta_tprod_ne_zero z.2
  have hnorm := Periodic.norm_qParam_lt_one (h := (1 : ℝ))
    (by norm_num) z.im_pos
  rw [weberF2]
  change weberSqrtTwo * ModularForm.eta (twicePoint z) /
      ModularForm.eta z = _
  rw [eta_eq_q_mul_euler (twicePoint z), eta_eq_q_mul_euler z,
    qParam_twice_eq_sq, etaEulerProduct_sq _ hnorm]
  unfold weberF2Lead
  field_simp [hq, hp]

theorem plusProduct_sub_one_norm_le (q : ℂ) (hq : ‖q‖ ≤ (1 / 2 : ℝ)) :
    ‖plusProduct q - 1‖ ≤ 4 * ‖q‖ := by
  have hr0 : 0 ≤ ‖q‖ := norm_nonneg q
  have hrlt : ‖q‖ < 1 := by linarith
  have hs : Summable (fun n : Nat ↦ ‖q ^ (n + 1)‖) := by
    refine ((summable_geometric_of_lt_one hr0 hrlt).mul_right ‖q‖).congr ?_
    intro n
    rw [pow_succ, norm_mul, norm_pow]
  have hsum : (∑' n : Nat, ‖q ^ (n + 1)‖) =
      ‖q‖ * (1 - ‖q‖)⁻¹ := by
    calc
      (∑' n : Nat, ‖q ^ (n + 1)‖) =
          ∑' n : Nat, ‖q‖ * ‖q‖ ^ n := by
        apply tsum_congr
        intro n
        rw [norm_pow, pow_succ']
      _ = ‖q‖ * ∑' n : Nat, ‖q‖ ^ n := tsum_mul_left
      _ = ‖q‖ * (1 - ‖q‖)⁻¹ := by
        rw [tsum_geometric_of_lt_one hr0 hrlt]
  have hprod := InfiniteProductBound.norm_tprod_one_add_sub_one_le_exp_tsum
    (fun n : Nat ↦ q ^ (n + 1)) hs
  rw [← plusProduct, hsum] at hprod
  let a : ℝ := ‖q‖ * (1 - ‖q‖)⁻¹
  have hden : 0 < 1 - ‖q‖ := by linarith
  have hinv : (1 - ‖q‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hden (by norm_num : (0 : ℝ) < 2)]
    linarith
  have ha0 : 0 ≤ a := mul_nonneg hr0 (inv_nonneg.mpr hden.le)
  have hale : a ≤ 2 * ‖q‖ := by
    simpa [a, mul_comm] using mul_le_mul_of_nonneg_left hinv hr0
  have ha1 : |a| ≤ 1 := by
    rw [abs_of_nonneg ha0]
    linarith
  have hexp0 : 0 ≤ Real.exp a - 1 :=
    sub_nonneg.mpr (Real.one_le_exp ha0)
  have hexp : Real.exp a - 1 ≤ 2 * a := by
    have h := Real.abs_exp_sub_one_le ha1
    simpa [abs_of_nonneg hexp0, abs_of_nonneg ha0] using h
  calc
    ‖plusProduct q - 1‖ ≤ Real.exp a - 1 := hprod
    _ ≤ 2 * a := hexp
    _ ≤ 4 * ‖q‖ := by linarith

def cmNome : ℝ := Real.exp (-Real.pi * Real.sqrt 163)
def cmHalfNome : ℝ := Real.exp (-Real.pi * Real.sqrt 163 / 2)

theorem cmNome_pos : 0 < cmNome := Real.exp_pos _
theorem cmHalfNome_pos : 0 < cmHalfNome := Real.exp_pos _

theorem cmHalfNome_sq : cmHalfNome ^ 2 = cmNome := by
  rw [cmHalfNome, cmNome, ← Real.exp_nat_mul]
  congr 1
  ring_nf

theorem halfQ_tau163 :
    halfQ tau163 = Complex.I * (cmHalfNome : ℝ) := by
  unfold halfQ cmHalfNome Periodic.qParam
  norm_num
  have hexponent :
      2 * (Real.pi : ℂ) * Complex.I *
          ((1 + Complex.I * Real.sqrt 163) / 2) / 2 =
        ((-Real.pi * Real.sqrt 163 / 2 : ℝ) : ℂ) +
          Real.pi / 2 * Complex.I := by
    calc
      2 * (Real.pi : ℂ) * Complex.I *
          ((1 + Complex.I * Real.sqrt 163) / 2) / 2 =
          Real.pi / 2 * Complex.I +
            Real.pi / 2 * (Complex.I * Complex.I) * Real.sqrt 163 := by ring_nf
      _ = ((-Real.pi * Real.sqrt 163 / 2 : ℝ) : ℂ) +
          Real.pi / 2 * Complex.I := by
        rw [Complex.I_mul_I]
        push_cast
        ring_nf
  rw [hexponent, Complex.exp_add, ← Complex.ofReal_exp,
    Complex.exp_pi_div_two_mul_I]
  push_cast
  ring_nf

theorem qParam_tau163_eq_neg_cmNome :
    Periodic.qParam (1 : ℝ) (tau163 : ℂ) = -(cmNome : ℝ) := by
  simpa [cmNome] using qParam_tau163

theorem cmHalfNome_lt_two_pow_neg_eighteen :
    cmHalfNome < ((2 : ℝ) ^ 18)⁻¹ := by
  have hs : (12 : ℝ) < Real.sqrt 163 := by
    nlinarith [Real.sqrt_nonneg (163 : ℝ), sqrt163_sq]
  have hexp : (-Real.pi * Real.sqrt 163 / 2 : ℝ) < -18 := by
    nlinarith [Real.pi_gt_three]
  have hmono := Real.exp_lt_exp.mpr hexp
  have heighteen : (2 : ℝ) ^ 18 < Real.exp 18 := by
    rw [show Real.exp 18 = Real.exp 1 ^ 18 by
      rw [← Real.exp_nat_mul]
      norm_num]
    exact pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num)
      (by norm_num : (18 : Nat) ≠ 0)
  calc
    cmHalfNome = Real.exp (-Real.pi * Real.sqrt 163 / 2) := rfl
    _ < Real.exp (-18) := hmono
    _ = (Real.exp 18)⁻¹ := Real.exp_neg 18
    _ < ((2 : ℝ) ^ 18)⁻¹ :=
      (inv_lt_inv₀ (Real.exp_pos 18) (pow_pos (by norm_num) 18)).2 heighteen

theorem cmNome_lt_two_pow_neg_thirty_six :
    cmNome < ((2 : ℝ) ^ 36)⁻¹ := by
  have hsq := pow_lt_pow_left₀ cmHalfNome_lt_two_pow_neg_eighteen
    cmHalfNome_pos.le (by norm_num : (2 : Nat) ≠ 0)
  calc
    cmNome = cmHalfNome ^ 2 := cmHalfNome_sq.symm
    _ < (((2 : ℝ) ^ 18)⁻¹) ^ 2 := hsq
    _ = ((2 : ℝ) ^ 36)⁻¹ := by norm_num [← inv_pow]

end CM163Certificate
