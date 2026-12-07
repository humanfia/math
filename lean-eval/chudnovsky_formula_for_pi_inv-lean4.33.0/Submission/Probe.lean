import Submission.SingularModulus41
import Mathlib
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Submission.Helpers

open Polynomial
open Complex UpperHalfPlane
open scoped Real

noncomputable def polynomialOfCoeffArrayComputable (a : Array Int) : Int[X] :=
  (Array.range a.size).foldl (fun p i => p + monomial i a[i]!) 0

noncomputable def phi41QuotientComputable : Int[X] :=
  polynomialOfCoeffArrayComputable phi41DiagonalQuotientCoeffs

noncomputable def phi41QuotientShiftComputable : Int[X] :=
  phi41QuotientComputable.comp (C (-(10 ^ 17 : Int)) - X)

def phi41QuotientShiftCoeff (bound : Int) (k : Nat) : Int :=
  ∑ i ∈ Finset.range (81 - k),
    phi41DiagonalQuotientCoeffs[i + k]! *
      (Nat.choose (i + k) k : Int) * (-bound) ^ i * (-1) ^ k

def phi41QuotientShiftCoeffFull (bound : Int) (k : Nat) : Int :=
  (∑ i ∈ Finset.range 81,
    phi41DiagonalQuotientCoeffs[i]! *
      (Nat.choose i k : Int) * (-bound) ^ (i - k)) * (-1) ^ k

#eval (Array.range 81).filter fun k => !(phi41QuotientShiftCoeff (10 ^ 17) k < 0)
#eval (Array.range 81).filter fun k => !(0 < phi41QuotientShiftCoeff (10 ^ 17) k)
#eval (Array.range 81).filter fun k =>
  !(phi41QuotientShiftCoeffFull (10 ^ 17) k < 0)

set_option maxRecDepth 10000 in
lemma coeff_comp_neg_X (p : Int[X]) (n : Nat) :
    (p.comp (-X)).coeff n = p.coeff n * (-1) ^ n := by
  have hpow (a : Nat) :
      (-X : Int[X]) ^ a = (-1 : Int[X]) ^ a * X ^ a := by
    rw [neg_pow]
  have hcoeff (a : Nat) :
      (((-1 : Int[X]) ^ a * X ^ a).coeff n) =
        if a = n then (-1 : Int) ^ n else 0 := by
    have hconst : (-1 : Int[X]) ^ a = C ((-1 : Int) ^ a) := by
      rw [show (-1 : Int[X]) = C (-1) by simp, map_pow]
    rw [hconst, coeff_C_mul_X_pow]
    by_cases h : n = a
    · subst a
      rfl
    · have h' : a ≠ n := fun ha => h ha.symm
      simp [h, h']
  rw [comp_eq_sum_left]
  simp_rw [hpow]
  rw [coeff_sum, sum_def]
  simp_rw [coeff_C_mul]
  have hsum :
      (∑ b ∈ p.support,
          p.coeff b * (((-1 : Int[X]) ^ b * X ^ b).coeff n)) =
        ∑ b ∈ p.support,
          p.coeff b * (if b = n then (-1 : Int) ^ n else 0) := by
    apply Finset.sum_congr rfl
    intro b hb
    rw [hcoeff b]
  rw [hsum]
  by_cases hn : n ∈ p.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b hb hbn
      simp [hbn]
    · intro hn'
      exact (hn' hn).elim
  · have hncoeff : p.coeff n = 0 := by
      simpa [mem_support_iff] using hn
    rw [hncoeff]
    simp only [zero_mul]
    apply Finset.sum_eq_zero
    intro b hb
    have hbn : b ≠ n := by
      intro h
      subst b
      exact hn hb
    simp [hbn]

noncomputable def phi41QuotientShift : Int[X] :=
  (phi41DiagonalQuotient.taylor (-(10 ^ 17 : Int))).comp (-X)

set_option maxRecDepth 10000 in
lemma coeff_phi41QuotientShift (k : Nat) :
    phi41QuotientShift.coeff k =
      phi41QuotientShiftCoeffFull (10 ^ 17) k := by
  rw [phi41QuotientShift, coeff_comp_neg_X, taylor_coeff]
  simp [phi41DiagonalQuotient, polynomialOfCoeffArray,
    phi41QuotientShiftCoeffFull, hasseDeriv_monomial,
    Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  have hsize : phi41DiagonalQuotientCoeffs.size = 81 := by rfl
  rw [hsize]
  apply Finset.sum_congr rfl
  intro i hi
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 1000 in
theorem phi41QuotientShiftCoeffFull_neg :
    ∀ k : Fin 81, phi41QuotientShiftCoeffFull (10 ^ 17) k < 0 := by
  intro k
  fin_cases k <;> decide

lemma phi41QuotientShift_natDegree_le :
    phi41QuotientShift.natDegree ≤ 80 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_phi41QuotientShift, phi41QuotientShiftCoeffFull]
  have hn81 : 81 ≤ n := by omega
  have hsum :
      (∑ i ∈ Finset.range 81,
        phi41DiagonalQuotientCoeffs[i]! *
          (Nat.choose i n : Int) * (-(10 ^ 17 : Int)) ^ (i - n)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    norm_num
  rw [hsum]
  norm_num

lemma eval₂_phi41QuotientShift_real_neg (y : Real) (hy : 0 ≤ y) :
    Polynomial.eval₂ (Int.castRingHom Real) y phi41QuotientShift < 0 := by
  rw [Polynomial.eval₂_eq_sum_range' (Int.castRingHom Real)
    (lt_of_le_of_lt phi41QuotientShift_natDegree_le (by norm_num : 80 < 81))]
  let term : Nat → Real := fun k =>
    (phi41QuotientShift.coeff k : Real) * y ^ k
  change (∑ k ∈ Finset.range 81, term k) < 0
  have hterm (k : Nat) (hk : k < 81) : term k ≤ 0 := by
    have hc := phi41QuotientShiftCoeffFull_neg ⟨k, hk⟩
    simp only [term, coeff_phi41QuotientShift]
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc.le) (pow_nonneg hy k)
  have hzero : term 0 < 0 := by
    have hc := phi41QuotientShiftCoeffFull_neg ⟨0, by norm_num⟩
    simp only [term, coeff_phi41QuotientShift, pow_zero, mul_one]
    exact_mod_cast hc
  have hmem : 0 ∈ Finset.range 81 := by simp
  rw [← Finset.sum_erase_add _ _ hmem]
  have hrest : ∑ k ∈ (Finset.range 81).erase 0, term k ≤ 0 := by
    apply Finset.sum_nonpos
    intro k hk
    exact hterm k (Finset.mem_range.mp (Finset.mem_of_mem_erase hk))
  linarith

lemma eval₂_phi41QuotientShift (y : Real) :
    Polynomial.eval₂ (Int.castRingHom Real) y phi41QuotientShift =
      Polynomial.eval₂ (Int.castRingHom Real) (-(10 ^ 17 : Real) - y)
        phi41DiagonalQuotient := by
  simp [phi41QuotientShift, Polynomial.taylor_apply, Polynomial.eval₂_comp]
  ring_nf

noncomputable def chudnovskyQRadius : Real :=
  Real.exp (-Real.pi * Real.sqrt 163)

lemma chudnovsky_sqrt_163_gt : (12.76 : Real) < Real.sqrt 163 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : Real) ≤ 163),
    Real.sqrt_nonneg (163 : Real)]

lemma chudnovsky_pi_sqrt_163_gt_40 :
    (40 : Real) < Real.pi * Real.sqrt 163 := by
  calc
    (40 : Real) < 3.1415 * 12.76 := by norm_num
    _ < Real.pi * Real.sqrt 163 := by
      exact mul_lt_mul Real.pi_gt_d4 chudnovsky_sqrt_163_gt.le
        (by norm_num) (by positivity)

lemma chudnovsky_exp_pi_sqrt_163_gt :
    (2 * 10 ^ 17 : Real) < Real.exp (Real.pi * Real.sqrt 163) := by
  calc
    (2 * 10 ^ 17 : Real) < (2.7182818283 : Real) ^ 40 := by norm_num
    _ < Real.exp 1 ^ 40 := by
      gcongr
      exact Real.exp_one_gt_d9
    _ = Real.exp 40 := by
      rw [← Real.exp_nat_mul]
      norm_num
    _ < Real.exp (Real.pi * Real.sqrt 163) :=
      Real.exp_lt_exp.mpr chudnovsky_pi_sqrt_163_gt_40

lemma chudnovskyQRadius_pos : 0 < chudnovskyQRadius := by
  exact Real.exp_pos _

lemma chudnovskyQRadius_lt :
    chudnovskyQRadius < (2 * 10 ^ 17 : Real)⁻¹ := by
  rw [chudnovskyQRadius,
    show -Real.pi * Real.sqrt 163 = -(Real.pi * Real.sqrt 163) by ring,
    Real.exp_neg]
  exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).2
    chudnovsky_exp_pi_sqrt_163_gt

lemma qParam_chudnovskyTau :
    Function.Periodic.qParam 1 (chudnovskyTau : Complex) =
      -(chudnovskyQRadius : Complex) := by
  rw [Function.Periodic.qParam]
  change Complex.exp
      (2 * (Real.pi : Complex) * Complex.I *
        ((1 + Complex.I * Real.sqrt 163) / 2) / 1) = _
  rw [show
      2 * (Real.pi : Complex) * Complex.I *
          ((1 + Complex.I * Real.sqrt 163) / 2) / 1 =
        (-(Real.pi * Real.sqrt 163) : Real) + Real.pi * Complex.I by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring]
  rw [Complex.exp_add, Complex.exp_pi_mul_I]
  simp [chudnovskyQRadius]

lemma hasSum_chudnovskyE4_tail :
    HasSum (fun n : Nat =>
      (240 * (ArithmeticFunction.sigma 3 (n + 2) : Int) : Complex) *
        (-(chudnovskyQRadius : Complex)) ^ (n + 2))
      (ModularForm.E₄ chudnovskyTau -
        (1 - 240 * chudnovskyQRadius : Real)) := by
  have hsum := UpperHalfPlane.hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄
      one_mem_strictPeriods_SL)
    (ModularFormClass.holo ModularForm.E₄)
    (ModularFormClass.bdd_at_infty ModularForm.E₄)
    chudnovskyTau
  rw [qExpansion_E4_eq_e4Formal, qParam_chudnovskyTau] at hsum
  have htail := (hasSum_nat_add_iff' 2).2 hsum
  have hprefix :
      (∑ i ∈ Finset.range 2,
        PowerSeries.coeff i e4Formal •
          (-(chudnovskyQRadius : Complex)) ^ i) =
        ((1 - 240 * chudnovskyQRadius : Real) : Complex) := by
    norm_num [e4Formal, smul_eq_mul, Finset.sum_range_succ]
    ring
  rw [hprefix] at htail
  simpa [e4Formal, smul_eq_mul] using htail

lemma hasSum_chudnovskyE6_tail :
    HasSum (fun n : Nat =>
      (-504 * (ArithmeticFunction.sigma 5 (n + 2) : Int) : Complex) *
        (-(chudnovskyQRadius : Complex)) ^ (n + 2))
      (ModularForm.E₆ chudnovskyTau -
        (1 + 504 * chudnovskyQRadius : Real)) := by
  have hsum := UpperHalfPlane.hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₆
      one_mem_strictPeriods_SL)
    (ModularFormClass.holo ModularForm.E₆)
    (ModularFormClass.bdd_at_infty ModularForm.E₆)
    chudnovskyTau
  rw [qExpansion_E6_eq_e6Formal, qParam_chudnovskyTau] at hsum
  have htail := (hasSum_nat_add_iff' 2).2 hsum
  have hprefix :
      (∑ i ∈ Finset.range 2,
        PowerSeries.coeff i e6Formal •
          (-(chudnovskyQRadius : Complex)) ^ i) =
        ((1 + 504 * chudnovskyQRadius : Real) : Complex) := by
    norm_num [e6Formal, smul_eq_mul, Finset.sum_range_succ]
  rw [hprefix] at htail
  simpa [e6Formal, smul_eq_mul] using htail

lemma norm_chudnovskyE4_tail_term_le (n : Nat) :
    ‖(240 * (ArithmeticFunction.sigma 3 (n + 2) : Int) : Complex) *
        (-(chudnovskyQRadius : Complex)) ^ (n + 2)‖ ≤
      240 * (16 * chudnovskyQRadius) ^ (n + 2) := by
  have hsigma := ArithmeticFunction.sigma_le_pow_succ 3 (n + 2)
  have hnat : n + 2 ≤ 2 ^ (n + 2) :=
    Nat.le_of_lt (n + 2).lt_two_pow_self
  have hpow : (n + 2) ^ 4 ≤ (2 ^ (n + 2)) ^ 4 :=
    Nat.pow_le_pow_left hnat 4
  have hbound : ArithmeticFunction.sigma 3 (n + 2) ≤ 16 ^ (n + 2) := by
    refine hsigma.trans ?_
    calc
      (n + 2) ^ 4 ≤ (2 ^ (n + 2)) ^ 4 := hpow
      _ = 16 ^ (n + 2) := by
        rw [← pow_mul]
        calc
          2 ^ ((n + 2) * 4) = 2 ^ (4 * (n + 2)) := by
            congr 1
            omega
          _ = (2 ^ 4) ^ (n + 2) := by rw [pow_mul]
          _ = 16 ^ (n + 2) := by norm_num
  simp only [norm_mul, norm_pow, norm_neg, Complex.norm_intCast]
  rw [Complex.norm_real, Real.norm_of_nonneg chudnovskyQRadius_pos.le]
  norm_num
  have hboundR :
      (ArithmeticFunction.sigma 3 (n + 2) : Real) ≤
        (16 : Real) ^ (n + 2) := by
    exact_mod_cast hbound
  calc
    240 * (ArithmeticFunction.sigma 3 (n + 2) : Real) *
        chudnovskyQRadius ^ (n + 2) ≤
      (240 * (16 : Real) ^ (n + 2)) *
        chudnovskyQRadius ^ (n + 2) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hboundR (by norm_num))
            (pow_nonneg chudnovskyQRadius_pos.le _)
    _ = 240 * (16 * chudnovskyQRadius) ^ (n + 2) := by
      rw [mul_pow]
      ring

lemma norm_chudnovskyE6_tail_term_le (n : Nat) :
    ‖(-504 * (ArithmeticFunction.sigma 5 (n + 2) : Int) : Complex) *
        (-(chudnovskyQRadius : Complex)) ^ (n + 2)‖ ≤
      504 * (64 * chudnovskyQRadius) ^ (n + 2) := by
  have hsigma := ArithmeticFunction.sigma_le_pow_succ 5 (n + 2)
  have hnat : n + 2 ≤ 2 ^ (n + 2) :=
    Nat.le_of_lt (n + 2).lt_two_pow_self
  have hpow : (n + 2) ^ 6 ≤ (2 ^ (n + 2)) ^ 6 :=
    Nat.pow_le_pow_left hnat 6
  have hbound : ArithmeticFunction.sigma 5 (n + 2) ≤ 64 ^ (n + 2) := by
    refine hsigma.trans ?_
    calc
      (n + 2) ^ 6 ≤ (2 ^ (n + 2)) ^ 6 := hpow
      _ = 64 ^ (n + 2) := by
        rw [← pow_mul]
        calc
          2 ^ ((n + 2) * 6) = 2 ^ (6 * (n + 2)) := by
            congr 1
            omega
          _ = (2 ^ 6) ^ (n + 2) := by rw [pow_mul]
          _ = 64 ^ (n + 2) := by norm_num
  simp only [norm_mul, norm_pow, norm_neg, Complex.norm_intCast]
  rw [Complex.norm_real, Real.norm_of_nonneg chudnovskyQRadius_pos.le]
  norm_num
  have hboundR :
      (ArithmeticFunction.sigma 5 (n + 2) : Real) ≤
        (64 : Real) ^ (n + 2) := by
    exact_mod_cast hbound
  calc
    504 * (ArithmeticFunction.sigma 5 (n + 2) : Real) *
        chudnovskyQRadius ^ (n + 2) ≤
      (504 * (64 : Real) ^ (n + 2)) *
        chudnovskyQRadius ^ (n + 2) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hboundR (by norm_num))
            (pow_nonneg chudnovskyQRadius_pos.le _)
    _ = 504 * (64 * chudnovskyQRadius) ^ (n + 2) := by
      rw [mul_pow]
      ring

lemma hasSum_chudnovskyE4_tail_majorant :
    HasSum (fun n : Nat => 240 * (16 * chudnovskyQRadius) ^ (n + 2))
      (240 * (16 * chudnovskyQRadius) ^ 2 *
        (1 - 16 * chudnovskyQRadius)⁻¹) := by
  have hr : 16 * chudnovskyQRadius < 1 := by
    nlinarith [chudnovskyQRadius_lt]
  have h := (hasSum_geometric_of_lt_one
    (show (0 : Real) ≤ 16 * chudnovskyQRadius by
      exact mul_nonneg (by norm_num) chudnovskyQRadius_pos.le) hr).mul_left
    (240 * (16 * chudnovskyQRadius) ^ 2)
  simpa [pow_add, mul_assoc, mul_left_comm, mul_comm] using h

lemma hasSum_chudnovskyE6_tail_majorant :
    HasSum (fun n : Nat => 504 * (64 * chudnovskyQRadius) ^ (n + 2))
      (504 * (64 * chudnovskyQRadius) ^ 2 *
        (1 - 64 * chudnovskyQRadius)⁻¹) := by
  have hr : 64 * chudnovskyQRadius < 1 := by
    nlinarith [chudnovskyQRadius_lt]
  have h := (hasSum_geometric_of_lt_one
    (show (0 : Real) ≤ 64 * chudnovskyQRadius by
      exact mul_nonneg (by norm_num) chudnovskyQRadius_pos.le) hr).mul_left
    (504 * (64 * chudnovskyQRadius) ^ 2)
  simpa [pow_add, mul_assoc, mul_left_comm, mul_comm] using h

lemma norm_chudnovskyE4_tail_le :
    ‖ModularForm.E₄ chudnovskyTau -
        (1 - 240 * chudnovskyQRadius : Real)‖ ≤ chudnovskyQRadius := by
  let term : Nat → Complex := fun n =>
    (240 * (ArithmeticFunction.sigma 3 (n + 2) : Int) : Complex) *
      (-(chudnovskyQRadius : Complex)) ^ (n + 2)
  let majorant : Nat → Real := fun n =>
    240 * (16 * chudnovskyQRadius) ^ (n + 2)
  have hmajorant : Summable majorant :=
    hasSum_chudnovskyE4_tail_majorant.summable
  have hnorm : Summable fun n => ‖term n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => by
      exact norm_chudnovskyE4_tail_term_le n) hmajorant
  calc
    ‖ModularForm.E₄ chudnovskyTau -
        (1 - 240 * chudnovskyQRadius : Real)‖ = ‖∑' n, term n‖ := by
      rw [hasSum_chudnovskyE4_tail.tsum_eq]
    _ ≤ ∑' n, ‖term n‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n, majorant n := hnorm.tsum_le_tsum
      (fun n => norm_chudnovskyE4_tail_term_le n) hmajorant
    _ = 240 * (16 * chudnovskyQRadius) ^ 2 *
        (1 - 16 * chudnovskyQRadius)⁻¹ :=
      hasSum_chudnovskyE4_tail_majorant.tsum_eq
    _ ≤ chudnovskyQRadius := by
      have hratio : 16 * chudnovskyQRadius < 1 := by
        nlinarith [chudnovskyQRadius_lt]
      rw [mul_inv_le_iff₀ (sub_pos.mpr hratio)]
      have hsmall : 61456 * chudnovskyQRadius ≤ 1 := by
        nlinarith [chudnovskyQRadius_lt]
      have hmul := mul_le_mul_of_nonneg_left hsmall chudnovskyQRadius_pos.le
      nlinarith

lemma norm_chudnovskyE6_tail_le :
    ‖ModularForm.E₆ chudnovskyTau -
        (1 + 504 * chudnovskyQRadius : Real)‖ ≤ chudnovskyQRadius := by
  let term : Nat → Complex := fun n =>
    (-504 * (ArithmeticFunction.sigma 5 (n + 2) : Int) : Complex) *
      (-(chudnovskyQRadius : Complex)) ^ (n + 2)
  let majorant : Nat → Real := fun n =>
    504 * (64 * chudnovskyQRadius) ^ (n + 2)
  have hmajorant : Summable majorant :=
    hasSum_chudnovskyE6_tail_majorant.summable
  have hnorm : Summable fun n => ‖term n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => by
      exact norm_chudnovskyE6_tail_term_le n) hmajorant
  calc
    ‖ModularForm.E₆ chudnovskyTau -
        (1 + 504 * chudnovskyQRadius : Real)‖ = ‖∑' n, term n‖ := by
      rw [hasSum_chudnovskyE6_tail.tsum_eq]
    _ ≤ ∑' n, ‖term n‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n, majorant n := hnorm.tsum_le_tsum
      (fun n => norm_chudnovskyE6_tail_term_le n) hmajorant
    _ = 504 * (64 * chudnovskyQRadius) ^ 2 *
        (1 - 64 * chudnovskyQRadius)⁻¹ :=
      hasSum_chudnovskyE6_tail_majorant.tsum_eq
    _ ≤ chudnovskyQRadius := by
      have hratio : 64 * chudnovskyQRadius < 1 := by
        nlinarith [chudnovskyQRadius_lt]
      rw [mul_inv_le_iff₀ (sub_pos.mpr hratio)]
      have hsmall : 2064448 * chudnovskyQRadius ≤ 1 := by
        nlinarith [chudnovskyQRadius_lt]
      have hmul := mul_le_mul_of_nonneg_left hsmall chudnovskyQRadius_pos.le
      nlinarith

lemma im_neg_chudnovskyQRadius_pow (n : Nat) :
    ((-(chudnovskyQRadius : Complex)) ^ n).im = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Complex.mul_im]
      simp [ih]

lemma chudnovskyE4_im_zero : (ModularForm.E₄ chudnovskyTau).im = 0 := by
  have him := hasSum_chudnovskyE4_tail.map Complex.imCLM
    Complex.imCLM.continuous
  have him' :
      HasSum (fun _ : Nat => (0 : Real))
        (Complex.imCLM
          (ModularForm.E₄ chudnovskyTau -
            (1 - 240 * chudnovskyQRadius : Real))) := by
    simpa [Function.comp_def, im_neg_chudnovskyQRadius_pow] using him
  have hzero : HasSum (fun _ : Nat => (0 : Real)) 0 := hasSum_zero
  have heq := him'.unique hzero
  simpa using heq

lemma chudnovskyE6_im_zero : (ModularForm.E₆ chudnovskyTau).im = 0 := by
  have him := hasSum_chudnovskyE6_tail.map Complex.imCLM
    Complex.imCLM.continuous
  have him' :
      HasSum (fun _ : Nat => (0 : Real))
        (Complex.imCLM
          (ModularForm.E₆ chudnovskyTau -
            (1 + 504 * chudnovskyQRadius : Real))) := by
    simpa [Function.comp_def, im_neg_chudnovskyQRadius_pow] using him
  have hzero : HasSum (fun _ : Nat => (0 : Real)) 0 := hasSum_zero
  have heq := him'.unique hzero
  simpa using heq

lemma chudnovskyE4_re_bounds :
    1 - 241 * chudnovskyQRadius ≤ (ModularForm.E₄ chudnovskyTau).re ∧
      (ModularForm.E₄ chudnovskyTau).re ≤ 1 - 239 * chudnovskyQRadius := by
  have hre := Complex.abs_re_le_norm
    (ModularForm.E₄ chudnovskyTau -
      (1 - 240 * chudnovskyQRadius : Real))
  have hdiff :
      |(ModularForm.E₄ chudnovskyTau).re -
          (1 - 240 * chudnovskyQRadius)| ≤ chudnovskyQRadius := by
    exact hre.trans norm_chudnovskyE4_tail_le
  rw [abs_le] at hdiff
  constructor <;> linarith

lemma chudnovskyE6_re_bounds :
    1 + 503 * chudnovskyQRadius ≤ (ModularForm.E₆ chudnovskyTau).re ∧
      (ModularForm.E₆ chudnovskyTau).re ≤ 1 + 505 * chudnovskyQRadius := by
  have hre := Complex.abs_re_le_norm
    (ModularForm.E₆ chudnovskyTau -
      (1 + 504 * chudnovskyQRadius : Real))
  have hdiff :
      |(ModularForm.E₆ chudnovskyTau).re -
          (1 + 504 * chudnovskyQRadius)| ≤ chudnovskyQRadius := by
    exact hre.trans norm_chudnovskyE6_tail_le
  rw [abs_le] at hdiff
  constructor <;> linarith

lemma chudnovskyE4_eq_real :
    ModularForm.E₄ chudnovskyTau =
      ((ModularForm.E₄ chudnovskyTau).re : Complex) := by
  apply Complex.ext
  · simp
  · simpa using chudnovskyE4_im_zero

lemma chudnovskyE6_eq_real :
    ModularForm.E₆ chudnovskyTau =
      ((ModularForm.E₆ chudnovskyTau).re : Complex) := by
  apply Complex.ext
  · simp
  · simpa using chudnovskyE6_im_zero

lemma chudnovskyJLevelOne_real_lt :
    ∃ x : Real,
      chudnovskyJLevelOne chudnovskyTau = (x : Complex) ∧
        x < -(10 ^ 17 : Real) := by
  let a : Real := (ModularForm.E₄ chudnovskyTau).re
  let b : Real := (ModularForm.E₆ chudnovskyTau).re
  let d : Real := b ^ 2 - a ^ 3
  let x : Real := a ^ 3 / ((a ^ 3 - b ^ 2) / 1728)
  have haBounds : 1 - 241 * chudnovskyQRadius ≤ a ∧
      a ≤ 1 - 239 * chudnovskyQRadius := by
    simpa [a] using chudnovskyE4_re_bounds
  have hbBounds : 1 + 503 * chudnovskyQRadius ≤ b ∧
      b ≤ 1 + 505 * chudnovskyQRadius := by
    simpa [b] using chudnovskyE6_re_bounds
  have haLower : (99 / 100 : Real) < a := by
    nlinarith [chudnovskyQRadius_lt]
  have haPos : 0 < a := lt_trans (by norm_num) haLower
  have haUpper : a < 1 := by
    nlinarith [haBounds.2, chudnovskyQRadius_pos]
  have hbLower : 1 < b := by
    nlinarith [hbBounds.1, chudnovskyQRadius_pos]
  have hbPos : 0 < b := lt_trans (by norm_num) hbLower
  have hbUpper : b < 2 := by
    nlinarith [hbBounds.2, chudnovskyQRadius_lt]
  have ha3lt : a ^ 3 < 1 := by
    have hfactor : 0 < (1 - a) * (1 + a + a ^ 2) := by
      exact mul_pos (sub_pos.mpr haUpper) (by nlinarith [sq_nonneg a])
    nlinarith
  have hb2gt : 1 < b ^ 2 := by
    have hfactor : 0 < (b - 1) * (b + 1) := by positivity
    nlinarith
  have hdpos : 0 < d := by
    dsimp [d]
    nlinarith
  have hbDiffUpper : b - 1 ≤ 505 * chudnovskyQRadius := by
    linarith [hbBounds.2]
  have hbPlusUpper : b + 1 ≤ 3 := by linarith
  have hbprod :
      (b - 1) * (b + 1) ≤ (505 * chudnovskyQRadius) * 3 := by
    exact mul_le_mul hbDiffUpper hbPlusUpper (by positivity) (by linarith)
  have haDiffUpper : 1 - a ≤ 241 * chudnovskyQRadius := by
    linarith [haBounds.1]
  have haSqUpper : a ^ 2 ≤ 1 := by
    have hmul : 0 ≤ a * (1 - a) :=
      mul_nonneg haPos.le (sub_nonneg.mpr haUpper.le)
    nlinarith
  have haFactorUpper : 1 + a + a ^ 2 ≤ 3 := by linarith
  have haprod :
      (1 - a) * (1 + a + a ^ 2) ≤
        (241 * chudnovskyQRadius) * 3 := by
    exact mul_le_mul haDiffUpper haFactorUpper (by positivity)
      (mul_nonneg (by norm_num) chudnovskyQRadius_pos.le)
  have hdUpper : d ≤ 2238 * chudnovskyQRadius := by
    dsimp [d]
    nlinarith [hbprod, haprod]
  have ha3Lower : (9 / 10 : Real) < a ^ 3 := by
    calc
      (9 / 10 : Real) < (99 / 100 : Real) ^ 3 := by norm_num
      _ < a ^ 3 := by
        exact pow_lt_pow_left₀ haLower (by norm_num) (by norm_num)
  have hscaledD : (10 ^ 17 : Real) * d < 1119 := by
    nlinarith [hdUpper, chudnovskyQRadius_lt]
  have hnumerator : 1119 < 1728 * a ^ 3 := by
    nlinarith [ha3Lower]
  have hratio : (10 ^ 17 : Real) < 1728 * a ^ 3 / d := by
    apply (lt_div_iff₀ hdpos).2
    linarith
  have hxform : x = -(1728 * a ^ 3 / d) := by
    dsimp [x]
    rw [show (a ^ 3 - b ^ 2) / 1728 = -(d / 1728) by
      dsimp [d]
      ring]
    rw [div_neg]
    congr 1
    field_simp [hdpos.ne']
  refine ⟨x, ?_, ?_⟩
  · rw [chudnovskyJLevelOne_apply,
      chudnovskyE4_eq_real]
    change ((a : Complex) ^ 3 / ModularForm.discriminant chudnovskyTau) =
      (x : Complex)
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq,
      chudnovskyE4_eq_real, chudnovskyE6_eq_real]
    dsimp [x, a, b]
    norm_cast
  · rw [hxform]
    linarith

lemma eval₂_phi41DiagonalQuotient_real_neg {x : Real}
    (hx : x ≤ -(10 ^ 17 : Real)) :
    Polynomial.eval₂ (Int.castRingHom Real) x phi41DiagonalQuotient < 0 := by
  let y : Real := -(10 ^ 17 : Real) - x
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hneg := eval₂_phi41QuotientShift_real_neg y hy
  rw [eval₂_phi41QuotientShift] at hneg
  convert hneg using 1
  dsimp [y]
  ring

lemma eval₂_int_complex_of_real (p : Int[X]) (x : Real) :
    Polynomial.eval₂ (Int.castRingHom Complex) (x : Complex) p =
      Complex.ofReal (Polynomial.eval₂ (Int.castRingHom Real) x p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp_all
  | monomial n a => simp [Polynomial.eval₂_monomial]

lemma phi41DiagonalQuotient_at_CM_ne_zero :
    Polynomial.eval₂ (Int.castRingHom Complex)
      (chudnovskyJLevelOne chudnovskyTau) phi41DiagonalQuotient ≠ 0 := by
  obtain ⟨x, hxJ, hx⟩ := chudnovskyJLevelOne_real_lt
  rw [hxJ, eval₂_int_complex_of_real]
  have hneg := eval₂_phi41DiagonalQuotient_real_neg hx.le
  exact Complex.ofReal_ne_zero.mpr hneg.ne

theorem chudnovskyJLevelOne_tau :
    chudnovskyJLevelOne chudnovskyTau = -(640320 : Complex) ^ 3 := by
  have hfactor := phi41Factor_at_CM
  have hpow :
      (chudnovskyJLevelOne chudnovskyTau + (640320 : Complex) ^ 3) ^ 2 = 0 :=
    (mul_eq_zero.mp hfactor).resolve_right phi41DiagonalQuotient_at_CM_ne_zero
  have hbase :
      chudnovskyJLevelOne chudnovskyTau + (640320 : Complex) ^ 3 = 0 := by
    exact eq_zero_of_pow_eq_zero hpow
  exact eq_neg_of_add_eq_zero_left hbase

end Submission.Helpers
