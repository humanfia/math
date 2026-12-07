import Submission.HypergeometricValue
import Submission.Probe

namespace Submission.Helpers

open Complex Filter Function PowerSeries UpperHalfPlane
open scoped ENNReal MatrixGroups NNReal Real Topology

noncomputable def chudnovskyContinuationRadius : ℝ :=
  (10 ^ 17 : ℝ)⁻¹

lemma chudnovskyContinuationRadius_pos :
    0 < chudnovskyContinuationRadius := by
  norm_num [chudnovskyContinuationRadius]

lemma chudnovskyContinuationRadius_lt_one :
    chudnovskyContinuationRadius < 1 := by
  norm_num [chudnovskyContinuationRadius]

lemma sigma_three_succ_le_sixteen_pow (n : ℕ) :
    ArithmeticFunction.sigma 3 (n + 1) ≤ 16 ^ (n + 1) := by
  have hsigma := ArithmeticFunction.sigma_le_pow_succ 3 (n + 1)
  have hnat : n + 1 ≤ 2 ^ (n + 1) :=
    Nat.le_of_lt (n + 1).lt_two_pow_self
  have hpow : (n + 1) ^ 4 ≤ (2 ^ (n + 1)) ^ 4 :=
    Nat.pow_le_pow_left hnat 4
  exact hsigma.trans (hpow.trans_eq (by
    rw [← pow_mul]
    calc
      2 ^ ((n + 1) * 4) = 2 ^ (4 * (n + 1)) := by
        congr 1
        omega
      _ = (2 ^ 4) ^ (n + 1) := by rw [pow_mul]
      _ = 16 ^ (n + 1) := by norm_num))

lemma sigma_five_succ_le_sixtyfour_pow (n : ℕ) :
    ArithmeticFunction.sigma 5 (n + 1) ≤ 64 ^ (n + 1) := by
  have hsigma := ArithmeticFunction.sigma_le_pow_succ 5 (n + 1)
  have hnat : n + 1 ≤ 2 ^ (n + 1) :=
    Nat.le_of_lt (n + 1).lt_two_pow_self
  have hpow : (n + 1) ^ 6 ≤ (2 ^ (n + 1)) ^ 6 :=
    Nat.pow_le_pow_left hnat 6
  exact hsigma.trans (hpow.trans_eq (by
    rw [← pow_mul]
    calc
      2 ^ ((n + 1) * 6) = 2 ^ (6 * (n + 1)) := by
        congr 1
        omega
      _ = (2 ^ 6) ^ (n + 1) := by rw [pow_mul]
      _ = 64 ^ (n + 1) := by norm_num))

lemma hasSum_chudnovskyE4Cusp_tail {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ =>
      (240 * (ArithmeticFunction.sigma 3 (n + 1) : Int) : ℂ) * q ^ (n + 1))
      (chudnovskyE4Cusp q - 1) := by
  have hsum := UpperHalfPlane.hasSum_qExpansion_of_norm_lt one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄
      one_mem_strictPeriods_SL)
    (ModularFormClass.holo ModularForm.E₄)
    (ModularFormClass.bdd_at_infty ModularForm.E₄) hq
  rw [qExpansion_E4_eq_e4Formal] at hsum
  have htail := (hasSum_nat_add_iff' 1).2 hsum
  have hprefix :
      (∑ i ∈ Finset.range 1, coeff i e4Formal • q ^ i) = 1 := by
    simp [e4Formal]
  rw [hprefix] at htail
  simpa [chudnovskyE4Cusp, e4Formal, smul_eq_mul] using htail

lemma hasSum_chudnovskyE6Cusp_tail {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ =>
      (-504 * (ArithmeticFunction.sigma 5 (n + 1) : Int) : ℂ) * q ^ (n + 1))
      (chudnovskyE6Cusp q - 1) := by
  have hsum := UpperHalfPlane.hasSum_qExpansion_of_norm_lt one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₆
      one_mem_strictPeriods_SL)
    (ModularFormClass.holo ModularForm.E₆)
    (ModularFormClass.bdd_at_infty ModularForm.E₆) hq
  rw [qExpansion_E6_eq_e6Formal] at hsum
  have htail := (hasSum_nat_add_iff' 1).2 hsum
  have hprefix :
      (∑ i ∈ Finset.range 1, coeff i e6Formal • q ^ i) = 1 := by
    simp [e6Formal]
  rw [hprefix] at htail
  simpa [chudnovskyE6Cusp, e6Formal, smul_eq_mul] using htail

lemma norm_chudnovskyE4Cusp_tail_term_le {q : ℂ}
    (hq : ‖q‖ ≤ chudnovskyContinuationRadius) (n : ℕ) :
    ‖(240 * (ArithmeticFunction.sigma 3 (n + 1) : Int) : ℂ) * q ^ (n + 1)‖ ≤
      240 * (16 * chudnovskyContinuationRadius) ^ (n + 1) := by
  have hsigma :
      (ArithmeticFunction.sigma 3 (n + 1) : ℝ) ≤ (16 : ℝ) ^ (n + 1) := by
    exact_mod_cast sigma_three_succ_le_sixteen_pow n
  simp only [norm_mul, norm_pow, Complex.norm_intCast]
  norm_num
  calc
    240 * (ArithmeticFunction.sigma 3 (n + 1) : ℝ) * ‖q‖ ^ (n + 1) ≤
        240 * (16 : ℝ) ^ (n + 1) *
          chudnovskyContinuationRadius ^ (n + 1) := by
      gcongr
    _ = 240 * (16 * chudnovskyContinuationRadius) ^ (n + 1) := by
      rw [mul_pow]
      ring

lemma norm_chudnovskyE6Cusp_tail_term_le {q : ℂ}
    (hq : ‖q‖ ≤ chudnovskyContinuationRadius) (n : ℕ) :
    ‖(-504 * (ArithmeticFunction.sigma 5 (n + 1) : Int) : ℂ) * q ^ (n + 1)‖ ≤
      504 * (64 * chudnovskyContinuationRadius) ^ (n + 1) := by
  have hsigma :
      (ArithmeticFunction.sigma 5 (n + 1) : ℝ) ≤ (64 : ℝ) ^ (n + 1) := by
    exact_mod_cast sigma_five_succ_le_sixtyfour_pow n
  simp only [norm_mul, norm_pow, Complex.norm_intCast]
  norm_num
  calc
    504 * (ArithmeticFunction.sigma 5 (n + 1) : ℝ) * ‖q‖ ^ (n + 1) ≤
        504 * (64 : ℝ) ^ (n + 1) *
          chudnovskyContinuationRadius ^ (n + 1) := by
      gcongr
    _ = 504 * (64 * chudnovskyContinuationRadius) ^ (n + 1) := by
      rw [mul_pow]
      ring

lemma hasSum_chudnovskyE4Cusp_majorant :
    HasSum (fun n : ℕ =>
      240 * (16 * chudnovskyContinuationRadius) ^ (n + 1))
      (240 * (16 * chudnovskyContinuationRadius) *
        (1 - 16 * chudnovskyContinuationRadius)⁻¹) := by
  have hr : 16 * chudnovskyContinuationRadius < 1 := by
    norm_num [chudnovskyContinuationRadius]
  have h := (hasSum_geometric_of_lt_one
    (show (0 : ℝ) ≤ 16 * chudnovskyContinuationRadius by
      norm_num [chudnovskyContinuationRadius]) hr).mul_left
    (240 * (16 * chudnovskyContinuationRadius))
  simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h

lemma hasSum_chudnovskyE6Cusp_majorant :
    HasSum (fun n : ℕ =>
      504 * (64 * chudnovskyContinuationRadius) ^ (n + 1))
      (504 * (64 * chudnovskyContinuationRadius) *
        (1 - 64 * chudnovskyContinuationRadius)⁻¹) := by
  have hr : 64 * chudnovskyContinuationRadius < 1 := by
    norm_num [chudnovskyContinuationRadius]
  have h := (hasSum_geometric_of_lt_one
    (show (0 : ℝ) ≤ 64 * chudnovskyContinuationRadius by
      norm_num [chudnovskyContinuationRadius]) hr).mul_left
    (504 * (64 * chudnovskyContinuationRadius))
  simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h

lemma norm_chudnovskyE4Cusp_sub_one_le {q : ℂ}
    (hq : ‖q‖ ≤ chudnovskyContinuationRadius) :
    ‖chudnovskyE4Cusp q - 1‖ ≤ (1 / 1000 : ℝ) := by
  have hq1 : ‖q‖ < 1 := lt_of_le_of_lt hq chudnovskyContinuationRadius_lt_one
  let term : ℕ → ℂ := fun n =>
    (240 * (ArithmeticFunction.sigma 3 (n + 1) : Int) : ℂ) * q ^ (n + 1)
  let majorant : ℕ → ℝ := fun n =>
    240 * (16 * chudnovskyContinuationRadius) ^ (n + 1)
  have hmajorant : Summable majorant := hasSum_chudnovskyE4Cusp_majorant.summable
  have hnorm : Summable fun n => ‖term n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => by
      exact norm_chudnovskyE4Cusp_tail_term_le hq n) hmajorant
  calc
    ‖chudnovskyE4Cusp q - 1‖ = ‖∑' n, term n‖ := by
      rw [hasSum_chudnovskyE4Cusp_tail hq1 |>.tsum_eq]
    _ ≤ ∑' n, ‖term n‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n, majorant n := hnorm.tsum_le_tsum
      (fun n => norm_chudnovskyE4Cusp_tail_term_le hq n) hmajorant
    _ = 240 * (16 * chudnovskyContinuationRadius) *
        (1 - 16 * chudnovskyContinuationRadius)⁻¹ :=
      hasSum_chudnovskyE4Cusp_majorant.tsum_eq
    _ ≤ (1 / 1000 : ℝ) := by
      norm_num [chudnovskyContinuationRadius]

lemma norm_chudnovskyE6Cusp_sub_one_le {q : ℂ}
    (hq : ‖q‖ ≤ chudnovskyContinuationRadius) :
    ‖chudnovskyE6Cusp q - 1‖ ≤ (1 / 1000 : ℝ) := by
  have hq1 : ‖q‖ < 1 := lt_of_le_of_lt hq chudnovskyContinuationRadius_lt_one
  let term : ℕ → ℂ := fun n =>
    (-504 * (ArithmeticFunction.sigma 5 (n + 1) : Int) : ℂ) * q ^ (n + 1)
  let majorant : ℕ → ℝ := fun n =>
    504 * (64 * chudnovskyContinuationRadius) ^ (n + 1)
  have hmajorant : Summable majorant := hasSum_chudnovskyE6Cusp_majorant.summable
  have hnorm : Summable fun n => ‖term n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => by
      exact norm_chudnovskyE6Cusp_tail_term_le hq n) hmajorant
  calc
    ‖chudnovskyE6Cusp q - 1‖ = ‖∑' n, term n‖ := by
      rw [hasSum_chudnovskyE6Cusp_tail hq1 |>.tsum_eq]
    _ ≤ ∑' n, ‖term n‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n, majorant n := hnorm.tsum_le_tsum
      (fun n => norm_chudnovskyE6Cusp_tail_term_le hq n) hmajorant
    _ = 504 * (64 * chudnovskyContinuationRadius) *
        (1 - 64 * chudnovskyContinuationRadius)⁻¹ :=
      hasSum_chudnovskyE6Cusp_majorant.tsum_eq
    _ ≤ (1 / 1000 : ℝ) := by
      norm_num [chudnovskyContinuationRadius]

lemma norm_chudnovskyE4Cusp_bounds {q : ℂ}
    (hq : ‖q‖ ≤ chudnovskyContinuationRadius) :
    (999 / 1000 : ℝ) ≤ ‖chudnovskyE4Cusp q‖ ∧
      ‖chudnovskyE4Cusp q‖ ≤ (1001 / 1000 : ℝ) := by
  have htail := norm_chudnovskyE4Cusp_sub_one_le hq
  have hlower := norm_sub_norm_le (1 : ℂ) (chudnovskyE4Cusp q)
  rw [norm_one, norm_sub_rev] at hlower
  have hupper := norm_add_le (chudnovskyE4Cusp q - 1) (1 : ℂ)
  rw [sub_add_cancel, norm_one] at hupper
  constructor <;> linarith

lemma norm_chudnovskyE6Cusp_upper {q : ℂ}
    (hq : ‖q‖ ≤ chudnovskyContinuationRadius) :
    ‖chudnovskyE6Cusp q‖ ≤ (1001 / 1000 : ℝ) := by
  have htail := norm_chudnovskyE6Cusp_sub_one_le hq
  have hupper := norm_add_le (chudnovskyE6Cusp q - 1) (1 : ℂ)
  rw [sub_add_cancel, norm_one] at hupper
  linarith

lemma chudnovskyE4Cusp_ne_zero {q : ℂ}
    (hq : ‖q‖ ≤ chudnovskyContinuationRadius) :
    chudnovskyE4Cusp q ≠ 0 := by
  intro hzero
  have hlower := (norm_chudnovskyE4Cusp_bounds hq).1
  rw [hzero, norm_zero] at hlower
  norm_num at hlower

lemma chudnovskyDeltaCusp_relation (q : ℂ) :
    1728 * chudnovskyDeltaCusp q =
      chudnovskyE4Cusp q ^ 3 - chudnovskyE6Cusp q ^ 2 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · simp [chudnovskyDeltaCusp, chudnovskyE4Cusp, chudnovskyE6Cusp,
      UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero,
      hq, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    ring

lemma norm_chudnovskyE4Cusp_cube_sub_one_le {q : ℂ}
    (hq : ‖q‖ ≤ chudnovskyContinuationRadius) :
    ‖chudnovskyE4Cusp q ^ 3 - 1‖ ≤ (4 / 1000 : ℝ) := by
  let e := chudnovskyE4Cusp q
  have htail := norm_chudnovskyE4Cusp_sub_one_le hq
  have he := (norm_chudnovskyE4Cusp_bounds hq).2
  change ‖e - 1‖ ≤ (1 / 1000 : ℝ) at htail
  change ‖e‖ ≤ (1001 / 1000 : ℝ) at he
  have hfactor : e ^ 3 - 1 = (e - 1) * (e ^ 2 + e + 1) := by ring
  rw [hfactor, norm_mul]
  have hsum : ‖e ^ 2 + e + 1‖ ≤ (4 : ℝ) := by
    calc
      ‖e ^ 2 + e + 1‖ ≤ ‖e ^ 2‖ + ‖e‖ + ‖(1 : ℂ)‖ := by
        calc
          _ ≤ ‖e ^ 2 + e‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ _ := by gcongr; exact norm_add_le _ _
      _ = ‖e‖ ^ 2 + ‖e‖ + 1 := by rw [norm_pow, norm_one]
      _ ≤ 4 := by
        have hsq : ‖e‖ ^ 2 ≤ (1001 / 1000 : ℝ) ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr he)
            (add_nonneg (norm_nonneg e) (by norm_num : (0 : ℝ) ≤ 1001 / 1000))]
        nlinarith
  calc
    ‖e - 1‖ * ‖e ^ 2 + e + 1‖ ≤
        (1 / 1000 : ℝ) * ‖e ^ 2 + e + 1‖ :=
      mul_le_mul_of_nonneg_right htail (norm_nonneg _)
    _ ≤ (1 / 1000 : ℝ) * 4 :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 4 / 1000 := by ring

lemma norm_chudnovskyE6Cusp_sq_sub_one_le {q : ℂ}
    (hq : ‖q‖ ≤ chudnovskyContinuationRadius) :
    ‖chudnovskyE6Cusp q ^ 2 - 1‖ ≤ (3 / 1000 : ℝ) := by
  let e := chudnovskyE6Cusp q
  have htail := norm_chudnovskyE6Cusp_sub_one_le hq
  have he := norm_chudnovskyE6Cusp_upper hq
  change ‖e - 1‖ ≤ (1 / 1000 : ℝ) at htail
  change ‖e‖ ≤ (1001 / 1000 : ℝ) at he
  have hfactor : e ^ 2 - 1 = (e - 1) * (e + 1) := by ring
  rw [hfactor, norm_mul]
  have hsum : ‖e + 1‖ ≤ (3 : ℝ) := by
    calc
      ‖e + 1‖ ≤ ‖e‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 := by rw [norm_one]; linarith
  calc
    ‖e - 1‖ * ‖e + 1‖ ≤ (1 / 1000 : ℝ) * ‖e + 1‖ :=
      mul_le_mul_of_nonneg_right htail (norm_nonneg _)
    _ ≤ (1 / 1000 : ℝ) * 3 :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 3 / 1000 := by ring

lemma norm_chudnovskyDeltaCusp_le {q : ℂ}
    (hq : ‖q‖ ≤ chudnovskyContinuationRadius) :
    ‖chudnovskyDeltaCusp q‖ ≤ (1 / 100000 : ℝ) := by
  have hrelation := congrArg norm (chudnovskyDeltaCusp_relation q)
  have hdiff :
      ‖chudnovskyE4Cusp q ^ 3 - chudnovskyE6Cusp q ^ 2‖ ≤
        ‖chudnovskyE4Cusp q ^ 3 - 1‖ +
          ‖chudnovskyE6Cusp q ^ 2 - 1‖ := by
    rw [show chudnovskyE4Cusp q ^ 3 - chudnovskyE6Cusp q ^ 2 =
      (chudnovskyE4Cusp q ^ 3 - 1) -
        (chudnovskyE6Cusp q ^ 2 - 1) by ring]
    exact norm_sub_le _ _
  rw [norm_mul] at hrelation
  have hnorm1728 : ‖(1728 : ℂ)‖ = (1728 : ℝ) := by norm_num
  rw [hnorm1728] at hrelation
  nlinarith [norm_chudnovskyE4Cusp_cube_sub_one_le hq,
    norm_chudnovskyE6Cusp_sq_sub_one_le hq]

lemma norm_chudnovskyJInvCusp_lt {q : ℂ}
    (hq : ‖q‖ ≤ chudnovskyContinuationRadius) :
    ‖chudnovskyJInvCusp q‖ < (1 / 3456 : ℝ) := by
  have hdelta := norm_chudnovskyDeltaCusp_le hq
  have he4lower := (norm_chudnovskyE4Cusp_bounds hq).1
  rw [chudnovskyJInvCusp, norm_mul, norm_pow, norm_inv]
  have he4pos : 0 < ‖chudnovskyE4Cusp q‖ :=
    lt_of_lt_of_le (by norm_num) he4lower
  have hinv : ‖chudnovskyE4Cusp q‖⁻¹ < (2 : ℝ) := by
    apply (inv_lt_iff_one_lt_mul₀ he4pos).2
    nlinarith
  have hinvCube : ‖chudnovskyE4Cusp q‖⁻¹ ^ 3 < (8 : ℝ) := by
    calc
      ‖chudnovskyE4Cusp q‖⁻¹ ^ 3 < (2 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hinv (inv_nonneg.mpr (norm_nonneg _)) (by norm_num)
      _ = 8 := by norm_num
  calc
    ‖chudnovskyDeltaCusp q‖ * ‖chudnovskyE4Cusp q‖⁻¹ ^ 3 ≤
        (1 / 100000 : ℝ) * ‖chudnovskyE4Cusp q‖⁻¹ ^ 3 :=
      mul_le_mul_of_nonneg_right hdelta (pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _)
    _ < (1 / 100000 : ℝ) * 8 :=
      mul_lt_mul_of_pos_left hinvCube (by norm_num)
    _ < 1 / 3456 := by norm_num

noncomputable def chudnovskyContinuationDisk : Set ℂ :=
  Metric.ball 0 chudnovskyContinuationRadius

lemma differentiableOn_chudnovskyE4Cusp_continuationDisk :
    DifferentiableOn ℂ chudnovskyE4Cusp chudnovskyContinuationDisk := by
  intro q hq
  have hqnorm : ‖q‖ < chudnovskyContinuationRadius :=
    mem_ball_zero_iff.mp hq
  have hq1 : ‖q‖ < 1 := hqnorm.trans chudnovskyContinuationRadius_lt_one
  exact (ModularFormClass.differentiableAt_cuspFunction ModularForm.E₄
    one_pos one_mem_strictPeriods_SL hq1).differentiableWithinAt

lemma differentiableOn_chudnovskyDeltaCusp_continuationDisk :
    DifferentiableOn ℂ chudnovskyDeltaCusp chudnovskyContinuationDisk := by
  intro q hq
  have hqnorm : ‖q‖ < chudnovskyContinuationRadius :=
    mem_ball_zero_iff.mp hq
  have hq1 : ‖q‖ < 1 := hqnorm.trans chudnovskyContinuationRadius_lt_one
  exact (ModularFormClass.differentiableAt_cuspFunction
    (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
    one_pos one_mem_strictPeriods_SL hq1).differentiableWithinAt

lemma differentiableOn_chudnovskyJInvCusp_continuationDisk :
    DifferentiableOn ℂ chudnovskyJInvCusp chudnovskyContinuationDisk := by
  intro q hq
  have hqnorm : ‖q‖ < chudnovskyContinuationRadius :=
    mem_ball_zero_iff.mp hq
  have hqle : ‖q‖ ≤ chudnovskyContinuationRadius := hqnorm.le
  have he4 := differentiableOn_chudnovskyE4Cusp_continuationDisk q hq
  have hdelta := differentiableOn_chudnovskyDeltaCusp_continuationDisk q hq
  have he4ne := chudnovskyE4Cusp_ne_zero hqle
  exact (hdelta.mul ((he4.inv he4ne).pow 3))

lemma analyticOnNhd_chudnovskyE4Cusp_continuationDisk :
    AnalyticOnNhd ℂ chudnovskyE4Cusp chudnovskyContinuationDisk :=
  differentiableOn_chudnovskyE4Cusp_continuationDisk.analyticOnNhd
    Metric.isOpen_ball

lemma analyticOnNhd_chudnovskyJInvCusp_continuationDisk :
    AnalyticOnNhd ℂ chudnovskyJInvCusp chudnovskyContinuationDisk :=
  differentiableOn_chudnovskyJInvCusp_continuationDisk.analyticOnNhd
    Metric.isOpen_ball

lemma analyticOnNhd_chudnovskyGaussAtJInv_continuationDisk :
    AnalyticOnNhd ℂ chudnovskyGaussAtJInv chudnovskyContinuationDisk := by
  intro q hq
  have hqnorm : ‖q‖ < chudnovskyContinuationRadius :=
    mem_ball_zero_iff.mp hq
  have hwbound := norm_chudnovskyJInvCusp_lt hqnorm.le
  have hwNN : ‖chudnovskyJInvCusp q‖₊ < (1 / 3456 : ℝ≥0) := by
    exact_mod_cast hwbound
  have hwENN : ‖chudnovskyJInvCusp q‖ₑ <
      ((1 / 3456 : ℝ≥0) : ENNReal) := enorm_lt_coe.mpr hwNN
  have hwRadius : ‖chudnovskyJInvCusp q‖ₑ <
      chudnovskyGaussFormalMultilinearSeries.radius :=
    lt_of_lt_of_le hwENN chudnovskyGaussFormal_radius_lower
  have hwmem : chudnovskyJInvCusp q ∈ Metric.eball 0
      chudnovskyGaussFormalMultilinearSeries.radius :=
    mem_eball_zero_iff.mpr hwRadius
  have houter := chudnovskyGaussComplex_hasFPowerSeriesOnBall.analyticAt_of_mem hwmem
  exact houter.comp (analyticOnNhd_chudnovskyJInvCusp_continuationDisk q hq)

lemma chudnovskyGaussAtJInv_pow_four_continuationDisk {q : ℂ}
    (hq : q ∈ chudnovskyContinuationDisk) :
    chudnovskyGaussAtJInv q ^ 4 = chudnovskyE4Cusp q := by
  have hKpow : AnalyticOnNhd ℂ (fun z => chudnovskyGaussAtJInv z ^ 4)
      chudnovskyContinuationDisk :=
    analyticOnNhd_chudnovskyGaussAtJInv_continuationDisk.pow 4
  have hzero : (0 : ℂ) ∈ chudnovskyContinuationDisk := by
    rw [chudnovskyContinuationDisk, mem_ball_zero_iff, norm_zero]
    exact chudnovskyContinuationRadius_pos
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    hKpow analyticOnNhd_chudnovskyE4Cusp_continuationDisk
    Metric.isPreconnected_ball hzero
    chudnovskyGaussAtJInv_pow_four_eventually hq

end Submission.Helpers
