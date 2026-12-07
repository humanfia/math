import Submission.LogMoment
import Submission.FiveImagePolynomial

namespace Submission.SmallFiveLog

open NumberField

set_option maxHeartbeats 800000

private lemma log_upper_of_pos
    {x a L : ℝ} (hx : 0 < x) (ha : 0 < a)
    (hlog : Real.log a < L) :
    Real.log x < L + x / a - 1 := by
  have hratio : 0 < x / a := div_pos hx ha
  have hle := Real.log_le_sub_one_of_pos hratio
  have heq : Real.log x = Real.log a + Real.log (x / a) := by
    rw [← Real.log_mul ha.ne' hratio.ne']
    congr 1
    field_simp
  rw [heq]
  linarith

private lemma log_two_lt : Real.log 2 < (7 : ℝ) / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 7 / 10) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith

private lemma log_three_lt : Real.log 3 < (11 : ℝ) / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 11 / 10) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith

private lemma log_four_lt : Real.log 4 < (7 : ℝ) / 5 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
  linarith [log_two_lt]

private lemma log_eleven_fourths_lt :
    Real.log ((11 : ℝ) / 4) < (61 : ℝ) / 60 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 61 / 60) 10
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith

private lemma log_seven_fourths_lt :
    Real.log ((7 : ℝ) / 4) < (23 : ℝ) / 40 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 23 / 40) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith

private lemma log_three_fourths_lt :
    Real.log ((3 : ℝ) / 4) < -(2 : ℝ) / 7 := by
  have h := Real.lt_log_one_add_of_pos
    (show (0 : ℝ) < 1 / 3 by norm_num)
  have hinv :
      Real.log ((3 : ℝ) / 4) = -Real.log ((4 : ℝ) / 3) := by
    rw [show (3 : ℝ) / 4 = ((4 : ℝ) / 3)⁻¹ by norm_num,
      Real.log_inv]
  rw [hinv]
  norm_num at h ⊢
  linarith

private lemma log_twenty_seven_sixteenths_lt :
    Real.log ((27 : ℝ) / 16) < (87 : ℝ) / 160 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 87 / 160) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith

private lemma log_three_halves_lt :
    Real.log ((3 : ℝ) / 2) < (41 : ℝ) / 100 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 41 / 100) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith

private lemma log_one_half_lt :
    Real.log ((1 : ℝ) / 2) < -(2 : ℝ) / 3 := by
  have h := Real.lt_log_one_add_of_pos
    (show (0 : ℝ) < 1 by norm_num)
  have hinv : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
    rw [show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [hinv]
  norm_num at h ⊢
  linarith

private lemma log_thirteen_fourths_lt :
    Real.log ((13 : ℝ) / 4) < (6 : ℝ) / 5 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 6 / 5) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith

private lemma log_three_fifths_lt :
    Real.log ((3 : ℝ) / 5) < -(1 : ℝ) / 2 := by
  have h := Real.lt_log_one_add_of_pos
    (show (0 : ℝ) < 2 / 3 by norm_num)
  have hinv :
      Real.log ((3 : ℝ) / 5) = -Real.log ((5 : ℝ) / 3) := by
    rw [show (3 : ℝ) / 5 = ((5 : ℝ) / 3)⁻¹ by norm_num,
      Real.log_inv]
  rw [hinv]
  norm_num at h ⊢
  linarith

private lemma log_two_fifths_lt :
    Real.log ((2 : ℝ) / 5) < -(6 : ℝ) / 7 := by
  have h := Real.lt_log_one_add_of_pos
    (show (0 : ℝ) < 3 / 2 by norm_num)
  have hinv :
      Real.log ((2 : ℝ) / 5) = -Real.log ((5 : ℝ) / 2) := by
    rw [show (2 : ℝ) / 5 = ((5 : ℝ) / 2)⁻¹ by norm_num,
      Real.log_inv]
  rw [hinv]
  norm_num at h ⊢
  linarith

private lemma log_seven_fifths_lt :
    Real.log ((7 : ℝ) / 5) < (7 : ℝ) / 20 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 7 / 20) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith

private lemma log_sixty_four_twenty_fifths_lt :
    Real.log ((64 : ℝ) / 25) < (19 : ℝ) / 20 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 19 / 20) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith

private lemma log_one_two_hundredth_lt :
    Real.log ((1 : ℝ) / 200) < -(5 : ℝ) := by
  have he :=
    Real.exp_bound' (x := (1 : ℝ)) (by norm_num) (by norm_num)
      (show 0 < 10 by norm_num)
  have he_bound : Real.exp 1 < (11 : ℝ) / 4 := by
    norm_num [Finset.sum_range_succ, Nat.factorial] at he ⊢
    linarith
  have he_five : Real.exp 5 < 200 := by
    rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num,
      Real.exp_nat_mul]
    have hp : Real.exp 1 ^ 5 < ((11 : ℝ) / 4) ^ 5 := by
      gcongr
    exact hp.trans (by norm_num)
  have hlog : (5 : ℝ) < Real.log 200 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 he_five
  have hinv :
      Real.log ((1 : ℝ) / 200) = -Real.log 200 := by
    rw [show (1 : ℝ) / 200 = (200 : ℝ)⁻¹ by norm_num,
      Real.log_inv]
  rw [hinv]
  linarith

private lemma log_one_hundred_thirty_nine_five_hundredths_lt :
    Real.log ((139 : ℝ) / 500) < -(1279 : ℝ) / 1000 := by
  have he := Real.exp_bound'
    (x := (1279 : ℝ) / 2000) (by norm_num) (by norm_num)
      (show 0 < 12 by norm_num)
  have he_half : Real.exp ((1279 : ℝ) / 2000) < (237 : ℝ) / 125 := by
    norm_num [Finset.sum_range_succ, Nat.factorial] at he ⊢
    linarith
  have he_full :
      Real.exp ((1279 : ℝ) / 1000) < (500 : ℝ) / 139 := by
    rw [show (1279 : ℝ) / 1000 =
        (2 : ℕ) * ((1279 : ℝ) / 2000) by norm_num,
      Real.exp_nat_mul]
    nlinarith [Real.exp_pos ((1279 : ℝ) / 2000)]
  have hlog :
      (1279 : ℝ) / 1000 < Real.log ((500 : ℝ) / 139) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 he_full
  have hinv :
      Real.log ((139 : ℝ) / 500) =
        -Real.log ((500 : ℝ) / 139) := by
    rw [show (139 : ℝ) / 500 =
        ((500 : ℝ) / 139)⁻¹ by norm_num, Real.log_inv]
  rw [hinv]
  linarith

private lemma log_twenty_two_thousand_one_hundred_seventy_nine_lt :
    Real.log ((22179 : ℝ) / 250000) < -(121 : ℝ) / 50 := by
  have he := Real.exp_bound'
    (x := (121 : ℝ) / 150) (by norm_num) (by norm_num)
      (show 0 < 12 by norm_num)
  have he_third : Real.exp ((121 : ℝ) / 150) < (2241 : ℝ) / 1000 := by
    norm_num [Finset.sum_range_succ, Nat.factorial] at he ⊢
    linarith
  have he_full :
      Real.exp ((121 : ℝ) / 50) < (250000 : ℝ) / 22179 := by
    rw [show (121 : ℝ) / 50 =
        (3 : ℕ) * ((121 : ℝ) / 150) by norm_num,
      Real.exp_nat_mul]
    have hp :
        Real.exp ((121 : ℝ) / 150) ^ 3 <
          ((2241 : ℝ) / 1000) ^ 3 := by
      gcongr
    exact hp.trans (by norm_num)
  have hlog :
      (121 : ℝ) / 50 < Real.log ((250000 : ℝ) / 22179) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 he_full
  have hinv :
      Real.log ((22179 : ℝ) / 250000) =
        -Real.log ((250000 : ℝ) / 22179) := by
    rw [show (22179 : ℝ) / 250000 =
        ((250000 : ℝ) / 22179)⁻¹ by norm_num, Real.log_inv]
  rw [hinv]
  linarith

lemma auxiliary_log_bound
    {t : ℝ} (ht_nonneg : 0 ≤ t)
    (ht_upper : t < ((76 : ℝ) / 33) ^ 2)
    (ht_three : t ≠ 3) (ht_four : t ≠ 4) (ht_five : t ≠ 5)
    (ht_q : t ^ 2 - 7 * t + 9 ≠ 0) :
    t + (5 : ℝ) / 4 * Real.log |t - 5| +
        (2 : ℝ) / 5 * Real.log |t - 4| +
        (2 : ℝ) / 5 * Real.log |t - 3| +
        (3 : ℝ) / 20 * Real.log |t ^ 2 - 7 * t + 9| <
      (15 : ℝ) / 4 := by
  rcases lt_or_gt_of_ne ht_three with ht3 | ht3
  · rcases lt_or_gt_of_ne (Ne.symm ht_q) with hq | hq
    · have h5 : 0 < 5 - t := by linarith
      have h4 : 0 < 4 - t := by linarith
      have h3 : 0 < 3 - t := by linarith
      have hqpos : 0 < t ^ 2 - 7 * t + 9 := hq
      have hb5 := log_upper_of_pos h5 (by norm_num : (0 : ℝ) < 4)
        log_four_lt
      have hb4 := log_upper_of_pos h4 (by norm_num : (0 : ℝ) < 3)
        log_three_lt
      have hb3 := log_upper_of_pos h3 (by norm_num : (0 : ℝ) < 2)
        log_two_lt
      have hbq := log_upper_of_pos hqpos (by norm_num : (0 : ℝ) < 3)
        log_three_lt
      rw [abs_of_neg (by linarith : t - 5 < 0),
        abs_of_neg (by linarith : t - 4 < 0),
        abs_of_neg (by linarith : t - 3 < 0),
        abs_of_pos hqpos, neg_sub, neg_sub, neg_sub]
      nlinarith [sq_nonneg t]
    · have h5 : 0 < 5 - t := by linarith
      have h4 : 0 < 4 - t := by linarith
      have h3 : 0 < 3 - t := by linarith
      have hqpos : 0 < -(t ^ 2 - 7 * t + 9) := by linarith
      have hb5 := log_upper_of_pos h5
        (by norm_num : (0 : ℝ) < 11 / 4) log_eleven_fourths_lt
      have hb4 := log_upper_of_pos h4
        (by norm_num : (0 : ℝ) < 7 / 4) log_seven_fourths_lt
      have hb3 := log_upper_of_pos h3
        (by norm_num : (0 : ℝ) < 3 / 4) log_three_fourths_lt
      have hbq := log_upper_of_pos hqpos
        (by norm_num : (0 : ℝ) < 27 / 16)
        log_twenty_seven_sixteenths_lt
      rw [abs_of_neg (by linarith : t - 5 < 0),
        abs_of_neg (by linarith : t - 4 < 0),
        abs_of_neg (by linarith : t - 3 < 0),
        abs_of_neg hq, neg_sub, neg_sub, neg_sub]
      nlinarith [sq_nonneg (t - (703 : ℝ) / 308)]
  · rcases lt_or_gt_of_ne ht_four with ht4 | ht4
    · have h5 : 0 < 5 - t := by linarith
      have h4 : 0 < 4 - t := by linarith
      have h3 : 0 < t - 3 := by linarith
      have hqneg : t ^ 2 - 7 * t + 9 < 0 := by
        have hp : (t - 3) * (4 - t) > 0 :=
          mul_pos (sub_pos.mpr ht3) (sub_pos.mpr ht4)
        nlinarith
      have hqpos : 0 < -(t ^ 2 - 7 * t + 9) := by linarith
      have hb5 := log_upper_of_pos h5
        (by norm_num : (0 : ℝ) < 3 / 2) log_three_halves_lt
      have hb4 := log_upper_of_pos h4
        (by norm_num : (0 : ℝ) < 1 / 2) log_one_half_lt
      have hb3 := log_upper_of_pos h3
        (by norm_num : (0 : ℝ) < 1 / 2) log_one_half_lt
      have hbq := log_upper_of_pos hqpos
        (by norm_num : (0 : ℝ) < 13 / 4) log_thirteen_fourths_lt
      rw [abs_of_neg (by linarith : t - 5 < 0),
        abs_of_neg (by linarith : t - 4 < 0),
        abs_of_pos h3, abs_of_neg hqneg, neg_sub, neg_sub]
      have hmono :
          0 < (4 - t) * ((191 : ℝ) / 390 - (3 : ℝ) / 65 * (4 + t)) := by
        apply mul_pos (sub_pos.mpr ht4)
        nlinarith
      nlinarith
    · rcases lt_or_gt_of_ne ht_five with ht5 | ht5
      · have h5 : 0 < 5 - t := by linarith
        have h4 : 0 < t - 4 := by linarith
        have h3 : 0 < t - 3 := by linarith
        have hqneg : t ^ 2 - 7 * t + 9 < 0 := by
          have hp : (t - 5) * (t - 2) < 0 :=
            mul_neg_of_neg_of_pos (sub_neg.mpr ht5) (by linarith)
          nlinarith
        have hqpos : 0 < -(t ^ 2 - 7 * t + 9) := by linarith
        have hb5 := log_upper_of_pos h5
          (by norm_num : (0 : ℝ) < 3 / 5) log_three_fifths_lt
        have hb4 := log_upper_of_pos h4
          (by norm_num : (0 : ℝ) < 2 / 5) log_two_fifths_lt
        have hb3 := log_upper_of_pos h3
          (by norm_num : (0 : ℝ) < 7 / 5) log_seven_fifths_lt
        have hbq := log_upper_of_pos hqpos
          (by norm_num : (0 : ℝ) < 64 / 25)
          log_sixty_four_twenty_fifths_lt
        rw [abs_of_neg (by linarith : t - 5 < 0),
          abs_of_pos h4, abs_of_pos h3, abs_of_neg hqneg, neg_sub]
        have hmono :
            0 < (5 - t) * ((30 : ℝ) / 256 * (5 + t) -
              (1 - (25 : ℝ) / 12 + 1 + (2 : ℝ) / 7 +
                (105 : ℝ) / 256)) := by
          apply mul_pos (sub_pos.mpr ht5)
          nlinarith
        nlinarith
      · have h5 : 0 < t - 5 := by linarith
        have h4 : 0 < t - 4 := by linarith
        have h3 : 0 < t - 3 := by linarith
        rcases lt_or_gt_of_ne ht_q with hq | hq
        · have hqpos : 0 < -(t ^ 2 - 7 * t + 9) := by linarith
          have hb5 := log_upper_of_pos h5
            (by norm_num : (0 : ℝ) < 139 / 500)
            log_one_hundred_thirty_nine_five_hundredths_lt
          have hb4 := log_upper_of_pos h4
            (by norm_num : (0 : ℝ) < 639 / 500)
            (show Real.log ((639 : ℝ) / 500) < (123 : ℝ) / 500 by
              rw [Real.log_lt_iff_lt_exp (by norm_num)]
              have h := Real.sum_le_exp_of_nonneg
                (by norm_num : (0 : ℝ) ≤ 123 / 500) 6
              norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
              linarith)
          have hb3 := log_upper_of_pos h3
            (by norm_num : (0 : ℝ) < 1139 / 500)
            (show Real.log ((1139 : ℝ) / 500) < (33 : ℝ) / 40 by
              rw [Real.log_lt_iff_lt_exp (by norm_num)]
              have h := Real.sum_le_exp_of_nonneg
                (by norm_num : (0 : ℝ) ≤ 33 / 40) 8
              norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
              linarith)
          have hbq := log_upper_of_pos hqpos
            (by norm_num : (0 : ℝ) < 22179 / 250000)
            log_twenty_two_thousand_one_hundred_seventy_nine_lt
          rw [abs_of_pos h5, abs_of_pos h4, abs_of_pos h3,
            abs_of_neg hq]
          nlinarith [sq_nonneg (t - (527 : ℝ) / 100)]
        · have hqsmall : t ^ 2 - 7 * t + 9 < (1 : ℝ) / 200 := by
            have ht_bound : t < (663 : ℝ) / 125 := by
              norm_num at ht_upper ⊢
              nlinarith
            have hprod :
                0 < ((663 : ℝ) / 125 - t) *
                  ((663 : ℝ) / 125 + t - 7) := by
              apply mul_pos (sub_pos.mpr ht_bound)
              nlinarith
            nlinarith
          have hb5 := log_upper_of_pos h5
            (by norm_num : (0 : ℝ) < 139 / 500)
            log_one_hundred_thirty_nine_five_hundredths_lt
          have hb4 := log_upper_of_pos h4
            (by norm_num : (0 : ℝ) < 639 / 500)
            (show Real.log ((639 : ℝ) / 500) < (123 : ℝ) / 500 by
              rw [Real.log_lt_iff_lt_exp (by norm_num)]
              have h := Real.sum_le_exp_of_nonneg
                (by norm_num : (0 : ℝ) ≤ 123 / 500) 6
              norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
              linarith)
          have hb3 := log_upper_of_pos h3
            (by norm_num : (0 : ℝ) < 1139 / 500)
            (show Real.log ((1139 : ℝ) / 500) < (33 : ℝ) / 40 by
              rw [Real.log_lt_iff_lt_exp (by norm_num)]
              have h := Real.sum_le_exp_of_nonneg
                (by norm_num : (0 : ℝ) ≤ 33 / 40) 8
              norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
              linarith)
          have hbq := log_upper_of_pos hq
            (by norm_num : (0 : ℝ) < 1 / 200)
            log_one_two_hundredth_lt
          rw [abs_of_pos h5, abs_of_pos h4, abs_of_pos h3,
            abs_of_pos hq]
          nlinarith [sq_nonneg t]

private lemma quartic_shift_ne_zero_of_five_images
    {K : Type*} [Field K] [Algebra ℚ K] {β : K}
    (g a b c : K ≃ₐ[ℚ] K)
    (hg : g β ≠ β) (ha : a β ≠ β) (hag : a β ≠ g β)
    (hb : b β ≠ β) (hbg : b β ≠ g β) (hba : b β ≠ a β)
    (hc : c β ≠ β) (hcg : c β ≠ g β)
    (hca : c β ≠ a β) (hcb : c β ≠ b β) :
    β ^ 4 - 7 * β ^ 2 + 9 ≠ 0 := by
  classical
  intro hquartic
  let P : Polynomial K :=
    Polynomial.X ^ 4 - Polynomial.C 7 * Polynomial.X ^ 2 +
      Polynomial.C 9
  let T : Finset K := {β, g β, a β, b β, c β}
  have hTcard : T.card = 5 := by
    dsimp [T]
    simp [Ne.symm hg, Ne.symm ha, Ne.symm hag, Ne.symm hb, Ne.symm hbg,
      Ne.symm hba, Ne.symm hc, Ne.symm hcg, Ne.symm hca, Ne.symm hcb]
  have hPne : P ≠ 0 := by
    intro hzero
    have hcoeff := congrArg (fun Q : Polynomial K => Q.coeff 4) hzero
    simp [P] at hcoeff
  have hroot (u : K ≃ₐ[ℚ] K) : P.IsRoot (u β) := by
    have hu := congrArg u hquartic
    rw [Polynomial.IsRoot]
    simpa only [P, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_ofNat, map_sub, map_add, map_mul,
      map_pow, map_ofNat, map_zero] using hu
  have hsubset : T.val ⊆ P.roots := by
    intro x hx
    change x ∈ T at hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    apply (Polynomial.mem_roots hPne).2
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · simpa using hroot (1 : K ≃ₐ[ℚ] K)
    · exact hroot g
    · exact hroot a
    · exact hroot b
    · exact hroot c
  have hcard := Polynomial.card_le_degree_of_subset_roots hsubset
  have hdegree : P.natDegree = 4 := by
    dsimp only [P]
    compute_degree <;> norm_num
  rw [hTcard, hdegree] at hcard
  omega

/-- Five distinct conjugates make the quartic auxiliary norm nonzero.  The
resulting logarithmic estimate sharpens the absolute second-moment budget to
`15 / 4`, the threshold needed for the five-point root graph. -/
theorem normalized_second_moment_lt_15_div_4_of_five_images
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ) (g a b c : K ≃ₐ[ℚ] K)
    (hg : g β ≠ β) (ha : a β ≠ β) (hag : a β ≠ g β)
    (hb : b β ≠ β) (hbg : b β ≠ g β) (hba : b β ≠ a β)
    (hc : c β ≠ β) (hcg : c β ≠ g β)
    (hca : c β ≠ a β) (hcb : c β ≠ b β) :
    (Algebra.normalizedTrace ℚ K (β ^ 2) : ℝ) < (15 : ℝ) / 4 := by
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  let G := K ≃ₐ[ℚ] K
  let q3 : K := β ^ 2 - 3
  let q4 : K := β ^ 2 - 4
  let q5 : K := β ^ 2 - 5
  let qQ : K := β ^ 4 - 7 * β ^ 2 + 9
  have hq3_ne : q3 ≠ 0 := by
    simpa [q3] using Cassels.quadratic_shift_ne_zero_of_three_images
      g a hg ha hag (3 : ℤ)
  have hq4_ne : q4 ≠ 0 := by
    simpa [q4] using Cassels.quadratic_shift_ne_zero_of_three_images
      g a hg ha hag (4 : ℤ)
  have hq5_ne : q5 ≠ 0 := by
    simpa [q5] using Cassels.quadratic_shift_ne_zero_of_three_images
      g a hg ha hag (5 : ℤ)
  have hqQ_ne : qQ ≠ 0 := by
    simpa only [qQ] using
      quartic_shift_ne_zero_of_five_images
        g a b c hg ha hag hb hbg hba hc hcg hca hcb
  have hq3_int : IsIntegral ℤ q3 :=
    (hβ_int.pow 2).sub (isIntegral_natCast 3)
  have hq4_int : IsIntegral ℤ q4 :=
    (hβ_int.pow 2).sub (isIntegral_natCast 4)
  have hq5_int : IsIntegral ℤ q5 :=
    (hβ_int.pow 2).sub (isIntegral_natCast 5)
  have hqQ_int : IsIntegral ℤ qQ :=
    ((hβ_int.pow 4).sub ((isIntegral_natCast 7).mul (hβ_int.pow 2))).add
      (isIntegral_natCast 9)
  have hlog3 : 0 ≤ ∑ d : G, Real.log ‖ι (d q3)‖ :=
    LogMoment.zero_le_sum_log_norm_automorphisms hq3_int hq3_ne ι
  have hlog4 : 0 ≤ ∑ d : G, Real.log ‖ι (d q4)‖ :=
    LogMoment.zero_le_sum_log_norm_automorphisms hq4_int hq4_ne ι
  have hlog5 : 0 ≤ ∑ d : G, Real.log ‖ι (d q5)‖ :=
    LogMoment.zero_le_sum_log_norm_automorphisms hq5_int hq5_ne ι
  have hlogQ : 0 ≤ ∑ d : G, Real.log ‖ι (d qQ)‖ :=
    LogMoment.zero_le_sum_log_norm_automorphisms hqQ_int hqQ_ne ι
  have hpoint (d : G) :
      ‖ι (d β)‖ ^ 2 +
          (5 : ℝ) / 4 * Real.log ‖ι (d q5)‖ +
          (2 : ℝ) / 5 * Real.log ‖ι (d q4)‖ +
          (2 : ℝ) / 5 * Real.log ‖ι (d q3)‖ +
          (3 : ℝ) / 20 * Real.log ‖ι (d qQ)‖ <
        (15 : ℝ) / 4 := by
    have him : (ι (d β)).im = 0 := by
      simpa using Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield
        hβ_real (ι.comp d.toRingHom)
    have hreal : ι (d β) = (((ι (d β)).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using him
    let r : ℝ := (ι (d β)).re
    have hreal' : ι (d β) = (r : ℂ) := hreal
    let t : ℝ := ‖ι (d β)‖ ^ 2
    have ht_nonneg : 0 ≤ t := by positivity
    have ht_upper : t < ((76 : ℝ) / 33) ^ 2 := by
      have hnorm := Helpers.embedding_norm_lt_of_house_lt
        hβ_upper (ι.comp d.toRingHom)
      change ‖ι (d β)‖ < (76 : ℝ) / 33 at hnorm
      dsimp only [t]
      nlinarith [norm_nonneg (ι (d β))]
    have ht_eq : t = r ^ 2 := by
      dsimp only [t]
      rw [hreal', Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hq3_map : ι (d q3) = (((r ^ 2 - 3 : ℝ)) : ℂ) := by
      dsimp only [q3]
      simp only [map_sub, map_pow, map_ofNat]
      rw [hreal']
      norm_num
    have hq4_map : ι (d q4) = (((r ^ 2 - 4 : ℝ)) : ℂ) := by
      dsimp only [q4]
      simp only [map_sub, map_pow, map_ofNat]
      rw [hreal']
      norm_num
    have hq5_map : ι (d q5) = (((r ^ 2 - 5 : ℝ)) : ℂ) := by
      dsimp only [q5]
      simp only [map_sub, map_pow, map_ofNat]
      rw [hreal']
      norm_num
    have hqQ_map :
        ι (d qQ) = (((r ^ 4 - 7 * r ^ 2 + 9 : ℝ)) : ℂ) := by
      dsimp only [qQ]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      rw [hreal']
      norm_num
    have hq3_norm : ‖ι (d q3)‖ = |t - 3| := by
      rw [hq3_map, Complex.norm_real, Real.norm_eq_abs, ht_eq]
    have hq4_norm : ‖ι (d q4)‖ = |t - 4| := by
      rw [hq4_map, Complex.norm_real, Real.norm_eq_abs, ht_eq]
    have hq5_norm : ‖ι (d q5)‖ = |t - 5| := by
      rw [hq5_map, Complex.norm_real, Real.norm_eq_abs, ht_eq]
    have hqQ_norm :
        ‖ι (d qQ)‖ = |t ^ 2 - 7 * t + 9| := by
      rw [hqQ_map, Complex.norm_real, Real.norm_eq_abs, ht_eq]
      ring_nf
    have ht_three : t ≠ 3 := by
      intro ht
      have : ‖ι (d q3)‖ = 0 := by rw [hq3_norm, ht]; norm_num
      apply hq3_ne
      apply d.injective
      apply ι.injective
      simpa using norm_eq_zero.mp this
    have ht_four : t ≠ 4 := by
      intro ht
      have : ‖ι (d q4)‖ = 0 := by rw [hq4_norm, ht]; norm_num
      apply hq4_ne
      apply d.injective
      apply ι.injective
      simpa using norm_eq_zero.mp this
    have ht_five : t ≠ 5 := by
      intro ht
      have : ‖ι (d q5)‖ = 0 := by rw [hq5_norm, ht]; norm_num
      apply hq5_ne
      apply d.injective
      apply ι.injective
      simpa using norm_eq_zero.mp this
    have ht_q : t ^ 2 - 7 * t + 9 ≠ 0 := by
      intro ht
      have : ‖ι (d qQ)‖ = 0 := by rw [hqQ_norm, ht]; norm_num
      apply hqQ_ne
      apply d.injective
      apply ι.injective
      simpa using norm_eq_zero.mp this
    rw [hq3_norm, hq4_norm, hq5_norm, hqQ_norm]
    exact auxiliary_log_bound
      ht_nonneg ht_upper ht_three ht_four ht_five ht_q
  have hsum :
      ∑ d : G, (‖ι (d β)‖ ^ 2 +
          (5 : ℝ) / 4 * Real.log ‖ι (d q5)‖ +
          (2 : ℝ) / 5 * Real.log ‖ι (d q4)‖ +
          (2 : ℝ) / 5 * Real.log ‖ι (d q3)‖ +
          (3 : ℝ) / 20 * Real.log ‖ι (d qQ)‖) <
        ∑ _d : G, ((15 : ℝ) / 4) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro d _
    exact hpoint d
  have hsum_beta :
      ∑ d : G, ‖ι (d β)‖ ^ 2 <
        ((15 : ℝ) / 4) * Fintype.card G := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum
    repeat' rw [← Finset.mul_sum] at hsum
    nlinarith
  have hcard_pos : 0 < (Fintype.card G : ℝ) := by positivity
  have habs :
      (Fintype.card G : ℝ)⁻¹ *
          ∑ d : G, ‖ι (d β)‖ ^ 2 < (15 : ℝ) / 4 := by
    calc
      (Fintype.card G : ℝ)⁻¹ * ∑ d : G, ‖ι (d β)‖ ^ 2 <
          (Fintype.card G : ℝ)⁻¹ *
            (((15 : ℝ) / 4) * Fintype.card G) := by
              exact mul_lt_mul_of_pos_left hsum_beta
                (inv_pos.mpr hcard_pos)
      _ = (15 : ℝ) / 4 := by field_simp
  rw [Cassels.absolute_moment_eq_normalized_second_moment_of_real
    n hβ_real ι] at habs
  exact habs

end Submission.SmallFiveLog
