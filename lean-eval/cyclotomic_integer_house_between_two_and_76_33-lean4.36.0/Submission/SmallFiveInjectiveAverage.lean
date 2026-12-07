import Submission.SmallFiveInjectiveAlgebra

namespace Submission.SmallFiveInjectiveAverage

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

private lemma sum_four_le_house_sq_sum_sq
    {I : Type*} [Fintype I]
    (A₁ A₂ A₃ A₄ : I → ℝ)
    (hA₁ : ∀ i, |A₁ i| < (76 : ℝ) / 33)
    (hA₂ : ∀ i, |A₂ i| < (76 : ℝ) / 33)
    (hA₃ : ∀ i, |A₃ i| < (76 : ℝ) / 33)
    (hA₄ : ∀ i, |A₄ i| < (76 : ℝ) / 33) :
    ∑ i, (A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4) ≤
      ((76 : ℝ) / 33) ^ 2 *
        ∑ i, (A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2) := by
  calc
    _ ≤ ∑ i, ((76 : ℝ) / 33) ^ 2 *
        (A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      have h₁ : A₁ i ^ 2 ≤ ((76 : ℝ) / 33) ^ 2 := by
        nlinarith [sq_abs (A₁ i), abs_nonneg (A₁ i), hA₁ i]
      have h₂ : A₂ i ^ 2 ≤ ((76 : ℝ) / 33) ^ 2 := by
        nlinarith [sq_abs (A₂ i), abs_nonneg (A₂ i), hA₂ i]
      have h₃ : A₃ i ^ 2 ≤ ((76 : ℝ) / 33) ^ 2 := by
        nlinarith [sq_abs (A₃ i), abs_nonneg (A₃ i), hA₃ i]
      have h₄ : A₄ i ^ 2 ≤ ((76 : ℝ) / 33) ^ 2 := by
        nlinarith [sq_abs (A₄ i), abs_nonneg (A₄ i), hA₄ i]
      nlinarith [sq_nonneg (A₁ i ^ 2), sq_nonneg (A₂ i ^ 2),
        sq_nonneg (A₃ i ^ 2), sq_nonneg (A₄ i ^ 2)]
    _ = _ := by rw [Finset.mul_sum]

lemma left_pattern_average_contradiction
    {I : Type*} [Fintype I] [Nonempty I]
    (T A₁ A₂ A₃ A₄ : I → ℝ)
    (hT : ∑ i, T i = 0)
    (hphase_sq : ∀ i,
      A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2 =
        14 + 2 * T i)
    (hphase_four : ∀ i,
      A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4 =
        152 + 64 * T i)
    (hA₁ : ∀ i, |A₁ i| < (76 : ℝ) / 33)
    (hA₂ : ∀ i, |A₂ i| < (76 : ℝ) / 33)
    (hA₃ : ∀ i, |A₃ i| < (76 : ℝ) / 33)
    (hA₄ : ∀ i, |A₄ i| < (76 : ℝ) / 33) :
    False := by
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by
    dsimp only [N]
    positivity
  have hsq :
      ∑ i, (A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2) =
        14 * N := by
    simp_rw [hphase_sq]
    simp only [Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hT, mul_zero,
      add_zero]
    dsimp only [N]
    ring
  have hfour :
      ∑ i, (A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4) =
        152 * N := by
    simp_rw [hphase_four]
    simp only [Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hT, mul_zero,
      add_zero]
    dsimp only [N]
    ring
  have hupper :=
    sum_four_le_house_sq_sum_sq A₁ A₂ A₃ A₄ hA₁ hA₂ hA₃ hA₄
  rw [hsq, hfour] at hupper
  have hnumeric :
      14 * ((76 : ℝ) / 33) ^ 2 < 152 := by norm_num
  nlinarith

lemma right_pattern_average_contradiction
    {I : Type*} [Fintype I] [Nonempty I]
    (T A₁ A₂ A₃ A₄ : I → ℝ)
    (hT : ∑ i, T i = 0)
    (hphase_sq : ∀ i,
      A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2 =
        14 - 2 * T i)
    (hphase_four : ∀ i,
      A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4 =
        92 - 4 * T i)
    (hA₁ : ∀ i, |A₁ i| < (76 : ℝ) / 33)
    (hA₂ : ∀ i, |A₂ i| < (76 : ℝ) / 33)
    (hA₃ : ∀ i, |A₃ i| < (76 : ℝ) / 33)
    (hA₄ : ∀ i, |A₄ i| < (76 : ℝ) / 33) :
    False := by
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by
    dsimp only [N]
    positivity
  have hsq :
      ∑ i, (A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2) =
        14 * N := by
    simp_rw [hphase_sq]
    simp only [Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hT, mul_zero,
      sub_zero]
    dsimp only [N]
    ring
  have hfour :
      ∑ i, (A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4) =
        92 * N := by
    simp_rw [hphase_four]
    simp only [Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hT, mul_zero,
      sub_zero]
    dsimp only [N]
    ring
  have hupper :=
    sum_four_le_house_sq_sum_sq A₁ A₂ A₃ A₄ hA₁ hA₂ hA₃ hA₄
  rw [hsq, hfour] at hupper
  have hnumeric :
      14 * ((76 : ℝ) / 33) ^ 2 < 92 := by norm_num
  nlinarith

lemma four_root_average_contradiction
    {I : Type*} [Fintype I] [Nonempty I]
    (U T A₁ A₂ A₃ A₄ : I → ℝ)
    (hrel : ∀ i, U i ^ 2 + T i ^ 2 - U i * T i = 3)
    (hUsq : ∑ i, U i ^ 2 = 2 * Fintype.card I)
    (hTsq : ∑ i, T i ^ 2 = 2 * Fintype.card I)
    (hphase_sq : ∀ i,
      A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2 =
        20 - (U i + T i) ^ 2)
    (hphase_four : ∀ i,
      A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4 =
        111 + 11 * (U i * T i) ^ 2 - 38 * (U i * T i) +
          20 * (2 - U i * T i) * U i ^ 2)
    (hA₁ : ∀ i, |A₁ i| < (76 : ℝ) / 33)
    (hA₂ : ∀ i, |A₂ i| < (76 : ℝ) / 33)
    (hA₃ : ∀ i, |A₃ i| < (76 : ℝ) / 33)
    (hA₄ : ∀ i, |A₄ i| < (76 : ℝ) / 33) :
    False := by
  let N : ℝ := Fintype.card I
  let P : I → ℝ := fun i => U i * T i
  have hN : 0 < N := by
    dsimp only [N]
    positivity
  have hPsum : ∑ i, P i = N := by
    have hsum :
        (∑ i : I, (U i ^ 2 + T i ^ 2 - U i * T i)) =
          ∑ _i : I, (3 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hrel i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    rw [hUsq, hTsq] at hsum
    dsimp only [N] at hsum ⊢
    linarith
  have hpoint_lower (i : I) :
      105 - 30 * P i ≤
        A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4 := by
    let p : ℝ := P i
    let d : ℝ := U i ^ 2 - T i ^ 2
    let r : ℝ := p - 2
    have hp_rel : U i ^ 2 + T i ^ 2 = p + 3 := by
      dsimp only [p, P]
      nlinarith [hrel i]
    have hp_lower : -1 ≤ p := by
      nlinarith [sq_nonneg (U i + T i)]
    have hp_upper : p ≤ 3 := by
      nlinarith [sq_nonneg (U i - T i)]
    have hd_sq : d ^ 2 = -3 * (p - 3) * (p + 1) := by
      dsimp only [d]
      rw [show
        (U i ^ 2 - T i ^ 2) ^ 2 =
          (U i ^ 2 + T i ^ 2) ^ 2 -
            4 * (U i * T i) ^ 2 by ring,
        hp_rel]
      dsimp only [p, P]
      ring
    have hrewrite :
        111 + 11 * p ^ 2 - 38 * p +
              20 * (2 - p) * U i ^ 2 + 30 * p - 105 =
          66 + p ^ 2 - 18 * p - 10 * r * d := by
      dsimp only [r, d]
      nlinarith [hp_rel]
    have hnonneg :
        0 ≤ 111 + 11 * p ^ 2 - 38 * p +
              20 * (2 - p) * U i ^ 2 + 30 * p - 105 := by
      by_cases hp_two : p ≤ 2
      · have hcoef :
            0 ≤ 20 * (2 - p) * U i ^ 2 :=
          mul_nonneg
            (mul_nonneg (by norm_num) (sub_nonneg.mpr hp_two))
            (sq_nonneg _)
        have hquad : 0 ≤ 6 + 11 * p ^ 2 - 8 * p := by
          nlinarith [sq_nonneg (p - (4 : ℝ) / 11)]
        nlinarith
      · push Not at hp_two
        have hr_nonneg : 0 ≤ r := by
          dsimp only [r]
          linarith
        have hr_le : r ≤ 1 := by
          dsimp only [r]
          linarith
        have hbase : 21 ≤ 66 + p ^ 2 - 18 * p := by
          have hprod :
              0 ≤ (3 - p) * (15 - p) :=
            mul_nonneg (sub_nonneg.mpr hp_upper) (by linarith)
          nlinarith
        by_cases hd_nonpos : d ≤ 0
        · rw [hrewrite]
          have hrd_nonpos : r * d ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hr_nonneg hd_nonpos
          have hcross : 0 ≤ -10 * r * d := by nlinarith
          linarith
        · push Not at hd_nonpos
          have hr_one_nonneg : 0 ≤ 1 - r := sub_nonneg.mpr hr_le
          have hr_third_nonneg : 0 ≤ r + (1 : ℝ) / 3 := by positivity
          have hsos :
              0 ≤ (r - (2 : ℝ) / 3) ^ 2 *
                (r + (1 : ℝ) / 3) :=
            mul_nonneg (sq_nonneg _) hr_third_nonneg
          have hcubic :
              r ^ 2 * (1 - r) ≤ (4 : ℝ) / 27 := by
            nlinarith
          have hr_three_nonneg : 0 ≤ r + 3 := by positivity
          have hr_three_le : r + 3 ≤ 4 := by linarith
          have hmul :
              r ^ 2 * (1 - r) * (r + 3) ≤ (16 : ℝ) / 27 := by
            calc
              r ^ 2 * (1 - r) * (r + 3) ≤
                  ((4 : ℝ) / 27) * (r + 3) :=
                mul_le_mul_of_nonneg_right hcubic hr_three_nonneg
              _ ≤ (4 : ℝ) / 27 * 4 :=
                mul_le_mul_of_nonneg_left hr_three_le (by norm_num)
              _ = (16 : ℝ) / 27 := by ring
          have hd_sq' : d ^ 2 = 3 * (1 - r) * (r + 3) := by
            rw [hd_sq]
            dsimp only [r]
            ring
          have hrd_sq : (r * d) ^ 2 ≤ (16 : ℝ) / 9 := by
            rw [mul_pow, hd_sq']
            nlinarith
          have hrd_nonneg : 0 ≤ r * d :=
            mul_nonneg hr_nonneg hd_nonpos.le
          have hrd_le : r * d ≤ (4 : ℝ) / 3 := by
            nlinarith [sq_nonneg (r * d - (4 : ℝ) / 3)]
          rw [hrewrite]
          nlinarith
    rw [hphase_four i]
    dsimp only [p] at hnonneg
    simpa only [P] using (show
      105 - 30 * P i ≤
          111 + 11 * (P i) ^ 2 - 38 * P i +
            20 * (2 - P i) * U i ^ 2 by linarith)
  have hsum_lower :
      75 * N ≤
        ∑ i, (A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4) := by
    calc
      75 * N = ∑ i, (105 - 30 * P i) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        rw [hPsum]
        ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => hpoint_lower i
  have hsum_sq :
      ∑ i, (A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2) =
        14 * N := by
    simp_rw [hphase_sq]
    simp_rw [show ∀ i : I,
      (U i + T i) ^ 2 =
        U i ^ 2 + T i ^ 2 + 2 * (U i * T i) by
          intro i
          ring]
    simp only [Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have hcross :
        ∑ i, U i * T i = N := by simpa only [P] using hPsum
    rw [hUsq, hTsq, hcross]
    dsimp only [N]
    ring
  have hupper_point (i : I) :
      A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4 ≤
        ((76 : ℝ) / 33) ^ 2 *
          (A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2) := by
    have h₁ : A₁ i ^ 2 ≤ ((76 : ℝ) / 33) ^ 2 := by
      nlinarith [sq_abs (A₁ i), abs_nonneg (A₁ i), hA₁ i]
    have h₂ : A₂ i ^ 2 ≤ ((76 : ℝ) / 33) ^ 2 := by
      nlinarith [sq_abs (A₂ i), abs_nonneg (A₂ i), hA₂ i]
    have h₃ : A₃ i ^ 2 ≤ ((76 : ℝ) / 33) ^ 2 := by
      nlinarith [sq_abs (A₃ i), abs_nonneg (A₃ i), hA₃ i]
    have h₄ : A₄ i ^ 2 ≤ ((76 : ℝ) / 33) ^ 2 := by
      nlinarith [sq_abs (A₄ i), abs_nonneg (A₄ i), hA₄ i]
    nlinarith [sq_nonneg (A₁ i ^ 2), sq_nonneg (A₂ i ^ 2),
      sq_nonneg (A₃ i ^ 2), sq_nonneg (A₄ i ^ 2)]
  have hsum_upper :
      ∑ i, (A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4) ≤
        ((76 : ℝ) / 33) ^ 2 *
          ∑ i, (A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2) := by
    calc
      _ ≤ ∑ i, ((76 : ℝ) / 33) ^ 2 *
          (A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2) :=
        Finset.sum_le_sum fun i _ => hupper_point i
      _ = _ := by rw [Finset.mul_sum]
  rw [hsum_sq] at hsum_upper
  have hnumeric :
      14 * ((76 : ℝ) / 33) ^ 2 < 75 := by norm_num
  nlinarith

end Submission.SmallFiveInjectiveAverage
