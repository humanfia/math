import Submission.SmallFiveOnePairTwoUnit

namespace Submission.SmallFiveOnePairResidual

open NumberField
open scoped ZMod

set_option maxHeartbeats 800000

private lemma zmod_five_neg_one : (-1 : ZMod 5) = 4 := by decide

private lemma zmod_five_neg_two : (-2 : ZMod 5) = 3 := by decide

private lemma zmod_five_one_ne_zero : (1 : ZMod 5) ≠ 0 := by decide

private lemma zmod_five_two_ne_zero : (2 : ZMod 5) ≠ 0 := by decide

private lemma zmod_five_three_ne_zero : (3 : ZMod 5) ≠ 0 := by decide

private lemma zmod_five_four_ne_zero : (4 : ZMod 5) ≠ 0 := by decide

private lemma zmod_five_two_eq_one_add_one :
    (2 : ZMod 5) = 1 + 1 := by decide

private lemma zmod_five_three_eq_two_add_one :
    (3 : ZMod 5) = 2 + 1 := by decide

private lemma zmod_five_four_eq_two_add_two :
    (4 : ZMod 5) = 2 + 2 := by decide

private lemma zmod_five_two_mul_one :
    (2 : ZMod 5) * 1 = 2 := by decide

private lemma zmod_five_two_mul_four :
    (2 : ZMod 5) * 4 = 3 := by decide

private lemma zmod_five_two_mul_two :
    (2 : ZMod 5) * 2 = 4 := by decide

private lemma zmod_five_two_mul_three :
    (2 : ZMod 5) * 3 = 1 := by decide

private lemma zmod_five_three_mul_one :
    (3 : ZMod 5) * 1 = 3 := by decide

private lemma zmod_five_three_mul_four :
    (3 : ZMod 5) * 4 = 2 := by decide

private lemma zmod_five_three_mul_two :
    (3 : ZMod 5) * 2 = 1 := by decide

private lemma zmod_five_three_mul_three :
    (3 : ZMod 5) * 3 = 4 := by decide

private lemma zmod_five_four_mul_one :
    (4 : ZMod 5) * 1 = 4 := by decide

private lemma zmod_five_four_mul_four :
    (4 : ZMod 5) * 4 = 1 := by decide

private lemma zmod_five_four_mul_two :
    (4 : ZMod 5) * 2 = 3 := by decide

private lemma zmod_five_four_mul_three :
    (4 : ZMod 5) * 3 = 2 := by decide

lemma primitive_five_two_pair_square_general_identity
    {y z : ℂ} (hy : IsPrimitiveRoot y 5) (D : ℝ) :
    let T : ℂ := z + star z
    let R : ℂ := z * star z
    let A₁ : ℂ := (y + y ^ 4) * D + y ^ 2 * z + y ^ 3 * star z
    let A₂ : ℂ := (y ^ 2 + y ^ 3) * D + y ^ 4 * z + y * star z
    let A₃ : ℂ := (y ^ 3 + y ^ 2) * D + y * z + y ^ 4 * star z
    let A₄ : ℂ := (y ^ 4 + y) * D + y ^ 3 * z + y ^ 2 * star z
    A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2 + A₄ ^ 2 =
      6 * D ^ 2 + 10 * R - 4 * D * T - T ^ 2 := by
  have hy5 : y ^ 5 = 1 := hy.pow_eq_one
  have hysum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using
      hy.geom_sum_eq_zero (by norm_num : 1 < 5)
  have hy4 : y ^ 4 = -(1 + y + y ^ 2 + y ^ 3) := by
    linear_combination hysum
  dsimp only
  ring_nf
  simp only [pow_eq_pow_mod 5 hy5, pow_eq_pow_mod 6 hy5,
    pow_eq_pow_mod 7 hy5, pow_eq_pow_mod 8 hy5]
  norm_num
  rw [hy4]
  ring_nf

lemma primitive_five_two_pair_fourth_general_identity
    {y z : ℂ} (hy : IsPrimitiveRoot y 5) (D : ℝ) :
    let T : ℂ := z + star z
    let R : ℂ := z * star z
    let A₁ : ℂ := (y + y ^ 4) * D + y ^ 2 * z + y ^ 3 * star z
    let A₂ : ℂ := (y ^ 2 + y ^ 3) * D + y ^ 4 * z + y * star z
    let A₃ : ℂ := (y ^ 3 + y ^ 2) * D + y * z + y ^ 4 * star z
    let A₄ : ℂ := (y ^ 4 + y) * D + y ^ 3 * z + y ^ 2 * star z
    A₁ ^ 4 + A₂ ^ 4 + A₃ ^ 4 + A₄ ^ 4 =
      14 * D ^ 4 - 12 * D ^ 3 * T + 120 * D ^ 2 * R -
        24 * D ^ 2 * T ^ 2 + 12 * D * T ^ 3 -
          60 * D * R * T + 30 * R ^ 2 - T ^ 4 := by
  have hy5 : y ^ 5 = 1 := hy.pow_eq_one
  have hysum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using
      hy.geom_sum_eq_zero (by norm_num : 1 < 5)
  have hy4 : y ^ 4 = -(1 + y + y ^ 2 + y ^ 3) := by
    linear_combination hysum
  dsimp only
  ring_nf
  simp only [pow_eq_pow_mod 5 hy5, pow_eq_pow_mod 6 hy5,
    pow_eq_pow_mod 7 hy5, pow_eq_pow_mod 8 hy5,
    pow_eq_pow_mod 9 hy5, pow_eq_pow_mod 10 hy5,
    pow_eq_pow_mod 11 hy5, pow_eq_pow_mod 12 hy5,
    pow_eq_pow_mod 13 hy5, pow_eq_pow_mod 14 hy5,
    pow_eq_pow_mod 15 hy5, pow_eq_pow_mod 16 hy5]
  norm_num
  rw [hy4]
  ring_nf

lemma primitive_five_unit_difference_square_identity
    {y z : ℂ} (hy : IsPrimitiveRoot y 5)
    (hz : Complex.normSq z = 1) (D : ℝ) :
    let T : ℂ := z + star z
    let A₁ : ℂ := -D + y ^ 2 * z + y ^ 3 * star z
    let A₂ : ℂ := -D + y ^ 4 * z + y * star z
    let A₃ : ℂ := -D + y * z + y ^ 4 * star z
    let A₄ : ℂ := -D + y ^ 3 * z + y ^ 2 * star z
    A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2 + A₄ ^ 2 =
      4 * D ^ 2 + 10 + 2 * D * T - T ^ 2 := by
  have hy5 : y ^ 5 = 1 := hy.pow_eq_one
  have hysum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using
      hy.geom_sum_eq_zero (by norm_num : 1 < 5)
  have hz_mul : z * star z = 1 :=
    PhaseFour.mul_star_eq_one_of_normSq_eq_one hz
  have hz_mul' : z * (starRingEnd ℂ) z = 1 := by
    simpa only [Complex.star_def] using hz_mul
  have hy4 : y ^ 4 = -(1 + y + y ^ 2 + y ^ 3) := by
    linear_combination hysum
  dsimp only
  ring_nf
  simp only [pow_eq_pow_mod 5 hy5, pow_eq_pow_mod 6 hy5,
    pow_eq_pow_mod 8 hy5]
  norm_num
  rw [hz_mul', hy4]
  ring_nf

lemma primitive_five_unit_difference_fourth_identity
    {y z : ℂ} (hy : IsPrimitiveRoot y 5)
    (hz : Complex.normSq z = 1) (D : ℝ) :
    let T : ℂ := z + star z
    let A₁ : ℂ := -D + y ^ 2 * z + y ^ 3 * star z
    let A₂ : ℂ := -D + y ^ 4 * z + y * star z
    let A₃ : ℂ := -D + y * z + y ^ 4 * star z
    let A₄ : ℂ := -D + y ^ 3 * z + y ^ 2 * star z
    A₁ ^ 4 + A₂ ^ 4 + A₃ ^ 4 + A₄ ^ 4 =
      4 * D ^ 4 + 4 * D ^ 3 * T + 60 * D ^ 2 -
        6 * D ^ 2 * T ^ 2 + 4 * D * T ^ 3 + 30 - T ^ 4 := by
  have hy5 : y ^ 5 = 1 := hy.pow_eq_one
  have hysum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using
      hy.geom_sum_eq_zero (by norm_num : 1 < 5)
  have hz_mul : z * star z = 1 :=
    PhaseFour.mul_star_eq_one_of_normSq_eq_one hz
  have hz_ne : z ≠ 0 := by
    intro hzero
    subst z
    norm_num at hz
  have hstar_z : star z = z⁻¹ := by
    apply mul_left_cancel₀ hz_ne
    rw [hz_mul, mul_inv_cancel₀ hz_ne]
  have hy4 : y ^ 4 = -(1 + y + y ^ 2 + y ^ 3) := by
    linear_combination hysum
  dsimp only
  rw [hstar_z]
  field_simp [hz_ne]
  ring_nf
  simp only [pow_eq_pow_mod 5 hy5, pow_eq_pow_mod 6 hy5,
    pow_eq_pow_mod 7 hy5, pow_eq_pow_mod 8 hy5,
    pow_eq_pow_mod 9 hy5, pow_eq_pow_mod 10 hy5,
    pow_eq_pow_mod 11 hy5, pow_eq_pow_mod 12 hy5,
    pow_eq_pow_mod 13 hy5, pow_eq_pow_mod 16 hy5]
  norm_num
  rw [hy4]
  ring_nf

private lemma four_phase_fourth_sum_le
    {I : Type*} [Fintype I]
    (A₁ A₂ A₃ A₄ : I → ℝ)
    (hA₁ : ∀ i, |A₁ i| < (76 : ℝ) / 33)
    (hA₂ : ∀ i, |A₂ i| < (76 : ℝ) / 33)
    (hA₃ : ∀ i, |A₃ i| < (76 : ℝ) / 33)
    (hA₄ : ∀ i, |A₄ i| < (76 : ℝ) / 33) :
    ∑ i, (A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4) ≤
      ((76 : ℝ) / 33) ^ 2 *
        ∑ i, (A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2) := by
  rw [Finset.mul_sum]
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

lemma mixed_left_average_contradiction
    {I : Type*} [Fintype I] [Nonempty I]
    (U A₁ A₂ A₃ A₄ : I → ℝ)
    (hU : ∑ i, U i = Fintype.card I)
    (hU_sq : ∑ i, U i ^ 2 = 7 * Fintype.card I)
    (hphase_sq : ∀ i,
      A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2 =
        (17 : ℝ) / 2 + (3 : ℝ) / 2 * U i ^ 2 - 4 * U i)
    (hphase_four : ∀ i,
      A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4 =
        (7 : ℝ) / 8 * U i ^ 4 - 3 * U i ^ 3 +
          (39 : ℝ) / 4 * U i ^ 2 - 27 * U i + (367 : ℝ) / 8)
    (hA₁ : ∀ i, |A₁ i| < (76 : ℝ) / 33)
    (hA₂ : ∀ i, |A₂ i| < (76 : ℝ) / 33)
    (hA₃ : ∀ i, |A₃ i| < (76 : ℝ) / 33)
    (hA₄ : ∀ i, |A₄ i| < (76 : ℝ) / 33) :
    False := by
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by
    dsimp only [N]
    positivity
  have hU' : ∑ i, U i = N := by simpa only [N] using hU
  have hU_sq' : ∑ i, U i ^ 2 = 7 * N := by
    simpa only [N] using hU_sq
  have hQpoint (i : I) :
      (7 : ℝ) / 8 * U i ^ 4 - 3 * U i ^ 3 =
        (7 : ℝ) / 8 *
            (U i ^ 2 - (12 : ℝ) / 7 * U i - (37 : ℝ) / 7) ^ 2 +
          (187 : ℝ) / 28 * U i ^ 2 -
            (111 : ℝ) / 7 * U i - (1369 : ℝ) / 56 := by
    ring
  have hQ_lower :
      (361 : ℝ) / 56 * N ≤
        ∑ i, ((7 : ℝ) / 8 * U i ^ 4 - 3 * U i ^ 3) := by
    simp_rw [hQpoint]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hsquares :
        0 ≤ ∑ i,
          (U i ^ 2 - (12 : ℝ) / 7 * U i - (37 : ℝ) / 7) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [hU', hU_sq']
    nlinarith
  have hsum_sq :
      ∑ i, (A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2) =
        15 * N := by
    simp_rw [hphase_sq]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [hU', hU_sq']
    ring
  have hsum_four :
      (655 : ℝ) / 7 * N ≤
        ∑ i, (A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4) := by
    calc
      (655 : ℝ) / 7 * N =
          (361 : ℝ) / 56 * N +
            (39 : ℝ) / 4 * (7 * N) -
              27 * N + (367 : ℝ) / 8 * N := by ring
      _ ≤ (∑ i, ((7 : ℝ) / 8 * U i ^ 4 - 3 * U i ^ 3)) +
            (39 : ℝ) / 4 * (∑ i, U i ^ 2) -
              27 * (∑ i, U i) + (367 : ℝ) / 8 * N := by
        rw [hU', hU_sq']
        gcongr
      _ = ∑ i, (A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4) := by
        simp_rw [hphase_four]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum]
        dsimp only [N]
        ring
  have hupper :=
    four_phase_fourth_sum_le A₁ A₂ A₃ A₄ hA₁ hA₂ hA₃ hA₄
  rw [hsum_sq] at hupper
  norm_num at hsum_four hupper
  nlinarith

lemma mixed_right_average_contradiction
    {I : Type*} [Fintype I] [Nonempty I]
    (D T A₁ A₂ A₃ A₄ : I → ℝ)
    (hT_sq_point : ∀ i, T i ^ 2 = 3)
    (hD_sq : ∑ i, D i ^ 2 = 2 * Fintype.card I)
    (hDT : ∑ i, D i * T i = Fintype.card I)
    (hphase_sq : ∀ i,
      A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2 =
        6 * D i ^ 2 + 7 - 4 * D i * T i)
    (hphase_four : ∀ i,
      A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4 =
        14 * D i ^ 4 - 12 * D i ^ 3 * T i +
          48 * D i ^ 2 - 24 * D i * T i + 21)
    (hA₁ : ∀ i, |A₁ i| < (76 : ℝ) / 33)
    (hA₂ : ∀ i, |A₂ i| < (76 : ℝ) / 33)
    (hA₃ : ∀ i, |A₃ i| < (76 : ℝ) / 33)
    (hA₄ : ∀ i, |A₄ i| < (76 : ℝ) / 33) :
    False := by
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by
    dsimp only [N]
    positivity
  have hD_sq' : ∑ i, D i ^ 2 = 2 * N := by
    simpa only [N] using hD_sq
  have hDT' : ∑ i, D i * T i = N := by
    simpa only [N] using hDT
  have hscaled (c : ℝ) :
      ∑ i, c * D i * T i = c * N := by
    calc
      ∑ i, c * D i * T i = ∑ i, c * (D i * T i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = c * ∑ i, D i * T i := by rw [Finset.mul_sum]
      _ = c * N := by rw [hDT']
  have hQpoint (i : I) :
      14 * D i ^ 4 - 12 * D i ^ 3 * T i =
        14 * (D i ^ 2 - (3 : ℝ) / 7 * D i * T i -
          (11 : ℝ) / 7) ^ 2 +
            (254 : ℝ) / 7 * D i ^ 2 -
              (132 : ℝ) / 7 * D i * T i - (242 : ℝ) / 7 := by
    linear_combination
      -((18 : ℝ) / 7 * D i ^ 2) * (hT_sq_point i)
  have hQ_lower :
      (134 : ℝ) / 7 * N ≤
        ∑ i, (14 * D i ^ 4 - 12 * D i ^ 3 * T i) := by
    simp_rw [hQpoint]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hsquares :
        0 ≤ ∑ i,
          (D i ^ 2 - (3 : ℝ) / 7 * D i * T i -
            (11 : ℝ) / 7) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [hD_sq', hscaled]
    change (134 : ℝ) / 7 * N ≤
      14 * ∑ i, (D i ^ 2 - (3 : ℝ) / 7 * D i * T i -
          (11 : ℝ) / 7) ^ 2 +
        (254 : ℝ) / 7 * (2 * N) -
          (132 : ℝ) / 7 * N - N * ((242 : ℝ) / 7)
    nlinarith
  have hsum_sq :
      ∑ i, (A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2) =
        15 * N := by
    simp_rw [hphase_sq]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [hD_sq', hscaled]
    change 6 * (2 * N) + N * 7 - 4 * N = 15 * N
    ring
  have hsum_four :
      (785 : ℝ) / 7 * N ≤
        ∑ i, (A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4) := by
    calc
      (785 : ℝ) / 7 * N =
          (134 : ℝ) / 7 * N + 48 * (2 * N) - 24 * N + 21 * N := by
        ring
      _ ≤ (∑ i, (14 * D i ^ 4 - 12 * D i ^ 3 * T i)) +
            48 * (∑ i, D i ^ 2) -
              24 * (∑ i, D i * T i) + 21 * N := by
        rw [hD_sq', hDT']
        gcongr
      _ = ∑ i, (A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4) := by
        simp_rw [hphase_four]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum]
        rw [hscaled, hDT']
        dsimp only [N]
        ring
  have hupper :=
    four_phase_fourth_sum_le A₁ A₂ A₃ A₄ hA₁ hA₂ hA₃ hA₄
  rw [hsum_sq] at hupper
  norm_num at hsum_four hupper
  nlinarith

lemma unit_difference_average_contradiction
    {I : Type*} [Fintype I] [Nonempty I]
    (D T A₁ A₂ A₃ A₄ : I → ℝ) (k : ℝ)
    (hk : k = 1 ∨ k = 2)
    (hD_bound : ∀ i, -2 ≤ D i ∧ D i ≤ 2)
    (hT_bound : ∀ i, -2 ≤ T i ∧ T i ≤ 2)
    (hD_sq : ∑ i, D i ^ 2 = 2 * Fintype.card I)
    (hDT : ∑ i, D i * T i = -Fintype.card I)
    (hT_sq : ∑ i, T i ^ 2 = k * Fintype.card I)
    (hphase_sq : ∀ i,
      A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2 =
        4 * D i ^ 2 + 10 + 2 * D i * T i - T i ^ 2)
    (hphase_four : ∀ i,
      A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4 =
        4 * D i ^ 4 + 4 * D i ^ 3 * T i + 60 * D i ^ 2 -
          6 * D i ^ 2 * T i ^ 2 + 4 * D i * T i ^ 3 +
            30 - T i ^ 4)
    (hA₁ : ∀ i, |A₁ i| < (76 : ℝ) / 33)
    (hA₂ : ∀ i, |A₂ i| < (76 : ℝ) / 33)
    (hA₃ : ∀ i, |A₃ i| < (76 : ℝ) / 33)
    (hA₄ : ∀ i, |A₄ i| < (76 : ℝ) / 33) :
    False := by
  let N : ℝ := Fintype.card I
  let X : I → ℝ := fun i => D i * T i
  let U : I → ℝ := fun i => T i ^ 2
  let W : I → ℝ := fun i => D i ^ 2 + X i / 2
  have hN : 0 < N := by
    dsimp only [N]
    positivity
  have hD_sq' : ∑ i, D i ^ 2 = 2 * N := by
    simpa only [N] using hD_sq
  have hDT' : ∑ i, X i = -N := by
    simpa only [X, N] using hDT
  have hT_sq' : ∑ i, U i = k * N := by
    simpa only [U, N] using hT_sq
  have hW_sum : ∑ i, W i = (3 : ℝ) / 2 * N := by
    simp only [W, X, Finset.sum_add_distrib]
    rw [← Finset.sum_div, hD_sq', hDT']
    ring
  have hW_lower : (9 : ℝ) / 4 * N ≤ ∑ i, W i ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset I)) (f := W)
    simp only [Finset.card_univ] at hcs
    rw [hW_sum] at hcs
    dsimp only [N] at hcs ⊢
    have hcard : (0 : ℝ) < Fintype.card I := by positivity
    nlinarith
  have hX_sq (i : I) : X i ^ 2 ≤ 4 * U i := by
    have hDsq : D i ^ 2 ≤ 4 := by
      nlinarith [(hD_bound i).1, (hD_bound i).2]
    have hUsq : 0 ≤ U i := sq_nonneg _
    dsimp only [X, U]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hDsq hUsq
  have hY_sq (i : I) :
      (2 * X i - U i) ^ 2 ≤ 4 * (2 * D i - T i) ^ 2 := by
    have hTsq : T i ^ 2 ≤ 4 := by
      nlinarith [(hT_bound i).1, (hT_bound i).2]
    have hnonneg : 0 ≤ (2 * D i - T i) ^ 2 := sq_nonneg _
    dsimp only [X, U]
    have hfactor :
        (2 * (D i * T i) - T i ^ 2) ^ 2 =
          T i ^ 2 * (2 * D i - T i) ^ 2 := by ring
    rw [hfactor]
    exact mul_le_mul_of_nonneg_right hTsq hnonneg
  have hX_sum : ∑ i, X i ^ 2 ≤ 4 * k * N := by
    calc
      ∑ i, X i ^ 2 ≤ ∑ i, 4 * U i :=
        Finset.sum_le_sum fun i _ => hX_sq i
      _ = 4 * ∑ i, U i := by rw [Finset.mul_sum]
      _ = 4 * k * N := by rw [hT_sq']; ring
  have hY_sum :
      ∑ i, (2 * X i - U i) ^ 2 ≤ (48 + 4 * k) * N := by
    have hexpand (i : I) :
        4 * (2 * D i - T i) ^ 2 =
          16 * D i ^ 2 - 16 * (D i * T i) + 4 * T i ^ 2 := by
      ring
    calc
      ∑ i, (2 * X i - U i) ^ 2 ≤
          ∑ i, 4 * (2 * D i - T i) ^ 2 :=
        Finset.sum_le_sum fun i _ => hY_sq i
      _ = 16 * ∑ i, D i ^ 2 -
          16 * ∑ i, D i * T i + 4 * ∑ i, T i ^ 2 := by
        simp_rw [hexpand]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum]
      _ = (48 + 4 * k) * N := by
        rw [hD_sq', hDT, hT_sq]
        change 16 * (2 * N) - 16 * (-N) + 4 * (k * N) =
          (48 + 4 * k) * N
        ring
  have hR (i : I) :
      4 * D i ^ 4 + 4 * D i ^ 3 * T i -
          6 * D i ^ 2 * T i ^ 2 + 4 * D i * T i ^ 3 - T i ^ 4 =
        4 * W i ^ 2 - 3 * X i ^ 2 - (2 * X i - U i) ^ 2 := by
    dsimp only [W, X, U]
    ring
  have hR_lower :
      (-39 - 16 * k) * N ≤
        ∑ i, (4 * D i ^ 4 + 4 * D i ^ 3 * T i -
          6 * D i ^ 2 * T i ^ 2 + 4 * D i * T i ^ 3 - T i ^ 4) := by
    simp_rw [hR]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    nlinarith
  have hsum_sq :
      ∑ i, (A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2) =
        (16 - k) * N := by
    have hcross : ∑ i, 2 * D i * T i = -2 * N := by
      calc
        ∑ i, 2 * D i * T i =
            ∑ i, 2 * (D i * T i) := by
              apply Finset.sum_congr rfl
              intro i _
              ring
        _ = 2 * ∑ i, D i * T i := by rw [Finset.mul_sum]
        _ = -2 * N := by rw [hDT]; dsimp only [N]; ring
    simp_rw [hphase_sq]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [hD_sq', hcross, hT_sq']
    change 4 * (2 * N) + N * 10 + -2 * N - k * N =
      (16 - k) * N
    ring
  have hsum_four :
      (111 - 16 * k) * N ≤
        ∑ i, (A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4) := by
    calc
      (111 - 16 * k) * N =
          (-39 - 16 * k) * N + 60 * (2 * N) + 30 * N := by ring
      _ ≤ (∑ i, (4 * D i ^ 4 + 4 * D i ^ 3 * T i -
          6 * D i ^ 2 * T i ^ 2 + 4 * D i * T i ^ 3 - T i ^ 4)) +
            60 * (∑ i, D i ^ 2) + 30 * N := by
        rw [hD_sq']
        gcongr
      _ = ∑ i, (A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4) := by
        simp_rw [hphase_four]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum]
        dsimp only [N]
        ring
  have hphase_upper :
      ∑ i, (A₁ i ^ 4 + A₂ i ^ 4 + A₃ i ^ 4 + A₄ i ^ 4) ≤
        ((76 : ℝ) / 33) ^ 2 *
          ∑ i, (A₁ i ^ 2 + A₂ i ^ 2 + A₃ i ^ 2 + A₄ i ^ 2) := by
    rw [Finset.mul_sum]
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
  rw [hsum_sq] at hphase_upper
  rcases hk with rfl | rfl
  · norm_num at hsum_four hphase_upper
    nlinarith
  · norm_num at hsum_four hphase_upper
    nlinarith

lemma no_one_stable_five_unit_difference_pair
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m)
    {β d δ δbar : K}
    (hβ_upper : house β < (76 : ℝ) / 33)
    (hd_lower : d ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    (hδ_lower : δ ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    (hδbar_lower : δbar ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    (hd_real : d ∈ NumberField.maximalRealSubfield K)
    (hδ_root : IsOfFinOrder δ)
    (hδbar_star : ∀ φ : K →+* ℂ, φ δbar = star (φ δ))
    (ι : K →+* ℂ)
    (hd_budget : TwoPower.HasRootListBudget d 2)
    (hd_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g d)‖ ^ 2 = 2)
    (hplus_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (d + δ))‖ ^ 2 = 2)
    (s : ℝ) (hs : s = 2 ∨ s = 3)
    (hskew_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (δ - δbar))‖ ^ 2 = s)
    (hformula :
      let weight : ZMod 5 → K :=
        Cassels.squarefreeWeight (K := K) 5 m
      β = -d + weight 2 * δ + weight 3 * δbar) :
    False := by
  let weight : ZMod 5 → K :=
    Cassels.squarefreeWeight (K := K) 5 m
  change β = -d + weight 2 * δ + weight 3 * δbar at hformula
  have hweight_add (r q : ZMod 5) :
      weight (r + q) = weight r * weight q := by
    dsimp only [weight, Cassels.squarefreeWeight,
      Cassels.algebraicPhaseChar]
    rw [show (r + q) * Cassels.excludedPhase 5 m =
      r * Cassels.excludedPhase 5 m +
        q * Cassels.excludedPhase 5 m by ring,
      AddChar.map_add_eq_mul]
  have hweight_two : weight 2 = weight 1 ^ 2 := by
    rw [zmod_five_two_eq_one_add_one, hweight_add]
    ring
  have hweight_three : weight 3 = weight 1 ^ 3 := by
    rw [zmod_five_three_eq_two_add_one, hweight_add, hweight_two]
    ring
  have hweight_four : weight 4 = weight 1 ^ 4 := by
    rw [zmod_five_four_eq_two_add_two, hweight_add, hweight_two]
    ring
  have hweight_primitive : IsPrimitiveRoot (weight 1) 5 := by
    have hse :
        (1 : ZMod 5) * Cassels.excludedPhase 5 m ≠ 0 :=
      mul_ne_zero zmod_five_one_ne_zero
        (Cassels.excludedPhase_ne_zero 5 m hpm)
    have hcop :
        ((1 : ZMod 5) * Cassels.excludedPhase 5 m).val.Coprime 5 := by
      apply Nat.Coprime.symm
      apply (show Nat.Prime 5 by norm_num).coprime_iff_not_dvd.mpr
      intro hdiv
      have hval :
          ((1 : ZMod 5) * Cassels.excludedPhase 5 m).val = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt _)
      exact hse ((ZMod.val_eq_zero _).mp hval)
    dsimp only [weight, Cassels.squarefreeWeight,
      Cassels.algebraicPhaseChar]
    rw [AddChar.zmodChar_apply]
    exact
      (Cassels.algebraicPhaseRoot_isPrimitive (K := K) 5 m).pow_of_coprime
        _ hcop
  have hphase (φ : K →+* ℂ) (q : ZMod 5) (hq : q ≠ 0) :
      ‖-φ d + φ (weight (q * 2)) * φ δ +
          φ (weight (q * 3)) * φ δbar‖ <
        (76 : ℝ) / 33 := by
    obtain ⟨g, hfix, hweight⟩ :=
      SquarefreeLinear.exists_fixing_aut_weight_dilate
        (K := K) 5 m hpm q hq
    have hmap :
        φ (g β) =
          -φ d + φ (weight (q * 2)) * φ δ +
            φ (weight (q * 3)) * φ δbar := by
      calc
        φ (g β) =
            φ (g (-d + weight 2 * δ + weight 3 * δbar)) := by
              rw [hformula]
        _ = _ := by
          simp only [map_add, map_neg, map_mul]
          rw [hfix d hd_lower, hfix δ hδ_lower,
            hfix δbar hδbar_lower, hweight 2, hweight 3]
    have hnorm :=
      Helpers.embedding_norm_lt_of_house_lt hβ_upper
        (φ.comp g.toRingHom)
    change ‖φ (g β)‖ < (76 : ℝ) / 33 at hnorm
    rwa [hmap] at hnorm
  obtain ⟨u, hu, hdu⟩ :=
    SmallOddSquarefree.trace_representation_of_real_rootListBudget_two
      hd_real ι hd_budget hd_moment
  let G := K ≃ₐ[ℚ] K
  let φ : G → K →+* ℂ := fun g => ι.comp g.toRingHom
  let y : G → ℂ := fun g => φ g (weight 1)
  let z : G → ℂ := fun g => φ g δ
  let D : G → ℝ := fun g => (φ g d).re
  let T : G → ℝ := fun g => (z g + star (z g)).re
  let A₁c : G → ℂ := fun g =>
    -(D g : ℂ) + y g ^ 2 * z g + y g ^ 3 * star (z g)
  let A₂c : G → ℂ := fun g =>
    -(D g : ℂ) + y g ^ 4 * z g + y g * star (z g)
  let A₃c : G → ℂ := fun g =>
    -(D g : ℂ) + y g * z g + y g ^ 4 * star (z g)
  let A₄c : G → ℂ := fun g =>
    -(D g : ℂ) + y g ^ 3 * z g + y g ^ 2 * star (z g)
  let A₁ : G → ℝ := fun g => (A₁c g).re
  let A₂ : G → ℝ := fun g => (A₂c g).re
  let A₃ : G → ℝ := fun g => (A₃c g).re
  let A₄ : G → ℝ := fun g => (A₄c g).re
  have hy (g : G) : IsPrimitiveRoot (y g) 5 :=
    hweight_primitive.map_of_injective (φ g).injective
  have hz (g : G) : Complex.normSq (z g) = 1 := by
    rw [Complex.normSq_eq_norm_sq,
      RootGeometry.embedding_norm_eq_one_of_isOfFinOrder (φ g) hδ_root]
    norm_num
  have hdmap (g : G) : φ g d = (D g : ℂ) := by
    exact (Complex.conj_eq_iff_re.mp
      (Helpers.embedding_fixed_by_conj_of_mem_maximalRealSubfield
        hd_real (φ g))).symm
  have hδbarmap (g : G) : φ g δbar = star (z g) := by
    simpa only [z] using hδbar_star (φ g)
  have hD_bound (g : G) : -2 ≤ D g ∧ D g ≤ 2 := by
    have hu_norm :
        ‖φ g u‖ = 1 :=
      RootGeometry.embedding_norm_eq_one_of_isOfFinOrder (φ g) hu
    have hu_inv :
        IsOfFinOrder u⁻¹ := RootGeometry.inv_isOfFinOrder hu
    have hu_inv_norm :
        ‖φ g u⁻¹‖ = 1 :=
      RootGeometry.embedding_norm_eq_one_of_isOfFinOrder (φ g) hu_inv
    have hd_norm : ‖φ g d‖ ≤ 2 := by
      rw [hdu, map_add]
      calc
        ‖φ g u + φ g u⁻¹‖ ≤ ‖φ g u‖ + ‖φ g u⁻¹‖ :=
          norm_add_le _ _
        _ = 2 := by rw [hu_norm, hu_inv_norm]; norm_num
    rw [hdmap] at hd_norm
    norm_num at hd_norm
    exact abs_le.mp hd_norm
  have hT_bound (g : G) : -2 ≤ T g ∧ T g ≤ 2 := by
    have hzg := hz g
    rw [Complex.normSq_apply] at hzg
    have hTre : T g = 2 * (z g).re := by
      dsimp only [T]
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
      ring
    constructor <;> rw [hTre] <;>
      nlinarith [sq_nonneg ((z g).re - 1), sq_nonneg ((z g).re + 1),
        sq_nonneg (z g).im, hzg]
  have hDpoint (g : G) : ‖ι (g d)‖ ^ 2 = D g ^ 2 := by
    change ‖φ g d‖ ^ 2 = D g ^ 2
    rw [hdmap, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hplus_point (g : G) :
      ‖ι (g (d + δ))‖ ^ 2 =
        D g ^ 2 + 1 + D g * T g := by
    change ‖φ g (d + δ)‖ ^ 2 = _
    rw [map_add, hdmap, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    have hzg := hz g
    rw [Complex.normSq_apply] at hzg
    dsimp only [T, z]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_add, Complex.star_def, Complex.conj_re]
    nlinarith
  have hskew_point (g : G) :
      ‖ι (g (δ - δbar))‖ ^ 2 = 4 - T g ^ 2 := by
    change ‖φ g (δ - δbar)‖ ^ 2 = _
    rw [map_sub, hδbarmap, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    have hzg := hz g
    rw [Complex.normSq_apply] at hzg
    dsimp only [T, z]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    nlinarith
  have hcard : (Fintype.card G : ℝ) ≠ 0 := by positivity
  have hD_sq : ∑ g : G, D g ^ 2 = 2 * Fintype.card G := by
    have hm := hd_moment
    simp_rw [hDpoint] at hm
    field_simp [hcard] at hm
    nlinarith
  have hDT : ∑ g : G, D g * T g = -Fintype.card G := by
    have hm := hplus_moment
    simp_rw [hplus_point] at hm
    simp only [Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hm
    field_simp [hcard] at hm
    nlinarith [hD_sq]
  have hT_sq :
      ∑ g : G, T g ^ 2 = (4 - s) * Fintype.card G := by
    have hm := hskew_moment
    simp_rw [hskew_point] at hm
    simp only [Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hm
    field_simp [hcard] at hm
    nlinarith
  have hstar_y (g : G) : star (y g) = y g ^ 4 :=
    SmallFiveFourier.primitive_five_unit_star (hy g)
  have hy5 (g : G) : y g ^ 5 = 1 := (hy g).pow_eq_one
  have hstar_y2 (g : G) : star (y g ^ 2) = y g ^ 3 := by
    rw [star_pow, hstar_y]
    calc
      (y g ^ 4) ^ 2 = y g ^ 5 * y g ^ 3 := by ring
      _ = y g ^ 3 := by rw [hy5, one_mul]
  have hstar_y3 (g : G) : star (y g ^ 3) = y g ^ 2 := by
    rw [star_pow, hstar_y]
    calc
      (y g ^ 4) ^ 3 = (y g ^ 5) ^ 2 * y g ^ 2 := by ring
      _ = y g ^ 2 := by rw [hy5, one_pow, one_mul]
  have hstar_y4 (g : G) : star (y g ^ 4) = y g := by
    rw [star_pow, hstar_y]
    calc
      (y g ^ 4) ^ 4 = (y g ^ 5) ^ 3 * y g := by ring
      _ = y g := by rw [hy5, one_pow, one_mul]
  have hTstar (g : G) :
      star (z g + star (z g)) = z g + star (z g) := by
    rw [star_add, star_star]
    ring
  have hstar_D (g : G) : star (D g : ℂ) = (D g : ℂ) := by simp
  have hA₁star (g : G) : star (A₁c g) = A₁c g := by
    dsimp only [A₁c]
    rw [star_add, star_add, star_neg, star_mul, star_mul,
      hstar_D, hstar_y2, hstar_y3, star_star]
    ring
  have hA₂star (g : G) : star (A₂c g) = A₂c g := by
    dsimp only [A₂c]
    rw [star_add, star_add, star_neg, star_mul, star_mul,
      hstar_D, hstar_y, hstar_y4, star_star]
    ring
  have hA₃star (g : G) : star (A₃c g) = A₃c g := by
    dsimp only [A₃c]
    rw [star_add, star_add, star_neg, star_mul, star_mul,
      hstar_D, hstar_y, hstar_y4, star_star]
    ring
  have hA₄star (g : G) : star (A₄c g) = A₄c g := by
    dsimp only [A₄c]
    rw [star_add, star_add, star_neg, star_mul, star_mul,
      hstar_D, hstar_y2, hstar_y3, star_star]
    ring
  have hTeq (g : G) :
      z g + star (z g) = ((T g : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp (hTstar g)).symm
  have hA₁eq (g : G) : A₁c g = ((A₁ g : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp (hA₁star g)).symm
  have hA₂eq (g : G) : A₂c g = ((A₂ g : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp (hA₂star g)).symm
  have hA₃eq (g : G) : A₃c g = ((A₃ g : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp (hA₃star g)).symm
  have hA₄eq (g : G) : A₄c g = ((A₄ g : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp (hA₄star g)).symm
  have hphase_sq (g : G) :
      A₁ g ^ 2 + A₂ g ^ 2 + A₃ g ^ 2 + A₄ g ^ 2 =
        4 * D g ^ 2 + 10 + 2 * D g * T g - T g ^ 2 := by
    have h :=
      primitive_five_unit_difference_square_identity
        (hy g) (hz g) (D g)
    dsimp only at h
    change A₁c g ^ 2 + A₂c g ^ 2 + A₃c g ^ 2 + A₄c g ^ 2 =
      4 * (D g : ℂ) ^ 2 + 10 +
        2 * (D g : ℂ) * (z g + star (z g)) -
          (z g + star (z g)) ^ 2 at h
    rw [hA₁eq, hA₂eq, hA₃eq, hA₄eq, hTeq] at h
    exact_mod_cast h
  have hphase_four (g : G) :
      A₁ g ^ 4 + A₂ g ^ 4 + A₃ g ^ 4 + A₄ g ^ 4 =
        4 * D g ^ 4 + 4 * D g ^ 3 * T g + 60 * D g ^ 2 -
          6 * D g ^ 2 * T g ^ 2 + 4 * D g * T g ^ 3 +
            30 - T g ^ 4 := by
    have h :=
      primitive_five_unit_difference_fourth_identity
        (hy g) (hz g) (D g)
    dsimp only at h
    change A₁c g ^ 4 + A₂c g ^ 4 + A₃c g ^ 4 + A₄c g ^ 4 =
      4 * (D g : ℂ) ^ 4 +
        4 * (D g : ℂ) ^ 3 * (z g + star (z g)) +
        60 * (D g : ℂ) ^ 2 -
        6 * (D g : ℂ) ^ 2 * (z g + star (z g)) ^ 2 +
        4 * (D g : ℂ) * (z g + star (z g)) ^ 3 +
        30 - (z g + star (z g)) ^ 4 at h
    rw [hA₁eq, hA₂eq, hA₃eq, hA₄eq, hTeq] at h
    exact_mod_cast h
  apply unit_difference_average_contradiction
    D T A₁ A₂ A₃ A₄ (4 - s)
  · rcases hs with rfl | rfl
    · right
      norm_num
    · left
      norm_num
  · exact hD_bound
  · exact hT_bound
  · exact hD_sq
  · exact hDT
  · exact hT_sq
  · exact hphase_sq
  · exact hphase_four
  · intro g
    have hq := hphase (φ g) 1 zmod_five_one_ne_zero
    simp only [one_mul] at hq
    rw [hdmap g, hδbarmap g, hweight_two, hweight_three,
      map_pow, map_pow] at hq
    change ‖A₁c g‖ < (76 : ℝ) / 33 at hq
    change |(A₁c g).re| < (76 : ℝ) / 33
    exact (Complex.abs_re_le_norm _).trans_lt hq
  · intro g
    have hq := hphase (φ g) 2 zmod_five_two_ne_zero
    rw [zmod_five_two_mul_two, zmod_five_two_mul_three] at hq
    rw [hdmap g, hδbarmap g, hweight_four, map_pow] at hq
    change ‖A₂c g‖ < (76 : ℝ) / 33 at hq
    change |(A₂c g).re| < (76 : ℝ) / 33
    exact (Complex.abs_re_le_norm _).trans_lt hq
  · intro g
    have hq := hphase (φ g) 3 zmod_five_three_ne_zero
    rw [zmod_five_three_mul_two, zmod_five_three_mul_three] at hq
    rw [hdmap g, hδbarmap g, hweight_four, map_pow] at hq
    change ‖A₃c g‖ < (76 : ℝ) / 33 at hq
    change |(A₃c g).re| < (76 : ℝ) / 33
    exact (Complex.abs_re_le_norm _).trans_lt hq
  · intro g
    have hq := hphase (φ g) 4 zmod_five_four_ne_zero
    rw [zmod_five_four_mul_two, zmod_five_four_mul_three] at hq
    rw [hdmap g, hδbarmap g, hweight_two, hweight_three,
      map_pow, map_pow] at hq
    change ‖A₄c g‖ < (76 : ℝ) / 33 at hq
    change |(A₄c g).re| < (76 : ℝ) / 33
    exact (Complex.abs_re_le_norm _).trans_lt hq

lemma no_one_stable_five_mixed_pair
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m)
    {β d e ebar δ η : K}
    (hβ_upper : house β < (76 : ℝ) / 33)
    (hd_lower : d ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    (he_lower : e ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    (hebar_lower : ebar ∈ Cassels.lowerCyclotomicField (K := K) 5 m)
    (hd_real : d ∈ NumberField.maximalRealSubfield K)
    (hebar_star : ∀ ψ : K →+* ℂ, ψ ebar = star (ψ e))
    (ι : K →+* ℂ) (a b : ℝ)
    (hcase :
      (a = 1 ∧ b = 2 ∧ IsOfFinOrder d) ∨
        (a = 2 ∧ b = 1 ∧ IsOfFinOrder e))
    (hd_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g d)‖ ^ 2 = a)
    (he_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g e)‖ ^ 2 = b)
    (hδ : δ = e - d)
    (hδ_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g δ)‖ ^ 2 = 2)
    (hη : η = e - ebar) (hη_root : IsOfFinOrder η)
    (hformula :
      let weight : ZMod 5 → K :=
        Cassels.squarefreeWeight (K := K) 5 m
      β = (weight 1 + weight 4) * d +
        weight 2 * e + weight 3 * ebar) :
    False := by
  let weight : ZMod 5 → K :=
    Cassels.squarefreeWeight (K := K) 5 m
  change β = (weight 1 + weight 4) * d +
    weight 2 * e + weight 3 * ebar at hformula
  have hweight_add (r q : ZMod 5) :
      weight (r + q) = weight r * weight q := by
    dsimp only [weight, Cassels.squarefreeWeight,
      Cassels.algebraicPhaseChar]
    rw [show (r + q) * Cassels.excludedPhase 5 m =
      r * Cassels.excludedPhase 5 m +
        q * Cassels.excludedPhase 5 m by ring,
      AddChar.map_add_eq_mul]
  have hweight_two : weight 2 = weight 1 ^ 2 := by
    rw [zmod_five_two_eq_one_add_one, hweight_add]
    ring
  have hweight_three : weight 3 = weight 1 ^ 3 := by
    rw [zmod_five_three_eq_two_add_one, hweight_add, hweight_two]
    ring
  have hweight_four : weight 4 = weight 1 ^ 4 := by
    rw [zmod_five_four_eq_two_add_two, hweight_add, hweight_two]
    ring
  have hweight_primitive : IsPrimitiveRoot (weight 1) 5 := by
    have hse :
        (1 : ZMod 5) * Cassels.excludedPhase 5 m ≠ 0 :=
      mul_ne_zero zmod_five_one_ne_zero
        (Cassels.excludedPhase_ne_zero 5 m hpm)
    have hcop :
        ((1 : ZMod 5) * Cassels.excludedPhase 5 m).val.Coprime 5 := by
      apply Nat.Coprime.symm
      apply (show Nat.Prime 5 by norm_num).coprime_iff_not_dvd.mpr
      intro hdiv
      have hval :
          ((1 : ZMod 5) * Cassels.excludedPhase 5 m).val = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt _)
      exact hse ((ZMod.val_eq_zero _).mp hval)
    dsimp only [weight, Cassels.squarefreeWeight,
      Cassels.algebraicPhaseChar]
    rw [AddChar.zmodChar_apply]
    exact
      (Cassels.algebraicPhaseRoot_isPrimitive (K := K) 5 m).pow_of_coprime
        _ hcop
  have hphase (ψ : K →+* ℂ) (q : ZMod 5) (hq : q ≠ 0) :
      ‖(ψ (weight (q * 1)) + ψ (weight (q * 4))) * ψ d +
          ψ (weight (q * 2)) * ψ e +
          ψ (weight (q * 3)) * ψ ebar‖ <
        (76 : ℝ) / 33 := by
    obtain ⟨g, hfix, hweight⟩ :=
      SquarefreeLinear.exists_fixing_aut_weight_dilate
        (K := K) 5 m hpm q hq
    have hmap :
        ψ (g β) =
          (ψ (weight (q * 1)) + ψ (weight (q * 4))) * ψ d +
            ψ (weight (q * 2)) * ψ e +
            ψ (weight (q * 3)) * ψ ebar := by
      calc
        ψ (g β) =
            ψ (g ((weight 1 + weight 4) * d +
              weight 2 * e + weight 3 * ebar)) := by rw [hformula]
        _ = _ := by
          simp only [map_add, map_mul]
          rw [hfix d hd_lower, hfix e he_lower, hfix ebar hebar_lower,
            hweight 1, hweight 4, hweight 2, hweight 3]
    have hnorm :=
      Helpers.embedding_norm_lt_of_house_lt hβ_upper
        (ψ.comp g.toRingHom)
    change ‖ψ (g β)‖ < (76 : ℝ) / 33 at hnorm
    rwa [hmap] at hnorm
  let G := K ≃ₐ[ℚ] K
  let φ : G → K →+* ℂ := fun g => ι.comp g.toRingHom
  let y : G → ℂ := fun g => φ g (weight 1)
  let z : G → ℂ := fun g => φ g e
  let D : G → ℝ := fun g => (φ g d).re
  let T : G → ℝ := fun g => (z g + star (z g)).re
  let R : G → ℝ := fun g => Complex.normSq (z g)
  let A₁c : G → ℂ := fun g =>
    (y g + y g ^ 4) * D g +
      y g ^ 2 * z g + y g ^ 3 * star (z g)
  let A₂c : G → ℂ := fun g =>
    (y g ^ 2 + y g ^ 3) * D g +
      y g ^ 4 * z g + y g * star (z g)
  let A₃c : G → ℂ := fun g =>
    (y g ^ 3 + y g ^ 2) * D g +
      y g * z g + y g ^ 4 * star (z g)
  let A₄c : G → ℂ := fun g =>
    (y g ^ 4 + y g) * D g +
      y g ^ 3 * z g + y g ^ 2 * star (z g)
  let A₁ : G → ℝ := fun g => (A₁c g).re
  let A₂ : G → ℝ := fun g => (A₂c g).re
  let A₃ : G → ℝ := fun g => (A₃c g).re
  let A₄ : G → ℝ := fun g => (A₄c g).re
  have hy (g : G) : IsPrimitiveRoot (y g) 5 :=
    hweight_primitive.map_of_injective (φ g).injective
  have hdmap (g : G) : φ g d = (D g : ℂ) := by
    exact (Complex.conj_eq_iff_re.mp
      (Helpers.embedding_fixed_by_conj_of_mem_maximalRealSubfield
        hd_real (φ g))).symm
  have hebarmap (g : G) : φ g ebar = star (z g) := by
    simpa only [z] using hebar_star (φ g)
  have hηmap (g : G) : ι (g η) = z g - star (z g) := by
    change φ g η = φ g e - star (φ g e)
    rw [hη, map_sub, hebarmap]
  have hηpoint (g : G) :
      Complex.normSq (z g - star (z g)) = 1 := by
    rw [← hηmap, Complex.normSq_eq_norm_sq]
    change ‖φ g η‖ ^ 2 = 1
    rw [RootGeometry.embedding_norm_eq_one_of_isOfFinOrder
      (φ g) hη_root]
    norm_num
  have hDpoint (g : G) : ‖ι (g d)‖ ^ 2 = D g ^ 2 := by
    change ‖φ g d‖ ^ 2 = D g ^ 2
    rw [hdmap, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hEpoint (g : G) : ‖ι (g e)‖ ^ 2 = R g := by
    change ‖z g‖ ^ 2 = Complex.normSq (z g)
    rw [Complex.normSq_eq_norm_sq]
  have hδpoint (g : G) :
      ‖ι (g δ)‖ ^ 2 =
        R g + D g ^ 2 - D g * T g := by
    change ‖φ g δ‖ ^ 2 = _
    rw [hδ, map_sub, hdmap, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    dsimp only [R, T, z]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero, Complex.add_re, Complex.star_def,
      Complex.conj_re]
    rw [Complex.normSq_apply]
    ring
  have hRTpoint (g : G) : 4 * R g = T g ^ 2 + 1 := by
    have hskew := hηpoint g
    rw [Complex.normSq_apply] at hskew
    dsimp only [R, T]
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im] at hskew ⊢
    nlinarith
  have hstar_y (g : G) : star (y g) = y g ^ 4 :=
    SmallFiveFourier.primitive_five_unit_star (hy g)
  have hy5 (g : G) : y g ^ 5 = 1 := (hy g).pow_eq_one
  have hstar_y2 (g : G) : star (y g ^ 2) = y g ^ 3 := by
    rw [star_pow, hstar_y]
    calc
      (y g ^ 4) ^ 2 = y g ^ 5 * y g ^ 3 := by ring
      _ = y g ^ 3 := by rw [hy5, one_mul]
  have hstar_y3 (g : G) : star (y g ^ 3) = y g ^ 2 := by
    rw [star_pow, hstar_y]
    calc
      (y g ^ 4) ^ 3 = (y g ^ 5) ^ 2 * y g ^ 2 := by ring
      _ = y g ^ 2 := by rw [hy5, one_pow, one_mul]
  have hstar_y4 (g : G) : star (y g ^ 4) = y g := by
    rw [star_pow, hstar_y]
    calc
      (y g ^ 4) ^ 4 = (y g ^ 5) ^ 3 * y g := by ring
      _ = y g := by rw [hy5, one_pow, one_mul]
  have hTstar (g : G) :
      star (z g + star (z g)) = z g + star (z g) := by
    rw [star_add, star_star]
    ring
  have hstar_D (g : G) : star (D g : ℂ) = (D g : ℂ) := by simp
  have hA₁star (g : G) : star (A₁c g) = A₁c g := by
    dsimp only [A₁c]
    rw [star_add, star_add, star_mul, star_mul, star_mul, star_add,
      hstar_y g, hstar_y2 g, hstar_y3 g, hstar_y4 g, hstar_D, star_star]
    ring
  have hA₂star (g : G) : star (A₂c g) = A₂c g := by
    dsimp only [A₂c]
    rw [star_add, star_add, star_mul, star_mul, star_mul, star_add,
      hstar_y g, hstar_y2 g, hstar_y3 g, hstar_y4 g, hstar_D, star_star]
    ring
  have hA₃star (g : G) : star (A₃c g) = A₃c g := by
    dsimp only [A₃c]
    rw [star_add, star_add, star_mul, star_mul, star_mul, star_add,
      hstar_y g, hstar_y2 g, hstar_y3 g, hstar_y4 g, hstar_D, star_star]
    ring
  have hA₄star (g : G) : star (A₄c g) = A₄c g := by
    dsimp only [A₄c]
    rw [star_add, star_add, star_mul, star_mul, star_mul, star_add,
      hstar_y g, hstar_y2 g, hstar_y3 g, hstar_y4 g, hstar_D, star_star]
    ring
  have hTeq (g : G) :
      z g + star (z g) = ((T g : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp (hTstar g)).symm
  have hReq (g : G) :
      z g * star (z g) = ((R g : ℝ) : ℂ) := by
    calc
      z g * star (z g) = star (z g) * z g := mul_comm _ _
      _ = ((Complex.normSq (z g) : ℝ) : ℂ) :=
        Complex.normSq_eq_conj_mul_self.symm
      _ = ((R g : ℝ) : ℂ) := rfl
  have hA₁eq (g : G) : A₁c g = ((A₁ g : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp (hA₁star g)).symm
  have hA₂eq (g : G) : A₂c g = ((A₂ g : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp (hA₂star g)).symm
  have hA₃eq (g : G) : A₃c g = ((A₃ g : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp (hA₃star g)).symm
  have hA₄eq (g : G) : A₄c g = ((A₄ g : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp (hA₄star g)).symm
  have hphase_sq (g : G) :
      A₁ g ^ 2 + A₂ g ^ 2 + A₃ g ^ 2 + A₄ g ^ 2 =
        6 * D g ^ 2 + 10 * R g -
          4 * D g * T g - T g ^ 2 := by
    have h :=
      primitive_five_two_pair_square_general_identity (hy g) (D g) (z := z g)
    dsimp only at h
    change A₁c g ^ 2 + A₂c g ^ 2 + A₃c g ^ 2 + A₄c g ^ 2 =
      6 * (D g : ℂ) ^ 2 + 10 * (z g * star (z g)) -
        4 * (D g : ℂ) * (z g + star (z g)) -
          (z g + star (z g)) ^ 2 at h
    rw [hA₁eq, hA₂eq, hA₃eq, hA₄eq, hReq, hTeq] at h
    exact_mod_cast h
  have hphase_four (g : G) :
      A₁ g ^ 4 + A₂ g ^ 4 + A₃ g ^ 4 + A₄ g ^ 4 =
        14 * D g ^ 4 - 12 * D g ^ 3 * T g +
          120 * D g ^ 2 * R g - 24 * D g ^ 2 * T g ^ 2 +
            12 * D g * T g ^ 3 - 60 * D g * R g * T g +
              30 * R g ^ 2 - T g ^ 4 := by
    have h :=
      primitive_five_two_pair_fourth_general_identity
        (hy g) (D g) (z := z g)
    dsimp only at h
    change A₁c g ^ 4 + A₂c g ^ 4 + A₃c g ^ 4 + A₄c g ^ 4 =
      14 * (D g : ℂ) ^ 4 -
        12 * (D g : ℂ) ^ 3 * (z g + star (z g)) +
        120 * (D g : ℂ) ^ 2 * (z g * star (z g)) -
        24 * (D g : ℂ) ^ 2 * (z g + star (z g)) ^ 2 +
        12 * (D g : ℂ) * (z g + star (z g)) ^ 3 -
        60 * (D g : ℂ) * (z g * star (z g)) *
          (z g + star (z g)) +
        30 * (z g * star (z g)) ^ 2 -
          (z g + star (z g)) ^ 4 at h
    rw [hA₁eq, hA₂eq, hA₃eq, hA₄eq, hReq, hTeq] at h
    exact_mod_cast h
  have hcard : (Fintype.card G : ℝ) ≠ 0 := by positivity
  have hDsum : ∑ g : G, D g ^ 2 = a * Fintype.card G := by
    have hm := hd_moment
    simp_rw [hDpoint] at hm
    field_simp [hcard] at hm
    nlinarith
  have hRsum : ∑ g : G, R g = b * Fintype.card G := by
    have hm := he_moment
    simp_rw [hEpoint] at hm
    field_simp [hcard] at hm
    nlinarith
  have hδsum :
      ∑ g : G, (R g + D g ^ 2 - D g * T g) =
        2 * Fintype.card G := by
    have hm := hδ_moment
    simp_rw [hδpoint] at hm
    field_simp [hcard] at hm
    nlinarith
  have hphase_bound :
      (∀ g, |A₁ g| < (76 : ℝ) / 33) ∧
      (∀ g, |A₂ g| < (76 : ℝ) / 33) ∧
      (∀ g, |A₃ g| < (76 : ℝ) / 33) ∧
      (∀ g, |A₄ g| < (76 : ℝ) / 33) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g
      have hq := hphase (φ g) 1 zmod_five_one_ne_zero
      simp only [one_mul] at hq
      rw [hdmap g, hebarmap g, hweight_two, hweight_three,
        hweight_four, map_pow] at hq
      simp only [map_pow] at hq
      exact (Complex.abs_re_le_norm _).trans_lt hq
    · intro g
      have hq := hphase (φ g) 2 zmod_five_two_ne_zero
      rw [zmod_five_two_mul_one, zmod_five_two_mul_four,
        zmod_five_two_mul_two, zmod_five_two_mul_three] at hq
      rw [hdmap g, hebarmap g, hweight_two, hweight_three,
        hweight_four, map_pow] at hq
      simp only [map_pow] at hq
      exact (Complex.abs_re_le_norm _).trans_lt hq
    · intro g
      have hq := hphase (φ g) 3 zmod_five_three_ne_zero
      rw [zmod_five_three_mul_one, zmod_five_three_mul_four,
        zmod_five_three_mul_two, zmod_five_three_mul_three] at hq
      rw [hdmap g, hebarmap g, hweight_two, hweight_three,
        hweight_four, map_pow] at hq
      simp only [map_pow] at hq
      exact (Complex.abs_re_le_norm _).trans_lt hq
    · intro g
      have hq := hphase (φ g) 4 zmod_five_four_ne_zero
      rw [zmod_five_four_mul_one, zmod_five_four_mul_four,
        zmod_five_four_mul_two, zmod_five_four_mul_three] at hq
      rw [hdmap g, hebarmap g, hweight_two, hweight_three,
        hweight_four, map_pow] at hq
      simp only [map_pow] at hq
      exact (Complex.abs_re_le_norm _).trans_lt hq
  rcases hcase with ⟨rfl, rfl, hd_root⟩ | ⟨rfl, rfl, he_root⟩
  · let U : G → ℝ := fun g => D g * T g
    have hDone (g : G) : D g ^ 2 = 1 := by
      rw [← hDpoint]
      change ‖φ g d‖ ^ 2 = 1
      rw [RootGeometry.embedding_norm_eq_one_of_isOfFinOrder
        (φ g) hd_root]
      norm_num
    have hDTsum :
        ∑ g : G, D g * T g = Fintype.card G := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hδsum
      rw [hDsum, hRsum] at hδsum
      norm_num at hδsum
      nlinarith
    have hTsqsum :
        ∑ g : G, T g ^ 2 = 7 * Fintype.card G := by
      have hsum :
          ∑ g : G, 4 * R g = ∑ g : G, (T g ^ 2 + 1) := by
        apply Finset.sum_congr rfl
        intro g _
        exact hRTpoint g
      simp only [Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hsum
      rw [hRsum] at hsum
      norm_num at hsum
      nlinarith
    have hUsum : ∑ g : G, U g = Fintype.card G := by
      simpa only [U] using hDTsum
    have hUsqsum :
        ∑ g : G, U g ^ 2 = 7 * Fintype.card G := by
      calc
        ∑ g : G, U g ^ 2 = ∑ g : G, T g ^ 2 := by
          apply Finset.sum_congr rfl
          intro g _
          dsimp only [U]
          rw [mul_pow, hDone, one_mul]
        _ = _ := hTsqsum
    apply mixed_left_average_contradiction
      U A₁ A₂ A₃ A₄ hUsum hUsqsum
    · intro g
      rw [hphase_sq g]
      have hR : R g = (T g ^ 2 + 1) / 4 := by
        linarith [hRTpoint g]
      have hU2 : U g ^ 2 = T g ^ 2 := by
        dsimp only [U]
        rw [mul_pow, hDone, one_mul]
      rw [hR, hDone]
      nlinarith
    · intro g
      rw [hphase_four g]
      have hR : R g = (T g ^ 2 + 1) / 4 := by
        linarith [hRTpoint g]
      have hD3 : D g ^ 3 = D g := by
        calc
          D g ^ 3 = D g ^ 2 * D g := by ring
          _ = D g := by rw [hDone]; ring
      have hD4 : D g ^ 4 = 1 := by
        calc
          D g ^ 4 = (D g ^ 2) ^ 2 := by ring
          _ = 1 := by rw [hDone]; norm_num
      have hU2 : U g ^ 2 = T g ^ 2 := by
        dsimp only [U]
        rw [mul_pow, hDone, one_mul]
      have hU3 : U g ^ 3 = D g * T g ^ 3 := by
        dsimp only [U]
        calc
          (D g * T g) ^ 3 = D g ^ 3 * T g ^ 3 := mul_pow _ _ _
          _ = D g * T g ^ 3 := by rw [hD3]
      have hU4 : U g ^ 4 = T g ^ 4 := by
        dsimp only [U]
        calc
          (D g * T g) ^ 4 = D g ^ 4 * T g ^ 4 := mul_pow _ _ _
          _ = T g ^ 4 := by rw [hD4, one_mul]
      rw [hR, hDone, hD3, hD4, hU2, hU3, hU4]
      dsimp only [U]
      ring
    · exact hphase_bound.1
    · exact hphase_bound.2.1
    · exact hphase_bound.2.2.1
    · exact hphase_bound.2.2.2
  · have hRone (g : G) : R g = 1 := by
      rw [← hEpoint]
      change ‖φ g e‖ ^ 2 = 1
      rw [RootGeometry.embedding_norm_eq_one_of_isOfFinOrder
        (φ g) he_root]
      norm_num
    have hTone (g : G) : T g ^ 2 = 3 := by
      nlinarith [hRTpoint g, hRone g]
    have hDTsum :
        ∑ g : G, D g * T g = Fintype.card G := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hδsum
      rw [hDsum, hRsum] at hδsum
      norm_num at hδsum
      nlinarith
    apply mixed_right_average_contradiction
      D T A₁ A₂ A₃ A₄ hTone
    · simpa only using hDsum
    · exact hDTsum
    · intro g
      rw [hphase_sq g, hRone g, hTone g]
      ring
    · intro g
      rw [hphase_four g, hRone g, hTone g]
      have hT3 : T g ^ 3 = 3 * T g := by
        calc
          T g ^ 3 = T g ^ 2 * T g := by ring
          _ = 3 * T g := by rw [hTone]
      have hT4 : T g ^ 4 = 9 := by
        calc
          T g ^ 4 = (T g ^ 2) ^ 2 := by ring
          _ = 9 := by rw [hTone]; norm_num
      rw [hT3, hT4]
      ring
    · exact hphase_bound.1
    · exact hphase_bound.2.1
    · exact hphase_bound.2.2.1
    · exact hphase_bound.2.2.2

lemma no_one_stable_coefficient_pair_of_mixed_moments
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 5,
        IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 5 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (h₁ : Cassels.squarefreeCoeff (K := K) 5 m f 4 =
      Cassels.squarefreeCoeff (K := K) 5 m f 1)
    (h₁₀ : Cassels.squarefreeCoeff (K := K) 5 m f 1 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 0)
    (h₂₀ : Cassels.squarefreeCoeff (K := K) 5 m f 2 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 0)
    (h₂₃ : Cassels.squarefreeCoeff (K := K) 5 m f 2 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 3)
    (a b : ℝ)
    (hcase : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1))
    (hd_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K,
            ‖ι (g (Cassels.squarefreeCoeff (K := K) 5 m f 1 -
              Cassels.squarefreeCoeff (K := K) 5 m f 0))‖ ^ 2 = a)
    (he_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K,
            ‖ι (g (Cassels.squarefreeCoeff (K := K) 5 m f 2 -
              Cassels.squarefreeCoeff (K := K) 5 m f 0))‖ ^ 2 = b)
    (hδ_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K,
            ‖ι (g ((Cassels.squarefreeCoeff (K := K) 5 m f 2 -
              Cassels.squarefreeCoeff (K := K) 5 m f 0) -
              (Cassels.squarefreeCoeff (K := K) 5 m f 1 -
                Cassels.squarefreeCoeff (K := K) 5 m f 0)))‖ ^ 2 = 2)
    (hη_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K,
            ‖ι (g (Cassels.squarefreeCoeff (K := K) 5 m f 2 -
              Cassels.squarefreeCoeff (K := K) 5 m f 3))‖ ^ 2 = 1) :
    False := by
  let coeff : ZMod 5 → K :=
    Cassels.squarefreeCoeff (K := K) 5 m f
  let weight : ZMod 5 → K :=
    Cassels.squarefreeWeight (K := K) 5 m
  let d : K := coeff 1 - coeff 0
  let e : K := coeff 2 - coeff 0
  let ebar : K := coeff 3 - coeff 0
  let δ : K := e - d
  let η : K := e - ebar
  have hd_int : IsIntegral ℤ d := by
    dsimp only [d, coeff]
    exact (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 1).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 0)
  have he_int : IsIntegral ℤ e := by
    dsimp only [e, coeff]
    exact (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 2).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 0)
  have hη_int : IsIntegral ℤ η := by
    dsimp only [η, e, ebar, coeff]
    simpa only [sub_sub_sub_cancel_right] using
      (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 2).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 3)
  have hd_lower :
      d ∈ Cassels.lowerCyclotomicField (K := K) 5 m := by
    dsimp only [d, coeff]
    exact sub_mem
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 1)
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 0)
  have he_lower :
      e ∈ Cassels.lowerCyclotomicField (K := K) 5 m := by
    dsimp only [e, coeff]
    exact sub_mem
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 2)
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 0)
  have hebar_lower :
      ebar ∈ Cassels.lowerCyclotomicField (K := K) 5 m := by
    dsimp only [ebar, coeff]
    exact sub_mem
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 3)
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 0)
  have hd_ne : d ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [coeff] using h₁₀)
  have he_ne : e ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [coeff] using h₂₀)
  have hη_ne : η ≠ 0 := by
    intro hzero
    apply h₂₃
    dsimp only [η, e, ebar, coeff] at hzero
    exact sub_eq_zero.mp (by linear_combination hzero)
  have hd_real : d ∈ NumberField.maximalRealSubfield K := by
    rw [NumberField.mem_maximalRealSubfield_iff]
    intro ψ
    have hstar :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        5 m hpm f hβ hβ_real ψ 1 0
    dsimp only [d, coeff]
    simpa only [zmod_five_neg_one, neg_zero, h₁] using hstar
  have hebarmap (ψ : K →+* ℂ) : ψ ebar = star (ψ e) := by
    have hstar :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        5 m hpm f hβ hβ_real ψ 2 0
    dsimp only [e, ebar, coeff]
    simpa only [zmod_five_neg_two, neg_zero] using hstar.symm
  have hd_root (ha : a = 1) : IsOfFinOrder d := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (5 * m) hd_int hd_ne ι
    rw [show
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g d)‖ ^ 2 = a by
            simpa only [d, coeff] using hd_moment,
      ha]
    norm_num
  have he_root (hb : b = 1) : IsOfFinOrder e := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (5 * m) he_int he_ne ι
    rw [show
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g e)‖ ^ 2 = b by
            simpa only [e, coeff] using he_moment,
      hb]
    norm_num
  have hη_root : IsOfFinOrder η := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (5 * m) hη_int hη_ne ι
    have hη_eq : η = coeff 2 - coeff 3 := by
      dsimp only [η, e, ebar]
      ring
    rw [hη_eq]
    rw [show
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (coeff 2 - coeff 3))‖ ^ 2 = 1 by
            simpa only [coeff] using hη_moment]
    norm_num
  have hweighted : ∑ r : ZMod 5, weight r * coeff r = β := by
    calc
      ∑ r : ZMod 5, weight r * coeff r =
          ∑ r : ZMod 5,
            IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r.val *
              Cassels.residueBlock 5 m f r := by
                apply Finset.sum_congr rfl
                intro r _
                exact Cassels.squarefreeWeight_mul_coeff 5 m f r
      _ = ∑ r ∈ Finset.range 5,
          IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
            (CyclotomicRepresentation.residuePart 5 r f).eval₂
              (algebraMap ℤ K)
              (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) := by
                rw [Cassels.sum_range_eq_sum_zmod]
                rfl
      _ = β := hβ
  have hfull :
      β = ∑ r : ZMod 5, weight r * (coeff r - coeff 0) := by
    calc
      β = ∑ r : ZMod 5, weight r * coeff r := hweighted.symm
      _ = ∑ r : ZMod 5, weight r * (coeff r - coeff 0) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul,
          Cassels.sum_squarefreeWeight_eq_zero (K := K) 5 m hpm,
          zero_mul, sub_zero]
  let ez : Fin 5 ≃ ZMod 5 := (ZMod.finEquiv 5).toEquiv
  have hez (r : Fin 5) : ez r = (r.val : ZMod 5) := by
    rw [← ZMod.natCast_zmod_val (ez r)]
    rfl
  have hconvert :
      (∑ r : ZMod 5, weight r * (coeff r - coeff 0)) =
        ∑ r : Fin 5,
          weight (r.val : ZMod 5) *
            (coeff (r.val : ZMod 5) - coeff 0) := by
    symm
    apply Fintype.sum_equiv ez
    intro r
    rw [hez r]
  have hformula :
      β = (weight 1 + weight 4) * d +
        weight 2 * e + weight 3 * ebar := by
    rw [hfull, hconvert]
    norm_num [Fin.sum_univ_succ, h₁, d, e, ebar, coeff]
    ring
  apply no_one_stable_five_mixed_pair
    m hpm hβ_upper hd_lower he_lower hebar_lower hd_real
      hebarmap ι a b
  · rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨ha, hb, hd_root ha⟩
    · exact Or.inr ⟨ha, hb, he_root hb⟩
  · simpa only [d, coeff] using hd_moment
  · simpa only [e, coeff] using he_moment
  · rfl
  · simpa only [δ, e, d, coeff] using hδ_moment
  · rfl
  · exact hη_root
  · exact hformula

lemma no_one_stable_coefficient_pair_of_unit_difference_moments
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m) (hm : LowerBudget.SmallConductorShape m)
    {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 5,
        IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 5 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_upper : house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (h₁ : Cassels.squarefreeCoeff (K := K) 5 m f 4 =
      Cassels.squarefreeCoeff (K := K) 5 m f 1)
    (h₁₀ : Cassels.squarefreeCoeff (K := K) 5 m f 1 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 0)
    (h₂₁ : Cassels.squarefreeCoeff (K := K) 5 m f 2 ≠
      Cassels.squarefreeCoeff (K := K) 5 m f 1)
    (hd_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K,
            ‖ι (g (Cassels.squarefreeCoeff (K := K) 5 m f 1 -
              Cassels.squarefreeCoeff (K := K) 5 m f 0))‖ ^ 2 = 2)
    (he_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K,
            ‖ι (g (Cassels.squarefreeCoeff (K := K) 5 m f 2 -
              Cassels.squarefreeCoeff (K := K) 5 m f 0))‖ ^ 2 = 2)
    (hδ_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K,
            ‖ι (g (Cassels.squarefreeCoeff (K := K) 5 m f 2 -
              Cassels.squarefreeCoeff (K := K) 5 m f 1))‖ ^ 2 = 1)
    (s : ℝ) (hs : s = 2 ∨ s = 3)
    (hη_moment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K,
            ‖ι (g (Cassels.squarefreeCoeff (K := K) 5 m f 2 -
              Cassels.squarefreeCoeff (K := K) 5 m f 3))‖ ^ 2 = s) :
    False := by
  let coeff : ZMod 5 → K :=
    Cassels.squarefreeCoeff (K := K) 5 m f
  let weight : ZMod 5 → K :=
    Cassels.squarefreeWeight (K := K) 5 m
  let d : K := coeff 1 - coeff 0
  let δ : K := coeff 2 - coeff 1
  let δbar : K := coeff 3 - coeff 1
  have hd_int : IsIntegral ℤ d := by
    dsimp only [d, coeff]
    exact (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 1).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 0)
  have hδ_int : IsIntegral ℤ δ := by
    dsimp only [δ, coeff]
    exact (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 2).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 5 m f 1)
  have hd_lower :
      d ∈ Cassels.lowerCyclotomicField (K := K) 5 m := by
    dsimp only [d, coeff]
    exact sub_mem
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 1)
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 0)
  have hδ_lower :
      δ ∈ Cassels.lowerCyclotomicField (K := K) 5 m := by
    dsimp only [δ, coeff]
    exact sub_mem
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 2)
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 1)
  have hδbar_lower :
      δbar ∈ Cassels.lowerCyclotomicField (K := K) 5 m := by
    dsimp only [δbar, coeff]
    exact sub_mem
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 3)
      (Cassels.squarefreeCoeff_mem_lower (K := K) 5 m hpm f 1)
  have hd_ne : d ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [coeff] using h₁₀)
  have hδ_ne : δ ≠ 0 :=
    sub_ne_zero.mpr (by simpa only [coeff] using h₂₁)
  have hd_real : d ∈ NumberField.maximalRealSubfield K := by
    rw [NumberField.mem_maximalRealSubfield_iff]
    intro ψ
    have hstar :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        5 m hpm f hβ hβ_real ψ 1 0
    dsimp only [d, coeff]
    simpa only [zmod_five_neg_one, neg_zero, h₁] using hstar
  have hδbar_star (ψ : K →+* ℂ) :
      ψ δbar = star (ψ δ) := by
    have hstar :=
      Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
        5 m hpm f hβ hβ_real ψ 2 1
    dsimp only [δ, δbar, coeff]
    simpa only [zmod_five_neg_two, zmod_five_neg_one, h₁] using hstar.symm
  have hδ_root : IsOfFinOrder δ := by
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves
      (5 * m) hδ_int hδ_ne ι
    rw [show
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g δ)‖ ^ 2 = 1 by
            simpa only [δ, coeff] using hδ_moment]
    norm_num
  have hd_budget : TwoPower.HasRootListBudget d 2 := by
    have hbudget := LowerBudget.rootListBudget_of_mem_lower
      5 m hm hd_int hd_lower ι
        (show
          (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
              ∑ g : K ≃ₐ[ℚ] K, ‖ι (g d)‖ ^ 2 < 4 by
          rw [show
            (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
                ∑ g : K ≃ₐ[ℚ] K, ‖ι (g d)‖ ^ 2 = 2 by
              simpa only [d, coeff] using hd_moment]
          norm_num)
    simpa only [d, coeff, hd_moment] using hbudget
  have hweighted : ∑ r : ZMod 5, weight r * coeff r = β := by
    calc
      ∑ r : ZMod 5, weight r * coeff r =
          ∑ r : ZMod 5,
            IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r.val *
              Cassels.residueBlock 5 m f r := by
                apply Finset.sum_congr rfl
                intro r _
                exact Cassels.squarefreeWeight_mul_coeff 5 m f r
      _ = ∑ r ∈ Finset.range 5,
          IsCyclotomicExtension.zeta (5 * m) ℚ K ^ r *
            (CyclotomicRepresentation.residuePart 5 r f).eval₂
              (algebraMap ℤ K)
              (IsCyclotomicExtension.zeta (5 * m) ℚ K ^ 5) := by
                rw [Cassels.sum_range_eq_sum_zmod]
                rfl
      _ = β := hβ
  have hfull :
      β = ∑ r : ZMod 5, weight r * (coeff r - coeff 0) := by
    calc
      β = ∑ r : ZMod 5, weight r * coeff r := hweighted.symm
      _ = ∑ r : ZMod 5, weight r * (coeff r - coeff 0) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul,
          Cassels.sum_squarefreeWeight_eq_zero (K := K) 5 m hpm,
          zero_mul, sub_zero]
  let ez : Fin 5 ≃ ZMod 5 := (ZMod.finEquiv 5).toEquiv
  have hez (r : Fin 5) : ez r = (r.val : ZMod 5) := by
    rw [← ZMod.natCast_zmod_val (ez r)]
    rfl
  have hconvert :
      (∑ r : ZMod 5, weight r * (coeff r - coeff 0)) =
        ∑ r : Fin 5,
          weight (r.val : ZMod 5) *
            (coeff (r.val : ZMod 5) - coeff 0) := by
    symm
    apply Fintype.sum_equiv ez
    intro r
    rw [hez r]
  have hweight_sum :
      (weight 1 + weight 4) + (weight 2 + weight 3) = -1 := by
    simpa only [weight, zmod_five_neg_one, zmod_five_neg_two] using
      SmallFiveStable.five_squarefreeWeight_pair_sum m hpm
  have hformula :
      β = -d + weight 2 * δ + weight 3 * δbar := by
    rw [hfull, hconvert]
    norm_num [Fin.sum_univ_succ, h₁, d, δ, δbar, coeff]
    linear_combination d * hweight_sum
  apply no_one_stable_five_unit_difference_pair
    m hpm hβ_upper hd_lower hδ_lower hδbar_lower hd_real
      hδ_root hδbar_star ι hd_budget
  · simpa only [d, coeff] using hd_moment
  · have hplus : d + δ = coeff 2 - coeff 0 := by
      dsimp only [d, δ]
      ring
    rw [hplus]
    simpa only [coeff] using he_moment
  · exact hs
  · have hskew :
        δ - δbar = coeff 2 - coeff 3 := by
      dsimp only [δ, δbar]
      ring
    rw [hskew]
    simpa only [coeff] using hη_moment
  · exact hformula

end Submission.SmallFiveOnePairResidual
