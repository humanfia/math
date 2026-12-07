import Submission.SquarefreeRoots

#check mul_inv
#check mul_inv_cancel₀
#check inv_mul_cancel₀

namespace Submission.Explore

open scoped ZMod

example
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 7)]
    [IsCyclotomicExtension {7 * m} ℚ K] :
    Cassels.squarefreeWeight (K := K) 7 m 0 = 1 := by
  simp [Cassels.squarefreeWeight]

end Submission.Explore

namespace Submission.Explore

lemma primitive_five_pair_two {L : Type*} [Field L] {y : L}
    (hy : IsPrimitiveRoot y 5) :
    let P := 1 + (y + y ^ 2) + (y + y ^ 2) ^ 2
    P ^ 2 + P - 1 = 0 := by
  have hy5 : y ^ 5 = 1 := hy.pow_eq_one
  have hsum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using
      hy.geom_sum_eq_zero (by norm_num : 1 < 5)
  dsimp
  ring_nf
  rw [show y ^ 8 = y ^ 3 by
    calc
      y ^ 8 = y ^ 5 * y ^ 3 := by ring
      _ = y ^ 3 := by rw [hy5, one_mul]]
  rw [show y ^ 7 = y ^ 2 by
    calc
      y ^ 7 = y ^ 5 * y ^ 2 := by ring
      _ = y ^ 2 := by rw [hy5, one_mul]]
  rw [show y ^ 6 = y by
    calc
      y ^ 6 = y ^ 5 * y := by ring
      _ = y := by rw [hy5, one_mul]]
  have hy6 : y ^ 6 = y := by
    calc
      y ^ 6 = y ^ 5 * y := by ring
      _ = y := by rw [hy5, one_mul]
  have hy5' : y ^ 5 = 1 := hy5
  linear_combination
    (y ^ 2 + 3 * y + 1) * hsum +
      6 * hsum + 6 * hy5' - hy6

lemma primitive_five_pair_three {L : Type*} [Field L] {y : L}
    (hy : IsPrimitiveRoot y 5) :
    let P := 1 + (y + y ^ 3) + (y + y ^ 3) ^ 2
    P ^ 2 + P - 1 = 0 := by
  have hy5 : y ^ 5 = 1 := hy.pow_eq_one
  have hsum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using
      hy.geom_sum_eq_zero (by norm_num : 1 < 5)
  dsimp
  ring_nf
  repeat' first
    | rw [show y ^ 12 = y ^ 2 by
        calc
          y ^ 12 = (y ^ 5) ^ 2 * y ^ 2 := by ring
          _ = y ^ 2 := by rw [hy5, one_pow, one_mul]]
    | rw [show y ^ 10 = 1 by
        calc
          y ^ 10 = (y ^ 5) ^ 2 := by ring
          _ = 1 := by rw [hy5, one_pow]]
    | rw [show y ^ 9 = y ^ 4 by
        calc
          y ^ 9 = y ^ 5 * y ^ 4 := by ring
          _ = y ^ 4 := by rw [hy5, one_mul]]
    | rw [show y ^ 8 = y ^ 3 by
        calc
          y ^ 8 = y ^ 5 * y ^ 3 := by ring
          _ = y ^ 3 := by rw [hy5, one_mul]]
    | rw [show y ^ 7 = y ^ 2 by
        calc
          y ^ 7 = y ^ 5 * y ^ 2 := by ring
          _ = y ^ 2 := by rw [hy5, one_mul]]
    | rw [show y ^ 6 = y by
        calc
          y ^ 6 = y ^ 5 * y := by ring
          _ = y := by rw [hy5, one_mul]]
  have hy6 : y ^ 6 = y := by
    calc
      y ^ 6 = y ^ 5 * y := by ring
      _ = y := by rw [hy5, one_mul]
  have hy7 : y ^ 7 = y ^ 2 := by
    calc
      y ^ 7 = y ^ 5 * y ^ 2 := by ring
      _ = y ^ 2 := by rw [hy5, one_mul]
  have hy8 : y ^ 8 = y ^ 3 := by
    calc
      y ^ 8 = y ^ 5 * y ^ 3 := by ring
      _ = y ^ 3 := by rw [hy5, one_mul]
  linear_combination
    (y ^ 4 + 2 * y ^ 3 + 2 * y ^ 2 + y + 1) * hsum +
      4 * hsum - 5 * hy6 - 3 * hy7 - hy8

lemma primitive_five_pair_two_complement_sum
    {L : Type*} [Field L] {y : L} (hy : IsPrimitiveRoot y 5) :
    (1 + (y + y ^ 2) + (y + y ^ 2) ^ 2) +
      (1 + (y ^ 2 + y ^ 4) + (y ^ 2 + y ^ 4) ^ 2) = -1 := by
  have hy5 : y ^ 5 = 1 := hy.pow_eq_one
  have hsum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using
      hy.geom_sum_eq_zero (by norm_num : 1 < 5)
  ring_nf
  rw [show y ^ 8 = y ^ 3 by
    calc
      y ^ 8 = y ^ 5 * y ^ 3 := by ring
      _ = y ^ 3 := by rw [hy5, one_mul]]
  rw [show y ^ 6 = y by
    calc
      y ^ 6 = y ^ 5 * y := by ring
      _ = y := by rw [hy5, one_mul]]
  linear_combination 3 * hsum

lemma primitive_five_pair_three_complement_sum
    {L : Type*} [Field L] {y : L} (hy : IsPrimitiveRoot y 5) :
    (1 + (y + y ^ 3) + (y + y ^ 3) ^ 2) +
      (1 + (y ^ 2 + y) + (y ^ 2 + y) ^ 2) = -1 := by
  have hy5 : y ^ 5 = 1 := hy.pow_eq_one
  have hsum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0 := by
    simpa [Finset.sum_range_succ] using
      hy.geom_sum_eq_zero (by norm_num : 1 < 5)
  ring_nf
  rw [show y ^ 6 = y by
    calc
      y ^ 6 = y ^ 5 * y := by ring
      _ = y := by rw [hy5, one_mul]]
  linear_combination 3 * hsum

lemma real_pair_bounds_contradiction
    (A B T P : ℝ)
    (hsum : A + B = T) (hprod : A * B = P)
    (hTsq : T ^ 2 = 3) (hP : P ≤ -(3 : ℝ) / 2)
    (hA : |A| < (76 : ℝ) / 33)
    (hB : |B| < (76 : ℝ) / 33) : False := by
  have hH : (0 : ℝ) < 76 / 33 := by norm_num
  have hAsq : A ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
    have hprodA :
        0 < ((76 : ℝ) / 33 - |A|) * ((76 : ℝ) / 33 + |A|) :=
      mul_pos (sub_pos.mpr hA) (add_pos_of_pos_of_nonneg hH (abs_nonneg A))
    nlinarith [sq_abs A]
  have hBsq : B ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
    have hprodB :
        0 < ((76 : ℝ) / 33 - |B|) * ((76 : ℝ) / 33 + |B|) :=
      mul_pos (sub_pos.mpr hB) (add_pos_of_pos_of_nonneg hH (abs_nonneg B))
    nlinarith [sq_abs B]
  have hsumsq : A ^ 2 + B ^ 2 = 3 - 2 * P := by
    calc
      A ^ 2 + B ^ 2 = (A + B) ^ 2 - 2 * (A * B) := by ring
      _ = 3 - 2 * P := by rw [hsum, hprod, hTsq]
  have hdiffsq :
      (A ^ 2 - B ^ 2) ^ 2 = 3 * (3 - 4 * P) := by
    calc
      (A ^ 2 - B ^ 2) ^ 2 =
          (A + B) ^ 2 * ((A + B) ^ 2 - 4 * (A * B)) := by ring
      _ = 3 * (3 - 4 * P) := by rw [hsum, hprod, hTsq]
  have hlower : 27 ≤ (A ^ 2 - B ^ 2) ^ 2 := by
    nlinarith
  rcases le_total (A ^ 2) (B ^ 2) with hAB | hBA
  · have hdiff :
        B ^ 2 - A ^ 2 < 2 * ((76 : ℝ) / 33) ^ 2 - 6 := by
      nlinarith
    have hnonneg : 0 ≤ B ^ 2 - A ^ 2 := sub_nonneg.mpr hAB
    have hupper :
        (B ^ 2 - A ^ 2) ^ 2 <
          (2 * ((76 : ℝ) / 33) ^ 2 - 6) ^ 2 := by
      nlinarith
    have hrat :
        (2 * ((76 : ℝ) / 33) ^ 2 - 6) ^ 2 < 27 := by
      norm_num
    nlinarith [show (B ^ 2 - A ^ 2) ^ 2 =
      (A ^ 2 - B ^ 2) ^ 2 by ring]
  · have hdiff :
        A ^ 2 - B ^ 2 < 2 * ((76 : ℝ) / 33) ^ 2 - 6 := by
      nlinarith
    have hnonneg : 0 ≤ A ^ 2 - B ^ 2 := sub_nonneg.mpr hBA
    have hupper :
        (A ^ 2 - B ^ 2) ^ 2 <
          (2 * ((76 : ℝ) / 33) ^ 2 - 6) ^ 2 := by
      nlinarith
    have hrat :
        (2 * ((76 : ℝ) / 33) ^ 2 - 6) ^ 2 < 27 := by
      norm_num
    nlinarith

end Submission.Explore
