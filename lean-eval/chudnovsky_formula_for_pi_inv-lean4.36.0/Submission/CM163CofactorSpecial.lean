import Submission.CM163CofactorBounds

set_option warningAsError false

namespace CM163EliminationCertificate

open CM163EliminationSparseData CM163SparsePolynomial

theorem narrow_abs_bound {x : ℝ}
    (hlo : (-71 : ℝ) / 1000 < x) (hhi : x < (-70 : ℝ) / 1000) :
    |x| ≤ (71 : ℝ) / 1000 := by
  apply (abs_lt.2 ?_).le
  constructor <;> norm_num <;> linarith

theorem factor2_ne_zero {x : ℝ}
    (hlo : (-71 : ℝ) / 1000 < x) (hhi : x < (-70 : ℝ) / 1000) :
    sparseEval x cofactorFactor2 ≠ 0 := by
  have hxneg : x < 0 := hhi.trans (by norm_num)
  have hxne : x ≠ 0 := ne_of_lt hxneg
  have hx3neg : x ^ 3 < 0 := by
    rw [show x ^ 3 = x ^ 2 * x by ring]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hxne) hxneg
  have hxabs : |x| < (71 : ℝ) / 1000 :=
    abs_lt.2 (by constructor <;> norm_num <;> linarith)
  have hx2 : x ^ 2 < ((71 : ℝ) / 1000) ^ 2 := by
    have hp := pow_lt_pow_left₀ hxabs (abs_nonneg x)
      (by norm_num : (2 : Nat) ≠ 0)
    simpa only [sq_abs] using hp
  intro hzero
  norm_num [cofactorFactor2, sparseEval] at hzero
  nlinarith

theorem factor5_ne_zero {x : ℝ}
    (hlo : (-71 : ℝ) / 1000 < x) (hhi : x < (-70 : ℝ) / 1000) :
    sparseEval x cofactorFactor5 ≠ 0 := by
  have hxneg : x < 0 := hhi.trans (by norm_num)
  have hxabs : |x| < (1 : ℝ) / 10 :=
    abs_lt.2 (by constructor <;> norm_num <;> linarith)
  have hx4 : x ^ 4 < ((1 : ℝ) / 10) ^ 4 := by
    have hp := pow_lt_pow_left₀ hxabs (abs_nonneg x)
      (by norm_num : (4 : Nat) ≠ 0)
    simpa [abs_of_neg hxneg, show (-x) ^ 4 = x ^ 4 by ring] using hp
  have hbase : 0 < 4 - 40 * x ^ 4 := by nlinarith
  intro hzero
  norm_num [cofactorFactor5, sparseEval] at hzero
  nlinarith [sq_nonneg x, sq_nonneg (x ^ 3)]

theorem factor24_ne_zero {x : ℝ}
    (hlo : (-71 : ℝ) / 1000 < x) (hhi : x < (-70 : ℝ) / 1000) :
    sparseEval x cofactorFactor24 ≠ 0 := by
  have hxneg : x < 0 := hhi.trans (by norm_num)
  have hxabs : |x| < (1 : ℝ) / 10 :=
    abs_lt.2 (by constructor <;> norm_num <;> linarith)
  have power_bound (n : Nat) (hn : n ≠ 0) :
      |x| ^ n < ((1 : ℝ) / 10) ^ n :=
    pow_lt_pow_left₀ hxabs (abs_nonneg x) hn
  have hx24 : x ^ 24 < ((1 : ℝ) / 10) ^ 24 := by
    simpa [abs_of_neg hxneg, show (-x) ^ 24 = x ^ 24 by ring] using
      power_bound 24 (by norm_num)
  have hx32 : x ^ 32 < ((1 : ℝ) / 10) ^ 32 := by
    simpa [abs_of_neg hxneg, show (-x) ^ 32 = x ^ 32 by ring] using
      power_bound 32 (by norm_num)
  have hx40 : x ^ 40 < ((1 : ℝ) / 10) ^ 40 := by
    simpa [abs_of_neg hxneg, show (-x) ^ 40 = x ^ 40 by ring] using
      power_bound 40 (by norm_num)
  have h24 : 9731901440 * x ^ 24 < (1 : ℝ) := by
    nlinarith
  have h32 : 1719340544 * x ^ 32 < (1 : ℝ) := by
    nlinarith
  have h40 : 110440576 * x ^ 40 < (1 : ℝ) := by
    nlinarith
  let positivePart : ℝ :=
    2732523520 * x ^ 4 + 6060032000 * x ^ 8 +
      85563031552 * x ^ 12 + 30338682880 * x ^ 16 +
      71726161920 * x ^ 20 + 11811418112 * x ^ 28 +
      266148864 * x ^ 36 + 37886336 * x ^ 44 +
      7404432 * x ^ 48 + 722448 * x ^ 52 +
      10060 * x ^ 56 + 828 * x ^ 60 + x ^ 64
  have hpos : 0 ≤ positivePart := by
    dsimp [positivePart]
    positivity
  have hrewrite :
      sparseEval x cofactorFactor24 =
        65536 + positivePart - 9731901440 * x ^ 24 -
          1719340544 * x ^ 32 - 110440576 * x ^ 40 := by
    norm_num [cofactorFactor24, sparseEval, positivePart]
    ring
  rw [hrewrite]
  nlinarith

end CM163EliminationCertificate
