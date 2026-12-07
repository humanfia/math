import Submission.CM163CofactorSpecial

set_option warningAsError false

namespace CM163EliminationCertificate

open CM163EliminationSparseData CM163SparsePolynomial

theorem cofactor_ne_zero_on_narrow_interval {x : ℝ}
    (hlo : (-71 : ℝ) / 1000 < x) (hhi : x < (-70 : ℝ) / 1000) :
    sparseEval x cofactorData ≠ 0 := by
  have hx := narrow_abs_bound hlo hhi
  have h0 := factor0_ne_zero hx
  have h1 := factor1_ne_zero hx
  have h2 := factor2_ne_zero hlo hhi
  have h3 := factor3_ne_zero hx
  have h4 := factor4_ne_zero hx
  have h5 := factor5_ne_zero hlo hhi
  have h6 := factor6_ne_zero hx
  have h7 := factor7_ne_zero hx
  have h8 := factor8_ne_zero hx
  have h9 := factor9_ne_zero hx
  have h10 := factor10_ne_zero hx
  have h11 := factor11_ne_zero hx
  have h12 := factor12_ne_zero hx
  have h13 := factor13_ne_zero hx
  have h14 := factor14_ne_zero hx
  have h15 := factor15_ne_zero hx
  have h16 := factor16_ne_zero hx
  have h17 := factor17_ne_zero hx
  have h18 := factor18_ne_zero hx
  have h19 := factor19_ne_zero hx
  have h20 := factor20_ne_zero hx
  have h21 := factor21_ne_zero hx
  have h22 := factor22_ne_zero hx
  have h23 := factor23_ne_zero hx
  have h24 := factor24_ne_zero hlo hhi
  rw [cofactor_factorization]
  apply neg_ne_zero.mpr
  simp [cofactorFactorData, h0, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24]

end CM163EliminationCertificate
