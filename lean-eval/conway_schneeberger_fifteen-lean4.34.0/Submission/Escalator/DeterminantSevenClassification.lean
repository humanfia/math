import Submission.Escalator.DeterminantSevenArithmetic

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix

namespace Submission.Escalator

private def conormTreePolynomialSeven (p q z u v w : ℤ) : ℤ :=
  p * q * z + p * q * v + p * q * w + p * z * u +
    p * z * w + p * u * v + p * u * w + p * v * w +
    q * z * u + q * z * v + q * u * v + q * u * w +
    q * v * w + z * u * v + z * u * w + z * v * w

private theorem le_triple_product_of_one_le_seven (x y z : ℤ)
    (hx : 0 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : x ≤ x * y * z := by
  have hy0 : 0 ≤ y - 1 := by omega
  have hz0 : 0 ≤ z - 1 := by omega
  have hyz : 1 ≤ y * z := by
    nlinarith [mul_nonneg hy0 hz0]
  have hyz0 : 0 ≤ y * z - 1 := by omega
  nlinarith [mul_nonneg hx hyz0]

private theorem conorm_sum_eq_two {a d : ℤ}
    (ha : 2 ≤ a) (had : a ≤ d) (hd : 3 * d ≤ 7) : d = 2 := by
  omega

private theorem seven_ne_twice (d : ℤ) : 7 ≠ 2 * d := by
  omega

private theorem int_four_le_of_not_le_three {d : ℤ} (hd : ¬d ≤ 3) : 4 ≤ d := by
  omega

private theorem int_eq_three_of_not_le_two_of_le_three {d : ℤ}
    (hlower : ¬d ≤ 2) (hupper : d ≤ 3) : d = 3 := by
  omega

private theorem int_four_le_of_three_le_of_ne {d : ℤ}
    (hlower : 3 ≤ d) (hne : d ≠ 3) : 4 ≤ d := by
  omega

private theorem cross_bounds_of_abs_two_le_three {d : ℤ}
    (hd : |2 * d| ≤ 3) : -1 ≤ d ∧ d ≤ 1 := by
  have hlinear := abs_le.mp hd
  omega

private theorem eq_zero_of_abs_two_le_one {d : ℤ} (hd : |2 * d| ≤ 1) : d = 0 := by
  have hlinear := abs_le.mp hd
  omega

private theorem int_eq_two_of_pos_le_two_ne_one {d : ℤ}
    (hpos : 0 < d) (hupper : d ≤ 2) (hne : d ≠ 1) : d = 2 := by
  omega

private theorem conorm_fourth_degree_bound_of_negative_seven
    {a b c t s r : ℤ} (hproduct : t * s * r < 0)
    (hpp : a ≤ a + b + c + 2 * t + 2 * s + 2 * r)
    (hpn : a ≤ a + b + c + 2 * t - 2 * s - 2 * r)
    (hnp : a ≤ a + b + c - 2 * t + 2 * s - 2 * r)
    (hnn : a ≤ a + b + c - 2 * t - 2 * s + 2 * r) :
    a ≤ (a - |t| - |s|) + (b - |t| - |r|) + (c - |s| - |r|) := by
  by_cases ht : 0 ≤ t <;> by_cases hs : 0 ≤ s <;> by_cases hr : 0 ≤ r
  all_goals first
    | rw [abs_of_nonneg (by omega : 0 ≤ t)]
    | rw [abs_of_neg (by omega : t < 0)]
  all_goals first
    | rw [abs_of_nonneg (by omega : 0 ≤ s)]
    | rw [abs_of_neg (by omega : s < 0)]
  all_goals first
    | rw [abs_of_nonneg (by omega : 0 ≤ r)]
    | rw [abs_of_neg (by omega : r < 0)]
  all_goals try
    exfalso
    apply (not_le_of_gt hproduct)
    first
      | exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
      | have hpair := mul_nonneg_of_nonpos_of_nonpos
          (by omega : s ≤ 0) (by omega : r ≤ 0)
        simpa [mul_assoc] using mul_nonneg (by omega : 0 ≤ t) hpair
      | have hpair := mul_nonneg_of_nonpos_of_nonpos
          (by omega : t ≤ 0) (by omega : r ≤ 0)
        have hnonneg := mul_nonneg (by omega : 0 ≤ s) hpair
        nlinarith only [hnonneg]
      | exact mul_nonneg
          (mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)) (by omega)
  all_goals omega

private theorem conorm_tree_identity_of_negative_seven
    {a b c t s r : ℤ}
    (hdet : a * b * c + 2 * t * s * r - a * r ^ 2 - b * s ^ 2 - c * t ^ 2 = 7)
    (hproduct : t * s * r < 0) :
    conormTreePolynomialSeven (a - |t| - |s|) (b - |t| - |r|)
      (c - |s| - |r|) |t| |s| |r| = 7 := by
  have hproductAbs : t * s * r = -(|t| * |s| * |r|) := by
    have habs : |t * s * r| = |t| * |s| * |r| := by simp [abs_mul]
    rw [abs_of_neg hproduct] at habs
    nlinarith
  rw [← hdet]
  simp only [conormTreePolynomialSeven]
  rw [show 2 * t * s * r = -2 * (|t| * |s| * |r|) by
    nlinarith only [hproductAbs]]
  ring_nf
  rw [sq_abs t, sq_abs s, sq_abs r]
  ring

private theorem reduced_det_seven_product_nonnegative
    {a b c t s r : ℤ} (hab : a ≤ b) (hbc : b ≤ c)
    (htAbs : |2 * t| ≤ a) (hsAbs : |2 * s| ≤ a) (hrAbs : |2 * r| ≤ b)
    (hpp : a ≤ a + b + c + 2 * t + 2 * s + 2 * r)
    (hpn : a ≤ a + b + c + 2 * t - 2 * s - 2 * r)
    (hnp : a ≤ a + b + c - 2 * t + 2 * s - 2 * r)
    (hnn : a ≤ a + b + c - 2 * t - 2 * s + 2 * r)
    (hdet : a * b * c + 2 * t * s * r - a * r ^ 2 - b * s ^ 2 - c * t ^ 2 = 7) :
    0 ≤ t * s * r := by
  by_contra hproduct
  have hproductNeg : t * s * r < 0 := by omega
  let u := |t|
  let v := |s|
  let w := |r|
  let p := a - u - v
  let q := b - u - w
  let z := c - v - w
  have htSize : 2 * u ≤ a := by simpa [u, abs_mul] using htAbs
  have hsSize : 2 * v ≤ a := by simpa [v, abs_mul] using hsAbs
  have hrSize : 2 * w ≤ b := by simpa [w, abs_mul] using hrAbs
  have hu : 0 ≤ u := abs_nonneg t
  have hv : 0 ≤ v := abs_nonneg s
  have hw : 0 ≤ w := abs_nonneg r
  have hp : 0 ≤ p := by
    dsimp [p]
    nlinarith only [htSize, hsSize]
  have hq : 0 ≤ q := by
    dsimp [q]
    nlinarith only [htSize, hrSize, hab]
  have hz : 0 ≤ z := by
    dsimp [z]
    nlinarith only [hsSize, hrSize, hab, hbc]
  have htu : 1 ≤ u := by
    have htNe : t ≠ 0 := by intro ht; simp [ht] at hproductNeg
    have hpos : 0 < u := by simpa [u] using (abs_pos.mpr htNe)
    exact (Int.add_one_le_iff.mpr hpos : 0 + 1 ≤ u)
  have hsv : 1 ≤ v := by
    have hsNe : s ≠ 0 := by intro hs; simp [hs] at hproductNeg
    have hpos : 0 < v := by simpa [v] using (abs_pos.mpr hsNe)
    exact (Int.add_one_le_iff.mpr hpos : 0 + 1 ≤ v)
  have hrw : 1 ≤ w := by
    have hrNe : r ≠ 0 := by intro hr; simp [hr] at hproductNeg
    have hpos : 0 < w := by simpa [w] using (abs_pos.mpr hrNe)
    exact (Int.add_one_le_iff.mpr hpos : 0 + 1 ≤ w)
  have hfourth : a ≤ p + q + z := by
    simpa [p, q, z, u, v, w] using
      conorm_fourth_degree_bound_of_negative_seven hproductNeg hpp hpn hnp hnn
  have htree : conormTreePolynomialSeven p q z u v w = 7 := by
    simpa [p, q, z, u, v, w] using
      conorm_tree_identity_of_negative_seven hdet hproductNeg
  have hpTerms : 3 * (p + q + z) ≤ conormTreePolynomialSeven p q z u v w := by
    have hpuv := le_triple_product_of_one_le_seven p u v hp htu hsv
    have hpuw := le_triple_product_of_one_le_seven p u w hp htu hrw
    have hpvw := le_triple_product_of_one_le_seven p v w hp hsv hrw
    have hquv := le_triple_product_of_one_le_seven q u v hq htu hsv
    have hquw := le_triple_product_of_one_le_seven q u w hq htu hrw
    have hqvw := le_triple_product_of_one_le_seven q v w hq hsv hrw
    have hzuv := le_triple_product_of_one_le_seven z u v hz htu hsv
    have hzuw := le_triple_product_of_one_le_seven z u w hz htu hrw
    have hzvw := le_triple_product_of_one_le_seven z v w hz hsv hrw
    have hnonneg : 0 ≤ conormTreePolynomialSeven p q z u v w -
        (p * u * v + p * u * w + p * v * w + q * u * v + q * u * w +
          q * v * w + z * u * v + z * u * w + z * v * w) := by
      simp only [conormTreePolynomialSeven]
      ring_nf
      positivity
    have hselected : 3 * (p + q + z) ≤
        p * u * v + p * u * w + p * v * w + q * u * v + q * u * w +
          q * v * w + z * u * v + z * u * w + z * v * w := by
      linarith only [hpuv, hpuw, hpvw, hquv, hquw, hqvw, hzuv, hzuw, hzvw]
    linarith only [hselected, hnonneg]
  have haTwo : 2 ≤ a := by
    have htwice : 2 ≤ 2 * u := by nlinarith only [htu]
    exact htwice.trans htSize
  have hsum : p + q + z = 2 := by
    have hbound : 3 * (p + q + z) ≤ 7 := by simpa [htree] using hpTerms
    exact conorm_sum_eq_two haTwo hfourth hbound
  have haEq : a = 2 := by nlinarith only [haTwo, hfourth, hsum]
  have huEq : u = 1 := by nlinarith only [htu, htSize, haEq]
  have hvEq : v = 1 := by nlinarith only [hsv, hsSize, haEq]
  have hpEq : p = 0 := by
    dsimp [p]
    nlinarith only [haEq, huEq, hvEq]
  have hqz : q + z = 2 := by nlinarith only [hsum, hpEq]
  have htreeEven :
      conormTreePolynomialSeven p q z u v w =
        2 * (q * z + q * w + z * w + 1) := by
    simp [conormTreePolynomialSeven, hpEq, huEq, hvEq]
    ring_nf
    linarith only [hqz]
  have hoddEven : 7 = 2 * (q * z + q * w + z * w + 1) :=
    htree.symm.trans htreeEven
  exact seven_ne_twice _ hoddEven

private theorem minkowski_reduced_det_seven_bounds
    {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : A.PosDef)
    (hreduced : IsMinkowskiReducedTernary A) (hdet : A.det = 7) :
    A 0 0 ≤ 2 := by
  rcases hreduced with ⟨hab, hbc, htBound, hsBound, hrBound,
    hpp, hpn, hnp, hnn⟩
  let a := A 0 0
  let b := A 1 1
  let c := A 2 2
  let t := A 0 1
  let s := A 0 2
  let r := A 1 2
  change a ≤ b at hab
  change b ≤ c at hbc
  change |2 * t| ≤ a at htBound
  change |2 * s| ≤ a at hsBound
  change |2 * r| ≤ b at hrBound
  have ha : 0 < a := hA.diag_pos
  have hb : 0 < b := hA.diag_pos
  have hc : 0 < c := hA.diag_pos
  have h10 : A 1 0 = t := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 1 0)
      hA.isHermitian
    simpa [t] using hentry.symm
  have h20 : A 2 0 = s := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 2 0)
      hA.isHermitian
    simpa [s] using hentry.symm
  have h21 : A 2 1 = r := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 2 1)
      hA.isHermitian
    simpa [r] using hentry.symm
  have hdetFormula :
      a * b * c + 2 * t * s * r - a * r ^ 2 - b * s ^ 2 - c * t ^ 2 = 7 := by
    rw [← hdet]
    simp [Matrix.det_fin_three, a, b, c, t, s, r, h10, h20, h21]
    ring
  have hproduct : 0 ≤ t * s * r :=
    reduced_det_seven_product_nonnegative hab hbc htBound hsBound hrBound
      hpp hpn hnp hnn hdetFormula
  have htLinear := abs_le.mp htBound
  have hsLinear := abs_le.mp hsBound
  have hrLinear := abs_le.mp hrBound
  have htSq : 4 * t ^ 2 ≤ a ^ 2 := by
    have hminus : 0 ≤ a - 2 * t := by omega
    have hplus : 0 ≤ a + 2 * t := by omega
    nlinarith only [mul_nonneg hminus hplus]
  have hsSq : 4 * s ^ 2 ≤ a ^ 2 := by
    have hminus : 0 ≤ a - 2 * s := by omega
    have hplus : 0 ≤ a + 2 * s := by omega
    nlinarith only [mul_nonneg hminus hplus]
  have hrSq : 4 * r ^ 2 ≤ b ^ 2 := by
    have hminus : 0 ≤ b - 2 * r := by omega
    have hplus : 0 ≤ b + 2 * r := by omega
    nlinarith only [mul_nonneg hminus hplus]
  have htScaled : 4 * c * t ^ 2 ≤ c * a ^ 2 := by
    have hdiff : 0 ≤ a ^ 2 - 4 * t ^ 2 := by nlinarith only [htSq]
    nlinarith only [mul_nonneg hc.le hdiff]
  have hsScaled : 4 * b * s ^ 2 ≤ b * a ^ 2 := by
    have hdiff : 0 ≤ a ^ 2 - 4 * s ^ 2 := by nlinarith only [hsSq]
    nlinarith only [mul_nonneg hb.le hdiff]
  have hrScaled : 4 * a * r ^ 2 ≤ a * b ^ 2 := by
    have hdiff : 0 ≤ b ^ 2 - 4 * r ^ 2 := by nlinarith only [hrSq]
    nlinarith only [mul_nonneg ha.le hdiff]
  have hfirstNonneg : 0 ≤ a * (b - a) * (3 * b + a) := by positivity
  have hfactor : 0 ≤ 4 * b - a := by nlinarith only [ha, hab]
  have hsecondNonneg : 0 ≤ a * (c - b) * (4 * b - a) :=
    mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hbc)) hfactor
  have hdetSos :
      a ^ 3 + a * (b - a) * (3 * b + a) +
          a * (c - b) * (4 * b - a) ≤ 28 := by
    nlinarith only [hdetFormula, hproduct, htScaled, hsScaled, hrScaled]
  have haLeThree : a ≤ 3 := by
    by_contra haNot
    have haFour : 4 ≤ a := int_four_le_of_not_le_three haNot
    have hfactorCubic : 0 ≤ a ^ 2 + 4 * a + 16 := by nlinarith [sq_nonneg a]
    have hcubic : 64 ≤ a ^ 3 := by
      nlinarith [mul_nonneg (by omega : 0 ≤ a - 4) hfactorCubic]
    nlinarith only [hdetSos, hfirstNonneg, hsecondNonneg, hcubic]
  by_contra haNot
  have haThree : a = 3 :=
    int_eq_three_of_not_le_two_of_le_three haNot haLeThree
  have hbThree : b = 3 := by
    by_contra hbNot
    have hbThreeLower : 3 ≤ b := by simpa [haThree] using hab
    have hbFour : 4 ≤ b := int_four_le_of_three_le_of_ne hbThreeLower hbNot
    have hlower : 45 ≤ a * (b - a) * (3 * b + a) := by
      rw [haThree]
      have hleft : 0 ≤ b - 4 := sub_nonneg.mpr hbFour
      have hright : 0 ≤ b + 2 := by linarith only [hbFour]
      nlinarith only [mul_nonneg hleft hright]
    rw [haThree] at hdetSos hsecondNonneg hlower
    nlinarith only [hdetSos, hsecondNonneg, hlower]
  have hcThree : c = 3 := by
    rw [haThree, hbThree] at hdetSos
    have hcUpper : c ≤ 3 := by nlinarith only [hdetSos]
    have hcLower : 3 ≤ c := by simpa [hbThree] using hbc
    exact le_antisymm hcUpper hcLower
  rw [haThree, hbThree, hcThree] at hdetFormula
  rw [haThree] at htLinear hsLinear
  rw [hbThree] at hrLinear
  rw [haThree] at htBound hsBound
  rw [hbThree] at hrBound
  obtain ⟨htLower, htUpper⟩ := cross_bounds_of_abs_two_le_three htBound
  obtain ⟨hsLower, hsUpper⟩ := cross_bounds_of_abs_two_le_three hsBound
  obtain ⟨hrLower, hrUpper⟩ := cross_bounds_of_abs_two_le_three hrBound
  interval_cases t <;> interval_cases s <;> interval_cases r <;>
    norm_num at hdetFormula

private def reducedDeterminantSevenMatrix (a b c t s r : ℤ) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  !![a, t, s; t, b, r; s, r, c]

private theorem reducedDeterminantSevenMatrix_det (a b c t s r : ℤ) :
    (reducedDeterminantSevenMatrix a b c t s r).det =
      a * b * c + 2 * t * s * r - a * r ^ 2 - b * s ^ 2 - c * t ^ 2 := by
  simp [reducedDeterminantSevenMatrix, Matrix.det_fin_three]
  ring

private def determinantSevenCertificateSource : Fin 12 → Matrix (Fin 3) (Fin 3) ℤ := ![
  reducedDeterminantSevenMatrix 2 2 3 (-1 : ℤ) (-1 : ℤ) 0,
  reducedDeterminantSevenMatrix 2 2 3 (-1 : ℤ) (-1 : ℤ) 1,
  reducedDeterminantSevenMatrix 2 2 3 (-1 : ℤ) 0 (-1 : ℤ),
  reducedDeterminantSevenMatrix 2 2 3 (-1 : ℤ) 0 1,
  reducedDeterminantSevenMatrix 2 2 3 (-1 : ℤ) 1 (-1 : ℤ),
  reducedDeterminantSevenMatrix 2 2 3 (-1 : ℤ) 1 0,
  reducedDeterminantSevenMatrix 2 2 3 1 (-1 : ℤ) (-1 : ℤ),
  reducedDeterminantSevenMatrix 2 2 3 1 (-1 : ℤ) 0,
  reducedDeterminantSevenMatrix 2 2 3 1 0 (-1 : ℤ),
  reducedDeterminantSevenMatrix 2 2 3 1 0 1,
  reducedDeterminantSevenMatrix 2 2 3 1 1 0,
  reducedDeterminantSevenMatrix 2 2 3 1 1 1]

private def determinantSevenCertificateChange : Fin 12 → Matrix (Fin 3) (Fin 3) ℤ := ![
  !![-1, 0, 0; -1, 1, 0; 0, 0, -1],
  !![-1, 0, 1; -1, 1, 0; 0, 0, 1],
  !![-1, 0, 1; -1, 1, 1; 0, 0, 1],
  !![-1, 0, 1; -1, 1, 1; 0, 0, -1],
  !![-1, 0, 1; -1, 1, 0; 0, 0, -1],
  !![-1, 0, 0; -1, 1, 0; 0, 0, 1],
  !![-1, 0, 1; 0, 1, 0; 0, 0, 1],
  !![-1, 0, 0; 0, 1, 0; 0, 0, -1],
  !![-1, 0, 1; 0, 1, -1; 0, 0, -1],
  !![-1, 0, 1; 0, 1, -1; 0, 0, 1],
  !![-1, 0, 0; 0, 1, 0; 0, 0, 1],
  !![-1, 0, 1; 0, 1, 0; 0, 0, -1]]

private theorem determinantSevenCertificates_valid (index : Fin 12) :
    IsUnit (determinantSevenCertificateChange index) ∧
      gram (determinantSevenCertificateSource index)
        (determinantSevenCertificateChange index) = determinantSevenNForm := by
  fin_cases index <;> constructor
  all_goals first
    | rw [Matrix.isUnit_iff_isUnit_det]
      simp [determinantSevenCertificateChange, Matrix.det_fin_three]
    | ext i j
      fin_cases i <;> fin_cases j <;>
        simp [determinantSevenCertificateSource,
          determinantSevenCertificateChange, gram, reducedDeterminantSevenMatrix,
          determinantSevenNForm, Matrix.mul_apply, Fin.sum_univ_three]

private theorem determinantSevenCertificateAt (index : Fin 12) :
    ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧
        gram (determinantSevenCertificateSource index) change =
          determinantSevenNForm := by
  exact ⟨determinantSevenCertificateChange index,
    (determinantSevenCertificates_valid index).1,
    (determinantSevenCertificates_valid index).2⟩

private theorem determinantSevenCertificate00 :
    ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧
        gram (reducedDeterminantSevenMatrix 2 2 3 (-1 : ℤ) (-1 : ℤ) 0) change =
          determinantSevenNForm := by
  simpa [determinantSevenCertificateSource] using
    determinantSevenCertificateAt (0 : Fin 12)

private theorem determinantSevenCertificate01 :
    ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧
        gram (reducedDeterminantSevenMatrix 2 2 3 (-1 : ℤ) (-1 : ℤ) 1) change =
          determinantSevenNForm := by
  simpa [determinantSevenCertificateSource] using
    determinantSevenCertificateAt (1 : Fin 12)

private theorem determinantSevenCertificate02 :
    ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧
        gram (reducedDeterminantSevenMatrix 2 2 3 (-1 : ℤ) 0 (-1 : ℤ)) change =
          determinantSevenNForm := by
  simpa [determinantSevenCertificateSource] using
    determinantSevenCertificateAt (2 : Fin 12)

private theorem determinantSevenCertificate03 :
    ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧
        gram (reducedDeterminantSevenMatrix 2 2 3 (-1 : ℤ) 0 1) change =
          determinantSevenNForm := by
  simpa [determinantSevenCertificateSource] using
    determinantSevenCertificateAt (3 : Fin 12)

private theorem determinantSevenCertificate04 :
    ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧
        gram (reducedDeterminantSevenMatrix 2 2 3 (-1 : ℤ) 1 (-1 : ℤ)) change =
          determinantSevenNForm := by
  simpa [determinantSevenCertificateSource] using
    determinantSevenCertificateAt (4 : Fin 12)

private theorem determinantSevenCertificate05 :
    ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧
        gram (reducedDeterminantSevenMatrix 2 2 3 (-1 : ℤ) 1 0) change =
          determinantSevenNForm := by
  simpa [determinantSevenCertificateSource] using
    determinantSevenCertificateAt (5 : Fin 12)

private theorem determinantSevenCertificate06 :
    ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧
        gram (reducedDeterminantSevenMatrix 2 2 3 1 (-1 : ℤ) (-1 : ℤ)) change =
          determinantSevenNForm := by
  simpa [determinantSevenCertificateSource] using
    determinantSevenCertificateAt (6 : Fin 12)

private theorem determinantSevenCertificate07 :
    ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧
        gram (reducedDeterminantSevenMatrix 2 2 3 1 (-1 : ℤ) 0) change =
          determinantSevenNForm := by
  simpa [determinantSevenCertificateSource] using
    determinantSevenCertificateAt (7 : Fin 12)

private theorem determinantSevenCertificate08 :
    ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧
        gram (reducedDeterminantSevenMatrix 2 2 3 1 0 (-1 : ℤ)) change =
          determinantSevenNForm := by
  simpa [determinantSevenCertificateSource] using
    determinantSevenCertificateAt (8 : Fin 12)

private theorem determinantSevenCertificate09 :
    ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧
        gram (reducedDeterminantSevenMatrix 2 2 3 1 0 1) change =
          determinantSevenNForm := by
  simpa [determinantSevenCertificateSource] using
    determinantSevenCertificateAt (9 : Fin 12)

private theorem determinantSevenCertificate10 :
    ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧
        gram (reducedDeterminantSevenMatrix 2 2 3 1 1 0) change =
          determinantSevenNForm := by
  simpa [determinantSevenCertificateSource] using
    determinantSevenCertificateAt (10 : Fin 12)

private theorem determinantSevenCertificate11 :
    ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧
        gram (reducedDeterminantSevenMatrix 2 2 3 1 1 1) change =
          determinantSevenNForm := by
  simpa [determinantSevenCertificateSource] using
    determinantSevenCertificateAt (11 : Fin 12)

set_option maxHeartbeats 1000000 in
private theorem reduced_det_seven_a_two_certificate {c t s r : ℤ}
    (hcLower : 2 ≤ c) (hcUpper : c ≤ 3)
    (htLower : -1 ≤ t) (htUpper : t ≤ 1)
    (hsLower : -1 ≤ s) (hsUpper : s ≤ 1)
    (hrLower : -1 ≤ r) (hrUpper : r ≤ 1)
    (hdet : 2 * 2 * c + 2 * t * s * r - 2 * r ^ 2 - 2 * s ^ 2 - c * t ^ 2 = 7) :
    ∃ change : Matrix (Fin 3) (Fin 3) ℤ,
      IsUnit change ∧
        gram (reducedDeterminantSevenMatrix 2 2 c t s r) change =
          determinantSevenNForm := by
  interval_cases c <;> interval_cases t <;> interval_cases s <;> interval_cases r <;>
    norm_num at hdet
  all_goals first
    | exact determinantSevenCertificate00
    | exact determinantSevenCertificate01
    | exact determinantSevenCertificate02
    | exact determinantSevenCertificate03
    | exact determinantSevenCertificate04
    | exact determinantSevenCertificate05
    | exact determinantSevenCertificate06
    | exact determinantSevenCertificate07
    | exact determinantSevenCertificate08
    | exact determinantSevenCertificate09
    | exact determinantSevenCertificate10
    | exact determinantSevenCertificate11

private theorem det_gram_of_isUnit_seven {Q change : Matrix (Fin 3) (Fin 3) ℤ}
    (hchange : IsUnit change) : (gram Q change).det = Q.det := by
  have hdetUnit : IsUnit change.det := (Matrix.isUnit_iff_isUnit_det change).mp hchange
  rcases Int.isUnit_iff.mp hdetUnit with hdet | hdet
  · simp [gram, Matrix.det_mul, Matrix.det_transpose, hdet]
  · simp [gram, Matrix.det_mul, Matrix.det_transpose, hdet]

set_option maxHeartbeats 2000000 in
theorem determinantSeven_classification : DeterminantSevenClassification := by
  intro Q hQ hdetQ
  obtain ⟨change, hchange, hreduced⟩ := exists_minkowski_reduced_gram_basis hQ
  let A := gram Q change
  have hA : A.PosDef := gram_posDef hQ (Matrix.mulVec_injective_of_isUnit hchange)
  have hdetA : A.det = 7 := (det_gram_of_isUnit_seven hchange).trans hdetQ
  have haUpper : A 0 0 ≤ 2 :=
    minkowski_reduced_det_seven_bounds hA hreduced hdetA
  rcases hreduced with ⟨hab, hbc, htBound, hsBound, hrBound,
    _hpp, _hpn, _hnp, _hnn⟩
  let a := A 0 0
  let b := A 1 1
  let c := A 2 2
  let t := A 0 1
  let s := A 0 2
  let r := A 1 2
  change a ≤ 2 at haUpper
  change a ≤ b at hab
  change b ≤ c at hbc
  change |2 * t| ≤ a at htBound
  change |2 * s| ≤ a at hsBound
  change |2 * r| ≤ b at hrBound
  have ha : 0 < a := hA.diag_pos
  have hb : 0 < b := hA.diag_pos
  have hc : 0 < c := hA.diag_pos
  have h10 : A 1 0 = t := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 1 0)
      hA.isHermitian
    simpa [t] using hentry.symm
  have h20 : A 2 0 = s := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 2 0)
      hA.isHermitian
    simpa [s] using hentry.symm
  have h21 : A 2 1 = r := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 2 1)
      hA.isHermitian
    simpa [r] using hentry.symm
  have hdetFormula :
      a * b * c + 2 * t * s * r - a * r ^ 2 - b * s ^ 2 - c * t ^ 2 = 7 := by
    rw [← hdetA]
    simp [Matrix.det_fin_three, a, b, c, t, s, r, h10, h20, h21]
    ring
  have hsource : A = reducedDeterminantSevenMatrix a b c t s r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reducedDeterminantSevenMatrix, a, b, c, t, s, r, h10, h20, h21]
  by_cases haOne : a = 1
  · rw [haOne] at htBound hsBound
    have htZero : t = 0 := eq_zero_of_abs_two_le_one htBound
    have hsZero : s = 0 := eq_zero_of_abs_two_le_one hsBound
    have hbinaryDet : b * c - r ^ 2 = 7 := by
      rw [haOne, htZero, hsZero] at hdetFormula
      nlinarith only [hdetFormula]
    have hrLinear := abs_le.mp hrBound
    have hrSq : 4 * r ^ 2 ≤ b ^ 2 := by
      have hminus : 0 ≤ b - 2 * r := by omega
      have hplus : 0 ≤ b + 2 * r := by omega
      nlinarith only [mul_nonneg hminus hplus]
    have hbcMul : b ^ 2 ≤ b * c := by
      have hdiff : 0 ≤ c - b := by omega
      nlinarith only [mul_nonneg hb.le hdiff]
    have hbSquareBound : 3 * b ^ 2 ≤ 28 := by
      nlinarith only [hbinaryDet, hrSq, hbcMul]
    have hbLeThree : b ≤ 3 := by
      by_contra hbNot
      have hbFour : 4 ≤ b := by omega
      have hbSquare : 16 ≤ b ^ 2 := by
        nlinarith only [mul_nonneg (by omega : 0 ≤ b - 4) (by omega : 0 ≤ b + 4)]
      nlinarith only [hbSquareBound, hbSquare]
    interval_cases b
    · have hrZero : r = 0 := by omega
      have hcSeven : c = 7 := by nlinarith only [hbinaryDet, hrZero]
      have hcanonical : A = determinantSevenFForm := by
        rw [hsource]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [reducedDeterminantSevenMatrix, determinantSevenFForm, haOne,
            hcSeven, htZero, hsZero, hrZero]
      exact ⟨change, hchange, Or.inr (Or.inl hcanonical)⟩
    · have hrLower : -1 ≤ r := by omega
      have hrUpper : r ≤ 1 := by omega
      have hcLower : 2 ≤ c := by omega
      have hcUpper : c ≤ 4 := by nlinarith only [hbinaryDet, hrSq]
      interval_cases c <;> interval_cases r <;> norm_num at hbinaryDet
      · let finalChange := change * !![1, 0, 0; 0, 1, 0; 0, 0, -1]
        have hlastUnit : IsUnit (!![1, 0, 0; 0, 1, 0; 0, 0, -1] :
            Matrix (Fin 3) (Fin 3) ℤ) := by
          rw [Matrix.isUnit_iff_isUnit_det]
          simp [Matrix.det_fin_three]
        refine ⟨finalChange, hchange.mul hlastUnit, Or.inl ?_⟩
        change gram Q (change * !![1, 0, 0; 0, 1, 0; 0, 0, -1]) =
          sevenAdicTernaryForm
        rw [← gram_mul]
        change gram A (!![1, 0, 0; 0, 1, 0; 0, 0, -1]) =
          sevenAdicTernaryForm
        rw [hsource]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [gram, reducedDeterminantSevenMatrix, sevenAdicTernaryForm,
            Matrix.mul_apply, Fin.sum_univ_three, haOne, htZero, hsZero]
      · have hcanonical : A = sevenAdicTernaryForm := by
          rw [hsource]
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [reducedDeterminantSevenMatrix, sevenAdicTernaryForm,
              haOne, htZero, hsZero]
        exact ⟨change, hchange, Or.inl hcanonical⟩
    · have hrLower : -1 ≤ r := by omega
      have hrUpper : r ≤ 1 := by omega
      interval_cases r <;> norm_num at hbinaryDet <;> omega
  · have haTwo : a = 2 :=
      int_eq_two_of_pos_le_two_ne_one ha haUpper haOne
    have htLinear := abs_le.mp htBound
    have hsLinear := abs_le.mp hsBound
    have hrLinear := abs_le.mp hrBound
    have htSq : 4 * t ^ 2 ≤ a ^ 2 := by
      have hminus : 0 ≤ a - 2 * t := by omega
      have hplus : 0 ≤ a + 2 * t := by omega
      nlinarith only [mul_nonneg hminus hplus]
    have hsSq : 4 * s ^ 2 ≤ a ^ 2 := by
      have hminus : 0 ≤ a - 2 * s := by omega
      have hplus : 0 ≤ a + 2 * s := by omega
      nlinarith only [mul_nonneg hminus hplus]
    have hrSq : 4 * r ^ 2 ≤ b ^ 2 := by
      have hminus : 0 ≤ b - 2 * r := by omega
      have hplus : 0 ≤ b + 2 * r := by omega
      nlinarith only [mul_nonneg hminus hplus]
    have htScaled : 4 * c * t ^ 2 ≤ c * a ^ 2 := by
      have hdiff : 0 ≤ a ^ 2 - 4 * t ^ 2 := by nlinarith only [htSq]
      nlinarith only [mul_nonneg hc.le hdiff]
    have hsScaled : 4 * b * s ^ 2 ≤ b * a ^ 2 := by
      have hdiff : 0 ≤ a ^ 2 - 4 * s ^ 2 := by nlinarith only [hsSq]
      nlinarith only [mul_nonneg hb.le hdiff]
    have hrScaled : 4 * a * r ^ 2 ≤ a * b ^ 2 := by
      have hdiff : 0 ≤ b ^ 2 - 4 * r ^ 2 := by nlinarith only [hrSq]
      nlinarith only [mul_nonneg ha.le hdiff]
    have hproduct : 0 ≤ t * s * r :=
      reduced_det_seven_product_nonnegative hab hbc htBound hsBound hrBound
        _hpp _hpn _hnp _hnn hdetFormula
    have hfirstNonneg : 0 ≤ a * (b - a) * (3 * b + a) := by positivity
    have hfactor : 0 ≤ 4 * b - a := by nlinarith only [ha, hab]
    have hsecondNonneg : 0 ≤ a * (c - b) * (4 * b - a) :=
      mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hbc)) hfactor
    have hdetSos :
        a ^ 3 + a * (b - a) * (3 * b + a) +
            a * (c - b) * (4 * b - a) ≤ 28 := by
      nlinarith only [hdetFormula, hproduct, htScaled, hsScaled, hrScaled]
    have hbTwo : b = 2 := by
      by_contra hbNot
      have hbThree : 3 ≤ b := by omega
      rw [haTwo] at hdetSos hsecondNonneg
      have hlower : 22 ≤ 2 * (b - 2) * (3 * b + 2) := by
        nlinarith [mul_nonneg (by omega : 0 ≤ b - 3) (by omega : 0 ≤ 6 * b + 22)]
      nlinarith only [hdetSos, hsecondNonneg, hlower]
    have hcUpper : c ≤ 3 := by
      rw [haTwo, hbTwo] at hdetSos
      nlinarith
    have hcLower : 2 ≤ c := by omega
    rw [haTwo, hbTwo] at hdetFormula
    rw [haTwo] at htLinear hsLinear
    rw [hbTwo] at hrLinear
    have htLower : -1 ≤ t := by omega
    have htUpper : t ≤ 1 := by omega
    have hsLower : -1 ≤ s := by omega
    have hsUpper : s ≤ 1 := by omega
    have hrLower : -1 ≤ r := by omega
    have hrUpper : r ≤ 1 := by omega
    obtain ⟨lastChange, hlastUnit, hlastCanonical⟩ :=
      reduced_det_seven_a_two_certificate hcLower hcUpper
        htLower htUpper hsLower hsUpper hrLower hrUpper hdetFormula
    let finalChange := change * lastChange
    refine ⟨finalChange, hchange.mul hlastUnit, Or.inr (Or.inr ?_)⟩
    change gram Q (change * lastChange) = determinantSevenNForm
    rw [← gram_mul]
    change gram A lastChange = determinantSevenNForm
    rw [hsource]
    simpa [haTwo, hbTwo] using hlastCanonical

end Submission.Escalator
