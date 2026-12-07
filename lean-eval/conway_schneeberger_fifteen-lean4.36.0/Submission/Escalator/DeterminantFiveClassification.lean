import Submission.Escalator.DeterminantFiveArithmetic

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix

namespace Submission.Escalator

private def conormTreePolynomialFive (p q z u v w : ℤ) : ℤ :=
  p * q * z + p * q * v + p * q * w + p * z * u +
    p * z * w + p * u * v + p * u * w + p * v * w +
    q * z * u + q * z * v + q * u * v + q * u * w +
    q * v * w + z * u * v + z * u * w + z * v * w

private theorem le_triple_product_of_one_le_five (x y z : ℤ)
    (hx : 0 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : x ≤ x * y * z := by
  have hy0 : 0 ≤ y - 1 := by omega
  have hz0 : 0 ≤ z - 1 := by omega
  have hyz : 1 ≤ y * z := by
    nlinarith [mul_nonneg hy0 hz0]
  have hyz0 : 0 ≤ y * z - 1 := by omega
  nlinarith [mul_nonneg hx hyz0]

private theorem conorm_fourth_degree_bound_of_negative_five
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

private theorem conorm_tree_identity_of_negative_five
    {a b c t s r : ℤ}
    (hdet : a * b * c + 2 * t * s * r - a * r ^ 2 - b * s ^ 2 - c * t ^ 2 = 5)
    (hproduct : t * s * r < 0) :
    conormTreePolynomialFive (a - |t| - |s|) (b - |t| - |r|)
      (c - |s| - |r|) |t| |s| |r| = 5 := by
  have hproductAbs : t * s * r = -(|t| * |s| * |r|) := by
    have habs : |t * s * r| = |t| * |s| * |r| := by simp [abs_mul]
    rw [abs_of_neg hproduct] at habs
    nlinarith
  rw [← hdet]
  simp only [conormTreePolynomialFive]
  rw [show 2 * t * s * r = -2 * (|t| * |s| * |r|) by
    nlinarith only [hproductAbs]]
  ring_nf
  rw [sq_abs t, sq_abs s, sq_abs r]
  ring

private theorem reduced_det_five_product_nonnegative
    {a b c t s r : ℤ} (hab : a ≤ b) (hbc : b ≤ c)
    (htAbs : |2 * t| ≤ a) (hsAbs : |2 * s| ≤ a) (hrAbs : |2 * r| ≤ b)
    (hpp : a ≤ a + b + c + 2 * t + 2 * s + 2 * r)
    (hpn : a ≤ a + b + c + 2 * t - 2 * s - 2 * r)
    (hnp : a ≤ a + b + c - 2 * t + 2 * s - 2 * r)
    (hnn : a ≤ a + b + c - 2 * t - 2 * s + 2 * r)
    (hdet : a * b * c + 2 * t * s * r - a * r ^ 2 - b * s ^ 2 - c * t ^ 2 = 5) :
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
  have hp : 0 ≤ p := by dsimp [p]; nlinarith
  have hq : 0 ≤ q := by dsimp [q]; nlinarith
  have hz : 0 ≤ z := by dsimp [z]; nlinarith
  have htu : 1 ≤ u := by
    have htNe : t ≠ 0 := by intro ht; simp [ht] at hproductNeg
    dsimp [u]
    have := abs_pos.mpr htNe
    omega
  have hsv : 1 ≤ v := by
    have hsNe : s ≠ 0 := by intro hs; simp [hs] at hproductNeg
    dsimp [v]
    have := abs_pos.mpr hsNe
    omega
  have hrw : 1 ≤ w := by
    have hrNe : r ≠ 0 := by intro hr; simp [hr] at hproductNeg
    dsimp [w]
    have := abs_pos.mpr hrNe
    omega
  have hfourth : a ≤ p + q + z := by
    simpa [p, q, z, u, v, w] using
      conorm_fourth_degree_bound_of_negative_five hproductNeg hpp hpn hnp hnn
  have htree : conormTreePolynomialFive p q z u v w = 5 := by
    simpa [p, q, z, u, v, w] using
      conorm_tree_identity_of_negative_five hdet hproductNeg
  have hpTerms : 3 * (p + q + z) ≤ conormTreePolynomialFive p q z u v w := by
    have hpuv := le_triple_product_of_one_le_five p u v hp htu hsv
    have hpuw := le_triple_product_of_one_le_five p u w hp htu hrw
    have hpvw := le_triple_product_of_one_le_five p v w hp hsv hrw
    have hquv := le_triple_product_of_one_le_five q u v hq htu hsv
    have hquw := le_triple_product_of_one_le_five q u w hq htu hrw
    have hqvw := le_triple_product_of_one_le_five q v w hq hsv hrw
    have hzuv := le_triple_product_of_one_le_five z u v hz htu hsv
    have hzuw := le_triple_product_of_one_le_five z u w hz htu hrw
    have hzvw := le_triple_product_of_one_le_five z v w hz hsv hrw
    have hnonneg : 0 ≤ conormTreePolynomialFive p q z u v w -
        (p * u * v + p * u * w + p * v * w + q * u * v + q * u * w +
          q * v * w + z * u * v + z * u * w + z * v * w) := by
      simp only [conormTreePolynomialFive]
      ring_nf
      positivity
    have hselected : 3 * (p + q + z) ≤
        p * u * v + p * u * w + p * v * w + q * u * v + q * u * w +
          q * v * w + z * u * v + z * u * w + z * v * w := by
      linarith only [hpuv, hpuw, hpvw, hquv, hquw, hqvw, hzuv, hzuw, hzvw]
    linarith only [hselected, hnonneg]
  have haTwo : 2 ≤ a := by nlinarith only [htSize, htu]
  rw [htree] at hpTerms
  omega

set_option maxHeartbeats 1000000 in
private theorem minkowski_reduced_det_five_first_eq_one
    {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : A.PosDef)
    (hreduced : IsMinkowskiReducedTernary A) (hdet : A.det = 5) :
    A 0 0 = 1 := by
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
      a * b * c + 2 * t * s * r - a * r ^ 2 - b * s ^ 2 - c * t ^ 2 = 5 := by
    rw [← hdet]
    simp [Matrix.det_fin_three, a, b, c, t, s, r, h10, h20, h21]
    ring
  have hproduct : 0 ≤ t * s * r :=
    reduced_det_five_product_nonnegative hab hbc htBound hsBound hrBound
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
          a * (c - b) * (4 * b - a) ≤ 20 := by
    nlinarith only [hdetFormula, hproduct, htScaled, hsScaled, hrScaled]
  have haLeTwo : a ≤ 2 := by
    by_contra haNot
    have haThree : 3 ≤ a := by omega
    have hfactorCubic : 0 ≤ a ^ 2 + 3 * a + 9 := by nlinarith [sq_nonneg a]
    have hcubic : 27 ≤ a ^ 3 := by
      nlinarith [mul_nonneg (by omega : 0 ≤ a - 3) hfactorCubic]
    nlinarith only [hdetSos, hfirstNonneg, hsecondNonneg, hcubic]
  by_cases haOne : a = 1
  · simpa [a] using haOne
  · have haTwo : a = 2 := by omega
    have hbLeTwo : b ≤ 2 := by
      by_contra hbNot
      have hbThree : 3 ≤ b := by omega
      have hproductLower : 11 ≤ (b - 2) * (3 * b + 2) := by
        have := mul_le_mul (by omega : 1 ≤ b - 2) (by omega : 11 ≤ 3 * b + 2)
          (by norm_num : 0 ≤ (11 : ℤ)) (by omega : 0 ≤ b - 2)
        norm_num at this ⊢
        exact this
      rw [haTwo] at hdetSos hsecondNonneg
      nlinarith only [hdetSos, hsecondNonneg, hproductLower]
    have hbTwo : b = 2 := by omega
    have hcLeThree : c ≤ 3 := by
      rw [haTwo, hbTwo] at hdetSos
      nlinarith
    rw [haTwo, hbTwo] at hdetFormula
    rw [haTwo] at htLinear hsLinear
    rw [hbTwo] at hrLinear
    have hcLower : 2 ≤ c := by omega
    have htLower : -1 ≤ t := by omega
    have htUpper : t ≤ 1 := by omega
    have hsLower : -1 ≤ s := by omega
    have hsUpper : s ≤ 1 := by omega
    have hrLower : -1 ≤ r := by omega
    have hrUpper : r ≤ 1 := by omega
    interval_cases c <;> interval_cases t <;> interval_cases s <;> interval_cases r <;>
      norm_num at hdetFormula

private def negateThirdFive : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, -1]

private theorem negateThirdFive_isUnit : IsUnit negateThirdFive := by
  have hdet : negateThirdFive.det = -1 := by decide
  rw [Matrix.isUnit_iff_isUnit_det, hdet]
  norm_num

private theorem det_gram_of_isUnit_five {Q change : Matrix (Fin 3) (Fin 3) ℤ}
    (hchange : IsUnit change) : (gram Q change).det = Q.det := by
  have hdetUnit : IsUnit change.det := (Matrix.isUnit_iff_isUnit_det change).mp hchange
  rcases Int.isUnit_iff.mp hdetUnit with hdet | hdet
  · simp [gram, Matrix.det_mul, Matrix.det_transpose, hdet]
  · simp [gram, Matrix.det_mul, Matrix.det_transpose, hdet]

set_option maxHeartbeats 2000000 in
theorem determinantFive_classification : DeterminantFiveClassification := by
  intro Q hQ hdetQ
  obtain ⟨change, hchange, hreduced⟩ := exists_minkowski_reduced_gram_basis hQ
  let A := gram Q change
  have hA : A.PosDef := gram_posDef hQ (Matrix.mulVec_injective_of_isUnit hchange)
  have hdetA : A.det = 5 := (det_gram_of_isUnit_five hchange).trans hdetQ
  have ha : A 0 0 = 1 :=
    minkowski_reduced_det_five_first_eq_one hA hreduced hdetA
  rcases hreduced with ⟨hab, hbc, htBound, hsBound, hrBound,
    _hpp, _hpn, _hnp, _hnn⟩
  change A 0 0 ≤ A 1 1 at hab
  change A 1 1 ≤ A 2 2 at hbc
  change |2 * A 0 1| ≤ A 0 0 at htBound
  change |2 * A 0 2| ≤ A 0 0 at hsBound
  change |2 * A 1 2| ≤ A 1 1 at hrBound
  have h10 : A 1 0 = A 0 1 := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 1 0)
      hA.isHermitian
    simpa using hentry.symm
  have h20 : A 2 0 = A 0 2 := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 2 0)
      hA.isHermitian
    simpa using hentry.symm
  have h21 : A 2 1 = A 1 2 := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 2 1)
      hA.isHermitian
    simpa using hentry.symm
  have htZero : A 0 1 = 0 := by
    have hlinear := abs_le.mp htBound
    rw [ha] at hlinear
    omega
  have hsZero : A 0 2 = 0 := by
    have hlinear := abs_le.mp hsBound
    rw [ha] at hlinear
    omega
  let b := A 1 1
  let c := A 2 2
  let r := A 1 2
  have hb : 0 < b := hA.diag_pos
  have hc : 0 < c := hA.diag_pos
  have hbc' : b ≤ c := hbc
  have hrAbs : |2 * r| ≤ b := hrBound
  have hbinaryDet : b * c - r ^ 2 = 5 := by
    rw [← hdetA]
    simp [Matrix.det_fin_three, b, c, r, ha, htZero, hsZero, h10, h20, h21]
    ring
  have hrLinear := abs_le.mp hrAbs
  have hrSq : 4 * r ^ 2 ≤ b ^ 2 := by
    have hminus : 0 ≤ b - 2 * r := by omega
    have hplus : 0 ≤ b + 2 * r := by omega
    nlinarith only [mul_nonneg hminus hplus]
  have hbcMul : b ^ 2 ≤ b * c := by
    have hdiff : 0 ≤ c - b := by omega
    nlinarith only [mul_nonneg hb.le hdiff]
  have hbSquareBound : 3 * b ^ 2 ≤ 20 := by
    nlinarith only [hbinaryDet, hrSq, hbcMul]
  have hbLeTwo : b ≤ 2 := by
    by_contra hbNot
    have hbThree : 3 ≤ b := by omega
    have hbSquare : 9 ≤ b ^ 2 := by
      nlinarith only [mul_nonneg (by omega : 0 ≤ b - 3) (by omega : 0 ≤ b + 3)]
    nlinarith only [hbSquareBound, hbSquare]
  by_cases hbOne : b = 1
  · have hrZero : r = 0 := by omega
    have hcFive : c = 5 := by nlinarith only [hbinaryDet, hbOne, hrZero]
    have hcanonical : A = determinantFiveSForm := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [determinantFiveSForm, ha, hbOne, hcFive, htZero, hsZero,
          hrZero, h10, h20, h21, b, c, r]
    exact ⟨change, hchange, Or.inr hcanonical⟩
  · have hbTwo : b = 2 := by omega
    have hrSqLeOne : r ^ 2 ≤ 1 := by nlinarith only [hrSq, hbTwo]
    have hcLeThree : c ≤ 3 := by
      nlinarith only [hbinaryDet, hrSqLeOne, hbTwo]
    have hcThree : c = 3 := by
      have hcTwo : 2 ≤ c := by omega
      have hcNotTwo : c ≠ 2 := by
        intro hcEq
        rw [hbTwo, hcEq] at hbinaryDet
        nlinarith only [hbinaryDet, sq_nonneg r]
      omega
    have hrSquare : r ^ 2 = 1 := by
      nlinarith only [hbinaryDet, hbTwo, hcThree]
    by_cases hrOne : r = 1
    · have hcanonical : A = determinantFiveTForm := by
        apply Matrix.ext
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [determinantFiveTForm, ha, hbTwo, hcThree, htZero, hsZero,
            hrOne, h10, h20, h21, b, c, r]
      exact ⟨change, hchange, Or.inl hcanonical⟩
    · have hrNegOne : r = -1 := (sq_eq_one_iff.mp hrSquare).resolve_left hrOne
      let finalChange := change * negateThirdFive
      have hfinalChange : IsUnit finalChange := hchange.mul negateThirdFive_isUnit
      refine ⟨finalChange, hfinalChange, Or.inl ?_⟩
      change gram Q (change * negateThirdFive) = determinantFiveTForm
      rw [← gram_mul]
      change gram A negateThirdFive = determinantFiveTForm
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [gram, negateThirdFive, determinantFiveTForm, Matrix.mul_apply,
          Fin.sum_univ_three, ha, hbTwo, hcThree, htZero, hsZero, hrNegOne,
          h10, h20, h21, b, c, r]

theorem determinantFive_primitive_coprime : DeterminantFivePrimitiveCoprimeCases :=
  determinantFive_primitive_coprime_of_classification determinantFive_classification

theorem oneTwoFive_even_primitive_coprime : OneTwoFiveEvenPrimitiveCoprimeCases :=
  oneTwoFive_even_primitive_coprime_of_determinantFiveClassification
    determinantFive_classification

end Submission.Escalator
