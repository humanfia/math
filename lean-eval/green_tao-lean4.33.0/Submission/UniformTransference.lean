import Submission.Transference

open scoped BigOperators Polynomial

namespace Submission.UniformTransference

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.Transference

noncomputable def positiveTail (cutoff : ℝ) (test : ℝ) : ℝ :=
  if cutoff < |test| then max test 0 else 0

lemma positiveTail_nonnegative (cutoff test : ℝ) :
    0 ≤ positiveTail cutoff test := by
  by_cases hTail : cutoff < |test|
  · simp [positiveTail, hTail]
  · simp [positiveTail, hTail]

lemma positiveTail_le_abs (cutoff test : ℝ) :
    positiveTail cutoff test ≤ |test| := by
  by_cases hTail : cutoff < |test|
  · simp only [positiveTail, if_pos hTail]
    exact max_le (le_abs_self test) (abs_nonneg test)
  · simp [positiveTail, hTail, abs_nonneg]

lemma positiveTail_le_power_div {momentOrder : ℕ} {cutoff test : ℝ}
    (hCutoff : 0 < cutoff) (hMomentOrder : 1 ≤ momentOrder) :
    positiveTail cutoff test ≤ |test| ^ momentOrder / cutoff ^ (momentOrder - 1) := by
  by_cases hTail : cutoff < |test|
  · have hPowerPositive : 0 < cutoff ^ (momentOrder - 1) :=
      pow_pos hCutoff _
    rw [div_eq_mul_inv]
    apply (le_div_iff₀ hPowerPositive).2
    calc
      positiveTail cutoff test * cutoff ^ (momentOrder - 1) ≤
          |test| * cutoff ^ (momentOrder - 1) :=
        mul_le_mul_of_nonneg_right (positiveTail_le_abs cutoff test) (pow_nonneg hCutoff.le _)
      _ ≤ |test| * |test| ^ (momentOrder - 1) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg test)
        exact pow_le_pow_left₀ hCutoff.le hTail.le _
      _ = |test| ^ momentOrder := by
        conv_rhs => rw [show momentOrder = (momentOrder - 1) + 1 by omega, pow_succ]
        ring
  · rw [positiveTail, if_neg hTail]
    positivity

theorem weightedPositiveTail_le {modulus momentOrder : ℕ} (hModulus : 0 < modulus)
    {majorant test : ZMod modulus → ℝ} {cutoff momentBound : ℝ}
    (hMajorant : ∀ value, 0 ≤ majorant value)
    (hCutoff : 0 < cutoff) (hMomentOrder : 1 ≤ momentOrder)
    (hMoment : weightedMomentFunctional hModulus majorant test momentOrder ≤ momentBound) :
    zmodAverage hModulus (fun value =>
      (majorant value + 1) * positiveTail cutoff (test value)) ≤
      momentBound / cutoff ^ (momentOrder - 1) := by
  calc
    zmodAverage hModulus (fun value =>
        (majorant value + 1) * positiveTail cutoff (test value)) ≤
      zmodAverage hModulus (fun value =>
        (majorant value + 1) *
          (|test value| ^ momentOrder / cutoff ^ (momentOrder - 1))) := by
      apply zmodAverage_mono hModulus
      intro value
      exact mul_le_mul_of_nonneg_left
        (positiveTail_le_power_div hCutoff hMomentOrder)
        (by linarith [hMajorant value])
    _ = weightedMomentFunctional hModulus majorant test momentOrder /
        cutoff ^ (momentOrder - 1) := by
      rw [show (fun value => (majorant value + 1) *
          (|test value| ^ momentOrder / cutoff ^ (momentOrder - 1))) =
          (fun value => (cutoff ^ (momentOrder - 1))⁻¹ *
            ((majorant value + 1) * |test value| ^ momentOrder)) by
        funext value
        rw [div_eq_mul_inv]
        ring, zmodAverage_smul, weightedMomentFunctional, div_eq_mul_inv]
      ring
    _ ≤ momentBound / cutoff ^ (momentOrder - 1) := by
      exact div_le_div_of_nonneg_right hMoment (pow_nonneg hCutoff.le _)

theorem convexDualTest_positiveTail_le {length momentOrder modulus : ℕ}
    (hModulus : 0 < modulus) {budget : ComplexityBudget}
    {pseudorandomError cutoff : ℝ} {majorant test : ZMod modulus → ℝ}
    (hPseudorandom :
      IsPseudorandomWithin length budget pseudorandomError modulus hModulus majorant)
    (hBudget : budget.LinearFormsDominates (dualMomentBudget length momentOrder))
    (hError : pseudorandomError ≤ 1) (hCutoff : 0 < cutoff)
    (hMomentOrder : 1 ≤ momentOrder)
    (hTest : test ∈ convexDualTestSet length hModulus majorant) :
    zmodAverage hModulus (fun value =>
      (majorant value + 1) * positiveTail cutoff (test value)) ≤
      (2 : ℝ) ^ (momentOrder * length + 2) /
        cutoff ^ (momentOrder - 1) := by
  exact weightedPositiveTail_le hModulus hPseudorandom.majorant_nonnegative hCutoff
    hMomentOrder
    (convexDualTest_weightedMoment_le hModulus hPseudorandom hBudget hError hTest)

noncomputable def polynomialTail (cutoff : ℝ) (polynomial : ℝ[X]) (test : ℝ) : ℝ :=
  if cutoff < |test| then |polynomial.eval test| else 0

lemma polynomialTail_nonnegative (cutoff : ℝ) (polynomial : ℝ[X]) (test : ℝ) :
    0 ≤ polynomialTail cutoff polynomial test := by
  by_cases hTail : cutoff < |test|
  · simp [polynomialTail, hTail, abs_nonneg]
  · simp [polynomialTail, hTail]

lemma abs_polynomial_eval_le_coefficientMass_mul_pow (polynomial : ℝ[X]) {test : ℝ}
    (hTest : 1 ≤ |test|) :
    |polynomial.eval test| ≤
      polynomialCoefficientMass polynomial * |test| ^ polynomial.natDegree := by
  classical
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  calc
    |∑ exponent ∈ polynomial.support,
        polynomial.coeff exponent * test ^ exponent| ≤
      ∑ exponent ∈ polynomial.support,
        |polynomial.coeff exponent * test ^ exponent| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ exponent ∈ polynomial.support,
        |polynomial.coeff exponent| * |test| ^ exponent := by
      apply Finset.sum_congr rfl
      intro exponent hExponent
      rw [abs_mul, abs_pow]
    _ ≤ ∑ exponent ∈ polynomial.support,
        |polynomial.coeff exponent| * |test| ^ polynomial.natDegree := by
      apply Finset.sum_le_sum
      intro exponent hExponent
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hTest
          (Polynomial.le_natDegree_of_mem_supp exponent hExponent))
        (abs_nonneg _)
    _ = polynomialCoefficientMass polynomial * |test| ^ polynomial.natDegree := by
      rw [polynomialCoefficientMass, Finset.sum_mul]

lemma pow_le_power_div {degree momentOrder : ℕ} {cutoff test : ℝ}
    (hCutoff : 0 < cutoff) (hTail : cutoff < |test|) (hDegree : degree ≤ momentOrder) :
    |test| ^ degree ≤ |test| ^ momentOrder / cutoff ^ (momentOrder - degree) := by
  have hDenominator : 0 < cutoff ^ (momentOrder - degree) := pow_pos hCutoff _
  apply (le_div_iff₀ hDenominator).2
  calc
    |test| ^ degree * cutoff ^ (momentOrder - degree) ≤
        |test| ^ degree * |test| ^ (momentOrder - degree) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hCutoff.le hTail.le _) (pow_nonneg (abs_nonneg test) _)
    _ = |test| ^ momentOrder := by
      rw [← pow_add]
      congr 1
      omega

lemma polynomialTail_le_power_div {momentOrder : ℕ} {cutoff test : ℝ}
    (polynomial : ℝ[X]) (hCutoffOne : 1 ≤ cutoff)
    (hDegree : polynomial.natDegree ≤ momentOrder) :
    polynomialTail cutoff polynomial test ≤
      polynomialCoefficientMass polynomial *
        (|test| ^ momentOrder / cutoff ^ (momentOrder - polynomial.natDegree)) := by
  by_cases hTail : cutoff < |test|
  · rw [polynomialTail, if_pos hTail]
    calc
      |polynomial.eval test| ≤
          polynomialCoefficientMass polynomial * |test| ^ polynomial.natDegree :=
        abs_polynomial_eval_le_coefficientMass_mul_pow polynomial (hCutoffOne.trans hTail.le)
      _ ≤ polynomialCoefficientMass polynomial *
          (|test| ^ momentOrder /
            cutoff ^ (momentOrder - polynomial.natDegree)) :=
        mul_le_mul_of_nonneg_left
          (pow_le_power_div (lt_of_lt_of_le zero_lt_one hCutoffOne) hTail hDegree)
          (polynomialCoefficientMass_nonnegative polynomial)
  · rw [polynomialTail, if_neg hTail]
    exact mul_nonneg (polynomialCoefficientMass_nonnegative polynomial)
      (div_nonneg (pow_nonneg (abs_nonneg test) _)
        (pow_nonneg (lt_of_lt_of_le zero_lt_one hCutoffOne).le _))

theorem weightedPolynomialTail_le {modulus momentOrder : ℕ} (hModulus : 0 < modulus)
    {majorant test : ZMod modulus → ℝ} {cutoff momentBound : ℝ}
    (polynomial : ℝ[X]) (hMajorant : ∀ value, 0 ≤ majorant value)
    (hCutoffOne : 1 ≤ cutoff) (hDegree : polynomial.natDegree ≤ momentOrder)
    (hMoment : weightedMomentFunctional hModulus majorant test momentOrder ≤ momentBound) :
    zmodAverage hModulus (fun value =>
      (majorant value + 1) * polynomialTail cutoff polynomial (test value)) ≤
      polynomialCoefficientMass polynomial * momentBound /
        cutoff ^ (momentOrder - polynomial.natDegree) := by
  have hCutoff : 0 < cutoff := lt_of_lt_of_le zero_lt_one hCutoffOne
  have hDenominator : 0 < cutoff ^ (momentOrder - polynomial.natDegree) :=
    pow_pos hCutoff _
  calc
    zmodAverage hModulus (fun value =>
        (majorant value + 1) * polynomialTail cutoff polynomial (test value)) ≤
      zmodAverage hModulus (fun value =>
        (majorant value + 1) *
          (polynomialCoefficientMass polynomial *
            (|test value| ^ momentOrder /
              cutoff ^ (momentOrder - polynomial.natDegree)))) := by
      apply zmodAverage_mono hModulus
      intro value
      exact mul_le_mul_of_nonneg_left
        (polynomialTail_le_power_div polynomial hCutoffOne hDegree)
        (by linarith [hMajorant value])
    _ = (polynomialCoefficientMass polynomial /
          cutoff ^ (momentOrder - polynomial.natDegree)) *
        weightedMomentFunctional hModulus majorant test momentOrder := by
      rw [show (fun value => (majorant value + 1) *
          (polynomialCoefficientMass polynomial *
            (|test value| ^ momentOrder /
              cutoff ^ (momentOrder - polynomial.natDegree)))) =
          (fun value => (polynomialCoefficientMass polynomial /
              cutoff ^ (momentOrder - polynomial.natDegree)) *
            ((majorant value + 1) * |test value| ^ momentOrder)) by
        funext value
        ring, zmodAverage_smul, weightedMomentFunctional]
    _ ≤ (polynomialCoefficientMass polynomial /
          cutoff ^ (momentOrder - polynomial.natDegree)) * momentBound := by
      exact mul_le_mul_of_nonneg_left hMoment
        (div_nonneg (polynomialCoefficientMass_nonnegative polynomial)
          hDenominator.le)
    _ = polynomialCoefficientMass polynomial * momentBound /
        cutoff ^ (momentOrder - polynomial.natDegree) := by ring

lemma positivePart_sub_polynomial_abs_le {cutoff tolerance test : ℝ}
    (polynomial : ℝ[X]) (hTolerance : 0 ≤ tolerance)
    (hApproximation : ∀ value ∈ Set.Icc (-cutoff) cutoff,
      |polynomial.eval value - max value 0| < tolerance) :
    |max test 0 - polynomial.eval test| ≤
      tolerance + positiveTail cutoff test + polynomialTail cutoff polynomial test := by
  by_cases hTail : cutoff < |test|
  · have hPositivePart : 0 ≤ max test 0 := le_max_right _ _
    calc
      |max test 0 - polynomial.eval test| ≤
          |max test 0| + |polynomial.eval test| := abs_sub _ _
      _ = max test 0 + |polynomial.eval test| := by rw [abs_of_nonneg hPositivePart]
      _ ≤ tolerance + positiveTail cutoff test + polynomialTail cutoff polynomial test := by
        rw [positiveTail, if_pos hTail, polynomialTail, if_pos hTail]
        linarith
  · have hInterval : test ∈ Set.Icc (-cutoff) cutoff := by
      exact (abs_le.mp (le_of_not_gt hTail))
    have hApproximation' := (hApproximation test hInterval).le
    rw [positiveTail, if_neg hTail, polynomialTail, if_neg hTail]
    simpa only [add_zero, abs_sub_comm] using hApproximation'

theorem positivePartControl_of_uniformPolynomialCorrelation
    (length momentOrder : ℕ) {tolerance cutoff : ℝ} (polynomial : ℝ[X])
    (hTolerance : 0 < tolerance) (hCutoffOne : 1 ≤ cutoff)
    (hMomentOrder : 1 ≤ momentOrder)
    (hDegree : polynomial.natDegree ≤ momentOrder)
    (hApproximation : ∀ value ∈ Set.Icc (-cutoff) cutoff,
      |polynomial.eval value - max value 0| < tolerance / 12)
    (hTailBound :
      (2 : ℝ) ^ (momentOrder * length + 2) / cutoff ^ (momentOrder - 1) +
        polynomialCoefficientMass polynomial *
          (2 : ℝ) ^ (momentOrder * length + 2) /
            cutoff ^ (momentOrder - polynomial.natDegree) ≤ tolerance / 2)
    {modulus : ℕ} (hModulus : 0 < modulus) {budget : ComplexityBudget}
    {pseudorandomError : ℝ} {majorant : ZMod modulus → ℝ}
    (hPseudorandom :
      IsPseudorandomWithin length budget pseudorandomError modulus hModulus majorant)
    (hBudget : budget.LinearFormsDominates (dualMomentBudget length momentOrder))
    (hError : pseudorandomError ≤ 1)
    (hPolynomialControl :
      PolynomialCorrelationControlAt length hModulus majorant polynomial (tolerance / 4)) :
    PositivePartControlAt length hModulus majorant tolerance := by
  intro test hTest
  let difference : ZMod modulus → ℝ := fun value =>
    (majorant value - 1) *
      (positivePartFunction test value - polynomial.eval (test value))
  have hMajorantAbs : ∀ value, |majorant value - 1| ≤ majorant value + 1 := by
    intro value
    calc
      |majorant value - 1| ≤ |majorant value| + |(1 : ℝ)| := abs_sub _ _
      _ = majorant value + 1 := by
        simp [abs_of_nonneg (hPseudorandom.majorant_nonnegative value)]
  have hDifferencePointwise : ∀ value,
      |difference value| ≤ (majorant value + 1) *
        (tolerance / 12 + positiveTail cutoff (test value) +
          polynomialTail cutoff polynomial (test value)) := by
    intro value
    dsimp only [difference, positivePartFunction]
    rw [abs_mul]
    exact mul_le_mul (hMajorantAbs value)
      (positivePart_sub_polynomial_abs_le polynomial (by positivity) hApproximation)
      (abs_nonneg _)
      (by linarith [hPseudorandom.majorant_nonnegative value])
  have hMajorantMean : zmodAverage hModulus majorant ≤ 2 := by
    have hNormalized := hPseudorandom.normalized
    rw [abs_le] at hNormalized
    linarith
  have hPositiveTail := convexDualTest_positiveTail_le hModulus hPseudorandom
    hBudget hError (lt_of_lt_of_le zero_lt_one hCutoffOne) hMomentOrder hTest
  have hMoment := convexDualTest_weightedMoment_le hModulus hPseudorandom
    hBudget hError hTest
  have hPolynomialTail := weightedPolynomialTail_le hModulus polynomial
    hPseudorandom.majorant_nonnegative hCutoffOne hDegree hMoment
  have hDifferenceAverage : |zmodAverage hModulus difference| ≤ 3 * tolerance / 4 := by
    calc
      |zmodAverage hModulus difference| ≤
          zmodAverage hModulus (fun value => |difference value|) :=
        abs_zmodAverage_le_average_abs hModulus difference
      _ ≤ zmodAverage hModulus (fun value => (majorant value + 1) *
          (tolerance / 12 + positiveTail cutoff (test value) +
            polynomialTail cutoff polynomial (test value))) :=
        zmodAverage_mono hModulus hDifferencePointwise
      _ = tolerance / 12 * (zmodAverage hModulus majorant + 1) +
          zmodAverage hModulus (fun value =>
            (majorant value + 1) * positiveTail cutoff (test value)) +
          zmodAverage hModulus (fun value =>
            (majorant value + 1) * polynomialTail cutoff polynomial (test value)) := by
        rw [show (fun value => (majorant value + 1) *
            (tolerance / 12 + positiveTail cutoff (test value) +
              polynomialTail cutoff polynomial (test value))) =
            (fun value => tolerance / 12 * (majorant value + 1) +
              (majorant value + 1) * positiveTail cutoff (test value) +
              (majorant value + 1) * polynomialTail cutoff polynomial (test value)) by
          funext value
          ring, zmodAverage_add, zmodAverage_add, zmodAverage_smul,
          zmodAverage_add, zmodAverage_const]
      _ ≤ tolerance / 4 +
          ((2 : ℝ) ^ (momentOrder * length + 2) /
              cutoff ^ (momentOrder - 1) +
            polynomialCoefficientMass polynomial *
              (2 : ℝ) ^ (momentOrder * length + 2) /
                cutoff ^ (momentOrder - polynomial.natDegree)) := by
        have hCore :
            tolerance / 12 * (zmodAverage hModulus majorant + 1) ≤ tolerance / 4 := by
          calc
            tolerance / 12 * (zmodAverage hModulus majorant + 1) ≤
                tolerance / 12 * 3 :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = tolerance / 4 := by ring
        simpa only [add_assoc] using
          add_le_add (add_le_add hCore hPositiveTail) hPolynomialTail
      _ ≤ tolerance / 4 + tolerance / 2 := add_le_add_right hTailBound _
      _ = 3 * tolerance / 4 := by ring
  have hPolynomialAverage := hPolynomialControl test hTest
  have hDecomposition :
      zmodAverage hModulus (fun value =>
          (majorant value - 1) * positivePartFunction test value) =
        zmodAverage hModulus (fun value =>
          (majorant value - 1) * polynomial.eval (test value)) +
          zmodAverage hModulus difference := by
    rw [← zmodAverage_add]
    congr 1
    funext value
    dsimp only [difference]
    ring
  change zmodAverage hModulus (fun value =>
    (majorant value - 1) * positivePartFunction test value) ≤ tolerance
  rw [hDecomposition]
  calc
    zmodAverage hModulus (fun value =>
          (majorant value - 1) * polynomial.eval (test value)) +
        zmodAverage hModulus difference ≤
      |zmodAverage hModulus (fun value =>
          (majorant value - 1) * polynomial.eval (test value))| +
        |zmodAverage hModulus difference| :=
      add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ tolerance / 4 + 3 * tolerance / 4 :=
      add_le_add hPolynomialAverage hDifferenceAverage
    _ = tolerance := by ring

noncomputable def uniformPositivePartCutoff (length : ℕ) : ℝ :=
  2 * (2 : ℝ) ^ length

lemma one_le_uniformPositivePartCutoff (length : ℕ) :
    1 ≤ uniformPositivePartCutoff length := by
  dsimp [uniformPositivePartCutoff]
  have hPower : 1 ≤ (2 : ℝ) ^ length := one_le_pow₀ (by norm_num)
  linarith

lemma two_pow_moment_eq (length momentOrder : ℕ) :
    (2 : ℝ) ^ (momentOrder * length + 2) =
      4 * ((2 : ℝ) ^ length) ^ momentOrder := by
  rw [Nat.mul_comm momentOrder length, pow_add, pow_mul]
  norm_num
  ring

lemma uniformPositivePart_firstTail_eq (length degree extra : ℕ) :
    (2 : ℝ) ^ ((degree + 1 + extra) * length + 2) /
        uniformPositivePartCutoff length ^ ((degree + 1 + extra) - 1) =
      (4 * (2 : ℝ) ^ length * ((1 : ℝ) / 2) ^ degree) *
        ((1 : ℝ) / 2) ^ extra := by
  let scale : ℝ := (2 : ℝ) ^ length
  have hScale : scale ≠ 0 := by positivity
  rw [two_pow_moment_eq]
  change 4 * scale ^ (degree + 1 + extra) /
      (2 * scale) ^ ((degree + 1 + extra) - 1) =
    (4 * scale * ((1 : ℝ) / 2) ^ degree) * ((1 : ℝ) / 2) ^ extra
  have hSubtraction : degree + 1 + extra - 1 = degree + extra := by omega
  rw [hSubtraction, show degree + 1 + extra = 1 + (degree + extra) by omega,
    pow_add, pow_one]
  calc
    4 * (scale * scale ^ (degree + extra)) / (2 * scale) ^ (degree + extra) =
        4 * scale * (scale ^ (degree + extra) / (2 * scale) ^ (degree + extra)) := by
      ring
    _ = 4 * scale * (scale / (2 * scale)) ^ (degree + extra) := by rw [div_pow]
    _ = 4 * scale * ((1 : ℝ) / 2) ^ (degree + extra) := by
      congr 2
      field_simp
    _ = (4 * scale * ((1 : ℝ) / 2) ^ degree) * ((1 : ℝ) / 2) ^ extra := by
      rw [pow_add]
      ring

lemma uniformPositivePart_polynomialTail_eq
    (length degree extra : ℕ) (coefficientMass : ℝ) :
    coefficientMass * (2 : ℝ) ^ ((degree + 1 + extra) * length + 2) /
        uniformPositivePartCutoff length ^ ((degree + 1 + extra) - degree) =
      (2 * coefficientMass * ((2 : ℝ) ^ length) ^ degree) *
        ((1 : ℝ) / 2) ^ extra := by
  let scale : ℝ := (2 : ℝ) ^ length
  have hScale : scale ≠ 0 := by positivity
  rw [two_pow_moment_eq]
  change coefficientMass * (4 * scale ^ (degree + 1 + extra)) /
      (2 * scale) ^ ((degree + 1 + extra) - degree) =
    (2 * coefficientMass * scale ^ degree) * ((1 : ℝ) / 2) ^ extra
  have hSubtraction : degree + 1 + extra - degree = 1 + extra := by omega
  rw [hSubtraction, show degree + 1 + extra = degree + (1 + extra) by omega, pow_add]
  calc
    coefficientMass * (4 * (scale ^ degree * scale ^ (1 + extra))) /
          (2 * scale) ^ (1 + extra) =
        4 * coefficientMass * scale ^ degree *
          (scale ^ (1 + extra) / (2 * scale) ^ (1 + extra)) := by ring
    _ = 4 * coefficientMass * scale ^ degree *
        (scale / (2 * scale)) ^ (1 + extra) := by rw [div_pow]
    _ = 4 * coefficientMass * scale ^ degree * ((1 : ℝ) / 2) ^ (1 + extra) := by
      congr 2
      field_simp
    _ = (2 * coefficientMass * scale ^ degree) * ((1 : ℝ) / 2) ^ extra := by
      rw [pow_add, pow_one]
      ring

theorem exists_uniformPositivePart_tailMomentOrder (length : ℕ) (polynomial : ℝ[X])
    {tailTolerance : ℝ} (hTailTolerance : 0 < tailTolerance) :
    ∃ momentOrder : ℕ,
      1 ≤ momentOrder ∧ polynomial.natDegree ≤ momentOrder ∧
        (2 : ℝ) ^ (momentOrder * length + 2) /
            uniformPositivePartCutoff length ^ (momentOrder - 1) +
          polynomialCoefficientMass polynomial *
            (2 : ℝ) ^ (momentOrder * length + 2) /
              uniformPositivePartCutoff length ^
                (momentOrder - polynomial.natDegree) ≤ tailTolerance := by
  let coefficient : ℝ :=
    4 * (2 : ℝ) ^ length * ((1 : ℝ) / 2) ^ polynomial.natDegree +
      2 * polynomialCoefficientMass polynomial *
        ((2 : ℝ) ^ length) ^ polynomial.natDegree
  have hPowers : Filter.Tendsto (fun extra : ℕ => ((1 : ℝ) / 2) ^ extra)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hScaled : Filter.Tendsto (fun extra : ℕ =>
      coefficient * ((1 : ℝ) / 2) ^ extra) Filter.atTop (nhds 0) := by
    simpa using hPowers.const_mul coefficient
  have hEventually : ∀ᶠ extra : ℕ in Filter.atTop,
      coefficient * ((1 : ℝ) / 2) ^ extra < tailTolerance :=
    hScaled.eventually_lt tendsto_const_nhds hTailTolerance
  obtain ⟨extra, hExtra⟩ := hEventually.exists
  refine ⟨polynomial.natDegree + 1 + extra, by omega, by omega, ?_⟩
  rw [uniformPositivePart_firstTail_eq, uniformPositivePart_polynomialTail_eq]
  calc
    (4 * (2 : ℝ) ^ length * ((1 : ℝ) / 2) ^ polynomial.natDegree) *
          ((1 : ℝ) / 2) ^ extra +
        (2 * polynomialCoefficientMass polynomial *
          ((2 : ℝ) ^ length) ^ polynomial.natDegree) * ((1 : ℝ) / 2) ^ extra =
      coefficient * ((1 : ℝ) / 2) ^ extra := by
        dsimp only [coefficient]
        ring
    _ ≤ tailTolerance := hExtra.le

structure UniformPositivePartParameters (length : ℕ) (tolerance : ℝ) where
  polynomial : ℝ[X]
  momentOrder : ℕ
  momentOrder_pos : 1 ≤ momentOrder
  degree_le : polynomial.natDegree ≤ momentOrder
  approximation : ∀ value ∈ Set.Icc (-uniformPositivePartCutoff length)
      (uniformPositivePartCutoff length),
    |polynomial.eval value - max value 0| < tolerance / 12
  tail_bound :
    (2 : ℝ) ^ (momentOrder * length + 2) /
        uniformPositivePartCutoff length ^ (momentOrder - 1) +
      polynomialCoefficientMass polynomial *
        (2 : ℝ) ^ (momentOrder * length + 2) /
          uniformPositivePartCutoff length ^ (momentOrder - polynomial.natDegree) ≤
      tolerance / 2

theorem exists_uniformPositivePartParameters (length : ℕ) {tolerance : ℝ}
    (hTolerance : 0 < tolerance) : Nonempty (UniformPositivePartParameters length tolerance) := by
  have hContinuous : ContinuousOn (fun value : ℝ => max value 0)
      (Set.Icc (-uniformPositivePartCutoff length) (uniformPositivePartCutoff length)) :=
    (continuous_id.max continuous_const).continuousOn
  obtain ⟨polynomial, hApproximation⟩ := exists_polynomial_near_of_continuousOn
    (-uniformPositivePartCutoff length) (uniformPositivePartCutoff length)
    (fun value : ℝ => max value 0) hContinuous (tolerance / 12) (by positivity)
  obtain ⟨momentOrder, hMomentOrder, hDegree, hTail⟩ :=
    exists_uniformPositivePart_tailMomentOrder length polynomial (show 0 < tolerance / 2 by positivity)
  exact ⟨⟨polynomial, momentOrder, hMomentOrder, hDegree, hApproximation, hTail⟩⟩

noncomputable def uniformPositivePartParameters (length : ℕ) (tolerance : ℝ)
    (hTolerance : 0 < tolerance) : UniformPositivePartParameters length tolerance :=
  Classical.choice (exists_uniformPositivePartParameters length hTolerance)

noncomputable def uniformPositivePartPolynomial (length : ℕ) (tolerance : ℝ)
    (hTolerance : 0 < tolerance) : ℝ[X] :=
  (uniformPositivePartParameters length tolerance hTolerance).polynomial

noncomputable def uniformPositivePartMomentOrder (length : ℕ) (tolerance : ℝ)
    (hTolerance : 0 < tolerance) : ℕ :=
  (uniformPositivePartParameters length tolerance hTolerance).momentOrder

noncomputable def uniformPositivePartLinearFormsBudget (length : ℕ) (tolerance : ℝ)
    (hTolerance : 0 < tolerance) : ComplexityBudget :=
  dualMomentBudget length (uniformPositivePartMomentOrder length tolerance hTolerance)

noncomputable def uniformPositivePartProductBudget (length : ℕ) (tolerance : ℝ)
    (hTolerance : 0 < tolerance) : ℕ :=
  (uniformPositivePartPolynomial length tolerance hTolerance).natDegree

noncomputable def uniformPositivePartCoefficientBound (length : ℕ) (tolerance : ℝ)
    (hTolerance : 0 < tolerance) : ℝ :=
  max (polynomialCoefficientMass
    (uniformPositivePartPolynomial length tolerance hTolerance)) 1

noncomputable def uniformPositivePartProductError (length : ℕ) (tolerance : ℝ)
    (hTolerance : 0 < tolerance) : ℝ :=
  tolerance / (4 * uniformPositivePartCoefficientBound length tolerance hTolerance)

def uniformPositivePartPseudorandomErrorThreshold (_length : ℕ) (_tolerance : ℝ) : ℝ :=
  1

theorem uniformPositivePartControl_of_polynomialCorrelation
    (length : ℕ) {tolerance : ℝ} (hTolerance : 0 < tolerance)
    {modulus : ℕ} (hModulus : 0 < modulus) {budget : ComplexityBudget}
    {pseudorandomError : ℝ} {majorant : ZMod modulus → ℝ}
    (hPseudorandom :
      IsPseudorandomWithin length budget pseudorandomError modulus hModulus majorant)
    (hBudget : budget.LinearFormsDominates
      (uniformPositivePartLinearFormsBudget length tolerance hTolerance))
    (hError : pseudorandomError ≤
      uniformPositivePartPseudorandomErrorThreshold length tolerance)
    (hPolynomialControl : PolynomialCorrelationControlAt length hModulus majorant
      (uniformPositivePartPolynomial length tolerance hTolerance) (tolerance / 4)) :
    PositivePartControlAt length hModulus majorant tolerance := by
  let parameters := uniformPositivePartParameters length tolerance hTolerance
  apply positivePartControl_of_uniformPolynomialCorrelation length parameters.momentOrder
    parameters.polynomial hTolerance (one_le_uniformPositivePartCutoff length)
    parameters.momentOrder_pos parameters.degree_le parameters.approximation
    parameters.tail_bound hModulus hPseudorandom
  · simpa [parameters, uniformPositivePartLinearFormsBudget,
      uniformPositivePartMomentOrder] using hBudget
  · simpa [uniformPositivePartPseudorandomErrorThreshold] using hError
  · simpa [parameters, uniformPositivePartPolynomial] using hPolynomialControl

theorem uniformPositivePartControl_of_dualProductControl
    (length : ℕ) {tolerance : ℝ} (hTolerance : 0 < tolerance)
    {modulus : ℕ} (hModulus : 0 < modulus) {budget : ComplexityBudget}
    {pseudorandomError : ℝ} {majorant : ZMod modulus → ℝ}
    (hPseudorandom :
      IsPseudorandomWithin length budget pseudorandomError modulus hModulus majorant)
    (hBudget : budget.LinearFormsDominates
      (uniformPositivePartLinearFormsBudget length tolerance hTolerance))
    (hError : pseudorandomError ≤
      uniformPositivePartPseudorandomErrorThreshold length tolerance)
    (hProductControl : DualProductControlAt length
      (uniformPositivePartProductBudget length tolerance hTolerance) hModulus majorant
      (uniformPositivePartProductError length tolerance hTolerance)) :
    PositivePartControlAt length hModulus majorant tolerance := by
  have hCoefficientBoundPositive :
      0 < uniformPositivePartCoefficientBound length tolerance hTolerance := by
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hProductErrorNonnegative :
      0 ≤ uniformPositivePartProductError length tolerance hTolerance := by
    exact (div_pos hTolerance (mul_pos (by norm_num) hCoefficientBoundPositive)).le
  have hRawControl := polynomialCorrelation_of_dualProductControl
    (uniformPositivePartPolynomial length tolerance hTolerance)
    hProductErrorNonnegative le_rfl hProductControl
  apply uniformPositivePartControl_of_polynomialCorrelation length hTolerance hModulus
    hPseudorandom hBudget hError
  intro test hTest
  calc
    |zmodAverage hModulus (fun value =>
        (majorant value - 1) *
          (uniformPositivePartPolynomial length tolerance hTolerance).eval (test value))| ≤
      polynomialCoefficientMass
          (uniformPositivePartPolynomial length tolerance hTolerance) *
        uniformPositivePartProductError length tolerance hTolerance :=
      hRawControl test hTest
    _ ≤ uniformPositivePartCoefficientBound length tolerance hTolerance *
        uniformPositivePartProductError length tolerance hTolerance :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hProductErrorNonnegative
    _ = tolerance / 4 := by
      rw [uniformPositivePartProductError]
      field_simp [hCoefficientBoundPositive.ne']

theorem finite_dense_model_of_uniformDualProductControl
    (length : ℕ) {density tolerance : ℝ} (hDensity : 0 < density)
    (hTolerance : 0 < tolerance) (hToleranceDensity : tolerance ≤ density / 2)
    {modulus : ℕ} (hModulus : 0 < modulus) {budget : ComplexityBudget}
    {pseudorandomError : ℝ} {majorant sparse : ZMod modulus → ℝ}
    (hPseudorandom :
      IsPseudorandomWithin length budget pseudorandomError modulus hModulus majorant)
    (hBudget : budget.LinearFormsDominates
      (uniformPositivePartLinearFormsBudget length tolerance hTolerance))
    (hError : pseudorandomError ≤
      uniformPositivePartPseudorandomErrorThreshold length tolerance)
    (hProductControl : DualProductControlAt length
      (uniformPositivePartProductBudget length tolerance hTolerance) hModulus majorant
      (uniformPositivePartProductError length tolerance hTolerance))
    (hSparseNonnegative : ∀ value, 0 ≤ sparse value)
    (hSparseMajorized : ∀ value, sparse value ≤ majorant value)
    (hSparseMean : density ≤ zmodAverage hModulus sparse) :
    ∃ model, IsDenseModel length hModulus majorant sparse density tolerance model := by
  apply finite_dense_model_of_positivePartControl hModulus hDensity hTolerance
    hToleranceDensity
  · exact uniformPositivePartControl_of_dualProductControl length hTolerance hModulus
      hPseudorandom hBudget hError hProductControl
  · exact hSparseNonnegative
  · exact hSparseMajorized
  · exact hSparseMean

end Submission.UniformTransference
