import Submission.Roth.Auxiliary

namespace Submission.Roth

open MvPolynomial

theorem denominator_pow_mul_ratio_pow
    (numerator denominator : ℤ) (degree exponent : ℕ)
    (hdenominator : denominator ≠ 0) (hexponent : exponent ≤ degree) :
    (denominator : ℚ) ^ degree *
        ((numerator : ℚ) / (denominator : ℚ)) ^ exponent =
      (numerator : ℚ) ^ exponent *
        (denominator : ℚ) ^ (degree - exponent) := by
  rw [div_pow, ← mul_div_assoc]
  apply (div_eq_iff (pow_ne_zero exponent (Int.cast_ne_zero.mpr hdenominator))).2
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hexponent]
  ring

theorem denominator_product_mul_ratio_product
    {σ : Type*} [Fintype σ]
    (numerator denominator : σ → ℤ) (degree exponent : σ → ℕ)
    (hdenominator : ∀ v, denominator v ≠ 0)
    (hexponent : ∀ v, exponent v ≤ degree v) :
    (∏ v, (denominator v : ℚ) ^ degree v) *
        (∏ v, ((numerator v : ℚ) / (denominator v : ℚ)) ^ exponent v) =
      ∏ v, (numerator v : ℚ) ^ exponent v *
        (denominator v : ℚ) ^ (degree v - exponent v) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  exact denominator_pow_mul_ratio_pow
    (numerator v) (denominator v) (degree v) (exponent v)
      (hdenominator v) (hexponent v)

theorem one_div_den_le_abs_cast_of_ne_zero (value : ℚ) (hvalue : value ≠ 0) :
    1 / (value.den : ℝ) ≤ |(value : ℝ)| := by
  have hnum : value.num ≠ 0 := Rat.num_ne_zero.mpr hvalue
  have hone_num : (1 : ℝ) ≤ |(value.num : ℝ)| := by
    exact_mod_cast Int.one_le_abs hnum
  have hden_pos : (0 : ℝ) < value.den := by
    exact_mod_cast value.den_pos
  rw [Rat.cast_def, abs_div, abs_of_pos hden_pos]
  exact div_le_div_of_nonneg_right hone_num hden_pos.le

def clearedEval {σ : Type*} [Fintype σ]
    (numerator denominator : σ → ℤ) (degree : σ → ℕ)
    (polynomial : MvPolynomial σ ℤ) : ℤ :=
  ∑ exponent ∈ polynomial.support,
    polynomial.coeff exponent *
      ∏ v, numerator v ^ exponent v * denominator v ^ (degree v - exponent v)

theorem clearedEval_eq_denominatorProduct_mul_eval
    {σ : Type*} [Fintype σ]
    (numerator denominator : σ → ℤ) (degree : σ → ℕ)
    (polynomial : MvPolynomial σ ℤ)
    (hdenominator : ∀ v, denominator v ≠ 0)
    (hdegree : ∀ v, degreeOf v polynomial ≤ degree v) :
    (clearedEval numerator denominator degree polynomial : ℚ) =
      (∏ v, (denominator v : ℚ) ^ degree v) *
        eval₂ (Int.castRingHom ℚ)
          (fun v ↦ (numerator v : ℚ) / (denominator v : ℚ)) polynomial := by
  classical
  rw [eval₂_eq', Finset.mul_sum]
  unfold clearedEval
  push_cast
  apply Finset.sum_congr rfl
  intro exponent hexponent
  have hclear := denominator_product_mul_ratio_product numerator denominator degree exponent
    hdenominator (fun v ↦ (monomial_le_degreeOf v hexponent).trans (hdegree v))
  calc
    ((polynomial.coeff exponent : ℤ) : ℚ) *
        ∏ v, (numerator v : ℚ) ^ exponent v *
          (denominator v : ℚ) ^ (degree v - exponent v) =
      ((polynomial.coeff exponent : ℤ) : ℚ) *
        ((∏ v, (denominator v : ℚ) ^ degree v) *
          ∏ v, ((numerator v : ℚ) / (denominator v : ℚ)) ^ exponent v) := by
            rw [hclear]
    _ = (∏ v, (denominator v : ℚ) ^ degree v) *
        (((polynomial.coeff exponent : ℤ) : ℚ) *
          ∏ v, ((numerator v : ℚ) / (denominator v : ℚ)) ^ exponent v) := by ring

theorem clearedEval_ne_zero_of_eval_ne_zero
    {σ : Type*} [Fintype σ]
    (numerator denominator : σ → ℤ) (degree : σ → ℕ)
    (polynomial : MvPolynomial σ ℤ)
    (hdenominator : ∀ v, denominator v ≠ 0)
    (hdegree : ∀ v, degreeOf v polynomial ≤ degree v)
    (heval : eval₂ (Int.castRingHom ℚ)
      (fun v ↦ (numerator v : ℚ) / (denominator v : ℚ)) polynomial ≠ 0) :
    clearedEval numerator denominator degree polynomial ≠ 0 := by
  have hdenominatorProduct : (∏ v, (denominator v : ℚ) ^ degree v) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    exact pow_ne_zero _ (Int.cast_ne_zero.mpr (hdenominator v))
  have hcast : (clearedEval numerator denominator degree polynomial : ℚ) ≠ 0 := by
    rw [clearedEval_eq_denominatorProduct_mul_eval
      numerator denominator degree polynomial hdenominator hdegree]
    exact mul_ne_zero hdenominatorProduct heval
  exact fun hzero ↦ hcast (by rw [hzero]; simp)

theorem one_div_abs_denominatorProduct_le_abs_eval
    {σ : Type*} [Fintype σ]
    (numerator denominator : σ → ℤ) (degree : σ → ℕ)
    (polynomial : MvPolynomial σ ℤ)
    (hdenominator : ∀ v, denominator v ≠ 0)
    (hdegree : ∀ v, degreeOf v polynomial ≤ degree v)
    (hcleared : clearedEval numerator denominator degree polynomial ≠ 0) :
    1 / |(((∏ v, (denominator v : ℚ) ^ degree v) : ℚ) : ℝ)| ≤
      |((eval₂ (Int.castRingHom ℚ)
        (fun v ↦ (numerator v : ℚ) / (denominator v : ℚ)) polynomial : ℚ) : ℝ)| := by
  let denominatorProduct : ℚ := ∏ v, (denominator v : ℚ) ^ degree v
  let value : ℚ := eval₂ (Int.castRingHom ℚ)
    (fun v ↦ (numerator v : ℚ) / (denominator v : ℚ)) polynomial
  have hdenominatorProduct : denominatorProduct ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    exact pow_ne_zero _ (Int.cast_ne_zero.mpr (hdenominator v))
  have hidentity : (clearedEval numerator denominator degree polynomial : ℚ) =
      denominatorProduct * value := by
    simpa [denominatorProduct, value] using
      clearedEval_eq_denominatorProduct_mul_eval
        numerator denominator degree polynomial hdenominator hdegree
  have hinteger : (1 : ℝ) ≤
      |((clearedEval numerator denominator degree polynomial : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hcleared
  have hdenominatorReal : (0 : ℝ) < |(denominatorProduct : ℝ)| :=
    abs_pos.mpr (Rat.cast_ne_zero.mpr hdenominatorProduct)
  apply (div_le_iff₀ hdenominatorReal).2
  have hidentityReal := congrArg (fun rational : ℚ ↦ (rational : ℝ)) hidentity
  have habsIdentity := congrArg abs hidentityReal
  rw [Rat.cast_mul, abs_mul] at habsIdentity
  rw [mul_comm, ← habsIdentity]
  exact hinteger

/-- Denominator clearing reduces derivative-level index transfer to a strict
analytic upper bound for every low Hasse derivative. -/
theorem hasIndexAtLeast_of_hasseDerivative_abs_lt
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (numerator denominator : σ → ℤ) (degree : σ → ℕ)
    (threshold : ℝ) (polynomial : MvPolynomial σ ℤ)
    (hdenominator : ∀ v, denominator v ≠ 0)
    (hdegree : ∀ index, weightedOrder degree index < threshold →
      ∀ v, degreeOf v (hasseDerivative index polynomial) ≤ degree v)
    (hupper : ∀ index, weightedOrder degree index < threshold →
      |((eval₂ (Int.castRingHom ℚ)
        (fun v ↦ (numerator v : ℚ) / (denominator v : ℚ))
          (hasseDerivative index polynomial) : ℚ) : ℝ)| <
        1 / |(((∏ v, (denominator v : ℚ) ^ degree v) : ℚ) : ℝ)|) :
    HasIndexAtLeast degree
      (fun v ↦ (numerator v : ℚ) / (denominator v : ℚ))
      threshold (map (Int.castRingHom ℚ) polynomial) := by
  intro index hweight
  have heval_eq :
      eval₂ (Int.castRingHom ℚ)
          (fun v ↦ (numerator v : ℚ) / (denominator v : ℚ))
          (hasseDerivative index polynomial) =
        hasseValue (fun v ↦ (numerator v : ℚ) / (denominator v : ℚ))
          index (map (Int.castRingHom ℚ) polynomial) := by
    rw [← eval_hasseDerivative, ← map_hasseDerivative, eval_map]
  by_contra hvalue
  have heval_ne : eval₂ (Int.castRingHom ℚ)
      (fun v ↦ (numerator v : ℚ) / (denominator v : ℚ))
      (hasseDerivative index polynomial) ≠ 0 := by
    rwa [heval_eq]
  have hcleared := clearedEval_ne_zero_of_eval_ne_zero
    numerator denominator degree (hasseDerivative index polynomial)
      hdenominator (hdegree index hweight) heval_ne
  have hlower := one_div_abs_denominatorProduct_le_abs_eval
    numerator denominator degree (hasseDerivative index polynomial)
      hdenominator (hdegree index hweight) hcleared
  exact (not_lt_of_ge hlower) (hupper index hweight)

noncomputable def transferGrowthBase
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg) : ℝ :=
  max 2 (max |x| (max (data.polynomial.natDegree : ℝ)
    ((2 : ℝ) * data.coordinateBase * data.denominatorBase)))

theorem two_le_transferGrowthBase
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg) :
    2 ≤ transferGrowthBase x h_alg data := by
  exact le_max_left _ _

theorem abs_le_transferGrowthBase
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg) :
    |x| ≤ transferGrowthBase x h_alg data := by
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem degree_le_transferGrowthBase
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg) :
    (data.polynomial.natDegree : ℝ) ≤ transferGrowthBase x h_alg data := by
  unfold transferGrowthBase
  exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))

theorem fixedFactor_le_transferGrowthBase
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg) :
    (2 : ℝ) * data.coordinateBase * data.denominatorBase ≤
      transferGrowthBase x h_alg data := by
  unfold transferGrowthBase
  exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))

theorem controlledCoefficientBudget_le_transferGrowthBase_pow
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg)
    {n : ℕ} (degree : Fin n → ℕ) (hdegree : ∀ v, 0 < degree v)
    [Nonempty (Fin n)] (threshold : ℝ) :
    controlledCoefficientBudget x h_alg data degree threshold ≤
      transferGrowthBase x h_alg data ^ (5 * totalDegree degree) := by
  let base := transferGrowthBase x h_alg data
  let total := totalDegree degree
  have hbase_two : (2 : ℝ) ≤ base := two_le_transferGrowthBase x h_alg data
  have hbase_one : (1 : ℝ) ≤ base := by linarith
  have htotal_pos : 0 < total := totalDegree_pos degree hdegree
  have htotal_one : 1 ≤ total := htotal_pos
  have hbox_nat := card_monomialBox_le_two_pow_totalDegree degree hdegree
  have hbox_two : (Fintype.card (MonomialBox degree) : ℝ) ≤
      (2 : ℝ) ^ total := by exact_mod_cast hbox_nat
  have htwo_base : (2 : ℝ) ^ total ≤ base ^ total :=
    pow_le_pow_left₀ (by norm_num) hbase_two _
  have hbox : (Fintype.card (MonomialBox degree) : ℝ) ≤ base ^ total :=
    hbox_two.trans htwo_base
  have hdegree_base : (data.polynomial.natDegree : ℝ) ≤ base ^ total := by
    apply (degree_le_transferGrowthBase x h_alg data).trans
    simpa using pow_le_pow_right₀ hbase_one htotal_one
  have hlow : (Fintype.card (LowIndexBox degree threshold) : ℝ) ≤
      Fintype.card (MonomialBox degree) := by
    exact_mod_cast Fintype.card_subtype_le (fun index : MonomialBox degree ↦
      weightedOrder degree (boxExponent degree index) < threshold)
  have hdimension : ((generatedFieldPowerBasis x h_alg).dim : ℝ) ≤
      data.polynomial.natDegree := by
    exact_mod_cast data.dimension_le_degree
  have hrow : (Fintype.card (LowIndexBox degree threshold ×
      Fin (generatedFieldPowerBasis x h_alg).dim) : ℝ) ≤ base ^ (2 * total) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    calc
      (Fintype.card (LowIndexBox degree threshold) : ℝ) *
          (generatedFieldPowerBasis x h_alg).dim ≤
        (Fintype.card (MonomialBox degree) : ℝ) *
          data.polynomial.natDegree := by gcongr
      _ ≤ base ^ total * base ^ total := by gcongr
      _ = base ^ (2 * total) := by
        rw [← pow_add]
        congr 1
        all_goals omega
  have hentry : fixedHasseEntryBound x h_alg data degree ≤ base ^ total := by
    unfold fixedHasseEntryBound
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (by norm_num)
        (zero_le_one.trans data.coordinateBase_one_le)) (Nat.cast_nonneg _))
      (fixedFactor_le_transferGrowthBase x h_alg data) _
  have hentry_nonneg : 0 ≤ fixedHasseEntryBound x h_alg data degree := by
    unfold fixedHasseEntryBound
    exact mul_nonneg
      (mul_nonneg (pow_nonneg (by norm_num) _)
        (pow_nonneg (zero_le_one.trans data.coordinateBase_one_le) _))
      (pow_nonneg (Nat.cast_nonneg _) _)
  have hmatrix : fixedHasseMatrixBound x h_alg data degree threshold ≤
      base ^ (4 * total) := by
    unfold fixedHasseMatrixBound
    calc
      (Fintype.card (LowIndexBox degree threshold ×
            Fin (generatedFieldPowerBasis x h_alg).dim) : ℝ) *
          Fintype.card (MonomialBox degree) *
            fixedHasseEntryBound x h_alg data degree ≤
        base ^ (2 * total) * base ^ total * base ^ total := by
          exact mul_le_mul
            (mul_le_mul hrow hbox (Nat.cast_nonneg _)
              (pow_nonneg (zero_le_one.trans hbase_one) _))
            hentry hentry_nonneg
            (mul_nonneg (pow_nonneg (zero_le_one.trans hbase_one) _)
              (pow_nonneg (zero_le_one.trans hbase_one) _))
      _ = base ^ (4 * total) := by
        rw [← pow_add, ← pow_add]
        congr 1
        all_goals omega
  have hone_matrix : (1 : ℝ) ≤ base ^ (4 * total) := by
    exact one_le_pow₀ hbase_one
  unfold controlledCoefficientBudget
  calc
    (Fintype.card (MonomialBox degree) : ℝ) *
        max 1 (fixedHasseMatrixBound x h_alg data degree threshold) ≤
      base ^ total * base ^ (4 * total) := by
        gcongr
        exact max_le hone_matrix hmatrix
    _ = base ^ (5 * total) := by
      rw [← pow_add]
      congr 1
      all_goals omega

noncomputable def transferInitialBound
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg) {epsilon : ℝ}
    (parameters : Parameters data.polynomial.natDegree epsilon) : ℕ :=
  ⌈Real.exp (256 * Real.log (transferGrowthBase x h_alg data) /
    parameters.delta)⌉₊ + 2

theorem transferInitialBound_two_le
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg) {epsilon : ℝ}
    (parameters : Parameters data.polynomial.natDegree epsilon) :
    2 ≤ transferInitialBound x h_alg data parameters := by
  unfold transferInitialBound
  omega

theorem transferInitialBound_log_lower
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg) {epsilon : ℝ}
    (parameters : Parameters data.polynomial.natDegree epsilon) :
    256 * Real.log (transferGrowthBase x h_alg data) / parameters.delta ≤
      Real.log (transferInitialBound x h_alg data parameters : ℝ) := by
  let exponent := 256 * Real.log (transferGrowthBase x h_alg data) /
    parameters.delta
  have hexp_le : Real.exp exponent ≤
      (transferInitialBound x h_alg data parameters : ℝ) := by
    calc
      Real.exp exponent ≤ (⌈Real.exp exponent⌉₊ : ℕ) := Nat.le_ceil _
      _ ≤ ((⌈Real.exp exponent⌉₊ + 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_right ⌈Real.exp exponent⌉₊ 2
      _ = (transferInitialBound x h_alg data parameters : ℝ) := by
        rfl
  calc
    256 * Real.log (transferGrowthBase x h_alg data) / parameters.delta =
        Real.log (Real.exp exponent) := by simp [exponent]
    _ ≤ Real.log (transferInitialBound x h_alg data parameters : ℝ) :=
      Real.log_le_log (Real.exp_pos _) hexp_le

theorem transferInitialBound_log_lower_of_le
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg) {epsilon : ℝ}
    (parameters : Parameters data.polynomial.natDegree epsilon)
    {initialBound : ℕ}
    (hinitial : transferInitialBound x h_alg data parameters ≤ initialBound) :
    256 * Real.log (transferGrowthBase x h_alg data) / parameters.delta ≤
      Real.log (initialBound : ℝ) := by
  apply (transferInitialBound_log_lower x h_alg data parameters).trans
  apply Real.log_le_log
  · exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2)
      (transferInitialBound_two_le x h_alg data parameters))
  · exact_mod_cast hinitial

theorem transferGrowthBase_pow_sixteen_totalDegree_lt
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (algebraicData : UniformAlgebraicData x h_alg) {epsilon : ℝ}
    (parameters : Parameters algebraicData.polynomial.natDegree epsilon)
    {initialBound : ℕ}
    (hinitial : transferInitialBound x h_alg algebraicData parameters ≤ initialBound)
    (tupleData : BalancedTupleData x parameters initialBound) :
    transferGrowthBase x h_alg algebraicData ^
        (16 * totalDegree tupleData.individualDegree) <
      Real.exp (parameters.delta / 16 *
        (parameters.arity : ℝ) * tupleData.scale) := by
  let base := transferGrowthBase x h_alg algebraicData
  let total := totalDegree tupleData.individualDegree
  have hbase_pos : 0 < base :=
    lt_of_lt_of_le (by norm_num) (two_le_transferGrowthBase x h_alg algebraicData)
  have hlog_pos : 0 < Real.log base :=
    Real.log_pos (lt_of_lt_of_le (by norm_num)
      (two_le_transferGrowthBase x h_alg algebraicData))
  have htotal_pos : 0 < total := by
    let first : Fin parameters.arity :=
      ⟨0, lt_of_lt_of_le (by omega) parameters.two_le_arity⟩
    letI : Nonempty (Fin parameters.arity) := ⟨first⟩
    exact totalDegree_pos tupleData.individualDegree tupleData.individualDegree_pos
  have hsum := tupleData.sum_degree_mul_log_initialBound_lt
  have htotalLog : (total : ℝ) *
      Real.log (initialBound : ℝ) <
        (parameters.arity : ℝ) * tupleData.scale := by
    simpa [totalDegree, total] using hsum
  have hlower := transferInitialBound_log_lower_of_le
    x h_alg algebraicData parameters hinitial
  have hscaled : (total : ℝ) *
      (256 * Real.log base / parameters.delta) <
        (parameters.arity : ℝ) * tupleData.scale :=
    (mul_le_mul_of_nonneg_left hlower (Nat.cast_nonneg total)).trans_lt htotalLog
  have hmul := mul_lt_mul_of_pos_left hscaled parameters.delta_pos
  have habsorb : (16 : ℝ) * total * Real.log base <
      parameters.delta / 16 * (parameters.arity : ℝ) * tupleData.scale := by
    have hidentity : parameters.delta *
        ((total : ℝ) * (256 * Real.log base / parameters.delta)) =
      256 * total * Real.log base := by
      field_simp [ne_of_gt parameters.delta_pos]
    rw [hidentity] at hmul
    nlinarith
  rw [← Real.log_lt_log_iff (pow_pos hbase_pos _) (Real.exp_pos _),
    Real.log_pow, Real.log_exp]
  norm_num at habsorb ⊢
  simpa [base, total, Nat.cast_mul] using habsorb

theorem weightedOrder_eq_sum_univ
    {σ : Type*} [Fintype σ] (degree : σ → ℕ) (index : MultiIndex σ) :
    weightedOrder degree index = ∑ v, (index v : ℝ) / degree v := by
  classical
  unfold weightedOrder
  rw [Finset.sum_subset (Finset.subset_univ index.support)]
  intro v _ hv
  rw [Finsupp.notMem_support_iff.mp hv]
  simp

theorem BalancedTupleData.weighted_log_lower
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (data : BalancedTupleData x parameters initialBound)
    (index : MultiIndex (Fin parameters.arity)) :
    (1 - parameters.eta) * data.scale *
        weightedOrder data.individualDegree index ≤
      ∑ i, (index i : ℝ) * Real.log ((data.tuple.point i).2 : ℝ) := by
  rw [weightedOrder_eq_sum_univ, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hdegree : (0 : ℝ) < data.individualDegree i := by
    exact_mod_cast data.individualDegree_pos i
  calc
    (1 - parameters.eta) * data.scale *
        ((index i : ℝ) / data.individualDegree i) =
      ((index i : ℝ) / data.individualDegree i) *
        ((1 - parameters.eta) * data.scale) := by ring
    _ ≤ ((index i : ℝ) / data.individualDegree i) *
        ((data.individualDegree i : ℝ) *
          Real.log ((data.tuple.point i).2 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (data.lower_balance i) (by positivity)
    _ = (index i : ℝ) * Real.log ((data.tuple.point i).2 : ℝ) := by
      field_simp

theorem BalancedTupleData.exceptional_error_product_le
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (data : BalancedTupleData x parameters initialBound)
    (index : MultiIndex (Fin parameters.arity)) :
    |∏ i, (((data.tuple.point i).1 : ℝ) /
        ((data.tuple.point i).2 : ℝ) - x) ^ index i| ≤
      Real.exp (-((2 : ℝ) + parameters.delta) *
        ((1 - parameters.eta) * data.scale *
          weightedOrder data.individualDegree index)) := by
  have hlog := data.weighted_log_lower index
  rw [Finset.abs_prod]
  calc
    ∏ i, |(((data.tuple.point i).1 : ℝ) /
        ((data.tuple.point i).2 : ℝ) - x) ^ index i| ≤
      ∏ i, (1 / ((data.tuple.point i).2 : ℝ) ^
        ((2 : ℝ) + parameters.delta)) ^ index i := by
      apply Finset.prod_le_prod₀
      · intro i _
        positivity
      · intro i _
        rw [abs_pow]
        apply pow_le_pow_left₀ (abs_nonneg _)
        simpa [abs_sub_comm] using (data.tuple.mem_exceptional i).2
    _ = ∏ i, Real.exp (-((2 : ℝ) + parameters.delta) *
        ((index i : ℝ) * Real.log ((data.tuple.point i).2 : ℝ))) := by
      apply Finset.prod_congr rfl
      intro i _
      have hdenominator : (0 : ℝ) < (data.tuple.point i).2 := by
        exact_mod_cast data.tuple.denominator_pos i
      rw [Real.rpow_def_of_pos hdenominator, one_div, ← Real.exp_neg,
        ← Real.exp_nat_mul]
      congr 1
      ring
    _ = Real.exp (∑ i, -((2 : ℝ) + parameters.delta) *
        ((index i : ℝ) * Real.log ((data.tuple.point i).2 : ℝ))) := by
      exact (Real.exp_sum Finset.univ _).symm
    _ = Real.exp (-((2 : ℝ) + parameters.delta) *
        (∑ i, (index i : ℝ) *
          Real.log ((data.tuple.point i).2 : ℝ))) := by
      congr 1
      rw [Finset.mul_sum]
    _ ≤ Real.exp (-((2 : ℝ) + parameters.delta) *
        ((1 - parameters.eta) * data.scale *
          weightedOrder data.individualDegree index)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left hlog (by
        nlinarith [parameters.two_lt_exponent])

theorem transfer_exponent_margin
    {degree : ℕ} {epsilon : ℝ} (parameters : Parameters degree epsilon) :
    1 + parameters.delta / 4 <
      ((2 : ℝ) + parameters.delta) / 2 * (1 - parameters.eta) *
        (1 - 3 * parameters.tolerance) := by
  rw [parameters.eta_eq, parameters.tolerance_eq]
  have hfactor :
      1 - 13 * parameters.delta / 176 ≤
        (1 - parameters.delta / 176) *
          (1 - 3 * (parameters.delta / 44)) := by
    nlinarith [sq_nonneg parameters.delta]
  have hpositive : 0 ≤ ((2 : ℝ) + parameters.delta) / 2 := by
    nlinarith [parameters.delta_pos]
  have hmul := mul_le_mul_of_nonneg_left hfactor hpositive
  have hlower :
      1 + parameters.delta / 4 <
        ((2 : ℝ) + parameters.delta) / 2 *
          (1 - 13 * parameters.delta / 176) := by
    nlinarith [parameters.delta_pos, parameters.delta_le_half,
      sq_nonneg parameters.delta]
  exact hlower.trans_le (by nlinarith)

theorem BalancedTupleData.low_derivative_error_product_lt
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (data : BalancedTupleData x parameters initialBound)
    (polynomial : MvPolynomial (Fin parameters.arity) ℝ)
    (hindex : HasIndexAtLeast data.individualDegree (fun _ ↦ x)
      (Parameters.auxiliaryThreshold parameters) polynomial)
    (first second : MultiIndex (Fin parameters.arity))
    (hfirst : weightedOrder data.individualDegree first <
      Parameters.transferThreshold parameters)
    (hsecond : second ∈ (shift (fun _ ↦ x)
      (hasseDerivative first polynomial)).support) :
    |∏ i, (((data.tuple.point i).1 : ℝ) /
        ((data.tuple.point i).2 : ℝ) - x) ^ second i| <
      Real.exp (-(1 + parameters.delta / 4) *
        (parameters.arity : ℝ) * data.scale) := by
  have hgap := weightedOrder_support_shift_hasseDerivative parameters.arity
    data.individualDegree x (Parameters.auxiliaryThreshold parameters)
      polynomial hindex first second hsecond
  have hweight : (parameters.arity : ℝ) / 2 *
      (1 - 3 * parameters.tolerance) <
        weightedOrder data.individualDegree second := by
    unfold Parameters.auxiliaryThreshold at hgap
    unfold Parameters.transferThreshold at hfirst
    nlinarith
  have hfactor_pos : 0 <
      ((2 : ℝ) + parameters.delta) * (1 - parameters.eta) * data.scale := by
    have heta : 0 < 1 - parameters.eta := by
      nlinarith [parameters.eta_lt_half]
    exact mul_pos (mul_pos (by nlinarith [parameters.delta_pos]) heta) data.scale_pos
  have harity_scale : 0 < (parameters.arity : ℝ) * data.scale := by
    exact mul_pos (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2)
      parameters.two_le_arity)) data.scale_pos
  have hdecay :
      (1 + parameters.delta / 4) * (parameters.arity : ℝ) * data.scale <
        ((2 : ℝ) + parameters.delta) * (1 - parameters.eta) * data.scale *
          weightedOrder data.individualDegree second := by
    calc
      (1 + parameters.delta / 4) * (parameters.arity : ℝ) * data.scale <
        (((2 : ℝ) + parameters.delta) / 2 * (1 - parameters.eta) *
          (1 - 3 * parameters.tolerance)) *
            ((parameters.arity : ℝ) * data.scale) :=
        by simpa [mul_assoc] using
          mul_lt_mul_of_pos_right (transfer_exponent_margin parameters) harity_scale
      _ = ((2 : ℝ) + parameters.delta) * (1 - parameters.eta) * data.scale *
          ((parameters.arity : ℝ) / 2 *
            (1 - 3 * parameters.tolerance)) := by ring
      _ < ((2 : ℝ) + parameters.delta) * (1 - parameters.eta) * data.scale *
          weightedOrder data.individualDegree second :=
        mul_lt_mul_of_pos_left hweight hfactor_pos
  exact (data.exceptional_error_product_le second).trans_lt
    (Real.exp_lt_exp.mpr (by nlinarith))

theorem hasseValue_map_polynomialOfVector_abs_le
    {n : ℕ} (degree : Fin n → ℕ)
    (coefficient : MonomialBox degree → ℤ) (point : ℝ)
    (index : Fin n →₀ ℕ) :
    |hasseValue (fun _ ↦ point) index
        (map (Int.castRingHom ℝ) (polynomialOfVector degree coefficient))| ≤
      (Fintype.card (MonomialBox degree) : ℝ) * ‖coefficient‖ *
        (2 : ℝ) ^ totalDegree degree *
          max 1 |point| ^ totalDegree degree := by
  classical
  unfold polynomialOfVector
  rw [map_sum]
  change |hasseValue (fun _ ↦ point) index
      (∑ column ∈ Finset.univ,
        map (Int.castRingHom ℝ)
          (monomial (boxExponent degree column) (coefficient column)))| ≤ _
  rw [hasseValue_sum]
  calc
    |∑ column ∈ Finset.univ,
        hasseValue (fun _ ↦ point) index
          (map (Int.castRingHom ℝ)
            (monomial (boxExponent degree column) (coefficient column)))| ≤
      ∑ _column : MonomialBox degree,
        (‖coefficient‖ * (2 : ℝ) ^ totalDegree degree *
          max 1 |point| ^ totalDegree degree) := by
      rw [← Real.norm_eq_abs]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro column _
      rw [map_monomial]
      have hmonomial :
          monomial (boxExponent degree column)
              ((Int.castRingHom ℝ) (coefficient column)) =
            C ((Int.castRingHom ℝ) (coefficient column)) *
              monomial (boxExponent degree column) 1 := by
        symm
        simpa using (C_mul_monomial (R := ℝ)
          (s := boxExponent degree column)
          (a := (Int.castRingHom ℝ) (coefficient column)) (a' := 1))
      rw [hmonomial, hasseValue_C_mul, hasseValue_diagonal_monomial,
        Real.norm_eq_abs]
      by_cases hle : ∀ v, index v ≤ boxExponent degree column v
      · rw [if_pos hle, abs_mul, abs_mul, abs_pow]
        have hcoefficient : |((coefficient column : ℤ) : ℝ)| ≤ ‖coefficient‖ := by
          rw [← Int.norm_eq_abs]
          exact norm_le_pi_norm coefficient column
        have hchoose :
            |((diagonalChooseProduct (boxExponent degree column) index : ℕ) : ℝ)| ≤
              (2 : ℝ) ^ totalDegree degree := by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast diagonalChooseProduct_box_le degree column index
        have hpoint : |point| ^ diagonalResidualDegree
              (boxExponent degree column) index ≤
            max 1 |point| ^ totalDegree degree := by
          have hresidual : diagonalResidualDegree
              (boxExponent degree column) index ≤ totalDegree degree := by
            unfold diagonalResidualDegree totalDegree
            apply Finset.sum_le_sum
            intro v _
            exact (Nat.sub_le _ _).trans (Nat.le_of_lt_succ (column v).isLt)
          apply (pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 |point|) _).trans
          exact pow_le_pow_right₀ (le_max_left 1 |point|)
            hresidual
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul hcoefficient hchoose (abs_nonneg _)
          (norm_nonneg _)) hpoint (pow_nonneg (abs_nonneg _) _)
          (mul_nonneg (norm_nonneg _) (pow_nonneg (by norm_num) _))
      · rw [if_neg hle]
        simp
    _ = _ := by simp; ring

theorem auxiliary_hasseValue_abs_le_transferGrowthBase_pow
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (algebraicData : UniformAlgebraicData x h_alg) {epsilon : ℝ}
    (parameters : Parameters algebraicData.polynomial.natDegree epsilon)
    {initialBound : ℕ} (tupleData : BalancedTupleData x parameters initialBound)
    (coefficient : MonomialBox tupleData.individualDegree → ℤ)
    (hnorm : ‖coefficient‖ ≤ controlledCoefficientBudget x h_alg algebraicData
      tupleData.individualDegree (Parameters.auxiliaryThreshold parameters))
    (index : MultiIndex (Fin parameters.arity)) :
    |hasseValue (fun _ ↦ x) index
        (map (Int.castRingHom ℝ)
          (polynomialOfVector tupleData.individualDegree coefficient))| ≤
      transferGrowthBase x h_alg algebraicData ^
        (8 * totalDegree tupleData.individualDegree) := by
  let base := transferGrowthBase x h_alg algebraicData
  let total := totalDegree tupleData.individualDegree
  let first : Fin parameters.arity :=
    ⟨0, lt_of_lt_of_le (by omega) parameters.two_le_arity⟩
  letI : Nonempty (Fin parameters.arity) := ⟨first⟩
  have hbase_two : (2 : ℝ) ≤ base := two_le_transferGrowthBase x h_alg algebraicData
  have hbase_one : (1 : ℝ) ≤ base := by linarith
  have hbox_nat := card_monomialBox_le_two_pow_totalDegree
    tupleData.individualDegree tupleData.individualDegree_pos
  have hbox : (Fintype.card (MonomialBox tupleData.individualDegree) : ℝ) ≤
      base ^ total := by
    calc
      (Fintype.card (MonomialBox tupleData.individualDegree) : ℝ) ≤
          (2 : ℝ) ^ total := by exact_mod_cast hbox_nat
      _ ≤ base ^ total := pow_le_pow_left₀ (by norm_num) hbase_two _
  have hnorm_base : ‖coefficient‖ ≤ base ^ (5 * total) :=
    hnorm.trans (controlledCoefficientBudget_le_transferGrowthBase_pow
      x h_alg algebraicData tupleData.individualDegree
        tupleData.individualDegree_pos (Parameters.auxiliaryThreshold parameters))
  have hpoint : max 1 |x| ≤ base := max_le hbase_one
    (abs_le_transferGrowthBase x h_alg algebraicData)
  apply (hasseValue_map_polynomialOfVector_abs_le
    tupleData.individualDegree coefficient x index).trans
  calc
    (Fintype.card (MonomialBox tupleData.individualDegree) : ℝ) *
        ‖coefficient‖ * (2 : ℝ) ^ total * max 1 |x| ^ total ≤
      base ^ total * base ^ (5 * total) * base ^ total * base ^ total := by
        gcongr
    _ = base ^ (8 * total) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      all_goals omega

theorem lowDerivative_real_eval_abs_lt
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (algebraicData : UniformAlgebraicData x h_alg) {epsilon : ℝ}
    (parameters : Parameters algebraicData.polynomial.natDegree epsilon)
    {initialBound : ℕ}
    (hinitial : transferInitialBound x h_alg algebraicData parameters ≤ initialBound)
    (tupleData : BalancedTupleData x parameters initialBound)
    (coefficient : MonomialBox tupleData.individualDegree → ℤ)
    (hnorm : ‖coefficient‖ ≤ controlledCoefficientBudget x h_alg algebraicData
      tupleData.individualDegree (Parameters.auxiliaryThreshold parameters))
    (hindex : HasIndexAtLeast tupleData.individualDegree
      (fun _ ↦ (generatedFieldPowerBasis x h_alg).gen)
      (Parameters.auxiliaryThreshold parameters)
      (map (algebraMap ℤ (GeneratedField x))
        (polynomialOfVector tupleData.individualDegree coefficient)))
    (first : MultiIndex (Fin parameters.arity))
    (hfirst : weightedOrder tupleData.individualDegree first <
      Parameters.transferThreshold parameters) :
    |eval (fun i ↦ ((tupleData.tuple.point i).1 : ℝ) /
        ((tupleData.tuple.point i).2 : ℝ))
      (hasseDerivative first (map (Int.castRingHom ℝ)
        (polynomialOfVector tupleData.individualDegree coefficient)))| <
      Real.exp (-(parameters.arity : ℝ) * tupleData.scale) := by
  let base := transferGrowthBase x h_alg algebraicData
  let total := totalDegree tupleData.individualDegree
  let polynomial := map (Int.castRingHom ℝ)
    (polynomialOfVector tupleData.individualDegree coefficient)
  have hindexReal : HasIndexAtLeast tupleData.individualDegree (fun _ ↦ x)
      (Parameters.auxiliaryThreshold parameters) polynomial := by
    have hmapped := hindex.map (algebraMap (GeneratedField x) ℝ)
    have hcomp : (algebraMap (GeneratedField x) ℝ).comp
        (algebraMap ℤ (GeneratedField x)) = Int.castRingHom ℝ := by
      ext value
      simp
    rw [map_map, hcomp] at hmapped
    simpa [polynomial] using hmapped
  rw [hasseDerivative_taylor_eval parameters.arity x]
  let support := (shift (fun _ ↦ x)
    (hasseDerivative first polynomial)).support
  let decay := Real.exp (-(1 + parameters.delta / 4) *
    (parameters.arity : ℝ) * tupleData.scale)
  have hdecay_pos : 0 < decay := Real.exp_pos _
  have hbase_one : (1 : ℝ) ≤ base := by
    linarith [two_le_transferGrowthBase x h_alg algebraicData]
  have hbase_pos : 0 < base := zero_lt_one.trans_le hbase_one
  have hbox_nat := card_monomialBox_le_two_pow_totalDegree
    tupleData.individualDegree tupleData.individualDegree_pos
  have hbox : (Fintype.card (MonomialBox tupleData.individualDegree) : ℝ) ≤
      base ^ total := by
    calc
      (Fintype.card (MonomialBox tupleData.individualDegree) : ℝ) ≤
          (2 : ℝ) ^ total := by exact_mod_cast hbox_nat
      _ ≤ base ^ total := pow_le_pow_left₀ (by norm_num)
        (two_le_transferGrowthBase x h_alg algebraicData) _
  have hsupport : (support.card : ℝ) ≤ base ^ total := by
    apply (show (support.card : ℝ) ≤
        Fintype.card (MonomialBox tupleData.individualDegree) by
      exact_mod_cast support_shift_hasseDerivative_map_polynomialOfVector_card_le
        tupleData.individualDegree coefficient (Int.castRingHom ℝ) x first).trans
    exact hbox
  have hterm : ∀ second ∈ support,
      |(diagonalChooseProduct (first + second) first : ℝ) *
        hasseValue (fun _ ↦ x) (first + second) polynomial *
          ∏ i, (((tupleData.tuple.point i).1 : ℝ) /
            ((tupleData.tuple.point i).2 : ℝ) - x) ^ second i| <
        base ^ (9 * total) * decay := by
    intro second hsecond
    have hcoefficient : hasseValue (fun _ ↦ x) second
        (hasseDerivative first polynomial) ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hsecond
    have hcombinedValue : hasseValue (fun _ ↦ x) (first + second) polynomial ≠ 0 := by
      intro hzero
      apply hcoefficient
      rw [hasseValue_hasseDerivative_diagonal parameters.arity x first second polynomial,
        hzero, mul_zero]
    have hcombinedSupport : first + second ∈
        (shift (fun _ ↦ x) polynomial).support :=
      MvPolynomial.mem_support_iff.mpr hcombinedValue
    let column : MonomialBox tupleData.individualDegree := fun i ↦
      ⟨(first + second) i, Nat.lt_succ_of_le
        ((monomial_le_degreeOf i hcombinedSupport).trans (by
          rw [degreeOf_shift]
          exact degreeOf_map_polynomialOfVector_le tupleData.individualDegree
            coefficient (Int.castRingHom ℝ) i))⟩
    have hcolumn : boxExponent tupleData.individualDegree column = first + second := by
      ext i
      simp [column]
    have hchoose : |(diagonalChooseProduct (first + second) first : ℝ)| ≤
        base ^ total := by
      rw [← hcolumn, abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        (diagonalChooseProduct (boxExponent tupleData.individualDegree column)
            first : ℝ) ≤ (2 : ℝ) ^ total := by
          exact_mod_cast diagonalChooseProduct_box_le
            tupleData.individualDegree column first
        _ ≤ base ^ total := pow_le_pow_left₀ (by norm_num)
          (two_le_transferGrowthBase x h_alg algebraicData) _
    have hvalue : |hasseValue (fun _ ↦ x) (first + second) polynomial| ≤
        base ^ (8 * total) := by
      exact auxiliary_hasseValue_abs_le_transferGrowthBase_pow
        x h_alg algebraicData parameters tupleData coefficient hnorm (first + second)
    have herror := tupleData.low_derivative_error_product_lt polynomial hindexReal
      first second hfirst hsecond
    rw [abs_mul, abs_mul]
    calc
      |(diagonalChooseProduct (first + second) first : ℝ)| *
          |hasseValue (fun _ ↦ x) (first + second) polynomial| *
            |∏ i, (((tupleData.tuple.point i).1 : ℝ) /
              ((tupleData.tuple.point i).2 : ℝ) - x) ^ second i| <
        (base ^ total * base ^ (8 * total)) * decay := by
          calc
            |(diagonalChooseProduct (first + second) first : ℝ)| *
                |hasseValue (fun _ ↦ x) (first + second) polynomial| *
                  |∏ i, (((tupleData.tuple.point i).1 : ℝ) /
                    ((tupleData.tuple.point i).2 : ℝ) - x) ^ second i| ≤
              (base ^ total * base ^ (8 * total)) *
                |∏ i, (((tupleData.tuple.point i).1 : ℝ) /
                  ((tupleData.tuple.point i).2 : ℝ) - x) ^ second i| := by
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul hchoose hvalue (abs_nonneg _)
                        (pow_nonneg hbase_pos.le _)) (abs_nonneg _)
            _ < (base ^ total * base ^ (8 * total)) * decay :=
              mul_lt_mul_of_pos_left herror
                (mul_pos (pow_pos hbase_pos _) (pow_pos hbase_pos _))
      _ = base ^ (9 * total) * decay := by
        rw [← pow_add]
        congr 2
        all_goals omega
  have hsum : |∑ second ∈ support,
      (diagonalChooseProduct (first + second) first : ℝ) *
        hasseValue (fun _ ↦ x) (first + second) polynomial *
          ∏ i, (((tupleData.tuple.point i).1 : ℝ) /
            ((tupleData.tuple.point i).2 : ℝ) - x) ^ second i| <
      base ^ (10 * total) * decay := by
    by_cases hempty : support = ∅
    · simp [hempty, hbase_pos, hdecay_pos]
    · have hnonempty : support.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      calc
        |∑ second ∈ support,
            (diagonalChooseProduct (first + second) first : ℝ) *
              hasseValue (fun _ ↦ x) (first + second) polynomial *
                ∏ i, (((tupleData.tuple.point i).1 : ℝ) /
                  ((tupleData.tuple.point i).2 : ℝ) - x) ^ second i| ≤
          ∑ second ∈ support, |(diagonalChooseProduct (first + second) first : ℝ) *
              hasseValue (fun _ ↦ x) (first + second) polynomial *
                ∏ i, (((tupleData.tuple.point i).1 : ℝ) /
                  ((tupleData.tuple.point i).2 : ℝ) - x) ^ second i| :=
            by
              rw [← Real.norm_eq_abs]
              exact norm_sum_le _ _
        _ < ∑ _second ∈ support, base ^ (9 * total) * decay := by
          exact Finset.sum_lt_sum_of_nonempty hnonempty hterm
        _ = (support.card : ℝ) * (base ^ (9 * total) * decay) := by simp
        _ ≤ base ^ total * (base ^ (9 * total) * decay) := by gcongr
        _ = base ^ (10 * total) * decay := by
          rw [← mul_assoc, ← pow_add]
          congr 2
          all_goals omega
  apply hsum.trans
  have hpower : base ^ (10 * total) ≤ base ^ (16 * total) :=
    pow_le_pow_right₀ hbase_one (by omega)
  have habsorb := transferGrowthBase_pow_sixteen_totalDegree_lt
    x h_alg algebraicData parameters hinitial tupleData
  calc
    base ^ (10 * total) * decay ≤ base ^ (16 * total) * decay := by gcongr
    _ < Real.exp (parameters.delta / 16 *
        (parameters.arity : ℝ) * tupleData.scale) * decay := by
      exact mul_lt_mul_of_pos_right habsorb hdecay_pos
    _ = Real.exp (-(1 + 3 * parameters.delta / 16) *
        (parameters.arity : ℝ) * tupleData.scale) := by
      dsimp [decay]
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-(parameters.arity : ℝ) * tupleData.scale) := by
      apply Real.exp_le_exp.mpr
      have harity_scale : 0 < (parameters.arity : ℝ) * tupleData.scale := by
        exact mul_pos (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2)
          parameters.two_le_arity)) tupleData.scale_pos
      nlinarith [parameters.delta_pos]

theorem exp_neg_arity_scale_le_denominator_inverse
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (data : BalancedTupleData x parameters initialBound) :
    Real.exp (-(parameters.arity : ℝ) * data.scale) ≤
      1 / |(((∏ i, ((data.tuple.point i).2 : ℚ) ^
        data.individualDegree i) : ℚ) : ℝ)| := by
  have hproduct_pos : 0 < ∏ i, ((data.tuple.point i).2 : ℝ) ^
      data.individualDegree i := by
    exact Finset.prod_pos fun i _ ↦ pow_pos (by
      exact_mod_cast data.tuple.denominator_pos i) _
  have hproduct_le : (∏ i, ((data.tuple.point i).2 : ℝ) ^
      data.individualDegree i) ≤
        Real.exp ((parameters.arity : ℝ) * data.scale) := by
    calc
      (∏ i, ((data.tuple.point i).2 : ℝ) ^ data.individualDegree i) ≤
          ∏ _i : Fin parameters.arity, Real.exp data.scale := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact pow_nonneg (by
            exact_mod_cast (data.tuple.denominator_pos i).le) _
        · intro i _
          exact data.upper_power i
      _ = Real.exp ((parameters.arity : ℝ) * data.scale) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
        rw [Fintype.card_fin]
  have hcast : (((∏ i, ((data.tuple.point i).2 : ℚ) ^
      data.individualDegree i : ℚ) : ℝ)) =
      ∏ i, ((data.tuple.point i).2 : ℝ) ^ data.individualDegree i := by
    push_cast
    rfl
  rw [hcast, abs_of_pos hproduct_pos,
    show -(parameters.arity : ℝ) * data.scale =
      -((parameters.arity : ℝ) * data.scale) by ring, Real.exp_neg]
  simpa [one_div] using one_div_le_one_div_of_le hproduct_pos hproduct_le

theorem exists_balancedTransferredAuxiliaryPolynomial
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (algebraicData : UniformAlgebraicData x h_alg) {epsilon : ℝ}
    (parameters : Parameters algebraicData.polynomial.natDegree epsilon)
    {initialBound : ℕ}
    (hinitial : transferInitialBound x h_alg algebraicData parameters ≤ initialBound)
    (tupleData : BalancedTupleData x parameters initialBound) :
    ∃ (coefficient : MonomialBox tupleData.individualDegree → ℤ)
      (polynomial : MvPolynomial (Fin parameters.arity) ℤ),
      coefficient ≠ 0 ∧
      polynomial = polynomialOfVector tupleData.individualDegree coefficient ∧
      polynomial ≠ 0 ∧
      ‖coefficient‖ ≤ controlledCoefficientBudget x h_alg algebraicData
        tupleData.individualDegree (Parameters.auxiliaryThreshold parameters) ∧
      HasIndexAtLeast tupleData.individualDegree
        (fun _ ↦ (generatedFieldPowerBasis x h_alg).gen)
        (Parameters.auxiliaryThreshold parameters)
        (map (algebraMap ℤ (GeneratedField x)) polynomial) ∧
      HasIndexAtLeast tupleData.individualDegree
        (fun i ↦ ((tupleData.tuple.point i).1 : ℚ) /
          ((tupleData.tuple.point i).2 : ℚ))
        (Parameters.transferThreshold parameters)
        (map (Int.castRingHom ℚ) polynomial) := by
  obtain ⟨coefficient, polynomial, hcoefficient, hpolynomial,
      hpolynomial_ne, hindex, hnorm⟩ :=
    exists_balancedControlledAuxiliaryPolynomial_linearBound
      x h_alg algebraicData parameters tupleData
  subst polynomial
  refine ⟨coefficient, polynomialOfVector tupleData.individualDegree coefficient,
    hcoefficient, rfl, hpolynomial_ne, hnorm, hindex, ?_⟩
  apply hasIndexAtLeast_of_hasseDerivative_abs_lt
    (fun i ↦ (tupleData.tuple.point i).1)
    (fun i ↦ (tupleData.tuple.point i).2)
    tupleData.individualDegree (Parameters.transferThreshold parameters)
    (polynomialOfVector tupleData.individualDegree coefficient)
  · intro i
    exact ne_of_gt (tupleData.tuple.denominator_pos i)
  · intro index _ i
    apply (degreeOf_hasseDerivative_le i index _).trans
    have hdegree := degreeOf_map_polynomialOfVector_le tupleData.individualDegree
      coefficient (RingHom.id ℤ) i
    rw [map_id] at hdegree
    exact hdegree
  · intro index hweight
    have hreal := lowDerivative_real_eval_abs_lt x h_alg algebraicData parameters
      hinitial tupleData coefficient hnorm hindex index hweight
    have hevalCast :
        ((eval₂ (Int.castRingHom ℚ)
          (fun i ↦ ((tupleData.tuple.point i).1 : ℚ) /
            ((tupleData.tuple.point i).2 : ℚ))
          (hasseDerivative index
            (polynomialOfVector tupleData.individualDegree coefficient)) : ℚ) : ℝ) =
        eval (fun i ↦ ((tupleData.tuple.point i).1 : ℝ) /
            ((tupleData.tuple.point i).2 : ℝ))
          (hasseDerivative index (map (Int.castRingHom ℝ)
            (polynomialOfVector tupleData.individualDegree coefficient))) := by
      calc
        ((eval₂ (Int.castRingHom ℚ)
            (fun i ↦ ((tupleData.tuple.point i).1 : ℚ) /
              ((tupleData.tuple.point i).2 : ℚ))
            (hasseDerivative index
              (polynomialOfVector tupleData.individualDegree coefficient)) : ℚ) : ℝ) =
          eval₂ (Int.castRingHom ℝ)
            (fun i ↦ ((tupleData.tuple.point i).1 : ℝ) /
              ((tupleData.tuple.point i).2 : ℝ))
            (hasseDerivative index
              (polynomialOfVector tupleData.individualDegree coefficient)) := by
          have heval := MvPolynomial.hom_eval₂
            (hasseDerivative index
              (polynomialOfVector tupleData.individualDegree coefficient))
            (Int.castRingHom ℚ) (Rat.castHom ℝ)
            (fun i ↦ ((tupleData.tuple.point i).1 : ℚ) /
              ((tupleData.tuple.point i).2 : ℚ))
          have hcomp : (Rat.castHom ℝ).comp (Int.castRingHom ℚ) =
              Int.castRingHom ℝ := by
            ext value
            simp
          rw [hcomp] at heval
          simpa using heval
        _ = eval (fun i ↦ ((tupleData.tuple.point i).1 : ℝ) /
              ((tupleData.tuple.point i).2 : ℝ))
            (map (Int.castRingHom ℝ)
              (hasseDerivative index
                (polynomialOfVector tupleData.individualDegree coefficient))) := by
          rw [eval_map]
        _ = eval (fun i ↦ ((tupleData.tuple.point i).1 : ℝ) /
              ((tupleData.tuple.point i).2 : ℝ))
            (hasseDerivative index (map (Int.castRingHom ℝ)
              (polynomialOfVector tupleData.individualDegree coefficient))) := by
          rw [map_hasseDerivative]
    rw [hevalCast]
    exact hreal.trans_le (exp_neg_arity_scale_le_denominator_inverse tupleData)

end Submission.Roth
