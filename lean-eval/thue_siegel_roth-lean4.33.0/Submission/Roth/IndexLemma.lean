import Mathlib.Algebra.MvPolynomial.Degrees
import Submission.Roth.Transfer
import Submission.Roth.DysonSharp

namespace Submission.Roth

open MvPolynomial

noncomputable def dysonSigma {degree : ℕ} {epsilon : ℝ}
    (parameters : Parameters degree epsilon) : ℝ :=
  parameters.eta ^ (2 ^ (parameters.arity - 1))

theorem dysonSigma_pos {degree : ℕ} {epsilon : ℝ}
    (parameters : Parameters degree epsilon) :
    0 < dysonSigma parameters := by
  exact pow_pos parameters.eta_pos _

theorem dysonSigma_lt_half {degree : ℕ} {epsilon : ℝ}
    (parameters : Parameters degree epsilon) :
    dysonSigma parameters < 1 / 2 := by
  let exponent := 2 ^ (parameters.arity - 1)
  have hexponent : exponent ≠ 0 := pow_ne_zero _ (by norm_num)
  obtain ⟨remaining, hremaining⟩ := Nat.exists_eq_succ_of_ne_zero hexponent
  have heta_nonneg : 0 ≤ parameters.eta := parameters.eta_pos.le
  have heta_one : parameters.eta ≤ 1 :=
    parameters.eta_lt_half.le.trans (by norm_num)
  have hpow : parameters.eta ^ remaining ≤ 1 :=
    pow_le_one₀ heta_nonneg heta_one
  calc
    dysonSigma parameters = parameters.eta ^ remaining * parameters.eta := by
      rw [dysonSigma, show 2 ^ (parameters.arity - 1) = remaining + 1 by
        omega, pow_succ]
    _ ≤ 1 * parameters.eta := by gcongr
    _ < 1 / 2 := by simpa using parameters.eta_lt_half

theorem BalancedTupleData.dyson_degree_ratio
    {x : ℝ} {degree : ℕ} {epsilon : ℝ}
    {parameters : Parameters degree epsilon} {initialBound : ℕ}
    (data : BalancedTupleData x parameters initialBound)
    (i : Fin parameters.arity) (hi : i.val + 1 < parameters.arity) :
    (data.individualDegree ⟨i.val + 1, hi⟩ : ℝ) ≤
      dysonSigma parameters * data.individualDegree i := by
  let next : Fin parameters.arity := ⟨i.val + 1, hi⟩
  let sigma := dysonSigma parameters
  have hsigma : 0 < sigma := dysonSigma_pos parameters
  have hlog : 0 < Real.log ((data.tuple.point i).2 : ℝ) :=
    data.tuple.log_denominator_pos data.initialBound_two i
  have hdenominator : (0 : ℝ) < (data.tuple.point i).2 := by
    exact_mod_cast data.tuple.denominator_pos i
  have hseparation : (2 / sigma) *
      Real.log ((data.tuple.point i).2 : ℝ) <
      Real.log ((data.tuple.point next).2 : ℝ) := by
    have := Real.lt_log_of_rpow_lt hdenominator
      (data.tuple.denominator_separation i hi)
    simpa [rothSeparationExponent, dysonSigma, sigma, next] using this
  have hnextDegree : (0 : ℝ) < data.individualDegree next := by
    exact_mod_cast data.individualDegree_pos next
  have hscaled : (data.individualDegree next : ℝ) *
      ((2 / sigma) * Real.log ((data.tuple.point i).2 : ℝ)) < data.scale :=
    (mul_lt_mul_of_pos_left hseparation hnextDegree).trans_le
      (data.upper_balance next)
  have hcleared : 2 * (data.individualDegree next : ℝ) *
      Real.log ((data.tuple.point i).2 : ℝ) < sigma * data.scale := by
    calc
      2 * (data.individualDegree next : ℝ) *
          Real.log ((data.tuple.point i).2 : ℝ) =
        sigma * ((data.individualDegree next : ℝ) *
          ((2 / sigma) * Real.log ((data.tuple.point i).2 : ℝ))) := by
            field_simp [ne_of_gt hsigma]
      _ < sigma * data.scale := mul_lt_mul_of_pos_left hscaled hsigma
  have hscale : data.scale < 2 *
      ((data.individualDegree i : ℝ) *
        Real.log ((data.tuple.point i).2 : ℝ)) := by
    have hhalf : (1 / 2 : ℝ) * data.scale <
        (1 - parameters.eta) * data.scale :=
      mul_lt_mul_of_pos_right (by linarith [parameters.eta_lt_half]) data.scale_pos
    nlinarith [hhalf.trans_le (data.lower_balance i)]
  have hcombined : 2 * (data.individualDegree next : ℝ) *
      Real.log ((data.tuple.point i).2 : ℝ) <
      sigma * (2 * ((data.individualDegree i : ℝ) *
        Real.log ((data.tuple.point i).2 : ℝ))) :=
    hcleared.trans (mul_lt_mul_of_pos_left hscale hsigma)
  have hfactor : 0 < 2 * Real.log ((data.tuple.point i).2 : ℝ) := by positivity
  apply le_of_lt
  apply lt_of_mul_lt_mul_left _ hfactor.le
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hcombined

noncomputable def dysonInitialBound
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg) {epsilon : ℝ}
    (parameters : Parameters data.polynomial.natDegree epsilon) : ℕ :=
  max (transferInitialBound x h_alg data parameters)
    (⌈Real.exp (64 * (parameters.arity : ℝ) *
      Real.log (transferGrowthBase x h_alg data) / dysonSigma parameters)⌉₊ + 2)

theorem transferInitialBound_le_dysonInitialBound
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg) {epsilon : ℝ}
    (parameters : Parameters data.polynomial.natDegree epsilon) :
    transferInitialBound x h_alg data parameters ≤
      dysonInitialBound x h_alg data parameters := by
  exact le_max_left _ _

theorem dysonInitialBound_two_le
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg) {epsilon : ℝ}
    (parameters : Parameters data.polynomial.natDegree epsilon) :
    2 ≤ dysonInitialBound x h_alg data parameters :=
  (transferInitialBound_two_le x h_alg data parameters).trans
    (transferInitialBound_le_dysonInitialBound x h_alg data parameters)

theorem dysonInitialBound_log_lower
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg) {epsilon : ℝ}
    (parameters : Parameters data.polynomial.natDegree epsilon) :
    64 * (parameters.arity : ℝ) *
        Real.log (transferGrowthBase x h_alg data) / dysonSigma parameters ≤
      Real.log (dysonInitialBound x h_alg data parameters : ℝ) := by
  let exponent := 64 * (parameters.arity : ℝ) *
    Real.log (transferGrowthBase x h_alg data) / dysonSigma parameters
  have hexp_le : Real.exp exponent ≤
      (dysonInitialBound x h_alg data parameters : ℝ) := by
    calc
      Real.exp exponent ≤ (⌈Real.exp exponent⌉₊ : ℕ) := Nat.le_ceil _
      _ ≤ ((⌈Real.exp exponent⌉₊ + 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_right ⌈Real.exp exponent⌉₊ 2
      _ ≤ (dysonInitialBound x h_alg data parameters : ℝ) := by
        exact_mod_cast le_max_right
          (transferInitialBound x h_alg data parameters)
          (⌈Real.exp exponent⌉₊ + 2)
  calc
    64 * (parameters.arity : ℝ) *
        Real.log (transferGrowthBase x h_alg data) / dysonSigma parameters =
      Real.log (Real.exp exponent) := by simp [exponent]
    _ ≤ Real.log (dysonInitialBound x h_alg data parameters : ℝ) :=
      Real.log_le_log (Real.exp_pos _) hexp_le

theorem BalancedTupleData.dyson_coefficient_height_lt
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (algebraicData : UniformAlgebraicData x h_alg) {epsilon : ℝ}
    (parameters : Parameters algebraicData.polynomial.natDegree epsilon)
    (tupleData : BalancedTupleData x parameters
      (dysonInitialBound x h_alg algebraicData parameters))
    (coefficient : MonomialBox tupleData.individualDegree → ℤ)
    (hnorm : ‖coefficient‖ ≤ controlledCoefficientBudget x h_alg algebraicData
      tupleData.individualDegree (Parameters.auxiliaryThreshold parameters)) :
    (2 : ℝ) ^ (4 * parameters.arity *
        tupleData.individualDegree
          ⟨0, lt_of_lt_of_le (by omega) parameters.two_le_arity⟩) *
        ‖coefficient‖ <
      Real.exp (dysonSigma parameters * (1 - parameters.eta) * tupleData.scale) := by
  let first : Fin parameters.arity :=
    ⟨0, lt_of_lt_of_le (by omega) parameters.two_le_arity⟩
  letI : Nonempty (Fin parameters.arity) := ⟨first⟩
  let base := transferGrowthBase x h_alg algebraicData
  let total := totalDegree tupleData.individualDegree
  let sigma := dysonSigma parameters
  have hbase_two : (2 : ℝ) ≤ base :=
    two_le_transferGrowthBase x h_alg algebraicData
  have hbase_pos : 0 < base := lt_of_lt_of_le (by norm_num) hbase_two
  have hbase_one : (1 : ℝ) ≤ base := by linarith
  have hlogbase : 0 < Real.log base :=
    Real.log_pos (lt_of_lt_of_le (by norm_num) hbase_two)
  have hsigma : 0 < sigma := dysonSigma_pos parameters
  have harity : (0 : ℝ) < parameters.arity := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) parameters.two_le_arity)
  have hdegree : (0 : ℝ) < tupleData.individualDegree first := by
    exact_mod_cast tupleData.individualDegree_pos first
  have htotal : (0 : ℝ) < total := by
    exact_mod_cast totalDegree_pos tupleData.individualDegree
      tupleData.individualDegree_pos
  have hlogInitial : 0 < Real.log
      (dysonInitialBound x h_alg algebraicData parameters : ℝ) := by
    apply Real.log_pos
    exact_mod_cast lt_of_lt_of_le (by omega : 1 < 2)
      (dysonInitialBound_two_le x h_alg algebraicData parameters)
  have hdegreeLog : (tupleData.individualDegree first : ℝ) *
      Real.log (dysonInitialBound x h_alg algebraicData parameters : ℝ) <
      tupleData.scale := by
    calc
      (tupleData.individualDegree first : ℝ) *
          Real.log (dysonInitialBound x h_alg algebraicData parameters : ℝ) <
        (tupleData.individualDegree first : ℝ) *
          Real.log ((tupleData.tuple.point first).2 : ℝ) := by
            exact mul_lt_mul_of_pos_left
              (tupleData.tuple.log_initialBound_lt_log_denominator
                tupleData.initialBound_two first) hdegree
      _ ≤ tupleData.scale := tupleData.upper_balance first
  have htotalLog : (total : ℝ) *
      Real.log (dysonInitialBound x h_alg algebraicData parameters : ℝ) <
      (parameters.arity : ℝ) * tupleData.scale := by
    simpa [totalDegree, total] using tupleData.sum_degree_mul_log_initialBound_lt
  have hlower := dysonInitialBound_log_lower
    x h_alg algebraicData parameters
  have hdegreeAbsorb : (64 : ℝ) * parameters.arity *
      tupleData.individualDegree first * Real.log base <
      sigma * tupleData.scale := by
    have hmul := (mul_le_mul_of_nonneg_left hlower
      (Nat.cast_nonneg (tupleData.individualDegree first))).trans_lt hdegreeLog
    have hmulSigma := mul_lt_mul_of_pos_left hmul hsigma
    have hidentity : sigma * ((tupleData.individualDegree first : ℝ) *
        (64 * (parameters.arity : ℝ) * Real.log base / sigma)) =
        64 * parameters.arity * tupleData.individualDegree first *
          Real.log base := by
      field_simp [ne_of_gt hsigma]
    rw [hidentity] at hmulSigma
    simpa [base, sigma, mul_assoc, mul_left_comm, mul_comm] using hmulSigma
  have htotalAbsorb : (64 : ℝ) * total * Real.log base <
      sigma * tupleData.scale := by
    have hmul := (mul_le_mul_of_nonneg_left hlower
      (Nat.cast_nonneg total)).trans_lt htotalLog
    have hmulSigma := mul_lt_mul_of_pos_left hmul hsigma
    have hidentity : sigma * ((total : ℝ) *
        (64 * (parameters.arity : ℝ) * Real.log base / sigma)) =
        (parameters.arity : ℝ) * (64 * total * Real.log base) := by
      field_simp [ne_of_gt hsigma]
    rw [hidentity] at hmulSigma
    apply lt_of_mul_lt_mul_left _ harity.le
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hmulSigma
  have hexponent : ((4 * parameters.arity *
      tupleData.individualDegree first + 5 * total : ℕ) : ℝ) * Real.log base <
      sigma * (1 - parameters.eta) * tupleData.scale := by
    have hhalf : (1 / 2 : ℝ) * (sigma * tupleData.scale) <
        (1 - parameters.eta) * (sigma * tupleData.scale) :=
      mul_lt_mul_of_pos_right (by linarith [parameters.eta_lt_half])
        (mul_pos hsigma tupleData.scale_pos)
    push_cast
    nlinarith [hdegreeAbsorb, htotalAbsorb, hhalf]
  have hnorm_base : ‖coefficient‖ ≤ base ^ (5 * total) :=
    hnorm.trans (controlledCoefficientBudget_le_transferGrowthBase_pow
      x h_alg algebraicData tupleData.individualDegree
      tupleData.individualDegree_pos (Parameters.auxiliaryThreshold parameters))
  calc
    (2 : ℝ) ^ (4 * parameters.arity * tupleData.individualDegree first) *
        ‖coefficient‖ ≤
      base ^ (4 * parameters.arity * tupleData.individualDegree first) *
        base ^ (5 * total) := by
          gcongr
    _ = base ^ (4 * parameters.arity * tupleData.individualDegree first +
        5 * total) := by rw [← pow_add]
    _ < Real.exp (sigma * (1 - parameters.eta) * tupleData.scale) := by
      rw [← Real.log_lt_log_iff (pow_pos hbase_pos _) (Real.exp_pos _),
        Real.log_pow, Real.log_exp]
      simpa [sigma] using hexponent

/-- The elementary degree bound underlying the Roth--Dyson index lemma: a
nonzero polynomial cannot vanish, with all Hasse derivatives, beyond the total
number of variables once every individual degree bound is positive. -/
theorem not_hasIndexAtLeast_of_card_lt
    {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (degree : σ → ℕ) (point : σ → R) (threshold : ℝ)
    (polynomial : MvPolynomial σ R) (hpolynomial : polynomial ≠ 0)
    (hdegree_pos : ∀ v, 0 < degree v)
    (hdegree : ∀ v, degreeOf v (shift point polynomial) ≤ degree v)
    (hthreshold : (Fintype.card σ : ℝ) < threshold) :
    ¬HasIndexAtLeast degree point threshold polynomial := by
  intro hindex
  obtain ⟨index, hindex_support⟩ :=
    MvPolynomial.support_nonempty.mpr (shift_ne_zero point hpolynomial)
  have hweight : weightedOrder degree index < threshold := by
    calc
      weightedOrder degree index =
          ∑ v ∈ index.support, (index v : ℝ) / degree v := rfl
      _ ≤ ∑ _v ∈ index.support, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro v hv
        apply (div_le_one (by exact_mod_cast hdegree_pos v)).2
        exact_mod_cast
          (MvPolynomial.monomial_le_degreeOf v hindex_support).trans (hdegree v)
      _ = index.support.card := by simp
      _ ≤ Fintype.card σ := by
        exact_mod_cast Finset.card_le_card (Finset.subset_univ index.support)
      _ < threshold := hthreshold
  have hzero := hindex index hweight
  exact (MvPolynomial.mem_support_iff.mp hindex_support) (by
    simpa [hasseValue] using hzero)

theorem not_hasIndexAtLeast_of_card_lt_of_degree
    {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] [Nontrivial R]
    (degree : σ → ℕ) (point : σ → R) (threshold : ℝ)
    (polynomial : MvPolynomial σ R) (hpolynomial : polynomial ≠ 0)
    (hdegree_pos : ∀ v, 0 < degree v)
    (hdegree : ∀ v, degreeOf v polynomial ≤ degree v)
    (hthreshold : (Fintype.card σ : ℝ) < threshold) :
    ¬HasIndexAtLeast degree point threshold polynomial := by
  apply not_hasIndexAtLeast_of_card_lt degree point threshold polynomial
    hpolynomial hdegree_pos
  · intro v
    rw [degreeOf_shift]
    exact hdegree v
  · exact hthreshold

/-- The sharp Roth--Dyson upper bound specialized to the controlled auxiliary
polynomial and balanced reduced rational tuple used in this development. -/
theorem not_hasIndexAtLeast_of_dyson_height
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (algebraicData : UniformAlgebraicData x h_alg) {epsilon : ℝ}
    (parameters : Parameters algebraicData.polynomial.natDegree epsilon)
    (tupleData : BalancedTupleData x parameters
      (dysonInitialBound x h_alg algebraicData parameters))
    (coefficient : MonomialBox tupleData.individualDegree → ℤ)
    (hcoefficient : coefficient ≠ 0)
    (hnorm : ‖coefficient‖ ≤ controlledCoefficientBudget x h_alg algebraicData
      tupleData.individualDegree (Parameters.auxiliaryThreshold parameters)) :
    ¬HasIndexAtLeast tupleData.individualDegree
      (fun i ↦ ((tupleData.tuple.point i).1 : ℚ) /
        ((tupleData.tuple.point i).2 : ℚ))
      (Parameters.transferThreshold parameters)
      (map (Int.castRingHom ℚ)
        (polynomialOfVector tupleData.individualDegree coefficient)) := by
  let first : Fin parameters.arity :=
    ⟨0, lt_of_lt_of_le (by omega) parameters.two_le_arity⟩
  letI : NeZero parameters.arity := ⟨Nat.ne_of_gt first.isLt⟩
  let point : Fin parameters.arity → ℚ := fun i ↦
    rationalValue (tupleData.tuple.point i)
  let data : DysonData parameters.arity ‖coefficient‖ := {
    eta := parameters.eta
    eta_pos := parameters.eta_pos
    eta_lt_half := parameters.eta_lt_half
    sigma := dysonSigma parameters
    sigma_eq := rfl
    scale := tupleData.scale
    scale_pos := tupleData.scale_pos
    degree := tupleData.individualDegree
    degree_pos := tupleData.individualDegree_pos
    point := point
    numerator := fun i ↦ (point i).num
    denominator := fun i ↦ (point i).den
    denominator_pos := fun i ↦ (point i).den_pos
    point_eq := fun i ↦ (point i).num_div_den.symm
    numerator_eq := fun _ ↦ rfl
    denominator_eq := fun _ ↦ rfl
    denominator_separation := by
      intro i hi
      have hseparation := tupleData.tuple.denominator_separation i hi
      rw [tupleData.tuple.denominator_eq_ratDen i,
        tupleData.tuple.denominator_eq_ratDen ⟨i.val + 1, hi⟩] at hseparation
      simpa [point, rothSeparationExponent, dysonSigma] using hseparation
    lower_power := by
      intro i
      have hlower := tupleData.lower_power i
      rw [tupleData.tuple.denominator_eq_ratDen i] at hlower
      simpa [point] using hlower
    upper_power := by
      intro i
      have hupper := tupleData.upper_power i
      rw [tupleData.tuple.denominator_eq_ratDen i] at hupper
      simpa [point] using hupper
    degree_ratio := tupleData.dyson_degree_ratio
    height_lt := tupleData.dyson_coefficient_height_lt
      x h_alg algebraicData parameters coefficient hnorm
  }
  let polynomial : DysonPolynomial data := {
    polynomial := polynomialOfVector tupleData.individualDegree coefficient
    polynomial_ne := polynomialOfVector_ne_zero
      tupleData.individualDegree hcoefficient
    degree_le := by
      intro i
      have hdegree := degreeOf_map_polynomialOfVector_le
        tupleData.individualDegree coefficient (RingHom.id ℤ) i
      rw [map_id] at hdegree
      exact hdegree
    coefficient_le := by
      intro index
      classical
      by_cases hindex : ∃ column, boxExponent tupleData.individualDegree column = index
      · obtain ⟨column, rfl⟩ := hindex
        rw [coeff_polynomialOfVector]
        simpa [Int.norm_eq_abs] using norm_le_pi_norm coefficient column
      · have hzero : coeff index
            (polynomialOfVector tupleData.individualDegree coefficient) = 0 := by
          unfold polynomialOfVector
          rw [coeff_sum]
          apply Finset.sum_eq_zero
          intro column _
          rw [coeff_monomial, if_neg]
          exact fun hequal ↦ hindex ⟨column, hequal⟩
        rw [hzero]
        rw [Int.cast_zero, abs_zero]
        exact norm_nonneg coefficient
  }
  have hthreshold :
      2 * parameters.arity * parameters.eta ≤
        Parameters.transferThreshold parameters := by
    apply (Parameters.dysonUpperThreshold_lt_transferThreshold parameters).le.trans'
    unfold Parameters.dysonUpperThreshold
    rw [parameters.eta_eq]
    ring_nf
    exact le_rfl
  intro hindex
  apply polynomial.toStable.not_hasIndexAtLeast_two_mul_arity_eta_any
  have hsmall := hindex.mono hthreshold
  simpa [polynomial, data, point, rationalValue, DysonPolynomial.toStable,
    DysonData.toStable] using hsmall

end Submission.Roth
