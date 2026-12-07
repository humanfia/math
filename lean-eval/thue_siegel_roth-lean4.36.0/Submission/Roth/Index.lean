import Mathlib.Algebra.MvPolynomial.CommRing
import Submission.MvCompat
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Submission.Roth.Approximation

noncomputable section

namespace Submission.Roth

open MvPolynomial

abbrev MultiIndex (σ : Type*) := σ →₀ ℕ

def weightedOrder {σ : Type*} (degree : σ → ℕ) (index : MultiIndex σ) : ℝ :=
  ∑ v ∈ index.support, (index v : ℝ) / degree v

theorem weightedOrder_nonneg {σ : Type*} (degree : σ → ℕ)
    (index : MultiIndex σ) : 0 ≤ weightedOrder degree index := by
  unfold weightedOrder
  apply Finset.sum_nonneg
  intro v _
  positivity

@[simp]
theorem weightedOrder_zero {σ : Type*} (degree : σ → ℕ) :
    weightedOrder degree 0 = 0 := by
  simp [weightedOrder]

/-- Translate the variables so that `point` becomes the origin. Its
coefficients are the multivariate Hasse derivatives at `point`. -/
def shift {σ R : Type*} [CommRing R] (point : σ → R)
    (polynomial : MvPolynomial σ R) : MvPolynomial σ R :=
  bind₁ (fun v ↦ X v + C (point v)) polynomial

theorem eval_shift {σ R : Type*} [CommRing R] (point offset : σ → R)
    (polynomial : MvPolynomial σ R) :
    eval offset (shift point polynomial) =
      eval (fun v ↦ offset v + point v) polynomial := by
  simp only [shift, eval, eval₂Hom_bind₁, map_add, eval₂Hom_X', eval₂Hom_C,
    RingHom.id_apply]

theorem shift_shift {σ R : Type*} [CommRing R] (first second : σ → R)
    (polynomial : MvPolynomial σ R) :
    shift second (shift first polynomial) =
      shift (fun v ↦ second v + first v) polynomial := by
  simp only [shift, bind₁_bind₁, map_add, bind₁_X_right, bind₁_C_right]
  congr 2
  funext v
  ring

@[simp]
theorem shift_zero {σ R : Type*} [CommRing R]
    (polynomial : MvPolynomial σ R) :
    shift (fun _ ↦ 0) polynomial = polynomial := by
  have hvariables : (fun v : σ ↦ X v + C (0 : R)) = X := by
    funext v
    simp
  rw [shift, hvariables, bind₁_X_left]
  rfl

theorem shift_ne_zero {σ R : Type*} [CommRing R] (point : σ → R)
    {polynomial : MvPolynomial σ R} (hpolynomial : polynomial ≠ 0) :
    shift point polynomial ≠ 0 := by
  intro hzero
  apply hpolynomial
  have hinverse := congrArg (shift fun v ↦ -point v) hzero
  rw [shift_shift] at hinverse
  have hpoint : (fun v ↦ -point v + point v) = (fun _ ↦ 0) := by
    funext v
    simp
  rw [hpoint, shift_zero] at hinverse
  simpa [shift] using hinverse

theorem degreeOf_shift_le {σ R : Type*} [CommRing R] [Nontrivial R]
    (point : σ → R) (polynomial : MvPolynomial σ R) (v : σ) :
    degreeOf v (shift point polynomial) ≤ degreeOf v polynomial := by
  classical
  unfold shift
  conv_lhs =>
    rw [polynomial.as_sum, map_sum]
  apply (degreeOf_sum_le v polynomial.support fun index ↦
    bind₁ (fun w ↦ X w + C (point w))
      (monomial index (polynomial.coeff index))).trans
  apply Finset.sup_le
  intro index hindex
  rw [bind₁_monomial]
  apply (degreeOf_mul_le v _ _).trans
  rw [degreeOf_C, zero_add]
  apply (degreeOf_prod_le v index.support fun w ↦
    (X w + C (point w)) ^ index w).trans
  calc
    ∑ w ∈ index.support, degreeOf v ((X w + C (point w)) ^ index w)
        ≤ ∑ w ∈ index.support, index w * degreeOf v (X w + C (point w)) := by
          exact Finset.sum_le_sum fun w _ ↦ degreeOf_pow_le v _ _
    _ ≤ ∑ w ∈ index.support, index w * (if v = w then 1 else 0) := by
          apply Finset.sum_le_sum
          intro w _
          apply Nat.mul_le_mul_left
          apply (degreeOf_add_le v _ _).trans
          rw [degreeOf_X v w, degreeOf_C]
          omega
    _ = index v := by
          simp [apply_ite]
          omega
    _ ≤ degreeOf v polynomial := monomial_le_degreeOf v hindex

theorem degreeOf_shift {σ R : Type*} [CommRing R] [Nontrivial R]
    (point : σ → R) (polynomial : MvPolynomial σ R) (v : σ) :
    degreeOf v (shift point polynomial) = degreeOf v polynomial := by
  apply Nat.le_antisymm (degreeOf_shift_le point polynomial v)
  have hinverse := degreeOf_shift_le (fun w ↦ -point w) (shift point polynomial) v
  rw [shift_shift] at hinverse
  have hpoint : (fun w ↦ -point w + point w) = (fun _ ↦ 0) := by
    funext w
    simp
  simpa [hpoint] using hinverse

theorem pderiv_shift {σ R : Type*} [CommRing R] (point : σ → R) (v : σ)
    (polynomial : MvPolynomial σ R) :
    pderiv v (shift point polynomial) = shift point (pderiv v polynomial) := by
  classical
  let translation : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
    bind₁ (fun w ↦ X w + C (point w))
  change pderiv v (translation polynomial) = translation (pderiv v polynomial)
  induction polynomial using MvPolynomial.induction_on with
  | C coefficient => simp [translation]
  | add left right hleft hright =>
      rw [map_add translation, map_add (pderiv v), map_add (pderiv v),
        map_add translation, hleft, hright]
  | mul_X polynomial w hpolynomial =>
      rw [map_mul translation, pderiv_mul, hpolynomial, pderiv_mul,
        map_add translation, map_mul translation, map_mul translation]
      have hvariable :
          pderiv v (translation (X w)) = translation (pderiv v (X w)) := by
        by_cases hvw : w = v
        · subst w
          simp [translation]
        · simp [translation, pderiv_X_of_ne hvw]
      rw [hvariable]

theorem taylor_eval {σ R : Type*} [CommRing R] (center point : σ → R)
    (polynomial : MvPolynomial σ R) :
    eval point polynomial =
      eval (fun v ↦ point v - center v)
        (shift center polynomial) := by
  rw [eval_shift]
  congr 2
  funext v
  ring

def hasseValue {σ R : Type*} [CommRing R] (point : σ → R)
    (index : MultiIndex σ) (polynomial : MvPolynomial σ R) : R :=
  (shift point polynomial).coeff index

/-- The universal translate `P(X + Y)`, represented as an outer polynomial in
`X` whose coefficients are inner polynomials in the point variables `Y`. -/
noncomputable def universalShift {σ R : Type*} [CommRing R]
    (polynomial : MvPolynomial σ R) : MvPolynomial σ (MvPolynomial σ R) :=
  bind₁ (fun v ↦ X v + C (X v)) (map C polynomial)

/-- The integral Hasse derivative polynomial. Evaluating this polynomial at a
point gives the corresponding coefficient of the translate around that point. -/
noncomputable def hasseDerivative {σ R : Type*} [CommRing R]
    (index : MultiIndex σ) (polynomial : MvPolynomial σ R) : MvPolynomial σ R :=
  (universalShift polynomial).coeff index

private theorem degreeOf_coeff_mul_le
    {σ R : Type*} [CommRing R] (v : σ)
    (left right : MvPolynomial σ (MvPolynomial σ R))
    (leftBound rightBound : ℕ)
    (hleft : ∀ index, degreeOf v (left.coeff index) ≤ leftBound)
    (hright : ∀ index, degreeOf v (right.coeff index) ≤ rightBound)
    (index : MultiIndex σ) :
    degreeOf v ((left * right).coeff index) ≤ leftBound + rightBound := by
  classical
  rw [coeff_mul]
  apply (degreeOf_sum_le v (Finset.antidiagonal index)
    (fun pair ↦ left.coeff pair.1 * right.coeff pair.2)).trans
  apply Finset.sup_le
  intro pair _
  exact (degreeOf_mul_le v _ _).trans (Nat.add_le_add
    (hleft pair.1) (hright pair.2))

private theorem degreeOf_X_le
    {σ R : Type*} [DecidableEq σ] [CommRing R] (v w : σ) :
    degreeOf v (X w : MvPolynomial σ R) ≤ if v = w then 1 else 0 := by
  rw [degreeOf_def]
  have hcount := Multiset.count_le_of_le v (degrees_X' (R := R) w)
  by_cases hvw : v = w
  · subst w
    simpa using hcount
  · simpa [hvw] using hcount

private theorem degreeOf_coeff_translationVariable_le
    {σ R : Type*} [DecidableEq σ] [CommRing R]
    (v w : σ) (index : MultiIndex σ) :
    degreeOf v
        ((X w + C (X w) : MvPolynomial σ (MvPolynomial σ R)).coeff index) ≤
      if v = w then 1 else 0 := by
  classical
  rw [coeff_add_apply]
  apply (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
  · rw [coeff_X]
    by_cases hindex : Finsupp.single w 1 = index
    · rw [if_pos hindex, degreeOf_one]
      exact Nat.zero_le _
    · rw [if_neg hindex, degreeOf_zero]
      exact Nat.zero_le _
  · rw [coeff_C]
    by_cases hindex : 0 = index
    · rw [if_pos hindex]
      exact degreeOf_X_le (R := R) v w
    · rw [if_neg hindex, degreeOf_zero]
      exact Nat.zero_le _

private theorem degreeOf_coeff_translationVariable_pow_le
    {σ R : Type*} [DecidableEq σ] [CommRing R] (v w : σ) (power : ℕ)
    (index : MultiIndex σ) :
    degreeOf v
        (((X w + C (X w) : MvPolynomial σ (MvPolynomial σ R)) ^ power).coeff index) ≤
      power * if v = w then 1 else 0 := by
  induction power generalizing index with
  | zero =>
      rw [pow_zero, ← C_1, coeff_C]
      split_ifs <;> simp
  | succ power inductionHypothesis =>
      rw [pow_succ]
      exact (degreeOf_coeff_mul_le v _ _
        (power * if v = w then 1 else 0)
        (if v = w then 1 else 0)
        inductionHypothesis
        (degreeOf_coeff_translationVariable_le v w) index).trans_eq (by
          by_cases hvw : v = w <;> simp [hvw])

private theorem degreeOf_coeff_translationProduct_le
    {σ R : Type*} [DecidableEq σ] [CommRing R] (v : σ)
    (exponent : MultiIndex σ) (variableSet : Finset σ)
    (index : MultiIndex σ) :
    degreeOf v
        ((∏ w ∈ variableSet,
            (X w + C (X w) : MvPolynomial σ (MvPolynomial σ R)) ^ exponent w).coeff index) ≤
      ∑ w ∈ variableSet, exponent w * if v = w then 1 else 0 := by
  classical
  induction variableSet using Finset.induction_on generalizing index with
  | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, ← C_1, coeff_C]
      split_ifs <;> simp
  | @insert w variableSet hw inductionHypothesis =>
      simp only [Finset.prod_insert hw, Finset.sum_insert hw]
      exact degreeOf_coeff_mul_le v _ _
        (exponent w * if v = w then 1 else 0)
        (∑ u ∈ variableSet, exponent u * if v = u then 1 else 0)
        (degreeOf_coeff_translationVariable_pow_le v w (exponent w))
        inductionHypothesis index

private theorem degreeOf_hasseDerivative_monomial_le
    {σ R : Type*} [DecidableEq σ] [CommRing R]
    (v : σ) (index exponent : MultiIndex σ)
    (coefficient : R) :
    degreeOf v (hasseDerivative index (monomial exponent coefficient)) ≤ exponent v := by
  classical
  rw [hasseDerivative, universalShift, map_monomial, bind₁_monomial]
  have hconstant : ∀ outerIndex,
      degreeOf v ((C (C coefficient) :
        MvPolynomial σ (MvPolynomial σ R)).coeff outerIndex) ≤ 0 := by
    intro outerIndex
    rw [coeff_C]
    split_ifs <;> simp
  have hproduct : ∀ outerIndex,
      degreeOf v ((∏ w ∈ exponent.support,
          (X w + C (X w) : MvPolynomial σ (MvPolynomial σ R)) ^ exponent w).coeff outerIndex) ≤
        exponent v := by
    intro outerIndex
    exact (degreeOf_coeff_translationProduct_le v exponent exponent.support outerIndex).trans_eq
      (by simp [apply_ite]; omega)
  exact (degreeOf_coeff_mul_le v _ _ 0 (exponent v)
    hconstant hproduct index).trans_eq (zero_add _)

/-- Taking a multivariate Hasse derivative cannot increase any individual
degree. -/
theorem degreeOf_hasseDerivative_le
    {σ R : Type*} [CommRing R] (v : σ) (index : MultiIndex σ)
    (polynomial : MvPolynomial σ R) :
    degreeOf v (hasseDerivative index polynomial) ≤ degreeOf v polynomial := by
  classical
  conv_lhs =>
    rw [polynomial.as_sum]
    simp only [hasseDerivative, universalShift, map_sum, coeff_sum]
  apply (degreeOf_sum_le v polynomial.support fun exponent ↦
    hasseDerivative index (monomial exponent (polynomial.coeff exponent))).trans
  apply Finset.sup_le
  intro exponent hexponent
  exact (degreeOf_hasseDerivative_monomial_le v index exponent _).trans
    (monomial_le_degreeOf v hexponent)

theorem map_eval_universalShift {σ R : Type*} [CommRing R]
    (point : σ → R) (polynomial : MvPolynomial σ R) :
    map (eval point) (universalShift polynomial) = shift point polynomial := by
  simp only [universalShift, shift, map_bind₁, map_add, map_X, map_C, eval_X]
  have hmap : map (eval point) (map C polynomial) = polynomial := by
    rw [map_map]
    convert map_id polynomial
    ext value
    simp
  rw [hmap]

theorem eval_hasseDerivative {σ R : Type*} [CommRing R]
    (point : σ → R) (index : MultiIndex σ) (polynomial : MvPolynomial σ R) :
    eval point (hasseDerivative index polynomial) =
      hasseValue point index polynomial := by
  rw [hasseDerivative, hasseValue, ← coeff_map, map_eval_universalShift]

theorem map_universalShift {σ R S : Type*} [CommRing R] [CommRing S]
    (ringHom : R →+* S) (polynomial : MvPolynomial σ R) :
    map (map ringHom) (universalShift polynomial) =
      universalShift (map ringHom polynomial) := by
  simp only [universalShift, map_bind₁, map_add, map_X, map_C]
  rw [map_map, map_map]
  have hcomp : (map ringHom).comp (C : R →+* MvPolynomial σ R) =
      (C : S →+* MvPolynomial σ S).comp ringHom := by
    ext value
    simp
  rw [hcomp]

theorem map_hasseDerivative {σ R S : Type*} [CommRing R] [CommRing S]
    (ringHom : R →+* S) (index : MultiIndex σ)
    (polynomial : MvPolynomial σ R) :
    map ringHom (hasseDerivative index polynomial) =
      hasseDerivative index (map ringHom polynomial) := by
  rw [hasseDerivative, hasseDerivative, ← coeff_map,
    map_universalShift]

theorem map_hasseValue {σ R S : Type*} [CommRing R] [CommRing S]
    (ringHom : R →+* S) (point : σ → R) (index : MultiIndex σ)
    (polynomial : MvPolynomial σ R) :
    ringHom (hasseValue point index polynomial) =
      hasseValue (fun v => ringHom (point v)) index (map ringHom polynomial) := by
  rw [← eval_hasseDerivative, ← eval_hasseDerivative,
    ← map_hasseDerivative, map_eval]
  rfl

theorem hasseValue_add {σ R : Type*} [CommRing R]
    (point : σ → R) (index : MultiIndex σ) (left right : MvPolynomial σ R) :
    hasseValue point index (left + right) =
      hasseValue point index left + hasseValue point index right := by
  simp [hasseValue, shift]

theorem hasseValue_C_mul {σ R : Type*} [CommRing R]
    (point : σ → R) (index : MultiIndex σ) (scalar : R)
    (polynomial : MvPolynomial σ R) :
    hasseValue point index (C scalar * polynomial) =
      scalar * hasseValue point index polynomial := by
  simp [hasseValue, shift, coeff_C_mul]

theorem hasseValue_pderiv {σ R : Type*} [CommRing R] (point : σ → R)
    (index : MultiIndex σ) (v : σ) (polynomial : MvPolynomial σ R) :
    hasseValue point index (pderiv v polynomial) =
      hasseValue point (index + Finsupp.single v 1) polynomial * (index v + 1) := by
  classical
  unfold hasseValue
  rw [← pderiv_shift, coeff_pderiv]

theorem weightedOrder_add_single {σ : Type*} (degree : σ → ℕ)
    (index : MultiIndex σ) (v : σ) :
    weightedOrder degree (index + Finsupp.single v 1) =
      weightedOrder degree index + 1 / degree v := by
  classical
  unfold weightedOrder
  change (index + Finsupp.single v 1).sum (fun w n ↦ (n : ℝ) / degree w) =
    index.sum (fun w n ↦ (n : ℝ) / degree w) + 1 / degree v
  rw [Finsupp.sum_add_index]
  · rw [Finsupp.sum_single_index (by norm_num)]
    norm_num
  · intro w _
    simp only [Nat.cast_zero, zero_div]
  · intro w _ left right
    push_cast
    ring

theorem weightedOrder_add {σ : Type*} (degree : σ → ℕ)
    (left right : MultiIndex σ) :
    weightedOrder degree (left + right) =
      weightedOrder degree left + weightedOrder degree right := by
  classical
  change (left + right).sum (fun v n ↦ (n : ℝ) / degree v) =
    left.sum (fun v n ↦ (n : ℝ) / degree v) +
      right.sum (fun v n ↦ (n : ℝ) / degree v)
  rw [Finsupp.sum_add_index]
  · intro v _
    simp only [Nat.cast_zero, zero_div]
  · intro v _ leftExponent rightExponent
    push_cast
    ring

theorem hasseValue_mul {σ R : Type*} [DecidableEq σ] [CommRing R]
    (point : σ → R) (index : MultiIndex σ)
    (left right : MvPolynomial σ R) :
    hasseValue point index (left * right) =
      ∑ pair ∈ Finset.antidiagonal index,
        hasseValue point pair.1 left * hasseValue point pair.2 right := by
  unfold hasseValue
  rw [show shift point (left * right) = shift point left * shift point right by
    simp only [shift, map_mul],
    MvPolynomial.coeff_mul]

def HasIndexAtLeast {σ R : Type*} [CommRing R] (degree : σ → ℕ)
    (point : σ → R) (threshold : ℝ) (polynomial : MvPolynomial σ R) : Prop :=
  ∀ index, weightedOrder degree index < threshold →
    hasseValue point index polynomial = 0

theorem hasIndexAtLeast_iff {σ R : Type*} [CommRing R]
    (degree : σ → ℕ) (point : σ → R) (threshold : ℝ)
    (polynomial : MvPolynomial σ R) :
    HasIndexAtLeast degree point threshold polynomial ↔
      ∀ index, weightedOrder degree index < threshold →
        (shift point polynomial).coeff index = 0 :=
  Iff.rfl

theorem HasIndexAtLeast.mono {σ R : Type*} [CommRing R]
    {degree : σ → ℕ} {point : σ → R} {lower upper : ℝ}
    {polynomial : MvPolynomial σ R}
    (hindex : HasIndexAtLeast degree point upper polynomial)
    (hle : lower ≤ upper) :
    HasIndexAtLeast degree point lower polynomial := by
  intro index hweight
  exact hindex index (hweight.trans_le hle)

theorem HasIndexAtLeast.map {σ R S : Type*} [CommRing R] [CommRing S]
    {degree : σ → ℕ} {point : σ → R} {threshold : ℝ}
    {polynomial : MvPolynomial σ R}
    (hindex : HasIndexAtLeast degree point threshold polynomial)
    (ringHom : R →+* S) :
    HasIndexAtLeast degree (fun v => ringHom (point v)) threshold
      (map ringHom polynomial) := by
  intro index hweight
  rw [← map_hasseValue]
  exact map_zero ringHom ▸ congrArg ringHom (hindex index hweight)

theorem HasIndexAtLeast.add {σ R : Type*} [CommRing R]
    {degree : σ → ℕ} {point : σ → R} {threshold : ℝ}
    {left right : MvPolynomial σ R}
    (hleft : HasIndexAtLeast degree point threshold left)
    (hright : HasIndexAtLeast degree point threshold right) :
    HasIndexAtLeast degree point threshold (left + right) := by
  intro index hweight
  rw [hasseValue_add, hleft index hweight, hright index hweight, add_zero]

theorem HasIndexAtLeast.neg {σ R : Type*} [CommRing R]
    {degree : σ → ℕ} {point : σ → R} {threshold : ℝ}
    {polynomial : MvPolynomial σ R}
    (hindex : HasIndexAtLeast degree point threshold polynomial) :
    HasIndexAtLeast degree point threshold (-polynomial) := by
  intro index hweight
  unfold hasseValue
  rw [show shift point (-polynomial) = -shift point polynomial by
    simp only [shift, map_neg],
    coeff_neg]
  exact neg_eq_zero.mpr (by simpa [hasseValue] using hindex index hweight)

theorem HasIndexAtLeast.mul {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R]
    {degree : σ → ℕ} {point : σ → R} {leftThreshold rightThreshold : ℝ}
    {left right : MvPolynomial σ R}
    (hleft : HasIndexAtLeast degree point leftThreshold left)
    (hright : HasIndexAtLeast degree point rightThreshold right) :
    HasIndexAtLeast degree point (leftThreshold + rightThreshold) (left * right) := by
  intro index hweight
  rw [hasseValue_mul]
  apply Finset.sum_eq_zero
  intro pair hpair
  have hadd : pair.1 + pair.2 = index := Finset.mem_antidiagonal.mp hpair
  have hweightAdd : weightedOrder degree pair.1 + weightedOrder degree pair.2 <
      leftThreshold + rightThreshold := by
    rw [← weightedOrder_add, hadd]
    exact hweight
  by_cases hleftWeight : weightedOrder degree pair.1 < leftThreshold
  · rw [hleft pair.1 hleftWeight, zero_mul]
  · have hrightWeight : weightedOrder degree pair.2 < rightThreshold := by
      exact lt_of_not_ge fun hge ↦ hleftWeight (by linarith)
    rw [hright pair.2 hrightWeight, mul_zero]

theorem HasIndexAtLeast.finset_sum {σ R ι : Type*} [CommRing R]
    {degree : σ → ℕ} {point : σ → R} {threshold : ℝ}
    (polynomial : ι → MvPolynomial σ R) (set : Finset ι)
    (hindex : ∀ i ∈ set,
      HasIndexAtLeast degree point threshold (polynomial i)) :
    HasIndexAtLeast degree point threshold (∑ i ∈ set, polynomial i) := by
  classical
  induction set using Finset.induction with
  | empty =>
      intro index _
      simp [hasseValue, shift]
  | @insert i set hi inductionHypothesis =>
      rw [Finset.sum_insert hi]
      exact (hindex i (Finset.mem_insert_self i set)).add
        (inductionHypothesis fun j hj ↦ hindex j (Finset.mem_insert_of_mem hj))

theorem HasIndexAtLeast.hasseValue_eq_zero {σ R : Type*} [CommRing R]
    {degree : σ → ℕ} {point : σ → R} {threshold : ℝ}
    {polynomial : MvPolynomial σ R}
    (hindex : HasIndexAtLeast degree point threshold polynomial)
    {index : MultiIndex σ} (hweight : weightedOrder degree index < threshold) :
    hasseValue point index polynomial = 0 :=
  hindex index hweight

theorem HasIndexAtLeast.constantCoeff_eq_zero {σ R : Type*} [CommRing R]
    {degree : σ → ℕ} {point : σ → R} {threshold : ℝ}
    {polynomial : MvPolynomial σ R}
    (hindex : HasIndexAtLeast degree point threshold polynomial)
    (hthreshold : 0 < threshold) :
    (shift point polynomial).coeff 0 = 0 := by
  exact hindex 0 (by simpa using hthreshold)

theorem HasIndexAtLeast.pderiv {σ R : Type*} [CommRing R]
    {degree : σ → ℕ} {point : σ → R} {threshold : ℝ}
    {polynomial : MvPolynomial σ R} (hindex : HasIndexAtLeast degree point threshold polynomial)
    (v : σ) (_hdegree : 0 < degree v) :
    HasIndexAtLeast degree point (threshold - 1 / degree v) (pderiv v polynomial) := by
  intro index hweight
  rw [hasseValue_pderiv, hindex]
  · exact zero_mul _
  · rw [weightedOrder_add_single]
    linarith

end Submission.Roth
