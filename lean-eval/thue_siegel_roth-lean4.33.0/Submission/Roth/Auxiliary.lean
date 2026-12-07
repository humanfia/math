import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.MvPolynomial.Coeff
import Submission.Roth.Algebraic
import Submission.Roth.Index

noncomputable section

namespace Submission.Roth

open MvPolynomial

attribute [local instance] Matrix.seminormedAddCommGroup

/-- An explicit height for a finite integer matrix: the sum of the absolute
values of all entries. It bounds the sup norm used by Siegel's lemma. -/
def matrixEntrySum {row column : Type*} [Fintype row] [Fintype column]
    (matrix : Matrix row column ℤ) : ℝ :=
  ∑ currentRow, ∑ currentColumn, ‖matrix currentRow currentColumn‖

theorem matrix_norm_le_entrySum {row column : Type*}
    [Fintype row] [Fintype column] (matrix : Matrix row column ℤ) :
    ‖matrix‖ ≤ matrixEntrySum matrix := by
  apply (Matrix.norm_le_iff (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).2
  intro currentRow currentColumn
  apply le_trans (Finset.single_le_sum
    (s := Finset.univ) (f := fun column : column ↦ ‖matrix currentRow column‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ currentColumn))
  have hrow := Finset.single_le_sum (s := Finset.univ)
    (f := fun row : row ↦ ∑ column : column, ‖matrix row column‖)
    (fun row _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (Finset.mem_univ currentRow)
  exact hrow

/-- The finite box of exponent vectors with the prescribed individual bounds. -/
abbrev MonomialBox {σ : Type*} (degree : σ → ℕ) :=
  (v : σ) → Fin (degree v + 1)

def totalDegree {n : ℕ} (degree : Fin n → ℕ) : ℕ :=
  ∑ v, degree v

def diagonalChooseProduct {n : ℕ}
    (exponent index : Fin n →₀ ℕ) : ℕ :=
  ∏ v, Nat.choose (exponent v) (index v)

def diagonalResidualDegree {n : ℕ}
    (exponent index : Fin n →₀ ℕ) : ℕ :=
  ∑ v, (exponent v - index v)

def boxExponent {σ : Type*} [Finite σ] (degree : σ → ℕ)
    (index : MonomialBox degree) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v ↦ (index v).val

@[simp]
theorem boxExponent_apply {σ : Type*} [Finite σ] (degree : σ → ℕ)
    (index : MonomialBox degree) (v : σ) :
    boxExponent degree index v = (index v).val := by
  change Finsupp.equivFunOnFinite
    (Finsupp.equivFunOnFinite.symm fun w ↦ (index w).val) v = _
  simp

theorem diagonalResidualDegree_boxExponent_le_totalDegree
    {n : ℕ} (degree : Fin n → ℕ)
    (column row : MonomialBox degree) :
    diagonalResidualDegree (boxExponent degree column)
      (boxExponent degree row) ≤ totalDegree degree := by
  unfold diagonalResidualDegree totalDegree
  apply Finset.sum_le_sum
  intro v _
  exact (Nat.sub_le _ _).trans (Nat.le_of_lt_succ (column v).isLt)

theorem boxExponent_injective {σ : Type*} [Finite σ] (degree : σ → ℕ) :
    Function.Injective (boxExponent degree) := by
  intro first second heq
  funext v
  apply Fin.ext
  have hvalue := congrArg (fun exponent : σ →₀ ℕ ↦ exponent v) heq
  simpa using hvalue

def polynomialOfVector {σ : Type*} [Fintype σ] [DecidableEq σ] (degree : σ → ℕ)
    (coefficient : MonomialBox degree → ℤ) : MvPolynomial σ ℤ :=
  ∑ index, monomial (boxExponent degree index) (coefficient index)

@[simp]
theorem coeff_polynomialOfVector {σ : Type*} [Fintype σ] [DecidableEq σ]
    (degree : σ → ℕ) (coefficient : MonomialBox degree → ℤ)
    (index : MonomialBox degree) :
    coeff (boxExponent degree index) (polynomialOfVector degree coefficient) =
      coefficient index := by
  classical
  unfold polynomialOfVector
  change coeff (boxExponent degree index)
      (∑ other ∈ Finset.univ,
        monomial (boxExponent degree other) (coefficient other)) = _
  rw [MvPolynomial.coeff_sum]
  simp [coeff_monomial, (boxExponent_injective degree).eq_iff]

theorem polynomialOfVector_ne_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    (degree : σ → ℕ) {coefficient : MonomialBox degree → ℤ}
    (hcoefficient : coefficient ≠ 0) :
    polynomialOfVector degree coefficient ≠ 0 := by
  intro hzero
  apply hcoefficient
  funext index
  have hcoeff := congrArg
    (MvPolynomial.coeff (boxExponent degree index)) hzero
  simpa using hcoeff

theorem map_ne_zero_of_injective
    {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (ringHom : R →+* S) (hinjective : Function.Injective ringHom)
    {polynomial : MvPolynomial σ R} (hpolynomial : polynomial ≠ 0) :
    map ringHom polynomial ≠ 0 := by
  intro hzero
  apply hpolynomial
  apply map_injective ringHom hinjective
  simpa using hzero

theorem degreeOf_map_polynomialOfVector_le
    {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (degree : σ → ℕ) (coefficient : MonomialBox degree → ℤ)
    (ringHom : ℤ →+* R) (v : σ) :
    degreeOf v (map ringHom (polynomialOfVector degree coefficient)) ≤ degree v := by
  classical
  unfold polynomialOfVector
  rw [map_sum]
  apply (degreeOf_sum_le v Finset.univ fun index ↦
    map ringHom (monomial (boxExponent degree index) (coefficient index))).trans
  apply Finset.sup_le
  intro index _
  rw [map_monomial]
  by_cases hcoefficient : ringHom (coefficient index) = 0
  · simp [hcoefficient]
  · rw [degreeOf_monomial_eq _ _ hcoefficient, boxExponent_apply]
    exact Nat.lt_succ_iff.mp (index v).isLt

abbrev LowIndexBox {σ : Type*} [Fintype σ] (degree : σ → ℕ) (threshold : ℝ) :=
  { index : MonomialBox degree //
    weightedOrder degree (boxExponent degree index) < threshold }

noncomputable instance lowIndexBoxFintype {σ : Type*} [Fintype σ] [DecidableEq σ]
    (degree : σ → ℕ) (threshold : ℝ) : Fintype (LowIndexBox degree threshold) :=
  Fintype.ofFinite _

private theorem fin_sum_val_real (degree : ℕ) :
    (∑ index : Fin (degree + 1), (index.val : ℝ)) =
      ((degree : ℝ) * (degree + 1)) / 2 := by
  rw [Fin.sum_univ_eq_sum_range]
  have hsum := Finset.sum_range_id_mul_two (degree + 1)
  simp only [Nat.add_sub_cancel] at hsum
  have hcast := congrArg (fun value : ℕ ↦ (value : ℝ)) hsum
  push_cast at hcast
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).2
  simpa [mul_comm] using hcast

private theorem fin_sum_ratio (degree : ℕ) (hdegree : 0 < degree) :
    (∑ index : Fin (degree + 1), (index.val : ℝ) / degree) =
      (degree + 1 : ℝ) / 2 := by
  rw [← Finset.sum_div, fin_sum_val_real]
  field_simp

private theorem exp_neg_mul_le_secant (lambda ratio : ℝ)
    (hratio_nonneg : 0 ≤ ratio) (hratio_le_one : ratio ≤ 1) :
    Real.exp (-lambda * ratio) ≤
      (1 - ratio) + ratio * Real.exp (-lambda) := by
  have hconvex := convexOn_exp.2 (Set.mem_univ (0 : ℝ))
    (Set.mem_univ (-lambda)) (sub_nonneg.mpr hratio_le_one)
    hratio_nonneg (by ring : (1 - ratio) + ratio = 1)
  simpa [smul_eq_mul, mul_comm] using hconvex

private theorem coordinate_exp_sum_le (lambda : ℝ) (degree : ℕ)
    (hdegree : 0 < degree) :
    (∑ index : Fin (degree + 1),
      Real.exp (-lambda * ((index.val : ℝ) / degree))) ≤
      (degree + 1 : ℝ) * ((1 + Real.exp (-lambda)) / 2) := by
  let ratio : Fin (degree + 1) → ℝ :=
    fun index ↦ (index.val : ℝ) / degree
  have hratio : (∑ index, ratio index) = (degree + 1 : ℝ) / 2 := by
    simpa [ratio] using fin_sum_ratio degree hdegree
  calc
    _ ≤ ∑ index : Fin (degree + 1),
        ((1 - ratio index) + ratio index * Real.exp (-lambda)) := by
      apply Finset.sum_le_sum
      intro index _
      apply exp_neg_mul_le_secant
      · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · exact (div_le_one (Nat.cast_pos.mpr hdegree)).2
          (Nat.cast_le.mpr (Nat.le_of_lt_succ index.isLt))
    _ = (∑ index : Fin (degree + 1), (1 - ratio index)) +
        ∑ index : Fin (degree + 1), ratio index * Real.exp (-lambda) := by
      rw [Finset.sum_add_distrib]
    _ = ((∑ _index : Fin (degree + 1), (1 : ℝ)) - ∑ index, ratio index) +
        ∑ index : Fin (degree + 1), ratio index * Real.exp (-lambda) := by
      rw [Finset.sum_sub_distrib]
    _ = ((degree + 1 : ℝ) - ∑ index, ratio index) +
        ∑ index : Fin (degree + 1), ratio index * Real.exp (-lambda) := by
      norm_num
    _ = ((degree + 1 : ℝ) - ∑ index, ratio index) +
        (∑ index, ratio index) * Real.exp (-lambda) := by
      rw [Finset.sum_mul]
    _ = _ := by rw [hratio]; ring

private theorem half_one_add_exp_neg_le (lambda : ℝ) :
    (1 + Real.exp (-lambda)) / 2 ≤
      Real.exp (-lambda / 2 + lambda ^ 2 / 8) := by
  calc
    (1 + Real.exp (-lambda)) / 2 =
        Real.exp (-lambda / 2) * Real.cosh (lambda / 2) := by
      have hone : Real.exp (-lambda / 2) * Real.exp (lambda / 2) = 1 := by
        rw [← Real.exp_add]
        rw [show -lambda / 2 + lambda / 2 = 0 by ring]
        exact Real.exp_zero
      have hneg : Real.exp (-lambda / 2) * Real.exp (-(lambda / 2)) =
          Real.exp (-lambda) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [Real.cosh_eq, ← hone, ← hneg]
      ring
    _ ≤ Real.exp (-lambda / 2) * Real.exp ((lambda / 2) ^ 2 / 2) := by
      exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _)
        (Real.exp_nonneg _)
    _ = Real.exp (-lambda / 2 + lambda ^ 2 / 8) := by
      rw [← Real.exp_add]
      congr 1
      ring

private theorem coordinate_exp_sum_bound (lambda : ℝ) (degree : ℕ)
    (hdegree : 0 < degree) :
    (∑ index : Fin (degree + 1),
      Real.exp (-lambda * ((index.val : ℝ) / degree))) ≤
      (degree + 1 : ℝ) * Real.exp (-lambda / 2 + lambda ^ 2 / 8) := by
  exact (coordinate_exp_sum_le lambda degree hdegree).trans
    (mul_le_mul_of_nonneg_left (half_one_add_exp_neg_le lambda) (by positivity))

theorem weightedOrder_boxExponent_eq_sum
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (degree : σ → ℕ) (index : MonomialBox degree) :
    weightedOrder degree (boxExponent degree index) =
      ∑ v, ((index v).val : ℝ) / degree v := by
  unfold weightedOrder
  rw [Finset.sum_subset (Finset.subset_univ _)]
  · simp only [boxExponent_apply]
  · intro v _ hv
    rw [Finsupp.notMem_support_iff.mp hv]
    simp

private theorem exp_neg_weightedOrder_box
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (degree : σ → ℕ) (index : MonomialBox degree) (lambda : ℝ) :
    Real.exp (-lambda * weightedOrder degree (boxExponent degree index)) =
      ∏ v, Real.exp (-lambda * (((index v).val : ℝ) / degree v)) := by
  rw [weightedOrder_boxExponent_eq_sum, Finset.mul_sum]
  exact Real.exp_sum Finset.univ _

private theorem sum_exp_neg_weightedOrder_box
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (degree : σ → ℕ) (lambda : ℝ) :
    (∑ index : MonomialBox degree,
      Real.exp (-lambda * weightedOrder degree (boxExponent degree index))) =
      ∏ v, ∑ coordinate : Fin (degree v + 1),
        Real.exp (-lambda * (((coordinate.val : ℝ) / degree v))) := by
  calc
    _ = ∑ index : MonomialBox degree,
        ∏ v, Real.exp (-lambda * (((index v).val : ℝ) / degree v)) := by
      apply Finset.sum_congr rfl
      intro index _
      exact exp_neg_weightedOrder_box degree index lambda
    _ = _ := (Fintype.prod_sum fun v (coordinate : Fin (degree v + 1)) ↦
      Real.exp (-lambda * (((coordinate.val : ℝ) / degree v)))).symm

theorem card_monomialBox_real {σ : Type*} [Fintype σ] [DecidableEq σ]
    (degree : σ → ℕ) :
    (Fintype.card (MonomialBox degree) : ℝ) =
      ∏ v, (degree v + 1 : ℝ) := by
  rw [Fintype.card_pi]
  push_cast
  simp

private theorem succ_le_two_pow_of_pos (value : ℕ) (hvalue : 0 < value) :
    value + 1 ≤ 2 ^ value := by
  induction value with
  | zero => omega
  | succ value inductionHypothesis =>
      by_cases hzero : value = 0
      · subst value
        norm_num
      · calc
          value + 1 + 1 ≤ 2 * (value + 1) := by omega
          _ ≤ 2 * 2 ^ value := Nat.mul_le_mul_left 2
            (inductionHypothesis (Nat.pos_of_ne_zero hzero))
          _ = 2 ^ (value + 1) := by rw [pow_succ]; ring

theorem card_monomialBox_le_two_pow_totalDegree
    {n : ℕ} (degree : Fin n → ℕ) (hdegree : ∀ v, 0 < degree v) :
    Fintype.card (MonomialBox degree) ≤ 2 ^ totalDegree degree := by
  rw [Fintype.card_pi]
  calc
    ∏ v, Fintype.card (Fin (degree v + 1)) ≤ ∏ v, 2 ^ degree v := by
      apply Finset.prod_le_prod
      · exact fun _ _ ↦ Nat.zero_le _
      · intro v _
        rw [Fintype.card_fin]
        exact succ_le_two_pow_of_pos (degree v) (hdegree v)
    _ = 2 ^ totalDegree degree := by
      exact Finset.prod_pow_eq_pow_sum Finset.univ degree 2

theorem totalDegree_pos {n : ℕ} (degree : Fin n → ℕ)
    (hdegree : ∀ v, 0 < degree v) [Nonempty (Fin n)] :
    0 < totalDegree degree := by
  unfold totalDegree
  exact Finset.sum_pos (fun v _ ↦ hdegree v) Finset.univ_nonempty

private theorem sum_exp_neg_weightedOrder_box_le
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (degree : σ → ℕ) (hdegree : ∀ v, 0 < degree v) (lambda : ℝ) :
    (∑ index : MonomialBox degree,
      Real.exp (-lambda * weightedOrder degree (boxExponent degree index))) ≤
      (Fintype.card (MonomialBox degree) : ℝ) *
        Real.exp ((Fintype.card σ : ℝ) * (-lambda / 2 + lambda ^ 2 / 8)) := by
  let exponentBound : ℝ := -lambda / 2 + lambda ^ 2 / 8
  calc
    _ = ∏ v, ∑ coordinate : Fin (degree v + 1),
        Real.exp (-lambda * (((coordinate.val : ℝ) / degree v))) :=
      sum_exp_neg_weightedOrder_box degree lambda
    _ ≤ ∏ v, ((degree v + 1 : ℝ) * Real.exp exponentBound) := by
      apply Finset.prod_le_prod
      · intro v _
        exact Finset.sum_nonneg fun coordinate _ ↦ Real.exp_nonneg _
      · intro v _
        simpa [exponentBound] using
          coordinate_exp_sum_bound lambda (degree v) (hdegree v)
    _ = (∏ v, (degree v + 1 : ℝ)) * ∏ _v : σ, Real.exp exponentBound := by
      rw [Finset.prod_mul_distrib]
    _ = (Fintype.card (MonomialBox degree) : ℝ) *
        Real.exp ((Fintype.card σ : ℝ) * exponentBound) := by
      rw [← card_monomialBox_real]
      congr 1
      rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
    _ = _ := rfl

theorem lowIndexBox_nonempty {σ : Type*} [Fintype σ] [DecidableEq σ]
    (degree : σ → ℕ) {threshold : ℝ} (hthreshold : 0 < threshold) :
    Nonempty (LowIndexBox degree threshold) := by
  let zeroBox : MonomialBox degree := fun v ↦ ⟨0, Nat.succ_pos _⟩
  refine ⟨⟨zeroBox, ?_⟩⟩
  have hzero : boxExponent degree zeroBox = 0 := by
    ext v
    simp [zeroBox]
  simpa [hzero] using hthreshold

theorem card_lowIndexBox_lt_exp_bound
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (degree : σ → ℕ) (hdegree : ∀ v, 0 < degree v)
    (threshold lambda : ℝ) (hthreshold : 0 < threshold) (hlambda : 0 < lambda) :
    (Fintype.card (LowIndexBox degree threshold) : ℝ) <
      (Fintype.card (MonomialBox degree) : ℝ) *
        Real.exp (lambda * threshold + (Fintype.card σ : ℝ) *
          (-lambda / 2 + lambda ^ 2 / 8)) := by
  classical
  let lowSet : Finset (MonomialBox degree) :=
    Finset.univ.filter fun index ↦
      weightedOrder degree (boxExponent degree index) < threshold
  let term : MonomialBox degree → ℝ := fun index ↦
    Real.exp (lambda * threshold) *
      Real.exp (-lambda * weightedOrder degree (boxExponent degree index))
  letI : Nonempty (LowIndexBox degree threshold) :=
    lowIndexBox_nonempty degree hthreshold
  have hstrict :
      (Fintype.card (LowIndexBox degree threshold) : ℝ) <
        ∑ index : LowIndexBox degree threshold, term index.val := by
    have hsum := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
      Finset.univ_nonempty
      (fun (index : LowIndexBox degree threshold) _ ↦
        show (1 : ℝ) < term index.val by
          simp only [term]
          rw [← Real.exp_add]
          apply Real.one_lt_exp_iff.mpr
          calc
            lambda * threshold + -lambda * weightedOrder degree
                (boxExponent degree index.val) =
                lambda * (threshold - weightedOrder degree
                  (boxExponent degree index.val)) := by ring
            _ > 0 := mul_pos hlambda (sub_pos.mpr index.property))
    simpa using hsum
  have hsubtype :
      (∑ index : LowIndexBox degree threshold, term index.val) =
        ∑ index ∈ lowSet, term index := by
    apply (Finset.sum_subtype lowSet ?_ term).symm
    intro index
    simp [lowSet]
  have hsubset : (∑ index ∈ lowSet, term index) ≤ ∑ index, term index := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro index _ _
    exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hfull :
      (∑ index : MonomialBox degree, term index) ≤
        (Fintype.card (MonomialBox degree) : ℝ) *
          Real.exp (lambda * threshold + (Fintype.card σ : ℝ) *
            (-lambda / 2 + lambda ^ 2 / 8)) := by
    rw [show (∑ index : MonomialBox degree, term index) =
        Real.exp (lambda * threshold) *
          ∑ index : MonomialBox degree,
            Real.exp (-lambda * weightedOrder degree
              (boxExponent degree index)) by
      rw [Finset.mul_sum]]
    calc
      _ ≤ Real.exp (lambda * threshold) *
          ((Fintype.card (MonomialBox degree) : ℝ) *
            Real.exp ((Fintype.card σ : ℝ) *
              (-lambda / 2 + lambda ^ 2 / 8))) := by
        exact mul_le_mul_of_nonneg_left
          (sum_exp_neg_weightedOrder_box_le degree hdegree lambda)
          (Real.exp_nonneg _)
      _ = (Fintype.card (MonomialBox degree) : ℝ) *
          (Real.exp (lambda * threshold) *
            Real.exp ((Fintype.card σ : ℝ) *
              (-lambda / 2 + lambda ^ 2 / 8))) := by ring
      _ = _ := by rw [← Real.exp_add]
  exact hstrict.trans_le ((hsubtype.trans_le hsubset).trans hfull)

theorem lowIndexBox_card_lt_auxiliary_exp
    {degreeNat : ℕ} {epsilon : ℝ}
    (parameters : Parameters degreeNat epsilon)
    (degree : Fin parameters.arity → ℕ) (hdegree : ∀ v, 0 < degree v) :
    (Fintype.card (LowIndexBox degree
      (Parameters.auxiliaryThreshold parameters)) : ℝ) <
      (Fintype.card (MonomialBox degree) : ℝ) *
        Real.exp (-(parameters.tolerance ^ 2 * parameters.arity / 16)) := by
  have hraw := card_lowIndexBox_lt_exp_bound degree hdegree
    (Parameters.auxiliaryThreshold parameters) parameters.tolerance
    (Parameters.auxiliaryThreshold_pos parameters) parameters.tolerance_pos
  apply hraw.trans_le
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Real.exp_le_exp]
  unfold Parameters.auxiliaryThreshold
  simp only [Fintype.card_fin]
  let scaledTolerance : ℝ := parameters.tolerance ^ 2 * parameters.arity
  have hscaledTolerance : 0 ≤ scaledTolerance :=
    mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  change parameters.tolerance * ((parameters.arity : ℝ) / 2 *
      (1 - parameters.tolerance)) + (parameters.arity : ℝ) *
      (-parameters.tolerance / 2 + parameters.tolerance ^ 2 / 8) ≤
        -(scaledTolerance / 16)
  rw [show parameters.tolerance * ((parameters.arity : ℝ) / 2 *
      (1 - parameters.tolerance)) + (parameters.arity : ℝ) *
      (-parameters.tolerance / 2 + parameters.tolerance ^ 2 / 8) =
      -(3 * scaledTolerance) / 8 by simp only [scaledTolerance]; ring]
  linarith

theorem lowIndexConstraint_card_lt
    {degreeNat : ℕ} {epsilon : ℝ}
    (parameters : Parameters degreeNat epsilon) (hdegreeNat : 0 < degreeNat)
    {K : Type*} [Field K] [Algebra ℚ K] (powerBasis : PowerBasis ℚ K)
    (hdim : powerBasis.dim ≤ degreeNat)
    (degree : Fin parameters.arity → ℕ) (hdegree : ∀ v, 0 < degree v) :
    Fintype.card (LowIndexBox degree
      (Parameters.auxiliaryThreshold parameters) × Fin powerBasis.dim) <
      Fintype.card (MonomialBox degree) := by
  let exponentScale : ℝ :=
    parameters.tolerance ^ 2 * parameters.arity / 16
  have hlow := lowIndexBox_card_lt_auxiliary_exp parameters degree hdegree
  have hdegreeExp : (degreeNat : ℝ) * Real.exp (-exponentScale) < 1 := by
    have hscaled := mul_lt_mul_of_pos_right parameters.dimension_growth
      (Real.exp_pos (-exponentScale))
    have hexp : Real.exp exponentScale * Real.exp (-exponentScale) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [hexp] at hscaled
    have heq : (2 : ℝ) * degreeNat * Real.exp (-exponentScale) =
        2 * ((degreeNat : ℝ) * Real.exp (-exponentScale)) := by ring
    rw [heq] at hscaled
    have hnonneg : 0 ≤ (degreeNat : ℝ) * Real.exp (-exponentScale) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)
    linarith
  have hlow_nonneg : 0 ≤ (Fintype.card (LowIndexBox degree
      (Parameters.auxiliaryThreshold parameters)) : ℝ) := Nat.cast_nonneg _
  have hdim_real : (powerBasis.dim : ℝ) ≤ degreeNat := by
    exact_mod_cast hdim
  have hdegreeNat_real : (0 : ℝ) < degreeNat := by
    exact_mod_cast hdegreeNat
  have hbox_pos : (0 : ℝ) < Fintype.card (MonomialBox degree) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hproduct :
      (Fintype.card (LowIndexBox degree
        (Parameters.auxiliaryThreshold parameters)) : ℝ) * powerBasis.dim <
        Fintype.card (MonomialBox degree) := by
    calc
      _ ≤ (Fintype.card (LowIndexBox degree
          (Parameters.auxiliaryThreshold parameters)) : ℝ) * degreeNat :=
        mul_le_mul_of_nonneg_left hdim_real hlow_nonneg
      _ < ((Fintype.card (MonomialBox degree) : ℝ) *
          Real.exp (-exponentScale)) * degreeNat :=
        mul_lt_mul_of_pos_right hlow hdegreeNat_real
      _ = (Fintype.card (MonomialBox degree) : ℝ) *
          ((degreeNat : ℝ) * Real.exp (-exponentScale)) := by ring
      _ < (Fintype.card (MonomialBox degree) : ℝ) * 1 :=
        mul_lt_mul_of_pos_left hdegreeExp hbox_pos
      _ = _ := by ring
  rw [Fintype.card_prod, Fintype.card_fin]
  exact_mod_cast hproduct

theorem two_mul_lowIndexConstraint_card_lt
    {degreeNat : ℕ} {epsilon : ℝ}
    (parameters : Parameters degreeNat epsilon) (hdegreeNat : 0 < degreeNat)
    {K : Type*} [Field K] [Algebra ℚ K] (powerBasis : PowerBasis ℚ K)
    (hdim : powerBasis.dim ≤ degreeNat)
    (degree : Fin parameters.arity → ℕ) (hdegree : ∀ v, 0 < degree v) :
    2 * Fintype.card (LowIndexBox degree
      (Parameters.auxiliaryThreshold parameters) × Fin powerBasis.dim) <
      Fintype.card (MonomialBox degree) := by
  let exponentScale : ℝ := parameters.tolerance ^ 2 * parameters.arity / 16
  have hlow := lowIndexBox_card_lt_auxiliary_exp parameters degree hdegree
  have hdegreeExp : (degreeNat : ℝ) * Real.exp (-exponentScale) < 1 / 2 := by
    have hscaled := mul_lt_mul_of_pos_right parameters.dimension_growth
      (Real.exp_pos (-exponentScale))
    have hexp : Real.exp exponentScale * Real.exp (-exponentScale) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [hexp] at hscaled
    nlinarith
  have hlow_nonneg : 0 ≤ (Fintype.card (LowIndexBox degree
      (Parameters.auxiliaryThreshold parameters)) : ℝ) := Nat.cast_nonneg _
  have hdim_real : (powerBasis.dim : ℝ) ≤ degreeNat := by exact_mod_cast hdim
  have hdegreeNat_real : (0 : ℝ) < degreeNat := by exact_mod_cast hdegreeNat
  have hbox_pos : (0 : ℝ) < Fintype.card (MonomialBox degree) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hproduct :
      (Fintype.card (LowIndexBox degree
        (Parameters.auxiliaryThreshold parameters)) : ℝ) * powerBasis.dim <
        Fintype.card (MonomialBox degree) / 2 := by
    calc
      _ ≤ (Fintype.card (LowIndexBox degree
          (Parameters.auxiliaryThreshold parameters)) : ℝ) * degreeNat :=
        mul_le_mul_of_nonneg_left hdim_real hlow_nonneg
      _ < ((Fintype.card (MonomialBox degree) : ℝ) *
          Real.exp (-exponentScale)) * degreeNat :=
        mul_lt_mul_of_pos_right hlow hdegreeNat_real
      _ = (Fintype.card (MonomialBox degree) : ℝ) *
          ((degreeNat : ℝ) * Real.exp (-exponentScale)) := by ring
      _ < (Fintype.card (MonomialBox degree) : ℝ) * (1 / 2) :=
        mul_lt_mul_of_pos_left hdegreeExp hbox_pos
      _ = _ := by ring
  rw [Fintype.card_prod, Fintype.card_fin]
  exact_mod_cast (show
    2 * ((Fintype.card (LowIndexBox degree
      (Parameters.auxiliaryThreshold parameters)) : ℝ) * powerBasis.dim) <
      Fintype.card (MonomialBox degree) by nlinarith)


theorem lowIndexConstraint_siegelExponent_le_one
    {degreeNat : ℕ} {epsilon : ℝ}
    (parameters : Parameters degreeNat epsilon) (hdegreeNat : 0 < degreeNat)
    {K : Type*} [Field K] [Algebra ℚ K] (powerBasis : PowerBasis ℚ K)
    (hdim : powerBasis.dim ≤ degreeNat)
    (degree : Fin parameters.arity → ℕ) (hdegree : ∀ v, 0 < degree v) :
    ((Fintype.card (LowIndexBox degree
      (Parameters.auxiliaryThreshold parameters) × Fin powerBasis.dim) : ℝ) /
      ((Fintype.card (MonomialBox degree) : ℝ) -
        Fintype.card (LowIndexBox degree
          (Parameters.auxiliaryThreshold parameters) × Fin powerBasis.dim))) ≤ 1 := by
  let rowCard := Fintype.card (LowIndexBox degree
    (Parameters.auxiliaryThreshold parameters) × Fin powerBasis.dim)
  let columnCard := Fintype.card (MonomialBox degree)
  have hslack : 2 * rowCard < columnCard :=
    two_mul_lowIndexConstraint_card_lt parameters hdegreeNat powerBasis
      hdim degree hdegree
  have hrowNat : rowCard ≤ columnCard - rowCard := by omega
  have hrow : (rowCard : ℝ) ≤ (columnCard : ℝ) - rowCard := by
    rw [← Nat.cast_sub (show rowCard ≤ columnCard by omega)]
    exact_mod_cast hrowNat
  have hdenominatorNat : 0 < columnCard - rowCard := by omega
  have hdenominator : 0 < (columnCard : ℝ) - rowCard := by
    rw [← Nat.cast_sub (show rowCard ≤ columnCard by omega)]
    exact_mod_cast hdenominatorNat
  exact (div_le_one hdenominator).2 hrow
private theorem finSuccEquiv_shift_monomial
    {R : Type*} [CommRing R] (n : ℕ) (point : R)
    (exponent : Fin (n + 1) →₀ ℕ) :
    MvPolynomial.finSuccEquiv R n
        (shift (fun _ ↦ point) (monomial exponent 1)) =
      (Polynomial.X + Polynomial.C (C point)) ^ exponent 0 *
        Polynomial.C (shift (fun _ ↦ point) (monomial exponent.tail 1)) := by
  simp only [shift, bind₁_monomial, C_1, one_mul, map_prod, map_pow, map_add]
  change exponent.prod (fun i k ↦
      ((MvPolynomial.finSuccEquiv R n) (X i) +
        (MvPolynomial.finSuccEquiv R n) (C point)) ^ k) = _
  rw [Finsupp.prod_fintype]
  · rw [Fin.prod_univ_succ]
    have hconstant :
        (MvPolynomial.finSuccEquiv R n) (C point) =
          Polynomial.C (C point) := by
      exact (MvPolynomial.finSuccEquiv R n).commutes point
    have hzero :
        (MvPolynomial.finSuccEquiv R n) (X 0) +
            (MvPolynomial.finSuccEquiv R n) (C point) =
          Polynomial.X + Polynomial.C (C point) := by
      rw [MvPolynomial.finSuccEquiv_X_zero, hconstant]
    have hsucc (i : Fin n) :
        (MvPolynomial.finSuccEquiv R n) (X i.succ) +
            (MvPolynomial.finSuccEquiv R n) (C point) =
          Polynomial.C (X i + C point) := by
      rw [MvPolynomial.finSuccEquiv_X_succ, hconstant, map_add]
    rw [hzero]
    simp_rw [hsucc, ← map_add, ← map_pow, ← map_prod]
    congr 2
    change (∏ x, (X x + C point) ^ exponent x.succ) =
      exponent.tail.prod (fun x k ↦ (X x + C point) ^ k)
    symm
    apply Finsupp.prod_fintype
    intro i
    simp
  · intro i
    simp

theorem universalShift_monomial_expansion {R : Type*} [CommRing R] (n : ℕ)
    (exponent : Fin n →₀ ℕ) (coefficient : R) :
    universalShift (monomial exponent coefficient) =
      ∑ choice : MonomialBox (fun v => exponent v),
        monomial (boxExponent (fun v => exponent v) choice)
          (monomial (exponent - boxExponent (fun v => exponent v) choice)
            (coefficient * (diagonalChooseProduct exponent
              (boxExponent (fun v => exponent v) choice) : R))) := by
  classical
  rw [universalShift, map_monomial, bind₁_monomial]
  change C (C coefficient) * exponent.prod (fun i power =>
    (X i + C (X i)) ^ power) = _
  rw [Finsupp.prod_pow]
  · simp_rw [add_pow, ← Fin.sum_univ_eq_sum_range]
    rw [Fintype.prod_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro choice _
    rw [show (∏ i, X i ^ (choice i).val * C (X i) ^
        (exponent i - (choice i).val) *
          ((exponent i).choose (choice i).val : MvPolynomial (Fin n) (MvPolynomial (Fin n) R))) =
        (∏ i, X i ^ (choice i).val) *
          (∏ i, C (X i) ^ (exponent i - (choice i).val)) *
            ∏ i, ((exponent i).choose (choice i).val :
              MvPolynomial (Fin n) (MvPolynomial (Fin n) R)) by
      simp_rw [mul_assoc, Finset.prod_mul_distrib]]
    have houter : (∏ i, (X i : MvPolynomial (Fin n) (MvPolynomial (Fin n) R)) ^
        (choice i).val) =
        monomial (boxExponent (fun v => exponent v) choice) 1 := by
      change (∏ i, X i ^ boxExponent (fun v => exponent v) choice i) = _
      rw [← Finsupp.prod_pow]
      exact prod_X_pow_eq_monomial
    have hinner : (∏ i, (C (X i) : MvPolynomial (Fin n) (MvPolynomial (Fin n) R)) ^
        (exponent i - (choice i).val)) =
        C (monomial (exponent - boxExponent (fun v => exponent v) choice) 1) := by
      simp_rw [← map_pow]
      rw [← map_prod]
      congr 1
      let residual : Fin n →₀ ℕ := exponent - boxExponent (fun v => exponent v) choice
      change (∏ i, X i ^ residual i) = monomial residual 1
      rw [← Finsupp.prod_pow]
      exact prod_X_pow_eq_monomial
    have hchoose :
        (∏ i, ((exponent i).choose (choice i).val :
          MvPolynomial (Fin n) (MvPolynomial (Fin n) R))) =
        C (C (diagonalChooseProduct exponent
          (boxExponent (fun v => exponent v) choice) : R)) := by
      change (∏ i, C (C ((exponent i).choose (choice i).val : R))) = _
      rw [← map_prod, ← map_prod]
      congr 3
      simp [diagonalChooseProduct, boxExponent_apply]
    rw [houter, hinner, hchoose]
    have hinnerCoefficient :
        monomial (exponent - boxExponent (fun v => exponent v) choice)
          (coefficient * diagonalChooseProduct exponent
            (boxExponent (fun v => exponent v) choice)) =
        C (coefficient * diagonalChooseProduct exponent
            (boxExponent (fun v => exponent v) choice)) *
          monomial (exponent - boxExponent (fun v => exponent v) choice) 1 := by
      symm
      simpa using (C_mul_monomial (R := R)
        (s := exponent - boxExponent (fun v => exponent v) choice)
        (a := coefficient * diagonalChooseProduct exponent
          (boxExponent (fun v => exponent v) choice)) (a' := 1))
    have htarget :
        monomial (boxExponent (fun v => exponent v) choice)
          (monomial (exponent - boxExponent (fun v => exponent v) choice)
            (coefficient * diagonalChooseProduct exponent
              (boxExponent (fun v => exponent v) choice))) =
        C (C coefficient) *
          (monomial (boxExponent (fun v => exponent v) choice) 1 *
            C (monomial (exponent - boxExponent (fun v => exponent v) choice) 1) *
              C (C (diagonalChooseProduct exponent
                (boxExponent (fun v => exponent v) choice) : R))) := by
      calc
        _ = C (monomial (exponent - boxExponent (fun v => exponent v) choice)
              (coefficient * diagonalChooseProduct exponent
                (boxExponent (fun v => exponent v) choice))) *
            monomial (boxExponent (fun v => exponent v) choice) 1 := by
              symm
              simpa using (C_mul_monomial (R := MvPolynomial (Fin n) R)
                (s := boxExponent (fun v => exponent v) choice)
                (a := monomial (exponent - boxExponent (fun v => exponent v) choice)
                  (coefficient * diagonalChooseProduct exponent
                    (boxExponent (fun v => exponent v) choice))) (a' := 1))
        _ = C (C (coefficient * diagonalChooseProduct exponent
                (boxExponent (fun v => exponent v) choice)) *
              monomial (exponent - boxExponent (fun v => exponent v) choice) 1) *
            monomial (boxExponent (fun v => exponent v) choice) 1 := by
              rw [hinnerCoefficient]
        _ = _ := by simp only [map_mul, map_natCast, mul_comm, mul_left_comm]
    exact htarget.symm

theorem hasseDerivative_monomial_formula {R : Type*} [CommRing R] (n : ℕ)
    (index exponent : Fin n →₀ ℕ) (coefficient : R) :
    hasseDerivative index (monomial exponent coefficient) =
      if ∀ v, index v ≤ exponent v then
        monomial (exponent - index)
          (coefficient * (diagonalChooseProduct exponent index : R))
      else 0 := by
  classical
  rw [hasseDerivative, universalShift_monomial_expansion, coeff_sum]
  by_cases hle : ∀ v, index v ≤ exponent v
  · rw [if_pos hle]
    let choice : MonomialBox (fun v => exponent v) :=
      fun v => ⟨index v, Nat.lt_succ_iff.mpr (hle v)⟩
    have hchoice : boxExponent (fun v => exponent v) choice = index := by
      ext v
      simp [choice]
    rw [Finset.sum_eq_single choice]
    · simp [hchoice]
    · intro other _ hne
      rw [coeff_monomial, if_neg]
      exact fun heq => hne ((boxExponent_injective (fun v => exponent v))
        (heq.trans hchoice.symm))
    · simp
  · rw [if_neg hle]
    apply Finset.sum_eq_zero
    intro choice _
    rw [coeff_monomial, if_neg]
    intro heq
    apply hle
    intro v
    rw [← heq, boxExponent_apply]
    exact Nat.le_of_lt_succ (choice v).isLt

theorem hasseDerivative_eq_sum_monomials {R : Type*} [CommRing R] (n : ℕ)
    (index : Fin n →₀ ℕ) (polynomial : MvPolynomial (Fin n) R) :
    hasseDerivative index polynomial =
      ∑ exponent ∈ polynomial.support,
        if ∀ v, index v ≤ exponent v then
          monomial (exponent - index)
            (coeff exponent polynomial *
              (diagonalChooseProduct exponent index : R))
        else 0 := by
  classical
  conv_lhs =>
    rw [polynomial.as_sum]
    simp only [hasseDerivative, universalShift, map_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro exponent _
  exact hasseDerivative_monomial_formula n index exponent (coeff exponent polynomial)

theorem hasseValue_diagonal_monomial
    {R : Type*} [CommRing R] (n : ℕ) (point : R)
    (exponent index : Fin n →₀ ℕ) :
    hasseValue (fun _ ↦ point) index (monomial exponent 1) =
      if ∀ v, index v ≤ exponent v then
        (diagonalChooseProduct exponent index : R) *
          point ^ diagonalResidualDegree exponent index
      else 0 := by
  induction n with
  | zero =>
      have hexponent : exponent = 0 := Subsingleton.elim _ _
      have hindex : index = 0 := Subsingleton.elim _ _
      subst exponent
      subst index
      simp [hasseValue, shift, diagonalChooseProduct, diagonalResidualDegree]
  | succ n inductionHypothesis =>
      have hrecurrence :
          hasseValue (fun _ ↦ point) index (monomial exponent 1) =
            (point ^ (exponent 0 - index 0) *
              (Nat.choose (exponent 0) (index 0) : R)) *
              hasseValue (fun _ ↦ point) index.tail
                (monomial exponent.tail 1) := by
        unfold hasseValue
        rw [← Finsupp.cons_tail index,
          ← MvPolynomial.finSuccEquiv_coeff_coeff index.tail
            (shift (fun _ ↦ point) (monomial exponent 1)) (index 0),
          finSuccEquiv_shift_monomial]
        rw [Polynomial.coeff_mul_C]
        have hcoefficient :
            ((Polynomial.X + Polynomial.C
              (C point : MvPolynomial (Fin n) R)) ^ exponent 0).coeff (index 0) =
              C (point ^ (exponent 0 - index 0) *
                (Nat.choose (exponent 0) (index 0) : R)) := by
          rw [Polynomial.coeff_X_add_C_pow]
          simp
        rw [hcoefficient, coeff_C_mul]
        simp only [Finsupp.cons_zero, Finsupp.tail_cons]
      rw [hrecurrence, inductionHypothesis]
      by_cases hall : ∀ v, index v ≤ exponent v
      · rw [if_pos hall]
        have htail : ∀ v, index.tail v ≤ exponent.tail v := by
          intro v
          simpa [Finsupp.tail_apply] using hall v.succ
        rw [if_pos htail]
        unfold diagonalChooseProduct diagonalResidualDegree
        rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
        simp only [Finsupp.tail_apply]
        push_cast
        rw [pow_add]
        ring
      · rw [if_neg hall]
        by_cases hzero : index 0 ≤ exponent 0
        · have htail : ¬ ∀ v, index.tail v ≤ exponent.tail v := by
            intro htail
            apply hall
            intro v
            refine Fin.cases hzero (fun i ↦ ?_) v
            simpa [Finsupp.tail_apply] using htail i
          rw [if_neg htail, mul_zero]
        · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hzero)]
          simp

private theorem fixedIntegerHasseEntry_div_pow_eq
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg) (n : ℕ)
    (exponent index : Fin n →₀ ℕ)
    (coordinate : Fin (generatedFieldPowerBasis x h_alg).dim)
    (bound : ℕ)
    (hle : ∀ v, index v ≤ exponent v)
    (hresidual : diagonalResidualDegree exponent index ≤ bound) :
    (((diagonalChooseProduct exponent index : ℤ) *
          data.integerCoordinate (diagonalResidualDegree exponent index) coordinate *
          (data.denominatorBase : ℤ) ^
            (bound - diagonalResidualDegree exponent index) : ℤ) : ℚ) /
        (data.denominatorBase : ℚ) ^ bound =
      ((generatedFieldPowerBasis x h_alg).basis.repr
        (hasseValue (fun _ ↦ (generatedFieldPowerBasis x h_alg).gen)
          index (monomial exponent 1))) coordinate := by
  rw [hasseValue_diagonal_monomial, if_pos hle]
  let residual := diagonalResidualDegree exponent index
  let chooseProduct := diagonalChooseProduct exponent index
  have hcoordinate := data.coordinate_eq residual coordinate
  have hrepr :
      ((generatedFieldPowerBasis x h_alg).basis.repr
        ((chooseProduct : GeneratedField x) *
          (generatedFieldPowerBasis x h_alg).gen ^ residual)) coordinate =
        (chooseProduct : ℚ) *
          ((generatedFieldPowerBasis x h_alg).basis.repr
            ((generatedFieldPowerBasis x h_alg).gen ^ residual)) coordinate := by
    have hcast : (chooseProduct : GeneratedField x) =
        algebraMap ℚ (GeneratedField x) (chooseProduct : ℚ) := by simp
    rw [hcast, ← Algebra.smul_def, map_smul]
    rfl
  change _ = ((generatedFieldPowerBasis x h_alg).basis.repr
    ((chooseProduct : GeneratedField x) *
      (generatedFieldPowerBasis x h_alg).gen ^ residual)) coordinate
  rw [hrepr, ← hcoordinate]
  have hdenominator : (data.denominatorBase : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt data.denominatorBase_pos)
  push_cast
  field_simp
  have hpow :
      (data.denominatorBase : ℚ) ^ (bound - residual) *
          (data.denominatorBase : ℚ) ^ residual =
        (data.denominatorBase : ℚ) ^ bound := by
    rw [← pow_add, Nat.sub_add_cancel hresidual]
  change (chooseProduct : ℚ) * (data.integerCoordinate residual coordinate : ℚ) *
      (data.denominatorBase : ℚ) ^ (bound - residual) *
        (data.denominatorBase : ℚ) ^ residual =
    (data.denominatorBase : ℚ) ^ bound * (chooseProduct : ℚ) *
      (data.integerCoordinate residual coordinate : ℚ)
  calc
    _ = ((chooseProduct : ℚ) * (data.integerCoordinate residual coordinate : ℚ)) *
        ((data.denominatorBase : ℚ) ^ (bound - residual) *
          (data.denominatorBase : ℚ) ^ residual) := by ring
    _ = _ := by rw [hpow]; ring

def rationalHasseConstraint
    {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K] [Algebra ℚ K]
    (powerBasis : PowerBasis ℚ K) (degree : σ → ℕ) (threshold : ℝ) :
    Matrix (LowIndexBox degree threshold × Fin powerBasis.dim)
      (MonomialBox degree) ℚ :=
  fun row column ↦
    (powerBasis.basis.repr
      (hasseValue (fun _ ↦ powerBasis.gen)
        (boxExponent degree row.1.val)
        (monomial (boxExponent degree column) 1))) row.2

def integerHasseConstraint
    {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K] [Algebra ℚ K]
    (powerBasis : PowerBasis ℚ K) (degree : σ → ℕ) (threshold : ℝ) :
    Matrix (LowIndexBox degree threshold × Fin powerBasis.dim)
      (MonomialBox degree) ℤ :=
  (rationalHasseConstraint powerBasis degree threshold).num

def fixedIntegerHasseConstraint
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg) {n : ℕ}
    (degree : Fin n → ℕ) (threshold : ℝ) :
    Matrix (LowIndexBox degree threshold × Fin (generatedFieldPowerBasis x h_alg).dim)
      (MonomialBox degree) ℤ :=
  fun row column ↦
    if ∀ v, boxExponent degree row.1.val v ≤ boxExponent degree column v then
      (diagonalChooseProduct (boxExponent degree column)
          (boxExponent degree row.1.val) : ℤ) *
        data.integerCoordinate
          (diagonalResidualDegree (boxExponent degree column)
            (boxExponent degree row.1.val)) row.2 *
        (data.denominatorBase : ℤ) ^
          (totalDegree degree -
            diagonalResidualDegree (boxExponent degree column)
              (boxExponent degree row.1.val))
    else 0

def fixedHasseEntryBound
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg) {n : ℕ}
    (degree : Fin n → ℕ) : ℝ :=
  (2 : ℝ) ^ totalDegree degree * data.coordinateBase ^ totalDegree degree *
    (data.denominatorBase : ℝ) ^ totalDegree degree

def fixedHasseMatrixBound
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg) {n : ℕ}
    (degree : Fin n → ℕ) (threshold : ℝ) : ℝ :=
  (Fintype.card (LowIndexBox degree threshold ×
      Fin (generatedFieldPowerBasis x h_alg).dim) : ℝ) *
    Fintype.card (MonomialBox degree) * fixedHasseEntryBound x h_alg data degree

noncomputable def controlledCoefficientBudget
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (algebraicData : UniformAlgebraicData x h_alg)
    {n : ℕ} (degree : Fin n → ℕ) (threshold : ℝ) : ℝ :=
  (Fintype.card (MonomialBox degree) : ℝ) *
    max 1 (fixedHasseMatrixBound x h_alg algebraicData degree threshold)

private theorem diagonalChooseProduct_le_two_pow_sum
    {n : ℕ} (exponent index : Fin n →₀ ℕ) :
    diagonalChooseProduct exponent index ≤ 2 ^ ∑ v, exponent v := by
  unfold diagonalChooseProduct
  calc
    ∏ v, Nat.choose (exponent v) (index v) ≤ ∏ v, 2 ^ exponent v := by
      apply Finset.prod_le_prod
      · exact fun _ _ ↦ Nat.zero_le _
      · exact fun v _ ↦ Nat.choose_le_two_pow (exponent v) (index v)
    _ = 2 ^ ∑ v, exponent v := by
      simpa using Finset.prod_pow_eq_pow_sum Finset.univ exponent 2

theorem diagonalChooseProduct_box_le
    {n : ℕ} (degree : Fin n → ℕ) (column : MonomialBox degree)
    (index : Fin n →₀ ℕ) :
    diagonalChooseProduct (boxExponent degree column) index ≤
      2 ^ totalDegree degree := by
  apply (diagonalChooseProduct_le_two_pow_sum _ _).trans
  apply pow_le_pow_right₀ (by omega : 1 ≤ (2 : ℕ))
  unfold totalDegree
  apply Finset.sum_le_sum
  intro v _
  exact Nat.le_of_lt_succ (column v).isLt
theorem support_polynomialOfVector_subset_range
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (degree : σ → ℕ) (coefficient : MonomialBox degree → ℤ) :
    (polynomialOfVector degree coefficient).support ⊆
      Finset.univ.image (boxExponent degree) := by
  classical
  unfold polynomialOfVector
  apply MvPolynomial.support_sum.trans
  intro exponent hexponent
  rw [Finset.mem_biUnion] at hexponent
  obtain ⟨column, _, hcolumn⟩ := hexponent
  rw [support_monomial] at hcolumn
  split at hcolumn
  · simp at hcolumn
  · simp only [Finset.mem_singleton] at hcolumn
    exact Finset.mem_image.mpr ⟨column, Finset.mem_univ _, hcolumn.symm⟩

theorem support_polynomialOfVector_card_le
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (degree : σ → ℕ) (coefficient : MonomialBox degree → ℤ) :
    (polynomialOfVector degree coefficient).support.card ≤
      Fintype.card (MonomialBox degree) := by
  calc
    _ ≤ (Finset.univ.image (boxExponent degree)).card :=
      Finset.card_le_card (support_polynomialOfVector_subset_range degree coefficient)
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = _ := Finset.card_univ

theorem support_card_le_monomialBox_of_degreeOf_le
    {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]
    (degree : σ → ℕ) (polynomial : MvPolynomial σ R)
    (hdegree : ∀ v, degreeOf v polynomial ≤ degree v) :
    polynomial.support.card ≤ Fintype.card (MonomialBox degree) := by
  let exponentToBox : { exponent // exponent ∈ polynomial.support } →
      MonomialBox degree := fun exponent v ↦
    ⟨exponent.1 v, Nat.lt_succ_of_le
      ((monomial_le_degreeOf v exponent.2).trans (hdegree v))⟩
  have hcard : Fintype.card { exponent // exponent ∈ polynomial.support } ≤
      Fintype.card (MonomialBox degree) := by
    apply Fintype.card_le_of_injective exponentToBox
    intro first second hequal
    apply Subtype.ext
    ext v
    have hvalue := congrFun hequal v
    exact congrArg Fin.val hvalue
  simpa using hcard

theorem support_shift_hasseDerivative_map_polynomialOfVector_card_le
    {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (degree : Fin n → ℕ) (coefficient : MonomialBox degree → ℤ)
    (ringHom : ℤ →+* R) (point : R) (index : Fin n →₀ ℕ) :
    (shift (fun _ ↦ point)
      (hasseDerivative index
        (map ringHom (polynomialOfVector degree coefficient)))).support.card ≤
        Fintype.card (MonomialBox degree) := by
  apply support_card_le_monomialBox_of_degreeOf_le
  intro v
  rw [degreeOf_shift]
  exact (degreeOf_hasseDerivative_le v index _).trans
    (degreeOf_map_polynomialOfVector_le degree coefficient ringHom v)

theorem coeff_hasseDerivative_polynomialOfVector_norm_le
    {n : ℕ} (degree : Fin n → ℕ)
    (coefficient : MonomialBox degree → ℤ)
    (index exponent : Fin n →₀ ℕ) :
    ‖coeff exponent (hasseDerivative index
      (polynomialOfVector degree coefficient))‖ ≤
      (Fintype.card (MonomialBox degree) : ℝ) * ‖coefficient‖ *
        (2 : ℝ) ^ totalDegree degree := by
  classical
  rw [hasseDerivative_eq_sum_monomials, coeff_sum]
  calc
    ‖∑ originalExponent ∈ (polynomialOfVector degree coefficient).support,
        coeff exponent
          (if ∀ v, index v ≤ originalExponent v then
            monomial (originalExponent - index)
              (coeff originalExponent (polynomialOfVector degree coefficient) *
                (diagonalChooseProduct originalExponent index : ℤ))
          else 0)‖ ≤
      ∑ _originalExponent ∈ (polynomialOfVector degree coefficient).support,
        (‖coefficient‖ * (2 : ℝ) ^ totalDegree degree) := by
          apply (norm_sum_le _ _).trans
          apply Finset.sum_le_sum
          intro originalExponent horiginal
          by_cases hle : ∀ v, index v ≤ originalExponent v
          · rw [if_pos hle, coeff_monomial]
            split_ifs with heq
            · have horiginal_eq :=
                support_polynomialOfVector_subset_range degree coefficient horiginal
              rw [Finset.mem_image] at horiginal_eq
              obtain ⟨column, _, hcolumn⟩ := horiginal_eq
              rw [norm_mul]
              apply mul_le_mul
              · rw [← hcolumn, coeff_polynomialOfVector]
                exact norm_le_pi_norm coefficient column
              · rw [Int.norm_eq_abs, abs_of_nonneg (by positivity)]
                rw [← hcolumn]
                exact_mod_cast diagonalChooseProduct_box_le degree column index
              · exact norm_nonneg _
              · positivity
            · simp
          · rw [if_neg hle, coeff_zero, norm_zero]
            positivity
    _ = ((polynomialOfVector degree coefficient).support.card : ℝ) *
        (‖coefficient‖ * (2 : ℝ) ^ totalDegree degree) := by simp
    _ ≤ (Fintype.card (MonomialBox degree) : ℝ) *
        (‖coefficient‖ * (2 : ℝ) ^ totalDegree degree) := by
          gcongr
          exact_mod_cast support_polynomialOfVector_card_le degree coefficient
    _ = _ := by ring

lemma diagonalChooseProduct_composition
    {n : ℕ} (exponent first second : Fin n →₀ ℕ) :
    diagonalChooseProduct exponent first *
        diagonalChooseProduct (exponent - first) second =
      diagonalChooseProduct (first + second) first *
        diagonalChooseProduct exponent (first + second) := by
  unfold diagonalChooseProduct
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  rw [mul_comm ((first + second) v |>.choose (first v))]
  rw [Nat.choose_mul (show first v ≤ (first + second) v by simp)]
  simp only [Finsupp.add_apply, Finsupp.tsub_apply]
  rw [Nat.add_sub_cancel_left]

lemma diagonalResidualDegree_sub
    {n : ℕ} (exponent first second : Fin n →₀ ℕ)
    (_hfirst : ∀ v, first v ≤ exponent v) :
    diagonalResidualDegree (exponent - first) second =
      diagonalResidualDegree exponent (first + second) := by
  unfold diagonalResidualDegree
  apply Finset.sum_congr rfl
  intro v _
  change exponent v - first v - second v =
    exponent v - (first v + second v)
  omega

lemma hasseValue_hasseDerivative_diagonal_monomial
    {R : Type*} [CommRing R] (n : ℕ) (point coefficient : R)
    (first second exponent : Fin n →₀ ℕ) :
    hasseValue (fun _ => point) second
        (hasseDerivative first (monomial exponent coefficient)) =
      (diagonalChooseProduct (first + second) first : R) *
        hasseValue (fun _ => point) (first + second)
          (monomial exponent coefficient) := by
  classical
  rw [hasseDerivative_monomial_formula]
  have horiginal : monomial exponent coefficient =
      C coefficient * monomial exponent 1 := by
    symm
    simpa using (C_mul_monomial (R := R) (s := exponent)
      (a := coefficient) (a' := 1))
  rw [horiginal, hasseValue_C_mul]
  by_cases hfirst : ∀ v, first v ≤ exponent v
  · rw [if_pos hfirst]
    rw [show monomial (exponent - first)
        (coefficient * (diagonalChooseProduct exponent first : R)) =
      C (coefficient * (diagonalChooseProduct exponent first : R)) *
        monomial (exponent - first) 1 by
          simpa using (C_mul_monomial (R := R) (s := exponent - first)
            (a := coefficient * (diagonalChooseProduct exponent first : R))
            (a' := 1)).symm]
    rw [hasseValue_C_mul, hasseValue_diagonal_monomial,
      hasseValue_diagonal_monomial]
    by_cases hcombined : ∀ v, (first + second) v ≤ exponent v
    · rw [if_pos hcombined]
      have hsecond : ∀ v, second v ≤ (exponent - first) v := by
        intro v
        have hv := hcombined v
        simp only [Finsupp.add_apply] at hv
        rw [Finsupp.tsub_apply]
        omega
      rw [if_pos hsecond, diagonalResidualDegree_sub exponent first second hfirst]
      have hchoose :
          (diagonalChooseProduct exponent first : R) *
              diagonalChooseProduct (exponent - first) second =
              diagonalChooseProduct (first + second) first *
              diagonalChooseProduct exponent (first + second) := by
        simpa only [Nat.cast_mul] using congrArg (fun value : ℕ => (value : R))
          (diagonalChooseProduct_composition exponent first second)
      calc
        _ = coefficient *
              ((diagonalChooseProduct exponent first : R) *
                diagonalChooseProduct (exponent - first) second) *
              point ^ diagonalResidualDegree exponent (first + second) := by ring
        _ = coefficient *
              ((diagonalChooseProduct (first + second) first : R) *
                diagonalChooseProduct exponent (first + second)) *
              point ^ diagonalResidualDegree exponent (first + second) := by rw [hchoose]
        _ = _ := by ring
    · rw [if_neg hcombined]
      have hsecond : ¬ ∀ v, second v ≤ (exponent - first) v := by
        intro hsecond
        apply hcombined
        intro v
        have hv := hsecond v
        have hfv := hfirst v
        simp only [Finsupp.add_apply]
        rw [Finsupp.tsub_apply] at hv
        omega
      rw [if_neg hsecond]
      ring
  · rw [if_neg hfirst, hasseValue_diagonal_monomial]
    have hcombined : ¬ ∀ v, (first + second) v ≤ exponent v := by
      intro hcombined
      apply hfirst
      intro v
      have hv := hcombined v
      simp only [Finsupp.add_apply] at hv
      omega
    rw [if_neg hcombined]
    simp only [mul_zero]
    unfold hasseValue shift
    rw [map_zero, coeff_zero]


lemma hasseDerivative_sum {R : Type*} [CommRing R]
    {n : ℕ} (index : Fin n →₀ ℕ) {ι : Type*} (values : Finset ι)
    (polynomial : ι → MvPolynomial (Fin n) R) :
    hasseDerivative index (∑ value ∈ values, polynomial value) =
      ∑ value ∈ values, hasseDerivative index (polynomial value) := by
  simp [hasseDerivative, universalShift]
  rw [coeff_sum]

lemma hasseValue_sum {R : Type*} [CommRing R]
    {n : ℕ} (point : Fin n → R) (index : Fin n →₀ ℕ)
    {ι : Type*} (values : Finset ι) (polynomial : ι → MvPolynomial (Fin n) R) :
    hasseValue point index (∑ value ∈ values, polynomial value) =
      ∑ value ∈ values, hasseValue point index (polynomial value) := by
  simp [hasseValue, shift]
  rw [coeff_sum]

theorem hasseValue_hasseDerivative_diagonal
    {R : Type*} [CommRing R] (n : ℕ) (point : R)
    (first second : Fin n →₀ ℕ) (polynomial : MvPolynomial (Fin n) R) :
    hasseValue (fun _ => point) second (hasseDerivative first polynomial) =
      (diagonalChooseProduct (first + second) first : R) *
        hasseValue (fun _ => point) (first + second) polynomial := by
  classical
  conv_lhs =>
    rw [polynomial.as_sum, hasseDerivative_sum, hasseValue_sum]
  conv_rhs =>
    rw [polynomial.as_sum, hasseValue_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro exponent _
  exact hasseValue_hasseDerivative_diagonal_monomial n point
    (coeff exponent polynomial) first second exponent


theorem hasseDerivative_taylor_eval
    {R : Type*} [CommRing R] (n : ℕ) (center : R) (point : Fin n → R)
    (first : Fin n →₀ ℕ) (polynomial : MvPolynomial (Fin n) R) :
    eval point (hasseDerivative first polynomial) =
      ∑ second ∈ (shift (fun _ => center)
          (hasseDerivative first polynomial)).support,
        (diagonalChooseProduct (first + second) first : R) *
          hasseValue (fun _ => center) (first + second) polynomial *
            ∏ v, (point v - center) ^ second v := by
  rw [taylor_eval (fun _ => center), eval_eq']
  apply Finset.sum_congr rfl
  intro second _
  rw [show coeff second (shift (fun _ => center)
      (hasseDerivative first polynomial)) =
        (diagonalChooseProduct (first + second) first : R) *
          hasseValue (fun _ => center) (first + second) polynomial by
    exact hasseValue_hasseDerivative_diagonal n center first second polynomial]
theorem weightedOrder_support_shift_hasseDerivative
    {R : Type*} [CommRing R] (n : ℕ) (degree : Fin n → ℕ)
    (center : R) (threshold : ℝ) (polynomial : MvPolynomial (Fin n) R)
    (hindex : HasIndexAtLeast degree (fun _ => center) threshold polynomial)
    (first second : Fin n →₀ ℕ)
    (hsecond : second ∈ (shift (fun _ => center)
      (hasseDerivative first polynomial)).support) :
    threshold - weightedOrder degree first ≤ weightedOrder degree second := by
  have hcoefficient : hasseValue (fun _ => center) second
      (hasseDerivative first polynomial) ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hsecond
  have hcombined : threshold ≤ weightedOrder degree (first + second) := by
    apply not_lt.mp
    intro hweight
    apply hcoefficient
    rw [hasseValue_hasseDerivative_diagonal n center first second polynomial,
      hindex (first + second) hweight, mul_zero]
  rw [weightedOrder_add] at hcombined
  linarith

theorem fixedIntegerHasseConstraint_entry_le
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg) {n : ℕ}
    (degree : Fin n → ℕ) (threshold : ℝ)
    (row : LowIndexBox degree threshold × Fin (generatedFieldPowerBasis x h_alg).dim)
    (column : MonomialBox degree) :
    ‖fixedIntegerHasseConstraint x h_alg data degree threshold row column‖ ≤
      fixedHasseEntryBound x h_alg data degree := by
  classical
  unfold fixedIntegerHasseConstraint
  by_cases hle : ∀ v, boxExponent degree row.1.val v ≤ boxExponent degree column v
  · rw [if_pos hle]
    let residual := diagonalResidualDegree (boxExponent degree column)
      (boxExponent degree row.1.val)
    have hresidual : residual ≤ totalDegree degree :=
      diagonalResidualDegree_boxExponent_le_totalDegree degree column row.1.val
    have hexponent : ∑ v, boxExponent degree column v ≤ totalDegree degree := by
      unfold totalDegree
      apply Finset.sum_le_sum
      intro v _
      exact Nat.le_of_lt_succ (column v).isLt
    have hchooseNat :
        diagonalChooseProduct (boxExponent degree column)
            (boxExponent degree row.1.val) ≤ 2 ^ totalDegree degree :=
      (diagonalChooseProduct_le_two_pow_sum _ _).trans
        (pow_le_pow_right₀ (by omega : 1 ≤ (2 : ℕ)) hexponent)
    have hchoose :
        (diagonalChooseProduct (boxExponent degree column)
            (boxExponent degree row.1.val) : ℝ) ≤
          (2 : ℝ) ^ totalDegree degree := by
      exact_mod_cast hchooseNat
    have hcoordinate :
        |(data.integerCoordinate residual row.2 : ℝ)| ≤
          data.coordinateBase ^ totalDegree degree :=
      (data.coordinate_abs_le residual row.2).trans
        (pow_le_pow_right₀ data.coordinateBase_one_le hresidual)
    have hdenominator_one : (1 : ℝ) ≤ data.denominatorBase := by
      exact_mod_cast data.denominatorBase_pos
    have hdenominator :
        (data.denominatorBase : ℝ) ^ (totalDegree degree - residual) ≤
          (data.denominatorBase : ℝ) ^ totalDegree degree :=
      pow_le_pow_right₀ hdenominator_one (Nat.sub_le _ _)
    rw [Int.norm_eq_abs]
    push_cast
    rw [abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (show (0 : ℝ) ≤ diagonalChooseProduct
        (boxExponent degree column) (boxExponent degree row.1.val) by positivity),
      abs_of_nonneg (show (0 : ℝ) ≤ data.denominatorBase by positivity)]
    unfold fixedHasseEntryBound
    exact mul_le_mul
      (mul_le_mul hchoose hcoordinate (abs_nonneg _)
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _))
      hdenominator (pow_nonneg (Nat.cast_nonneg _) _)
      (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
        (pow_nonneg (zero_le_one.trans data.coordinateBase_one_le) _))
  · rw [if_neg hle, norm_zero]
    unfold fixedHasseEntryBound
    exact mul_nonneg
      (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
        (pow_nonneg (zero_le_one.trans data.coordinateBase_one_le) _))
      (pow_nonneg (Nat.cast_nonneg _) _)

theorem fixedIntegerHasseConstraint_entrySum_le
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg) {n : ℕ}
    (degree : Fin n → ℕ) (threshold : ℝ) :
    matrixEntrySum (fixedIntegerHasseConstraint x h_alg data degree threshold) ≤
      fixedHasseMatrixBound x h_alg data degree threshold := by
  classical
  unfold matrixEntrySum fixedHasseMatrixBound
  calc
    ∑ row, ∑ column,
        ‖fixedIntegerHasseConstraint x h_alg data degree threshold row column‖ ≤
      ∑ _row, ∑ _column, fixedHasseEntryBound x h_alg data degree := by
        apply Finset.sum_le_sum
        intro row _
        apply Finset.sum_le_sum
        intro column _
        exact fixedIntegerHasseConstraint_entry_le
          x h_alg data degree threshold row column
    _ = _ := by simp [mul_assoc]

theorem fixedIntegerHasseConstraint_div_pow_eq
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg) {n : ℕ}
    (degree : Fin n → ℕ) (threshold : ℝ)
    (row : LowIndexBox degree threshold × Fin (generatedFieldPowerBasis x h_alg).dim)
    (column : MonomialBox degree) :
    (fixedIntegerHasseConstraint x h_alg data degree threshold row column : ℚ) /
        (data.denominatorBase : ℚ) ^ totalDegree degree =
      rationalHasseConstraint (generatedFieldPowerBasis x h_alg)
        degree threshold row column := by
  classical
  unfold fixedIntegerHasseConstraint rationalHasseConstraint
  by_cases hle : ∀ v, boxExponent degree row.1.val v ≤
      boxExponent degree column v
  · rw [if_pos hle]
    exact fixedIntegerHasseEntry_div_pow_eq x h_alg data n
      (boxExponent degree column) (boxExponent degree row.1.val)
      row.2 (totalDegree degree) hle
      (diagonalResidualDegree_boxExponent_le_totalDegree degree column row.1.val)
  · rw [if_neg hle, Int.cast_zero, zero_div]
    rw [hasseValue_diagonal_monomial, if_neg hle]
    simp

theorem lowIndexConstraint_card_pos
    {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K] [Algebra ℚ K]
    (powerBasis : PowerBasis ℚ K) (degree : σ → ℕ) {threshold : ℝ}
    (hthreshold : 0 < threshold) :
    0 < Fintype.card (LowIndexBox degree threshold × Fin powerBasis.dim) := by
  apply Fintype.card_pos_iff.mpr
  let zeroBox : MonomialBox degree := fun v ↦ ⟨0, Nat.succ_pos _⟩
  have hzero : weightedOrder degree (boxExponent degree zeroBox) < threshold := by
    have hbox : boxExponent degree zeroBox = 0 := by
      ext v
      simp [zeroBox]
    simpa [hbox] using hthreshold
  exact ⟨⟨zeroBox, hzero⟩, ⟨0, powerBasis.dim_pos⟩⟩

theorem rationalHasseConstraint_mulVec
    {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K] [Algebra ℚ K]
    (powerBasis : PowerBasis ℚ K) (degree : σ → ℕ) (threshold : ℝ)
    (coefficient : MonomialBox degree → ℤ)
    (row : LowIndexBox degree threshold × Fin powerBasis.dim) :
    (rationalHasseConstraint powerBasis degree threshold).mulVec
        (fun column ↦ (coefficient column : ℚ)) row =
      (powerBasis.basis.repr
        (hasseValue (fun _ ↦ powerBasis.gen)
          (boxExponent degree row.1.val)
          (map (algebraMap ℤ K) (polynomialOfVector degree coefficient)))) row.2 := by
  classical
  simp only [rationalHasseConstraint, Matrix.mulVec, dotProduct, polynomialOfVector,
    map_sum, map_monomial, hasseValue, shift, coeff_sum]
  change _ = Finsupp.lapply (R := ℚ) row.2 (∑ column, powerBasis.basis.repr
    (coeff (boxExponent degree row.1.val)
      (bind₁ (fun v ↦ X v + C powerBasis.gen)
        (monomial (boxExponent degree column)
          ((algebraMap ℤ K) (coefficient column))))))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro column _
  have hscalar : (algebraMap ℤ K) (coefficient column) =
      algebraMap ℚ K (coefficient column : ℚ) := by
    simp
  have hmonomial :
      monomial (boxExponent degree column) ((algebraMap ℤ K) (coefficient column)) =
        C (algebraMap ℚ K (coefficient column : ℚ)) *
          monomial (boxExponent degree column) 1 := by
    rw [C_mul_monomial, mul_one, hscalar]
  rw [hmonomial]
  change _ = (Finsupp.lapply (R := ℚ) row.2)
    (powerBasis.basis.repr
      (hasseValue (fun _ ↦ powerBasis.gen) (boxExponent degree row.1.val)
        (C (algebraMap ℚ K (coefficient column : ℚ)) *
          monomial (boxExponent degree column) 1)))
  rw [hasseValue_C_mul, ← Algebra.smul_def, map_smul, map_smul]
  simp only [smul_eq_mul]
  change (powerBasis.basis.repr
      (hasseValue (fun _ ↦ powerBasis.gen) (boxExponent degree row.1.val)
        (monomial (boxExponent degree column) 1))) row.2 * (coefficient column : ℚ) =
    (coefficient column : ℚ) * (powerBasis.basis.repr
      (hasseValue (fun _ ↦ powerBasis.gen) (boxExponent degree row.1.val)
        (monomial (boxExponent degree column) 1))) row.2
  ring

theorem rational_mulVec_eq_zero_of_integer_mulVec_eq_zero
    {row column : Type*} [Fintype row] [Fintype column]
    (matrix : Matrix row column ℚ) (vector : column → ℤ)
    (hkernel : matrix.num.mulVec vector = 0) :
    matrix.mulVec (fun currentColumn ↦ (vector currentColumn : ℚ)) = 0 := by
  funext currentRow
  have hrow := congrFun hkernel currentRow
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow ⊢
  have hcast : (∑ currentColumn, (matrix.num currentRow currentColumn : ℚ) *
      (vector currentColumn : ℚ)) = 0 := by
    exact_mod_cast hrow
  calc
    ∑ currentColumn, matrix currentRow currentColumn * (vector currentColumn : ℚ) =
        ∑ currentColumn, ((matrix.num currentRow currentColumn : ℚ) / matrix.den) *
          (vector currentColumn : ℚ) := by
            apply Finset.sum_congr rfl
            intro currentColumn _
            rw [matrix.num_div_den]
    _ = ∑ currentColumn, ((matrix.num currentRow currentColumn : ℚ) *
          (vector currentColumn : ℚ)) / matrix.den := by
            apply Finset.sum_congr rfl
            intro currentColumn _
            ring
    _ = (∑ currentColumn, (matrix.num currentRow currentColumn : ℚ) *
          (vector currentColumn : ℚ)) / matrix.den := by
            rw [Finset.sum_div]
    _ = 0 := by rw [hcast, zero_div]

theorem rationalHasseConstraint_mulVec_eq_zero_of_fixedInteger
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg) {n : ℕ}
    (degree : Fin n → ℕ) (threshold : ℝ)
    (coefficient : MonomialBox degree → ℤ)
    (hkernel : (fixedIntegerHasseConstraint x h_alg data degree threshold).mulVec
      coefficient = 0) :
    (rationalHasseConstraint (generatedFieldPowerBasis x h_alg) degree threshold).mulVec
      (fun column ↦ (coefficient column : ℚ)) = 0 := by
  funext row
  have hrow := congrFun hkernel row
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow ⊢
  have hcast :
      (∑ column,
        (fixedIntegerHasseConstraint x h_alg data degree threshold row column : ℚ) *
          (coefficient column : ℚ)) = 0 := by
    exact_mod_cast hrow
  calc
    ∑ column,
        rationalHasseConstraint (generatedFieldPowerBasis x h_alg)
            degree threshold row column * (coefficient column : ℚ) =
      ∑ column,
        ((fixedIntegerHasseConstraint x h_alg data degree threshold row column : ℚ) /
          (data.denominatorBase : ℚ) ^ totalDegree degree) *
            (coefficient column : ℚ) := by
              apply Finset.sum_congr rfl
              intro column _
              rw [fixedIntegerHasseConstraint_div_pow_eq]
    _ = (∑ column,
        (fixedIntegerHasseConstraint x h_alg data degree threshold row column : ℚ) *
          (coefficient column : ℚ)) /
            (data.denominatorBase : ℚ) ^ totalDegree degree := by
              rw [Finset.sum_div]
              apply Finset.sum_congr rfl
              intro column _
              ring
    _ = 0 := by rw [hcast, zero_div]

theorem fixedIntegerHasseConstraint_kernel_hasIndexAtLeast
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg) {n : ℕ}
    (degree : Fin n → ℕ) (threshold : ℝ)
    (coefficient : MonomialBox degree → ℤ)
    (hkernel : (fixedIntegerHasseConstraint x h_alg data degree threshold).mulVec
      coefficient = 0) :
    HasIndexAtLeast degree
      (fun _ ↦ (generatedFieldPowerBasis x h_alg).gen) threshold
      (map (algebraMap ℤ (GeneratedField x))
        (polynomialOfVector degree coefficient)) := by
  let castPolynomial := map (Int.castRingHom (GeneratedField x))
    (polynomialOfVector degree coefficient)
  have hcastPolynomial :
      map (algebraMap ℤ (GeneratedField x))
          (polynomialOfVector degree coefficient) = castPolynomial := by
    simp only [castPolynomial]
    rw [RingHom.ext_int (algebraMap ℤ (GeneratedField x))
      (Int.castRingHom (GeneratedField x))]
  rw [hcastPolynomial]
  let polynomial := map (Int.castRingHom (GeneratedField x))
    (polynomialOfVector degree coefficient)
  have hrational := rationalHasseConstraint_mulVec_eq_zero_of_fixedInteger
    x h_alg data degree threshold coefficient hkernel
  intro index hweight
  by_cases hbox : ∀ v, index v ≤ degree v
  · let boxIndex : MonomialBox degree :=
      fun v ↦ ⟨index v, Nat.lt_succ_iff.mpr (hbox v)⟩
    have hboxExponent : boxExponent degree boxIndex = index := by
      ext v
      simp [boxIndex]
    let lowIndex : LowIndexBox degree threshold :=
      ⟨boxIndex, by simpa [hboxExponent] using hweight⟩
    apply (generatedFieldPowerBasis x h_alg).basis.repr.injective
    ext coordinate
    have hrow := congrFun hrational (lowIndex, coordinate)
    rw [rationalHasseConstraint_mulVec] at hrow
    simpa [polynomial, lowIndex, hboxExponent] using hrow
  · push Not at hbox
    obtain ⟨v, hv⟩ := hbox
    unfold hasseValue
    apply notMem_support_iff.mp
    apply notMem_support_of_degreeOf_lt v
    exact (degreeOf_shift_le
      (fun _ ↦ (generatedFieldPowerBasis x h_alg).gen) polynomial v).trans_lt
      ((degreeOf_map_polynomialOfVector_le degree coefficient
        (algebraMap ℤ (GeneratedField x)) v).trans_lt hv)

theorem integerHasseConstraint_kernel_hasIndexAtLeast
    {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K] [Algebra ℚ K]
    (powerBasis : PowerBasis ℚ K) (degree : σ → ℕ) (threshold : ℝ)
    (coefficient : MonomialBox degree → ℤ)
    (hkernel : (integerHasseConstraint powerBasis degree threshold).mulVec coefficient = 0) :
    HasIndexAtLeast degree (fun _ ↦ powerBasis.gen) threshold
      (map (algebraMap ℤ K) (polynomialOfVector degree coefficient)) := by
  let polynomial := map (algebraMap ℤ K) (polynomialOfVector degree coefficient)
  have hrational := rational_mulVec_eq_zero_of_integer_mulVec_eq_zero
    (rationalHasseConstraint powerBasis degree threshold) coefficient hkernel
  intro index hweight
  by_cases hbox : ∀ v, index v ≤ degree v
  · let boxIndex : MonomialBox degree :=
      fun v ↦ ⟨index v, Nat.lt_succ_iff.mpr (hbox v)⟩
    have hboxExponent : boxExponent degree boxIndex = index := by
      ext v
      simp [boxIndex]
    let lowIndex : LowIndexBox degree threshold :=
      ⟨boxIndex, by simpa [hboxExponent] using hweight⟩
    apply powerBasis.basis.repr.injective
    ext coordinate
    have hrow := congrFun hrational (lowIndex, coordinate)
    rw [rationalHasseConstraint_mulVec] at hrow
    simpa [polynomial, lowIndex, hboxExponent] using hrow
  · push Not at hbox
    obtain ⟨v, hv⟩ := hbox
    unfold hasseValue
    apply notMem_support_iff.mp
    apply notMem_support_of_degreeOf_lt v
    exact (degreeOf_shift_le (fun _ ↦ powerBasis.gen) polynomial v).trans_lt
      ((degreeOf_map_polynomialOfVector_le degree coefficient (algebraMap ℤ K) v).trans_lt hv)

/-- Quantitative conversion of an underdetermined integer constraint matrix
into a nonzero multivariate integer polynomial supported in a degree box. -/
theorem exists_auxiliaryPolynomial_of_matrix
    {row σ : Type*} [Fintype row] [Fintype σ] [DecidableEq σ]
    (degree : σ → ℕ) (constraint : Matrix row (MonomialBox degree) ℤ)
    (fewer_constraints : Fintype.card row < Fintype.card (MonomialBox degree))
    (constraint_nonempty : 0 < Fintype.card row) :
    ∃ (coefficient : MonomialBox degree → ℤ)
      (polynomial : MvPolynomial σ ℤ),
      coefficient ≠ 0 ∧ constraint.mulVec coefficient = 0 ∧
      polynomial = polynomialOfVector degree coefficient ∧ polynomial ≠ 0 ∧
      ‖coefficient‖ ≤
        ((Fintype.card (MonomialBox degree) : ℝ) * max 1 ‖constraint‖) ^
          ((Fintype.card row : ℝ) /
            ((Fintype.card (MonomialBox degree) : ℝ) - Fintype.card row)) := by
  obtain ⟨coefficient, hcoefficient, hkernel, hnorm⟩ :=
    Int.Matrix.exists_ne_zero_int_vec_norm_le constraint
      fewer_constraints constraint_nonempty
  let polynomial := polynomialOfVector degree coefficient
  exact ⟨coefficient, polynomial, hcoefficient, hkernel, rfl,
    polynomialOfVector_ne_zero degree hcoefficient, hnorm⟩

theorem exists_highIndex_auxiliaryPolynomial
    {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K] [Algebra ℚ K]
    (powerBasis : PowerBasis ℚ K) (degree : σ → ℕ) (threshold : ℝ)
    (fewer_constraints :
      Fintype.card (LowIndexBox degree threshold × Fin powerBasis.dim) <
        Fintype.card (MonomialBox degree))
    (constraint_nonempty :
      0 < Fintype.card (LowIndexBox degree threshold × Fin powerBasis.dim)) :
    ∃ (coefficient : MonomialBox degree → ℤ)
      (polynomial : MvPolynomial σ ℤ),
      coefficient ≠ 0 ∧ polynomial = polynomialOfVector degree coefficient ∧
      polynomial ≠ 0 ∧
      HasIndexAtLeast degree (fun _ ↦ powerBasis.gen) threshold
        (map (algebraMap ℤ K) polynomial) ∧
      ‖coefficient‖ ≤
        ((Fintype.card (MonomialBox degree) : ℝ) *
          max 1 ‖integerHasseConstraint powerBasis degree threshold‖) ^
            ((Fintype.card
              (LowIndexBox degree threshold × Fin powerBasis.dim) : ℝ) /
              ((Fintype.card (MonomialBox degree) : ℝ) -
                Fintype.card
                  (LowIndexBox degree threshold × Fin powerBasis.dim))) := by
  obtain ⟨coefficient, polynomial, hcoefficient, hkernel, hpolynomial,
      hpolynomial_ne, hnorm⟩ :=
    exists_auxiliaryPolynomial_of_matrix degree
      (integerHasseConstraint powerBasis degree threshold)
      fewer_constraints constraint_nonempty
  refine ⟨coefficient, polynomial, hcoefficient, hpolynomial,
    hpolynomial_ne, ?_, hnorm⟩
  subst polynomial
  exact integerHasseConstraint_kernel_hasIndexAtLeast
    powerBasis degree threshold coefficient hkernel

/-- The parameter inequalities make the Hasse system underdetermined, so
Siegel's lemma directly supplies the high-index auxiliary polynomial. -/
theorem exists_parameterAuxiliaryPolynomial
    {degreeNat : ℕ} {epsilon : ℝ}
    (parameters : Parameters degreeNat epsilon) (hdegreeNat : 0 < degreeNat)
    {K : Type*} [Field K] [Algebra ℚ K] (powerBasis : PowerBasis ℚ K)
    (hdim : powerBasis.dim ≤ degreeNat)
    (degree : Fin parameters.arity → ℕ) (hdegree : ∀ v, 0 < degree v) :
    ∃ (coefficient : MonomialBox degree → ℤ)
      (polynomial : MvPolynomial (Fin parameters.arity) ℤ),
      coefficient ≠ 0 ∧ polynomial = polynomialOfVector degree coefficient ∧
      polynomial ≠ 0 ∧
      HasIndexAtLeast degree (fun _ ↦ powerBasis.gen)
        (Parameters.auxiliaryThreshold parameters)
        (map (algebraMap ℤ K) polynomial) ∧
      ‖coefficient‖ ≤
        ((Fintype.card (MonomialBox degree) : ℝ) *
          max 1 ‖integerHasseConstraint powerBasis degree
            (Parameters.auxiliaryThreshold parameters)‖) ^
          ((Fintype.card (LowIndexBox degree
            (Parameters.auxiliaryThreshold parameters) × Fin powerBasis.dim) : ℝ) /
            ((Fintype.card (MonomialBox degree) : ℝ) -
              Fintype.card (LowIndexBox degree
                (Parameters.auxiliaryThreshold parameters) × Fin powerBasis.dim))) := by
  apply exists_highIndex_auxiliaryPolynomial powerBasis degree
    (Parameters.auxiliaryThreshold parameters)
  · exact lowIndexConstraint_card_lt parameters hdegreeNat powerBasis hdim degree hdegree
  · exact lowIndexConstraint_card_pos powerBasis degree
      (Parameters.auxiliaryThreshold_pos parameters)

/-- The parameter-level Siegel construction with an explicit entry-sum height
in place of the opaque matrix sup norm. -/
theorem exists_parameterAuxiliaryPolynomial_entryBound
    {degreeNat : ℕ} {epsilon : ℝ}
    (parameters : Parameters degreeNat epsilon) (hdegreeNat : 0 < degreeNat)
    {K : Type*} [Field K] [Algebra ℚ K] (powerBasis : PowerBasis ℚ K)
    (hdim : powerBasis.dim ≤ degreeNat)
    (degree : Fin parameters.arity → ℕ) (hdegree : ∀ v, 0 < degree v) :
    ∃ (coefficient : MonomialBox degree → ℤ)
      (polynomial : MvPolynomial (Fin parameters.arity) ℤ),
      coefficient ≠ 0 ∧ polynomial = polynomialOfVector degree coefficient ∧
      polynomial ≠ 0 ∧
      HasIndexAtLeast degree (fun _ ↦ powerBasis.gen)
        (Parameters.auxiliaryThreshold parameters)
        (map (algebraMap ℤ K) polynomial) ∧
      ‖coefficient‖ ≤
        ((Fintype.card (MonomialBox degree) : ℝ) *
          max 1 (matrixEntrySum (integerHasseConstraint powerBasis degree
            (Parameters.auxiliaryThreshold parameters)))) ^
          ((Fintype.card (LowIndexBox degree
            (Parameters.auxiliaryThreshold parameters) × Fin powerBasis.dim) : ℝ) /
            ((Fintype.card (MonomialBox degree) : ℝ) -
              Fintype.card (LowIndexBox degree
                (Parameters.auxiliaryThreshold parameters) × Fin powerBasis.dim))) := by
  obtain ⟨coefficient, polynomial, hcoefficient, hpolynomial,
      hpolynomial_ne, hindex, hnorm⟩ :=
    exists_parameterAuxiliaryPolynomial parameters hdegreeNat powerBasis hdim degree hdegree
  refine ⟨coefficient, polynomial, hcoefficient, hpolynomial,
    hpolynomial_ne, hindex, hnorm.trans ?_⟩
  let rowCard : ℕ := Fintype.card (LowIndexBox degree
    (Parameters.auxiliaryThreshold parameters) × Fin powerBasis.dim)
  let columnCard : ℕ := Fintype.card (MonomialBox degree)
  let constraint := integerHasseConstraint powerBasis degree
    (Parameters.auxiliaryThreshold parameters)
  have hfewer : rowCard < columnCard :=
    lowIndexConstraint_card_lt parameters hdegreeNat powerBasis hdim degree hdegree
  have hdenominator : 0 ≤ (columnCard : ℝ) - rowCard := by
    exact sub_nonneg.mpr (by exact_mod_cast hfewer.le)
  have hexponent : 0 ≤ (rowCard : ℝ) / ((columnCard : ℝ) - rowCard) :=
    div_nonneg (Nat.cast_nonneg _) hdenominator
  have hbase :
      (columnCard : ℝ) * max 1 ‖constraint‖ ≤
        (columnCard : ℝ) * max 1 (matrixEntrySum constraint) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact max_le_max_left 1 (matrix_norm_le_entrySum constraint)
  exact Real.rpow_le_rpow
    (mul_nonneg (Nat.cast_nonneg _) (le_max_of_le_left zero_le_one))
    hbase hexponent

/-- A high-index auxiliary polynomial whose coefficient budget refers only to
the fixed algebraic coordinate constants and finite box cardinalities. -/
theorem exists_controlledAuxiliaryPolynomial
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (data : UniformAlgebraicData x h_alg)
    {epsilon : ℝ} (parameters : Parameters data.polynomial.natDegree epsilon)
    (degree : Fin parameters.arity → ℕ) (hdegree : ∀ v, 0 < degree v) :
    ∃ (coefficient : MonomialBox degree → ℤ)
      (polynomial : MvPolynomial (Fin parameters.arity) ℤ),
      coefficient ≠ 0 ∧ polynomial = polynomialOfVector degree coefficient ∧
      polynomial ≠ 0 ∧
      HasIndexAtLeast degree
        (fun _ ↦ (generatedFieldPowerBasis x h_alg).gen)
        (Parameters.auxiliaryThreshold parameters)
        (map (algebraMap ℤ (GeneratedField x)) polynomial) ∧
      ‖coefficient‖ ≤
        ((Fintype.card (MonomialBox degree) : ℝ) *
          max 1 (fixedHasseMatrixBound x h_alg data degree
            (Parameters.auxiliaryThreshold parameters))) ^
          ((Fintype.card (LowIndexBox degree
            (Parameters.auxiliaryThreshold parameters) ×
              Fin (generatedFieldPowerBasis x h_alg).dim) : ℝ) /
            ((Fintype.card (MonomialBox degree) : ℝ) -
              Fintype.card (LowIndexBox degree
                (Parameters.auxiliaryThreshold parameters) ×
                  Fin (generatedFieldPowerBasis x h_alg).dim))) := by
  have hdegreeNat : 0 < data.polynomial.natDegree :=
    Nat.zero_lt_of_lt (lt_of_lt_of_le Nat.zero_lt_two data.degree_two)
  let constraint := fixedIntegerHasseConstraint x h_alg data degree
    (Parameters.auxiliaryThreshold parameters)
  obtain ⟨coefficient, polynomial, hcoefficient, hkernel,
      hpolynomial, hpolynomial_ne, hnorm⟩ :=
    exists_auxiliaryPolynomial_of_matrix degree constraint
      (lowIndexConstraint_card_lt parameters hdegreeNat
        (generatedFieldPowerBasis x h_alg) data.dimension_le_degree degree hdegree)
      (lowIndexConstraint_card_pos (generatedFieldPowerBasis x h_alg) degree
        (Parameters.auxiliaryThreshold_pos parameters))
  have hindex := fixedIntegerHasseConstraint_kernel_hasIndexAtLeast
    x h_alg data degree (Parameters.auxiliaryThreshold parameters)
      coefficient hkernel
  refine ⟨coefficient, polynomial, hcoefficient, hpolynomial, hpolynomial_ne, ?_,
    hnorm.trans ?_⟩
  · rw [hpolynomial]
    exact hindex
  let rowCard : ℕ := Fintype.card (LowIndexBox degree
    (Parameters.auxiliaryThreshold parameters) ×
      Fin (generatedFieldPowerBasis x h_alg).dim)
  let columnCard : ℕ := Fintype.card (MonomialBox degree)
  have hfewer : rowCard < columnCard :=
    lowIndexConstraint_card_lt parameters hdegreeNat
      (generatedFieldPowerBasis x h_alg) data.dimension_le_degree degree hdegree
  have hdenominator : 0 ≤ (columnCard : ℝ) - rowCard := by
    exact sub_nonneg.mpr (by exact_mod_cast hfewer.le)
  have hexponent : 0 ≤ (rowCard : ℝ) / ((columnCard : ℝ) - rowCard) :=
    div_nonneg (Nat.cast_nonneg _) hdenominator
  have hmatrix : ‖constraint‖ ≤
      fixedHasseMatrixBound x h_alg data degree
        (Parameters.auxiliaryThreshold parameters) :=
    (matrix_norm_le_entrySum constraint).trans
      (fixedIntegerHasseConstraint_entrySum_le x h_alg data degree
        (Parameters.auxiliaryThreshold parameters))
  have hbase :
      (columnCard : ℝ) * max 1 ‖constraint‖ ≤
        (columnCard : ℝ) * max 1
          (fixedHasseMatrixBound x h_alg data degree
            (Parameters.auxiliaryThreshold parameters)) := by
    exact mul_le_mul_of_nonneg_left (max_le_max_left 1 hmatrix) (Nat.cast_nonneg _)
  exact Real.rpow_le_rpow
    (mul_nonneg (Nat.cast_nonneg _) (le_max_of_le_left zero_le_one))
    hbase hexponent

theorem exists_balancedControlledAuxiliaryPolynomial
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (algebraicData : UniformAlgebraicData x h_alg)
    {epsilon : ℝ}
    (parameters : Parameters algebraicData.polynomial.natDegree epsilon)
    {initialBound : ℕ}
    (tupleData : BalancedTupleData x parameters initialBound) :
    ∃ (coefficient : MonomialBox tupleData.individualDegree → ℤ)
      (polynomial : MvPolynomial (Fin parameters.arity) ℤ),
      coefficient ≠ 0 ∧
      polynomial = polynomialOfVector tupleData.individualDegree coefficient ∧
      polynomial ≠ 0 ∧
      HasIndexAtLeast tupleData.individualDegree
        (fun _ ↦ (generatedFieldPowerBasis x h_alg).gen)
        (Parameters.auxiliaryThreshold parameters)
        (map (algebraMap ℤ (GeneratedField x)) polynomial) ∧
      ‖coefficient‖ ≤
        ((Fintype.card (MonomialBox tupleData.individualDegree) : ℝ) *
          max 1 (fixedHasseMatrixBound x h_alg algebraicData
            tupleData.individualDegree
              (Parameters.auxiliaryThreshold parameters))) ^
          ((Fintype.card (LowIndexBox tupleData.individualDegree
            (Parameters.auxiliaryThreshold parameters) ×
              Fin (generatedFieldPowerBasis x h_alg).dim) : ℝ) /
            ((Fintype.card (MonomialBox tupleData.individualDegree) : ℝ) -
              Fintype.card (LowIndexBox tupleData.individualDegree
                (Parameters.auxiliaryThreshold parameters) ×
                  Fin (generatedFieldPowerBasis x h_alg).dim))) := by
  exact exists_controlledAuxiliaryPolynomial x h_alg algebraicData parameters
    tupleData.individualDegree tupleData.individualDegree_pos

theorem exists_balancedControlledAuxiliaryPolynomial_linearBound
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (algebraicData : UniformAlgebraicData x h_alg)
    {epsilon : ℝ}
    (parameters : Parameters algebraicData.polynomial.natDegree epsilon)
    {initialBound : ℕ}
    (tupleData : BalancedTupleData x parameters initialBound) :
    ∃ (coefficient : MonomialBox tupleData.individualDegree → ℤ)
      (polynomial : MvPolynomial (Fin parameters.arity) ℤ),
      coefficient ≠ 0 ∧
      polynomial = polynomialOfVector tupleData.individualDegree coefficient ∧
      polynomial ≠ 0 ∧
      HasIndexAtLeast tupleData.individualDegree
        (fun _ ↦ (generatedFieldPowerBasis x h_alg).gen)
        (Parameters.auxiliaryThreshold parameters)
        (map (algebraMap ℤ (GeneratedField x)) polynomial) ∧
      ‖coefficient‖ ≤ controlledCoefficientBudget x h_alg algebraicData
        tupleData.individualDegree (Parameters.auxiliaryThreshold parameters) := by
  obtain ⟨coefficient, polynomial, hcoefficient, hpolynomial,
      hpolynomial_ne, hindex, hnorm⟩ :=
    exists_balancedControlledAuxiliaryPolynomial
      x h_alg algebraicData parameters tupleData
  refine ⟨coefficient, polynomial, hcoefficient, hpolynomial,
    hpolynomial_ne, hindex, hnorm.trans ?_⟩
  let columnCard := Fintype.card (MonomialBox tupleData.individualDegree)
  let rowCard := Fintype.card (LowIndexBox tupleData.individualDegree
    (Parameters.auxiliaryThreshold parameters) ×
      Fin (generatedFieldPowerBasis x h_alg).dim)
  let base := controlledCoefficientBudget x h_alg algebraicData
    tupleData.individualDegree (Parameters.auxiliaryThreshold parameters)
  have hcolumn : (1 : ℝ) ≤ columnCard := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hbase : 1 ≤ base := by
    unfold base controlledCoefficientBudget
    nlinarith [le_max_left (1 : ℝ)
      (fixedHasseMatrixBound x h_alg algebraicData tupleData.individualDegree
        (Parameters.auxiliaryThreshold parameters))]
  have hexponent : (rowCard : ℝ) / ((columnCard : ℝ) - rowCard) ≤ 1 :=
    lowIndexConstraint_siegelExponent_le_one parameters
      (Nat.zero_lt_of_lt (lt_of_lt_of_le Nat.zero_lt_two algebraicData.degree_two))
      (generatedFieldPowerBasis x h_alg) algebraicData.dimension_le_degree
      tupleData.individualDegree tupleData.individualDegree_pos
  exact Real.rpow_le_self_of_one_le hbase hexponent

/-- The specialized auxiliary polynomial attached to balanced exceptional
approximation data in the canonical field `ℚ(x)`. -/
theorem exists_balancedAuxiliaryPolynomial
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (minimalPolynomial : Polynomial ℤ) (hminimal_ne : minimalPolynomial ≠ 0)
    (hminimal_root : Polynomial.aeval x minimalPolynomial = 0)
    (hminimal_degree : 2 ≤ minimalPolynomial.natDegree)
    {epsilon : ℝ} (parameters : Parameters minimalPolynomial.natDegree epsilon)
    {initialBound : ℕ}
    (data : BalancedTupleData x parameters initialBound) :
    ∃ (coefficient : MonomialBox data.individualDegree → ℤ)
      (polynomial : MvPolynomial (Fin parameters.arity) ℤ),
      coefficient ≠ 0 ∧
      polynomial = polynomialOfVector data.individualDegree coefficient ∧
      polynomial ≠ 0 ∧
      HasIndexAtLeast data.individualDegree
        (fun _ ↦ (generatedFieldPowerBasis x h_alg).gen)
        (Parameters.auxiliaryThreshold parameters)
        (map (algebraMap ℤ (GeneratedField x)) polynomial) ∧
      ‖coefficient‖ ≤
        ((Fintype.card (MonomialBox data.individualDegree) : ℝ) *
          max 1 (matrixEntrySum (integerHasseConstraint
            (generatedFieldPowerBasis x h_alg) data.individualDegree
            (Parameters.auxiliaryThreshold parameters)))) ^
          ((Fintype.card (LowIndexBox data.individualDegree
            (Parameters.auxiliaryThreshold parameters) ×
              Fin (generatedFieldPowerBasis x h_alg).dim) : ℝ) /
            ((Fintype.card (MonomialBox data.individualDegree) : ℝ) -
              Fintype.card (LowIndexBox data.individualDegree
                (Parameters.auxiliaryThreshold parameters) ×
                  Fin (generatedFieldPowerBasis x h_alg).dim))) := by
  apply exists_parameterAuxiliaryPolynomial_entryBound parameters
  · omega
  · exact generatedFieldPowerBasis_dim_le_natDegree
      x h_alg minimalPolynomial hminimal_ne hminimal_root
  · exact data.individualDegree_pos

end Submission.Roth
