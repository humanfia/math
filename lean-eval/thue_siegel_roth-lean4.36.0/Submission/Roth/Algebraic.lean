import ChallengeDeps
import Mathlib.LinearAlgebra.Matrix.Integer
import Submission.Roth.Parameters

namespace Submission.Roth

abbrev GeneratedField (x : ℝ) :=
  ↥(IntermediateField.adjoin ℚ ({x} : Set ℝ))

private theorem exists_common_abs_bound
    {ι : Type*} [Fintype ι] (value : ι → ℝ) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ i, |value i| ≤ bound := by
  classical
  let bound := 1 + ∑ i, |value i|
  refine ⟨bound, ?_, ?_⟩
  · have hsum : 0 ≤ ∑ i, |value i| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    simp only [bound]
    linarith
  · intro i
    have hsingle : |value i| ≤ ∑ j, |value j| := by
      apply Finset.single_le_sum (f := fun j ↦ |value j|)
      · intro j _
        exact abs_nonneg (value j)
      · exact Finset.mem_univ i
    simp only [bound]
    linarith

theorem isAlgebraic_rat_of_isAlgebraic_int
    {x : ℝ} (h_alg : IsAlgebraic ℤ x) : IsAlgebraic ℚ x :=
  h_alg.extendScalars Int.cast_injective

noncomputable def generatedFieldPowerBasis
    (x : ℝ) (h_alg : IsAlgebraic ℤ x) : PowerBasis ℚ (GeneratedField x) :=
  IntermediateField.adjoin.powerBasis
    (isAlgebraic_rat_of_isAlgebraic_int h_alg).isIntegral

@[simp]
theorem generatedFieldPowerBasis_gen
    (x : ℝ) (h_alg : IsAlgebraic ℤ x) :
    ((generatedFieldPowerBasis x h_alg).gen : ℝ) = x := by
  rw [generatedFieldPowerBasis, IntermediateField.adjoin.powerBasis_gen]
  rfl

theorem generatedFieldPowerBasis_dim_le_natDegree
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (polynomial : Polynomial ℤ) (hpolynomial : polynomial ≠ 0)
    (hroot : Polynomial.aeval x polynomial = 0) :
    (generatedFieldPowerBasis x h_alg).dim ≤ polynomial.natDegree := by
  let rationalPolynomial : Polynomial ℚ :=
    polynomial.map (algebraMap ℤ ℚ)
  have hrational_ne : rationalPolynomial ≠ 0 := by
    exact (Polynomial.map_eq_zero_iff Int.cast_injective).not.mpr hpolynomial
  have hrational_root : Polynomial.aeval x rationalPolynomial = 0 := by
    change Polynomial.aeval x (polynomial.map (algebraMap ℤ ℚ)) = 0
    exact (Polynomial.aeval_map_algebraMap ℚ x polynomial).trans hroot
  have hdvd : minpoly ℚ x ∣ rationalPolynomial :=
    minpoly.dvd ℚ x hrational_root
  have hdegree : (minpoly ℚ x).natDegree ≤ rationalPolynomial.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hrational_ne
  have hmapdegree : rationalPolynomial.natDegree = polynomial.natDegree := by
    exact Polynomial.natDegree_map_eq_of_injective
      (f := algebraMap ℤ ℚ) Int.cast_injective polynomial
  rw [hmapdegree] at hdegree
  simpa [generatedFieldPowerBasis, IntermediateField.adjoin.powerBasis] using hdegree

noncomputable def generatedFieldMultiplicationMatrix
    (x : ℝ) (h_alg : IsAlgebraic ℤ x) :
    Matrix (Fin (generatedFieldPowerBasis x h_alg).dim)
      (Fin (generatedFieldPowerBasis x h_alg).dim) ℚ :=
  Algebra.leftMulMatrix (generatedFieldPowerBasis x h_alg).basis
    (generatedFieldPowerBasis x h_alg).gen

noncomputable def generatedFieldDenominatorBase
    (x : ℝ) (h_alg : IsAlgebraic ℤ x) : ℕ :=
  (generatedFieldMultiplicationMatrix x h_alg).den

noncomputable def generatedFieldNumeratorMatrix
    (x : ℝ) (h_alg : IsAlgebraic ℤ x) :
    Matrix (Fin (generatedFieldPowerBasis x h_alg).dim)
      (Fin (generatedFieldPowerBasis x h_alg).dim) ℤ :=
  (generatedFieldMultiplicationMatrix x h_alg).num

def integerMatrixEntrySum {n : Type*} [Fintype n]
    (matrix : Matrix n n ℤ) : ℝ :=
  ∑ i, ∑ j, |(matrix i j : ℝ)|

theorem abs_entry_le_integerMatrixEntrySum
    {n : Type*} [Fintype n] (matrix : Matrix n n ℤ) (i j : n) :
    |(matrix i j : ℝ)| ≤ integerMatrixEntrySum matrix := by
  apply le_trans
    (Finset.single_le_sum (fun k _ ↦ abs_nonneg (matrix i k : ℝ))
      (Finset.mem_univ j))
  unfold integerMatrixEntrySum
  exact Finset.single_le_sum
    (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (matrix k j : ℝ))
    (Finset.mem_univ i)

theorem rowSum_le_integerMatrixEntrySum
    {n : Type*} [Fintype n] (matrix : Matrix n n ℤ) (i : n) :
    (∑ j, |(matrix i j : ℝ)|) ≤ integerMatrixEntrySum matrix := by
  unfold integerMatrixEntrySum
  exact Finset.single_le_sum
    (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (matrix k j : ℝ))
    (Finset.mem_univ i)

noncomputable def generatedFieldCoordinateBase
    (x : ℝ) (h_alg : IsAlgebraic ℤ x) : ℝ :=
  max 1 (integerMatrixEntrySum (generatedFieldNumeratorMatrix x h_alg))

theorem generatedFieldDenominatorBase_pos
    (x : ℝ) (h_alg : IsAlgebraic ℤ x) :
    0 < generatedFieldDenominatorBase x h_alg :=
  Nat.pos_of_ne_zero (generatedFieldMultiplicationMatrix x h_alg).den_ne_zero

theorem generatedFieldMultiplicationMatrix_entry
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (i j : Fin (generatedFieldPowerBasis x h_alg).dim) :
    (generatedFieldNumeratorMatrix x h_alg i j : ℚ) /
        generatedFieldDenominatorBase x h_alg =
      generatedFieldMultiplicationMatrix x h_alg i j := by
  exact (generatedFieldMultiplicationMatrix x h_alg).num_div_den i j

theorem generatedFieldCoordinateBase_one_le
    (x : ℝ) (h_alg : IsAlgebraic ℤ x) :
    1 ≤ generatedFieldCoordinateBase x h_alg :=
  le_max_left _ _

theorem generatedFieldNumeratorMatrix_entry_abs_le
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (i j : Fin (generatedFieldPowerBasis x h_alg).dim) :
    |(generatedFieldNumeratorMatrix x h_alg i j : ℝ)| ≤
      generatedFieldCoordinateBase x h_alg := by
  exact (abs_entry_le_integerMatrixEntrySum
    (generatedFieldNumeratorMatrix x h_alg) i j).trans (le_max_right 1 _)

def powerBasisInitialVector {K : Type*} [Field K] [Algebra ℚ K]
    (powerBasis : PowerBasis ℚ K) : Fin powerBasis.dim → ℤ :=
  fun i ↦ if i.val = 0 then 1 else 0

noncomputable def generatedFieldIntegerCoordinate
    (x : ℝ) (h_alg : IsAlgebraic ℤ x) :
    ℕ → Fin (generatedFieldPowerBasis x h_alg).dim → ℤ
  | 0 => powerBasisInitialVector (generatedFieldPowerBasis x h_alg)
  | n + 1 => (generatedFieldNumeratorMatrix x h_alg).mulVec
      (generatedFieldIntegerCoordinate x h_alg n)

@[simp]
theorem generatedFieldIntegerCoordinate_zero
    (x : ℝ) (h_alg : IsAlgebraic ℤ x) :
    generatedFieldIntegerCoordinate x h_alg 0 =
      powerBasisInitialVector (generatedFieldPowerBasis x h_alg) := rfl

@[simp]
theorem generatedFieldIntegerCoordinate_succ
    (x : ℝ) (h_alg : IsAlgebraic ℤ x) (n : ℕ) :
    generatedFieldIntegerCoordinate x h_alg (n + 1) =
      (generatedFieldNumeratorMatrix x h_alg).mulVec
        (generatedFieldIntegerCoordinate x h_alg n) := rfl

theorem powerBasisInitialVector_cast_eq_repr_one
    {K : Type*} [Field K] [Algebra ℚ K]
    (powerBasis : PowerBasis ℚ K) :
    (fun i ↦ (powerBasisInitialVector powerBasis i : ℚ)) =
      powerBasis.basis.repr 1 := by
  funext i
  have hbasis : powerBasis.basis ⟨0, powerBasis.dim_pos⟩ = 1 := by
    rw [powerBasis.basis_eq_pow]
    simp
  rw [← hbasis, powerBasis.basis.repr_self_apply]
  by_cases hi : i = ⟨0, powerBasis.dim_pos⟩
  · subst i
    simp [powerBasisInitialVector]
  · have hval : i.val ≠ 0 := fun hzero ↦ hi (Fin.ext hzero)
    have hi' : ¬(⟨0, powerBasis.dim_pos⟩ : Fin powerBasis.dim) = i :=
      fun hequal ↦ hi hequal.symm
    simp [powerBasisInitialVector, hval, hi']

theorem generatedFieldIntegerCoordinate_div_pow_eq
    (x : ℝ) (h_alg : IsAlgebraic ℤ x) (n : ℕ)
    (i : Fin (generatedFieldPowerBasis x h_alg).dim) :
    (generatedFieldIntegerCoordinate x h_alg n i : ℚ) /
        (generatedFieldDenominatorBase x h_alg : ℚ) ^ n =
      ((generatedFieldPowerBasis x h_alg).basis.repr
        ((generatedFieldPowerBasis x h_alg).gen ^ n)) i := by
  induction n generalizing i with
  | zero =>
      rw [generatedFieldIntegerCoordinate_zero, pow_zero, div_one, pow_zero]
      exact congrFun
        (powerBasisInitialVector_cast_eq_repr_one
          (generatedFieldPowerBasis x h_alg)) i
  | succ n inductionHypothesis =>
      rw [generatedFieldIntegerCoordinate_succ, Matrix.mulVec, dotProduct]
      push_cast
      rw [pow_succ]
      have hdenominator : (generatedFieldDenominatorBase x h_alg : ℚ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (generatedFieldDenominatorBase_pos x h_alg))
      calc
        (∑ j, (generatedFieldNumeratorMatrix x h_alg i j : ℚ) *
              generatedFieldIntegerCoordinate x h_alg n j) /
            ((generatedFieldDenominatorBase x h_alg : ℚ) ^ n *
              generatedFieldDenominatorBase x h_alg) =
          ∑ j,
            ((generatedFieldNumeratorMatrix x h_alg i j : ℚ) /
              generatedFieldDenominatorBase x h_alg) *
            ((generatedFieldIntegerCoordinate x h_alg n j : ℚ) /
              (generatedFieldDenominatorBase x h_alg : ℚ) ^ n) := by
                rw [Finset.sum_div]
                apply Finset.sum_congr rfl
                intro j _
                field_simp
        _ = ∑ j, generatedFieldMultiplicationMatrix x h_alg i j *
            (((generatedFieldPowerBasis x h_alg).basis.repr
              ((generatedFieldPowerBasis x h_alg).gen ^ n)) j) := by
              apply Finset.sum_congr rfl
              intro j _
              rw [generatedFieldMultiplicationMatrix_entry,
                inductionHypothesis j]
        _ = ((generatedFieldPowerBasis x h_alg).basis.repr
            ((generatedFieldPowerBasis x h_alg).gen *
              (generatedFieldPowerBasis x h_alg).gen ^ n)) i := by
              exact congrFun (Algebra.leftMulMatrix_mulVec_repr
                (generatedFieldPowerBasis x h_alg).basis
                (generatedFieldPowerBasis x h_alg).gen
                ((generatedFieldPowerBasis x h_alg).gen ^ n)) i
        _ = ((generatedFieldPowerBasis x h_alg).basis.repr
            ((generatedFieldPowerBasis x h_alg).gen ^ (n + 1))) i := by
              rw [pow_succ']

theorem generatedFieldIntegerCoordinate_abs_le
    (x : ℝ) (h_alg : IsAlgebraic ℤ x) (n : ℕ)
    (i : Fin (generatedFieldPowerBasis x h_alg).dim) :
    |(generatedFieldIntegerCoordinate x h_alg n i : ℝ)| ≤
      generatedFieldCoordinateBase x h_alg ^ n := by
  induction n generalizing i with
  | zero =>
      rw [generatedFieldIntegerCoordinate_zero, pow_zero]
      by_cases hi : i.val = 0 <;> simp [powerBasisInitialVector, hi]
  | succ n inductionHypothesis =>
      rw [generatedFieldIntegerCoordinate_succ, Matrix.mulVec, dotProduct]
      push_cast
      calc
        |∑ j, (generatedFieldNumeratorMatrix x h_alg i j : ℝ) *
            generatedFieldIntegerCoordinate x h_alg n j| ≤
            ∑ j, |(generatedFieldNumeratorMatrix x h_alg i j : ℝ) *
              generatedFieldIntegerCoordinate x h_alg n j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |(generatedFieldNumeratorMatrix x h_alg i j : ℝ)| *
            |(generatedFieldIntegerCoordinate x h_alg n j : ℝ)| := by
              apply Finset.sum_congr rfl
              intro j _
              rw [abs_mul]
        _ ≤ ∑ j, |(generatedFieldNumeratorMatrix x h_alg i j : ℝ)| *
            generatedFieldCoordinateBase x h_alg ^ n := by
              apply Finset.sum_le_sum
              intro j _
              exact mul_le_mul_of_nonneg_left (inductionHypothesis j) (abs_nonneg _)
        _ = (∑ j, |(generatedFieldNumeratorMatrix x h_alg i j : ℝ)|) *
            generatedFieldCoordinateBase x h_alg ^ n := by
              rw [Finset.sum_mul]
        _ ≤ generatedFieldCoordinateBase x h_alg *
            generatedFieldCoordinateBase x h_alg ^ n := by
              apply mul_le_mul_of_nonneg_right
              · exact (rowSum_le_integerMatrixEntrySum
                  (generatedFieldNumeratorMatrix x h_alg) i).trans
                    (le_max_right 1 _)
              · exact pow_nonneg
                  (zero_le_one.trans (generatedFieldCoordinateBase_one_le x h_alg)) _
        _ = generatedFieldCoordinateBase x h_alg ^ (n + 1) := by
              rw [pow_succ']

theorem generatedFieldPowerCoordinate_abs_le
    (x : ℝ) (h_alg : IsAlgebraic ℤ x) (n : ℕ)
    (i : Fin (generatedFieldPowerBasis x h_alg).dim) :
    |(((generatedFieldPowerBasis x h_alg).basis.repr
        ((generatedFieldPowerBasis x h_alg).gen ^ n)) i : ℝ)| ≤
      generatedFieldCoordinateBase x h_alg ^ n := by
  have hcoordinate := generatedFieldIntegerCoordinate_div_pow_eq x h_alg n i
  have hcoordinate_real := congrArg (fun rational : ℚ ↦ (rational : ℝ)) hcoordinate
  have hdenominator_one : (1 : ℝ) ≤ generatedFieldDenominatorBase x h_alg := by
    exact_mod_cast generatedFieldDenominatorBase_pos x h_alg
  have hdenominator_pow_one : (1 : ℝ) ≤
      (generatedFieldDenominatorBase x h_alg : ℝ) ^ n :=
    one_le_pow₀ hdenominator_one
  have hdenominator_abs :
      |(generatedFieldDenominatorBase x h_alg : ℝ) ^ n| =
        (generatedFieldDenominatorBase x h_alg : ℝ) ^ n :=
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_natCast] at hcoordinate_real
  rw [← hcoordinate_real, abs_div, hdenominator_abs]
  exact (div_le_self (abs_nonneg _) hdenominator_pow_one).trans
    (generatedFieldIntegerCoordinate_abs_le x h_alg n i)

/-- Fixed algebraic data whose coordinate constants are independent of every
later separated tuple and degree box. -/
structure UniformAlgebraicData (x : ℝ) (h_alg : IsAlgebraic ℤ x) where
  polynomial : Polynomial ℤ
  polynomial_ne : polynomial ≠ 0
  polynomial_root : Polynomial.aeval x polynomial = 0
  degree_two : 2 ≤ polynomial.natDegree
  dimension_le_degree :
    (generatedFieldPowerBasis x h_alg).dim ≤ polynomial.natDegree
  denominatorBase : ℕ
  denominatorBase_eq : denominatorBase = generatedFieldDenominatorBase x h_alg
  denominatorBase_pos : 0 < denominatorBase
  coordinateBase : ℝ
  coordinateBase_eq : coordinateBase = generatedFieldCoordinateBase x h_alg
  coordinateBase_one_le : 1 ≤ coordinateBase
  integerCoordinate :
    ℕ → Fin (generatedFieldPowerBasis x h_alg).dim → ℤ
  integerCoordinate_eq : integerCoordinate = generatedFieldIntegerCoordinate x h_alg
  coordinate_eq : ∀ n i,
    (integerCoordinate n i : ℚ) / (denominatorBase : ℚ) ^ n =
      ((generatedFieldPowerBasis x h_alg).basis.repr
        ((generatedFieldPowerBasis x h_alg).gen ^ n)) i
  coordinate_abs_le : ∀ n i,
    |(integerCoordinate n i : ℝ)| ≤ coordinateBase ^ n

noncomputable def uniformAlgebraicDataOfPolynomial
    (x : ℝ) (h_alg : IsAlgebraic ℤ x)
    (polynomial : Polynomial ℤ) (hpolynomial_ne : polynomial ≠ 0)
    (hpolynomial_root : Polynomial.aeval x polynomial = 0)
    (hdegree : 2 ≤ polynomial.natDegree) :
    UniformAlgebraicData x h_alg := by
  refine {
    polynomial := polynomial
    polynomial_ne := hpolynomial_ne
    polynomial_root := hpolynomial_root
    degree_two := hdegree
    dimension_le_degree := generatedFieldPowerBasis_dim_le_natDegree
      x h_alg polynomial hpolynomial_ne hpolynomial_root
    denominatorBase := generatedFieldDenominatorBase x h_alg
    denominatorBase_eq := rfl
    denominatorBase_pos := generatedFieldDenominatorBase_pos x h_alg
    coordinateBase := generatedFieldCoordinateBase x h_alg
    coordinateBase_eq := rfl
    coordinateBase_one_le := generatedFieldCoordinateBase_one_le x h_alg
    integerCoordinate := generatedFieldIntegerCoordinate x h_alg
    integerCoordinate_eq := rfl
    coordinate_eq := generatedFieldIntegerCoordinate_div_pow_eq x h_alg
    coordinate_abs_le := generatedFieldIntegerCoordinate_abs_le x h_alg }

noncomputable def uniformAlgebraicData
    (x : ℝ) (h_irr : Irrational x) (h_alg : IsAlgebraic ℤ x) :
    UniformAlgebraicData x h_alg := by
  let polynomial : Polynomial ℤ := Classical.choose h_alg
  have hpolynomial_spec := Classical.choose_spec h_alg
  have hpolynomial_ne : polynomial ≠ 0 := hpolynomial_spec.1
  have hpolynomial_root : Polynomial.aeval x polynomial = 0 := hpolynomial_spec.2
  have hdegree : 2 ≤ polynomial.natDegree :=
    one_lt_natDegree_of_irrational_root
      x polynomial h_irr hpolynomial_ne hpolynomial_root
  exact uniformAlgebraicDataOfPolynomial x h_alg polynomial
    hpolynomial_ne hpolynomial_root hdegree

/-- A finite power basis for `ℚ(x)`, together with uniform bounds on all
coordinates and real powers needed up to a prescribed exponent. -/
theorem exists_powerBasis_coordinate_bounds
    (x : ℝ) (h_alg : IsAlgebraic ℤ x) (maxPower : ℕ) :
    ∃ powerBasis : PowerBasis ℚ (GeneratedField x),
      ∃ coordinateBound realPowerBound : ℝ,
      0 < coordinateBound ∧ 0 < realPowerBound ∧
      (∀ (n : Fin (maxPower + 1)) (i : Fin powerBasis.dim),
        |((powerBasis.basis.repr (powerBasis.gen ^ n.val)) i : ℝ)| ≤
          coordinateBound) ∧
      (∀ n : Fin (maxPower + 1), |x ^ n.val| ≤ realPowerBound) := by
  let powerBasis : PowerBasis ℚ (GeneratedField x) :=
    generatedFieldPowerBasis x h_alg
  obtain ⟨coordinateBound, hcoordinate_pos, hcoordinate⟩ :=
    exists_common_abs_bound fun z :
      Fin (maxPower + 1) × Fin powerBasis.dim ↦
        ((powerBasis.basis.repr (powerBasis.gen ^ z.1.val)) z.2 : ℝ)
  obtain ⟨realPowerBound, hreal_pos, hreal⟩ :=
    exists_common_abs_bound fun n : Fin (maxPower + 1) ↦ x ^ n.val
  exact ⟨powerBasis, coordinateBound, realPowerBound,
    hcoordinate_pos, hreal_pos, fun n i ↦ hcoordinate (n, i), hreal⟩

/-- The finitely many power-basis coordinates needed in an auxiliary-polynomial
box have one common positive denominator and integer numerators. -/
theorem exists_powerBasis_integer_coordinates
    (x : ℝ) (h_alg : IsAlgebraic ℤ x) (maxPower : ℕ) :
    ∃ powerBasis : PowerBasis ℚ (GeneratedField x),
      ∃ denominator : ℕ,
        ∃ integerCoordinates : Matrix (Fin (maxPower + 1)) (Fin powerBasis.dim) ℤ,
          0 < denominator ∧
          ∀ n i,
            (integerCoordinates n i : ℚ) / denominator =
              (powerBasis.basis.repr (powerBasis.gen ^ n.val)) i := by
  let powerBasis : PowerBasis ℚ (GeneratedField x) :=
    generatedFieldPowerBasis x h_alg
  let coordinates : Matrix (Fin (maxPower + 1)) (Fin powerBasis.dim) ℚ :=
    fun n i ↦ (powerBasis.basis.repr (powerBasis.gen ^ n.val)) i
  refine ⟨powerBasis, coordinates.den, coordinates.num,
    Nat.pos_of_ne_zero coordinates.den_ne_zero, ?_⟩
  intro n i
  exact coordinates.num_div_den n i

end Submission.Roth
