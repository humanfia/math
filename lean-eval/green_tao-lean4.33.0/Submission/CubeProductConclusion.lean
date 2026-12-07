import Submission.CubeProductControl

open scoped BigOperators

namespace Submission.CubeProductConclusion

open Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.Pseudorandom
open Submission.Transference
open Submission.DualProductExpansion
open Submission.CubeCS
open Submission.CubeProductControl

def terminalConstant {length terms : ℕ} {coordinates : Fin terms → Fin length} :
    PureIndex coordinates → ℝ
  | Sum.inl _address => -1
  | Sum.inr _weight => 1

lemma terminalConstant_abs {length terms : ℕ} {coordinates : Fin terms → Fin length}
    (index : PureIndex coordinates) : |terminalConstant index| = 1 := by
  cases index <;> simp [terminalConstant]

lemma terminalConstant_cancellation {length terms : ℕ}
    (coordinates : Fin terms → Fin length) :
    (∏ index : PureIndex coordinates, (1 + terminalConstant index)) = 0 := by
  classical
  let central : PureIndex coordinates := Sum.inl (fun _round => false)
  apply Finset.prod_eq_zero (Finset.mem_univ central)
  simp [central, terminalConstant]

lemma terminalCubeConfiguration_eq_product {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length) (majorant : ZMod modulus → ℝ)
    (point : Fin ((terms + 1) + factorCount coordinates) → ZMod modulus) :
    terminalCubeConfiguration coordinates (fun value => majorant value - 1) majorant point =
      ∏ index : PureIndex coordinates,
        (majorant ((pureForm coordinates index).evalMod point) + terminalConstant index) := by
  apply Finset.prod_congr rfl
  intro index _
  cases index <;> rfl

lemma pureForm_hasNonzeroLinearPartMod {length terms modulus : ℕ}
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    (coordinates : Fin terms → Fin length) (index : PureIndex coordinates) :
    AffineForm.HasNonzeroLinearPartMod (N := modulus) (pureForm coordinates index) := by
  letI : Fact (1 < modulus) := ⟨by omega⟩
  refine ⟨Fin.castAdd (factorCount coordinates) (0 : Fin (terms + 1)), ?_⟩
  rw [pureForm_anchor_coefficient]
  simpa only [Int.cast_one] using (one_ne_zero : (1 : ZMod modulus) ≠ 0)

lemma pureForm_not_proportionalMod {length terms modulus : ℕ}
    (hLengthModulus : length < modulus) (coordinates : Fin terms → Fin length)
    (first second : PureIndex coordinates) (hDifferent : first ≠ second) :
    ¬AffineForm.LinearPartsProportionalMod (N := modulus)
      (pureForm coordinates first) (pureForm coordinates second) := by
  intro hProportional
  apply hDifferent
  exact pureForm_injective_mod hLengthModulus coordinates first second
    (proportional_pureForms_coefficients_eq coordinates first second hProportional)

lemma pureForm_arity_le {length terms productBudget : ℕ}
    (coordinates : Fin terms → Fin length) (hTerms : terms ≤ productBudget) :
    (terms + 1) + factorCount coordinates ≤
      (cubeLinearFormsBudget length productBudget).variableCount := by
  have hTermProduct : terms * length ≤ productBudget * length :=
    Nat.mul_le_mul_right length hTerms
  have hFactor := factorCount_le length terms coordinates
  simp only [cubeLinearFormsBudget]
  omega

lemma pureForm_card_le {length terms productBudget : ℕ}
    (coordinates : Fin terms → Fin length) (hTerms : terms ≤ productBudget) :
    Fintype.card (PureIndex coordinates) ≤
      (cubeLinearFormsBudget length productBudget).formCount := by
  exact (pureIndex_card_le_cubeFormCountBound coordinates).trans
    (cubeFormCountBound_mono_terms hTerms)

theorem terminalCubeConfiguration_average_abs_le
    {length terms modulus productBudget : ℕ} [NeZero modulus]
    (coordinates : Fin terms → Fin length) (hModulus : 0 < modulus)
    (hTerms : terms ≤ productBudget) (majorant : ZMod modulus → ℝ) {error : ℝ}
    (hPseudorandom : IsPseudorandomWithin length
      (cubeLinearFormsBudget length productBudget) error modulus hModulus majorant) :
    |configurationAverage hModulus
      (terminalCubeConfiguration coordinates (fun value => majorant value - 1) majorant)| ≤
        (2 : ℝ) ^ cubeFormCountBound length productBudget * error := by
  rw [show terminalCubeConfiguration coordinates (fun value => majorant value - 1) majorant =
      fun point => ∏ index : PureIndex coordinates,
        (majorant ((pureForm coordinates index).evalMod point) + terminalConstant index) by
    funext point
    exact terminalCubeConfiguration_eq_product coordinates majorant point]
  have hRaw := product_add_constants_average_abs_le hModulus majorant
    hPseudorandom.linear_forms (pureForm coordinates) terminalConstant
    terminalConstant_abs (terminalConstant_cancellation coordinates)
    (pureForm_arity_le coordinates hTerms) (pureForm_card_le coordinates hTerms)
    (pureForm_coefficientsBounded hPseudorandom.two_le_length coordinates)
    (pureForm_hasNonzeroLinearPartMod hPseudorandom.two_le_length
      hPseudorandom.length_lt_modulus coordinates)
    (pureForm_not_proportionalMod hPseudorandom.length_lt_modulus coordinates)
  exact hRaw.trans <| mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (pureForm_card_le coordinates hTerms))
    hPseudorandom.error_nonnegative

lemma factorCount_eq {length terms : ℕ} (coordinates : Fin terms → Fin length) :
    factorCount coordinates = terms * (length - 1) := by
  classical
  simp [factorCount, Factor, MixedDualFactorIndex, Fintype.card_sigma, Set.card_ne_eq]

lemma factorCount_pos {length terms : ℕ} (hLength : 2 ≤ length) (hTerms : 1 ≤ terms)
    (coordinates : Fin terms → Fin length) : 0 < factorCount coordinates := by
  rw [factorCount_eq]
  exact Nat.mul_pos hTerms (by omega)

def repeatedSquaringBound (bound : ℕ) : ℕ → ℕ
  | 0 => 1
  | steps + 1 => repeatedSquaringBound bound steps ^ 2 * bound

lemma repeatedSquaringPrefactor_le_bound (prefactors : ℕ → ℝ) (bound steps : ℕ)
    (hNonnegative : ∀ round, 0 ≤ prefactors round)
    (hBound : ∀ round, round < steps → prefactors round ≤ bound) :
    repeatedSquaringPrefactor prefactors steps ≤ repeatedSquaringBound bound steps := by
  induction steps with
  | zero => simp [repeatedSquaringPrefactor, repeatedSquaringBound]
  | succ steps induction =>
      rw [repeatedSquaringPrefactor, repeatedSquaringBound]
      simp only [Nat.cast_mul, Nat.cast_pow]
      have hPreviousNonnegative :=
        repeatedSquaringPrefactor_nonnegative prefactors hNonnegative steps
      have hPrevious := induction (fun round hRound => hBound round (by omega))
      have hBoundNonnegative : (0 : ℝ) ≤ repeatedSquaringBound bound steps := by positivity
      exact mul_le_mul
        (pow_le_pow_left₀ hPreviousNonnegative hPrevious 2)
        (hBound steps (by omega)) (hNonnegative steps)
        (pow_nonneg hBoundNonnegative 2)

def localCubeScale (length productBudget terms : ℕ)
    (coordinates : Fin terms → Fin length) : ℕ :=
  repeatedSquaringBound (2 ^ (cubeFormCountBound length productBudget + 1))
      (factorCount coordinates) *
    2 ^ cubeFormCountBound length productBudget

abbrev CubeSystem (length productBudget : ℕ) :=
  Σ terms : Fin (productBudget + 1), Fin terms.val → Fin length

def dualProductScale (length productBudget : ℕ) : ℕ :=
  1 + ∑ system : CubeSystem length productBudget,
    localCubeScale length productBudget system.1.val system.2

lemma localCubeScale_le_dualProductScale {length productBudget terms : ℕ}
    (hTerms : terms ≤ productBudget) (coordinates : Fin terms → Fin length) :
    localCubeScale length productBudget terms coordinates ≤
      dualProductScale length productBudget := by
  classical
  let system : CubeSystem length productBudget :=
    ⟨⟨terms, by omega⟩, coordinates⟩
  have hSingle : localCubeScale length productBudget terms coordinates ≤
      ∑ item : CubeSystem length productBudget,
        localCubeScale length productBudget item.1.val item.2 := by
    simpa only [system] using Finset.single_le_sum
      (fun item (_hItem : item ∈ (Finset.univ : Finset (CubeSystem length productBudget))) =>
        Nat.zero_le (localCubeScale length productBudget item.1.val item.2))
      (Finset.mem_univ system)
  exact hSingle.trans (Nat.le_add_left _ _)

noncomputable def dualProductPseudorandomErrorThreshold
    (length productBudget : ℕ) (targetError : ℝ) : ℝ :=
  min 1 (targetError ^ (2 ^ (productBudget * length)) /
    dualProductScale length productBudget)

end Submission.CubeProductConclusion
