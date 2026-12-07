import Submission.CubeCS

open scoped BigOperators

namespace Submission.CubeProductControl

open Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.Pseudorandom
open Submission.Transference
open Submission.DualProductExpansion
open Submission.CubeCS

def cubeFormCountBound (length terms : ℕ) : ℕ :=
  (terms * length + 1) * 2 ^ (terms * length)

def cubeLinearFormsBudget (length productBudget : ℕ) : ComplexityBudget where
  variableCount := productBudget + 1 + productBudget * length
  formCount := cubeFormCountBound length productBudget
  coefficientBound := 2 * length
  correlationTermCount := 0
  momentOrder := 0
  momentValueBound := 0

lemma factorCount_le (length terms : ℕ) (coordinates : Fin terms → Fin length) :
    factorCount coordinates ≤ terms * length := by
  unfold factorCount Factor MixedDualFactorIndex
  rw [Fintype.card_sigma]
  calc
    (∑ term, Fintype.card {index : Fin length // index ≠ coordinates term}) ≤
        ∑ _term : Fin terms, length := by
      apply Finset.sum_le_sum
      intro term _
      simpa only [Fintype.card_fin] using
        (Fintype.card_subtype_le fun index : Fin length => index ≠ coordinates term)
    _ = terms * length := by simp

lemma cubeFormCountBound_mono_terms {length first second : ℕ} (hTerms : first ≤ second) :
    cubeFormCountBound length first ≤ cubeFormCountBound length second := by
  unfold cubeFormCountBound
  apply Nat.mul_le_mul
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right length hTerms) 1
  · exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right length hTerms)

lemma address_card_le_cubeFormCountBound {length terms rounds : ℕ}
    (coordinates : Fin terms → Fin length) (hRounds : rounds ≤ factorCount coordinates) :
    Fintype.card (Fin rounds → Bool) ≤ cubeFormCountBound length terms := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hExponent : rounds ≤ terms * length :=
    hRounds.trans (factorCount_le length terms coordinates)
  calc
    2 ^ rounds ≤ 2 ^ (terms * length) := Nat.pow_le_pow_right (by omega) hExponent
    _ ≤ (terms * length + 1) * 2 ^ (terms * length) := by
      exact Nat.le_mul_of_pos_left _ (by omega)

lemma pureIndex_card_le_cubeFormCountBound {length terms : ℕ}
    (coordinates : Fin terms → Fin length) :
    Fintype.card (PureIndex coordinates) ≤ cubeFormCountBound length terms := by
  let rounds := factorCount coordinates
  have hRounds : rounds ≤ terms * length := factorCount_le length terms coordinates
  have hAddress : Fintype.card (Fin rounds → Bool) = 2 ^ rounds := by simp
  have hWeight : Fintype.card (WeightIndex rounds) ≤ rounds * 2 ^ rounds := by
    unfold WeightIndex
    rw [Fintype.card_sigma]
    calc
      (∑ round : Fin rounds,
          Fintype.card {address : Fin rounds → Bool // address round = false}) ≤
          ∑ _round : Fin rounds, 2 ^ rounds := by
        apply Finset.sum_le_sum
        intro round _
        rw [← hAddress]
        exact Fintype.card_subtype_le fun address : Fin rounds → Bool =>
          address round = false
      _ = rounds * 2 ^ rounds := by simp
  calc
    Fintype.card (PureIndex coordinates) =
        Fintype.card (Fin rounds → Bool) + Fintype.card (WeightIndex rounds) := by
      simpa only [PureIndex, Fintype.card_sum, rounds]
    _ = 2 ^ rounds + Fintype.card (WeightIndex rounds) := by rw [hAddress]
    _ ≤ 2 ^ rounds + rounds * 2 ^ rounds := Nat.add_le_add_left hWeight _
    _ = (rounds + 1) * 2 ^ rounds := by ring
    _ ≤ (terms * length + 1) * 2 ^ (terms * length) := by
      exact Nat.mul_le_mul (Nat.add_le_add_right hRounds 1)
        (Nat.pow_le_pow_right (by omega) hRounds)
    _ = cubeFormCountBound length terms := rfl

noncomputable def restrictedFamily {arity : ℕ} {ι : Type*} [Fintype ι]
    (family : ι → AffineForm arity) (selected : Finset ι) :
    Fin selected.card → AffineForm arity :=
  fun index => family (selected.equivFin.symm index).1

lemma restrictedFamily_isAdmissibleWithin {arity modulus : ℕ} {ι : Type*} [Fintype ι]
    {budget : ComplexityBudget} (family : ι → AffineForm arity)
    (selected : Finset ι)
    (hArity : arity ≤ budget.variableCount)
    (hForms : Fintype.card ι ≤ budget.formCount)
    (hCoefficients : ∀ index,
      AffineForm.CoefficientsBounded budget.coefficientBound (family index))
    (hNonzero : ∀ index, AffineForm.HasNonzeroLinearPartMod
      (N := modulus) (family index))
    (hNonproportional : ∀ first second, first ≠ second →
      ¬AffineForm.LinearPartsProportionalMod
        (N := modulus) (family first) (family second)) :
    IsAdmissibleFamilyWithin budget modulus (restrictedFamily family selected) where
  arity_le := hArity
  forms_le := by
    rw [← Fintype.card_coe]
    exact (Fintype.card_subtype_le fun index : ι => index ∈ selected).trans hForms
  coefficients_bounded := fun index => hCoefficients (selected.equivFin.symm index).1
  admissible_mod := by
    constructor
    · intro index
      exact hNonzero (selected.equivFin.symm index).1
    · intro first second hDifferent
      exact hNonproportional (selected.equivFin.symm first).1
        (selected.equivFin.symm second).1 fun hEqual =>
          hDifferent (selected.equivFin.symm.injective (Subtype.ext hEqual))

lemma configurationAverage_fintypeSum {arity modulus : ℕ} (hModulus : 0 < modulus)
    {ι : Type*} [Fintype ι]
    (summand : ι → (Fin arity → ZMod modulus) → ℝ) :
    configurationAverage hModulus (fun point => ∑ index, summand index point) =
      ∑ index, configurationAverage hModulus (summand index) := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  simp only [configurationAverage, typeAverage]
  rw [Finset.sum_comm, Finset.mul_sum]

lemma configurationAverage_fintypeSum_smul {arity modulus : ℕ} (hModulus : 0 < modulus)
    {ι : Type*} [Fintype ι] (coefficient : ι → ℝ)
    (summand : ι → (Fin arity → ZMod modulus) → ℝ) :
    configurationAverage hModulus
        (fun point => ∑ index, coefficient index * summand index point) =
      ∑ index, coefficient index * configurationAverage hModulus (summand index) := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  rw [configurationAverage_fintypeSum hModulus]
  apply Finset.sum_congr rfl
  intro index _
  exact typeAverage_smul Fintype.card_pos (coefficient index) (summand index)

lemma restrictedProduct_eq {arity modulus : ℕ} {ι : Type*} [Fintype ι]
    (family : ι → AffineForm arity) (selected : Finset ι)
    (majorant : ZMod modulus → ℝ) (point : Fin arity → ZMod modulus) :
    (∏ index : Fin selected.card,
        majorant ((restrictedFamily family selected index).evalMod point)) =
      ∏ index ∈ selected, majorant ((family index).evalMod point) := by
  calc
    (∏ index : Fin selected.card,
        majorant ((restrictedFamily family selected index).evalMod point)) =
        ∏ index : selected, majorant ((family index.1).evalMod point) := by
      apply Fintype.prod_equiv selected.equivFin.symm
      intro index
      rfl
    _ = ∏ index ∈ selected, majorant ((family index).evalMod point) := by
      symm
      exact Finset.prod_subtype selected (fun _ => Iff.rfl)
        (fun index => majorant ((family index).evalMod point))

lemma restrictedProduct_average_close {arity modulus : ℕ} {ι : Type*} [Fintype ι]
    (hModulus : 0 < modulus) {budget : ComplexityBudget} {error : ℝ}
    (majorant : ZMod modulus → ℝ)
    (hLinearForms : LinearFormsConditionWithin budget error modulus hModulus majorant)
    (family : ι → AffineForm arity) (selected : Finset ι)
    (hArity : arity ≤ budget.variableCount)
    (hForms : Fintype.card ι ≤ budget.formCount)
    (hCoefficients : ∀ index,
      AffineForm.CoefficientsBounded budget.coefficientBound (family index))
    (hNonzero : ∀ index, AffineForm.HasNonzeroLinearPartMod
      (N := modulus) (family index))
    (hNonproportional : ∀ first second, first ≠ second →
      ¬AffineForm.LinearPartsProportionalMod
        (N := modulus) (family first) (family second)) :
    |configurationAverage hModulus
        (fun point => ∏ index ∈ selected, majorant ((family index).evalMod point)) - 1| ≤
      error := by
  have hCondition := hLinearForms arity selected.card (restrictedFamily family selected)
    (restrictedFamily_isAdmissibleWithin family selected hArity hForms hCoefficients
      hNonzero hNonproportional)
  simpa only [restrictedProduct_eq] using hCondition

lemma product_add_one_average_le {arity modulus : ℕ} {ι : Type*} [Fintype ι]
    (hModulus : 0 < modulus) {budget : ComplexityBudget} {error : ℝ}
    (majorant : ZMod modulus → ℝ)
    (hLinearForms : LinearFormsConditionWithin budget error modulus hModulus majorant)
    (family : ι → AffineForm arity)
    (hArity : arity ≤ budget.variableCount)
    (hForms : Fintype.card ι ≤ budget.formCount)
    (hCoefficients : ∀ index,
      AffineForm.CoefficientsBounded budget.coefficientBound (family index))
    (hNonzero : ∀ index, AffineForm.HasNonzeroLinearPartMod
      (N := modulus) (family index))
    (hNonproportional : ∀ first second, first ≠ second →
      ¬AffineForm.LinearPartsProportionalMod
        (N := modulus) (family first) (family second)) :
    configurationAverage hModulus (fun point =>
        ∏ index, (majorant ((family index).evalMod point) + 1)) ≤
      (2 : ℝ) ^ Fintype.card ι * (1 + error) := by
  classical
  have hPointwise :
      (fun point : Fin arity → ZMod modulus =>
        ∏ index, (majorant ((family index).evalMod point) + 1)) =
      (fun point => ∑ selected : Finset ι,
        ∏ index ∈ selected, majorant ((family index).evalMod point)) := by
    funext point
    simpa using Fintype.prod_add
      (fun index => majorant ((family index).evalMod point)) (fun _index => (1 : ℝ))
  rw [hPointwise, configurationAverage_fintypeSum hModulus]
  calc
    (∑ selected : Finset ι, configurationAverage hModulus (fun point =>
        ∏ index ∈ selected, majorant ((family index).evalMod point))) ≤
        ∑ _selected : Finset ι, (1 + error) := by
      apply Finset.sum_le_sum
      intro selected _
      have hClose := restrictedProduct_average_close hModulus majorant hLinearForms
        family selected hArity hForms hCoefficients hNonzero hNonproportional
      have hUpper := le_trans (le_abs_self
        (configurationAverage hModulus (fun point =>
          ∏ index ∈ selected, majorant ((family index).evalMod point)) - 1)) hClose
      linarith
    _ = (2 : ℝ) ^ Fintype.card ι * (1 + error) := by
      simp [Fintype.card_finset]
      ring

lemma product_add_constants_average_abs_le {arity modulus : ℕ}
    {ι : Type*} [Fintype ι]
    (hModulus : 0 < modulus) {budget : ComplexityBudget} {error : ℝ}
    (majorant : ZMod modulus → ℝ)
    (hLinearForms : LinearFormsConditionWithin budget error modulus hModulus majorant)
    (family : ι → AffineForm arity) (constants : ι → ℝ)
    (hConstants : ∀ index, |constants index| = 1)
    (hCancellation : (∏ index, (1 + constants index)) = 0)
    (hArity : arity ≤ budget.variableCount)
    (hForms : Fintype.card ι ≤ budget.formCount)
    (hCoefficients : ∀ index,
      AffineForm.CoefficientsBounded budget.coefficientBound (family index))
    (hNonzero : ∀ index, AffineForm.HasNonzeroLinearPartMod
      (N := modulus) (family index))
    (hNonproportional : ∀ first second, first ≠ second →
      ¬AffineForm.LinearPartsProportionalMod
        (N := modulus) (family first) (family second)) :
    |configurationAverage hModulus (fun point =>
        ∏ index, (majorant ((family index).evalMod point) + constants index))| ≤
      (2 : ℝ) ^ Fintype.card ι * error := by
  classical
  let coefficient : Finset ι → ℝ := fun selected =>
    ∏ index ∈ selectedᶜ, constants index
  let average : Finset ι → ℝ := fun selected =>
    configurationAverage hModulus (fun point =>
      ∏ index ∈ selected, majorant ((family index).evalMod point))
  have hPointwise :
      (fun point : Fin arity → ZMod modulus =>
        ∏ index, (majorant ((family index).evalMod point) + constants index)) =
      (fun point => ∑ selected : Finset ι,
        coefficient selected *
          ∏ index ∈ selected, majorant ((family index).evalMod point)) := by
    funext point
    simpa only [coefficient, mul_comm] using Fintype.prod_add
      (fun index => majorant ((family index).evalMod point)) constants
  have hExpanded :
      configurationAverage hModulus (fun point =>
        ∏ index, (majorant ((family index).evalMod point) + constants index)) =
      ∑ selected : Finset ι, coefficient selected * average selected := by
    rw [hPointwise, configurationAverage_fintypeSum_smul hModulus]
  have hCoefficientSum : (∑ selected : Finset ι, coefficient selected) = 0 := by
    calc
      (∑ selected : Finset ι, coefficient selected) =
          ∏ index, (1 + constants index) := by
        symm
        simpa only [coefficient, prod_const_one, one_mul] using
          Fintype.prod_add (fun _index : ι => (1 : ℝ)) constants
      _ = 0 := hCancellation
  have hCentered :
      (∑ selected : Finset ι, coefficient selected * average selected) =
        ∑ selected : Finset ι, coefficient selected * (average selected - 1) := by
    calc
      (∑ selected : Finset ι, coefficient selected * average selected) =
          ∑ selected : Finset ι,
            (coefficient selected * (average selected - 1) + coefficient selected) := by
        apply Finset.sum_congr rfl
        intro selected _
        ring
      _ = (∑ selected : Finset ι, coefficient selected * (average selected - 1)) +
          ∑ selected : Finset ι, coefficient selected := Finset.sum_add_distrib
      _ = ∑ selected : Finset ι,
          coefficient selected * (average selected - 1) := by
        rw [hCoefficientSum, add_zero]
  rw [hExpanded, hCentered]
  calc
    |∑ selected : Finset ι, coefficient selected * (average selected - 1)| ≤
        ∑ selected : Finset ι,
          |coefficient selected * (average selected - 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _selected : Finset ι, error := by
      apply Finset.sum_le_sum
      intro selected _
      have hCoefficientAbs : |coefficient selected| = 1 := by
        simp only [coefficient, abs_prod]
        simp_rw [hConstants]
        simp
      rw [abs_mul, hCoefficientAbs, one_mul]
      exact restrictedProduct_average_close hModulus majorant hLinearForms
        family selected hArity hForms hCoefficients hNonzero hNonproportional
    _ = (2 : ℝ) ^ Fintype.card ι * error := by
      simp [Fintype.card_finset]

noncomputable def prefactorForm {length terms rounds : ℕ}
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (address : Fin rounds → Bool) : AffineForm ((terms + 1) + rounds) :=
  cubeForm coordinates (show rounds ≤ factorCount coordinates by omega)
    (some (selectedAt coordinates hNext)) address

lemma prefactorForm_coefficientsBounded {length terms rounds : ℕ}
    (hLength : 2 ≤ length) (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (address : Fin rounds → Bool) :
    AffineForm.CoefficientsBounded (2 * length)
      (prefactorForm coordinates hNext address) := by
  exact cubeForm_coefficientsBounded hLength coordinates
    (show rounds ≤ factorCount coordinates by omega)
    (some (selectedAt coordinates hNext)) address

lemma prefactorForm_hasNonzeroLinearPartMod {length terms rounds modulus : ℕ}
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (address : Fin rounds → Bool) :
    AffineForm.HasNonzeroLinearPartMod (N := modulus)
      (prefactorForm coordinates hNext address) := by
  letI : Fact (1 < modulus) := ⟨by omega⟩
  refine ⟨Fin.castAdd rounds (0 : Fin (terms + 1)), ?_⟩
  change ((cubeForm coordinates (show rounds ≤ factorCount coordinates by omega)
    (some (selectedAt coordinates hNext)) address).coefficient
      (Fin.castAdd rounds (0 : Fin (terms + 1))) : ZMod modulus) ≠ 0
  rw [cubeForm_anchor_coefficient]
  simpa only [Int.cast_one] using (one_ne_zero : (1 : ZMod modulus) ≠ 0)

lemma prefactorForm_not_proportionalMod {length terms rounds modulus : ℕ}
    (_hModulus : 0 < modulus) (hLengthModulus : length < modulus)
    (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates)
    (first second : Fin rounds → Bool) (hDifferent : first ≠ second) :
    ¬AffineForm.LinearPartsProportionalMod (N := modulus)
      (prefactorForm coordinates hNext first)
      (prefactorForm coordinates hNext second) := by
  intro hProportional
  have hCoefficients : ∀ coordinate,
      ((prefactorForm coordinates hNext first).coefficient coordinate : ZMod modulus) =
        (prefactorForm coordinates hNext second).coefficient coordinate := by
    intro coordinate
    have h := hProportional (Fin.castAdd rounds (0 : Fin (terms + 1))) coordinate
    have hFirstAnchor :
        (prefactorForm coordinates hNext first).coefficient
          (Fin.castAdd rounds (0 : Fin (terms + 1))) = 1 := by
      exact cubeForm_anchor_coefficient coordinates
        (show rounds ≤ factorCount coordinates by omega)
        (some (selectedAt coordinates hNext)) first
    have hSecondAnchor :
        (prefactorForm coordinates hNext second).coefficient
          (Fin.castAdd rounds (0 : Fin (terms + 1))) = 1 := by
      exact cubeForm_anchor_coefficient coordinates
        (show rounds ≤ factorCount coordinates by omega)
        (some (selectedAt coordinates hNext)) second
    rw [hFirstAnchor, hSecondAnchor] at h
    simpa using h.symm
  apply hDifferent
  funext round
  let previous := factorSchedule coordinates
    (Fin.castLE (show rounds ≤ factorCount coordinates by omega) round)
  let selected := selectedAt coordinates hNext
  have hFactors : selected ≠ previous := by
    intro hEqual
    have hIndices := (factorSchedule coordinates).injective hEqual
    have hValues := congrArg Fin.val hIndices
    simp only [Fin.val_castLE] at hValues
    omega
  have hNonzero := directionCoefficient_ne_zero_of_ne hLengthModulus coordinates
    previous selected hFactors
  have h := hCoefficients (Fin.natAdd (terms + 1) round)
  simp only [prefactorForm, cubeForm_shift_coefficient] at h
  cases hFirst : first round <;> cases hSecond : second round
  · rfl
  · exfalso
    apply hNonzero
    simpa [hFirst, hSecond, previous, selected] using h.symm
  · exfalso
    apply hNonzero
    simpa [hFirst, hSecond, previous, selected] using h
  · rfl

lemma prefactorForm_arity_le {length terms rounds productBudget : ℕ}
    (coordinates : Fin terms → Fin length) (hTerms : terms ≤ productBudget)
    (hRounds : rounds ≤ factorCount coordinates) :
    (terms + 1) + rounds ≤
      (cubeLinearFormsBudget length productBudget).variableCount := by
  have hTermProduct : terms * length ≤ productBudget * length :=
    Nat.mul_le_mul_right length hTerms
  have hRoundProduct := hRounds.trans (factorCount_le length terms coordinates)
  simp only [cubeLinearFormsBudget]
  omega

lemma prefactorForm_card_le {length terms rounds productBudget : ℕ}
    (coordinates : Fin terms → Fin length) (hTerms : terms ≤ productBudget)
    (hRounds : rounds ≤ factorCount coordinates) :
    Fintype.card (Fin rounds → Bool) ≤
      (cubeLinearFormsBudget length productBudget).formCount := by
  exact (address_card_le_cubeFormCountBound coordinates hRounds).trans
    (cubeFormCountBound_mono_terms hTerms)

lemma cubePrefactorAverage_eq_configurationAverage {length terms rounds modulus : ℕ}
    [NeZero modulus] (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates) (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) :
    cubePrefactorAverage coordinates hNext majorant =
      configurationAverage hModulus
        (selectedMajorantProduct coordinates hNext majorant) := by
  have hFunction : selectedMajorantProduct coordinates hNext majorant =
      fun point => selectedCenterWeight coordinates hNext majorant
        (fiberPointEquiv (selectedAt coordinates hNext) point).1 := by
    funext point
    have hFiber := selectedMajorantProduct_fiberPoint coordinates hNext majorant
      (fiberPointEquiv (selectedAt coordinates hNext) point).1
      (fiberPointEquiv (selectedAt coordinates hNext) point).2
    rw [(fiberPointEquiv (selectedAt coordinates hNext)).symm_apply_apply point] at hFiber
    exact hFiber
  rw [hFunction]
  have hFubini := configurationAverage_fubini hModulus Fintype.card_pos
    (Fintype.card_pos : 0 < Fintype.card (ZMod modulus))
    (fiberPointEquiv (selectedAt coordinates hNext))
    (fun center (_fiber : ZMod modulus) =>
      selectedCenterWeight coordinates hNext majorant center)
  simpa only [cubePrefactorAverage, typeAverage_const] using hFubini.symm

theorem cubePrefactorAverage_le {length terms rounds modulus productBudget : ℕ}
    [NeZero modulus] (coordinates : Fin terms → Fin length)
    (hNext : rounds + 1 ≤ factorCount coordinates) (hModulus : 0 < modulus)
    (hTerms : terms ≤ productBudget) (majorant : ZMod modulus → ℝ)
    {error : ℝ}
    (hPseudorandom : IsPseudorandomWithin length
      (cubeLinearFormsBudget length productBudget) error modulus hModulus majorant)
    (hError : error ≤ 1) :
    cubePrefactorAverage coordinates hNext majorant ≤
      (2 : ℝ) ^ (cubeFormCountBound length productBudget + 1) := by
  rw [cubePrefactorAverage_eq_configurationAverage coordinates hNext hModulus majorant]
  have hAverage := product_add_one_average_le hModulus majorant
    hPseudorandom.linear_forms (prefactorForm coordinates hNext)
    (prefactorForm_arity_le coordinates hTerms (by omega))
    (prefactorForm_card_le coordinates hTerms (by omega))
    (prefactorForm_coefficientsBounded hPseudorandom.two_le_length coordinates hNext)
    (prefactorForm_hasNonzeroLinearPartMod hPseudorandom.two_le_length
      hPseudorandom.length_lt_modulus coordinates hNext)
    (prefactorForm_not_proportionalMod hModulus hPseudorandom.length_lt_modulus
      coordinates hNext)
  calc
    configurationAverage hModulus (selectedMajorantProduct coordinates hNext majorant) =
        configurationAverage hModulus (fun point =>
          ∏ address, (majorant
            ((prefactorForm coordinates hNext address).evalMod point) + 1)) := by
      rfl
    _ ≤ (2 : ℝ) ^ Fintype.card (Fin rounds → Bool) * (1 + error) := hAverage
    _ ≤ (2 : ℝ) ^ cubeFormCountBound length productBudget * 2 := by
      apply mul_le_mul
      · exact pow_le_pow_right₀ (by norm_num)
          (prefactorForm_card_le coordinates hTerms (by omega))
      · linarith
      · linarith [hPseudorandom.error_nonnegative]
      · positivity
    _ = (2 : ℝ) ^ (cubeFormCountBound length productBudget + 1) := by
      rw [pow_succ]

end Submission.CubeProductControl
