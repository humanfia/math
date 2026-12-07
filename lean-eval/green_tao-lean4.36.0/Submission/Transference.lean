import Submission.Pseudorandom

open scoped BigOperators Polynomial

namespace Submission.Transference

open Finset
open Submission.FiniteAverage
open Submission.Pseudorandom

lemma finsetProduct_equivFin {index monoid : Type*} [DecidableEq index]
    [Fintype index] [CommMonoid monoid] (selected : Finset index)
    (function : index → monoid) :
    (∏ item : Fin selected.card, function (selected.equivFin.symm item).1) =
      ∏ item ∈ selected, function item := by
  calc
    (∏ item : Fin selected.card, function (selected.equivFin.symm item).1) =
      ∏ item : {item // item ∈ selected}, function item.1 := by
        exact Fintype.prod_equiv selected.equivFin.symm
          (fun item => function (selected.equivFin.symm item).1)
          (fun item => function item.1) (fun item => rfl)
    _ = ∏ item ∈ selected, function item := by
      exact (Finset.prod_subtype selected (fun _ => Iff.rfl) function).symm

def apOffsetInt {length : ℕ} (coordinate index : Fin length) : ℤ :=
  (index.val : ℤ) - coordinate.val

def apOffset {length modulus : ℕ} (coordinate index : Fin length) : ZMod modulus :=
  apOffsetInt coordinate index

lemma apOffsetInt_natAbs_lt {length : ℕ} (coordinate index : Fin length) :
    (apOffsetInt coordinate index).natAbs < length := by
  by_cases hOrder : coordinate.val ≤ index.val
  · have hNonnegative : (0 : ℤ) ≤ (index.val : ℤ) - coordinate.val := by omega
    have hEquality : ((index.val : ℤ) - coordinate.val).natAbs =
        index.val - coordinate.val := by
      apply Int.ofNat_inj.mp
      rw [Int.natAbs_of_nonneg hNonnegative]
      omega
    rw [apOffsetInt, hEquality]
    omega
  · have hRewrite : (index.val : ℤ) - coordinate.val =
        -((coordinate.val : ℤ) - index.val) := by ring
    rw [apOffsetInt, hRewrite, Int.natAbs_neg]
    have hNonnegative : (0 : ℤ) ≤ (coordinate.val : ℤ) - index.val := by omega
    have hEquality : ((coordinate.val : ℤ) - index.val).natAbs =
        coordinate.val - index.val := by
      apply Int.ofNat_inj.mp
      rw [Int.natAbs_of_nonneg hNonnegative]
      omega
    rw [hEquality]
    omega

lemma apOffset_injective {length modulus : ℕ} (hLengthModulus : length < modulus)
    (coordinate : Fin length) : Function.Injective (apOffset (modulus := modulus) coordinate) := by
  intro first second hEquality
  have hCast : (first.val : ZMod modulus) = second.val := by
    apply (sub_left_injective (G := ZMod modulus) (b := (coordinate.val : ZMod modulus)))
    simpa [apOffset, apOffsetInt] using hEquality
  have hValues := congrArg ZMod.val hCast
  rw [ZMod.val_natCast_of_lt (first.isLt.trans hLengthModulus),
    ZMod.val_natCast_of_lt (second.isLt.trans hLengthModulus)] at hValues
  exact Fin.ext hValues

lemma apOffset_ne_zero {length modulus : ℕ} (hLengthModulus : length < modulus)
    {coordinate index : Fin length} (hIndex : index ≠ coordinate) :
    apOffset (modulus := modulus) coordinate index ≠ 0 := by
  intro hZero
  have hCast : (index.val : ZMod modulus) = coordinate.val := by
    apply sub_eq_zero.mp
    simpa [apOffset, apOffsetInt] using hZero
  have hValues := congrArg ZMod.val hCast
  rw [ZMod.val_natCast_of_lt (index.isLt.trans hLengthModulus),
    ZMod.val_natCast_of_lt (coordinate.isLt.trans hLengthModulus)] at hValues
  exact hIndex (Fin.ext hValues)

noncomputable def dualAP {length modulus : ℕ} (hModulus : 0 < modulus)
    (coordinate : Fin length) (functions : Fin length → ZMod modulus → ℝ)
    (value : ZMod modulus) : ℝ :=
  zmodAverage hModulus fun step =>
    ∏ index ∈ univ.erase coordinate,
      functions index (value + apOffset coordinate index * step)

abbrev DualMomentIndex (length copies : ℕ) (coordinate : Fin length) :=
  Fin copies × {index : Fin length // index ≠ coordinate}

abbrev DualMomentFamilyIndex (length copies : ℕ) (coordinate : Fin length) :=
  Option (DualMomentIndex length copies coordinate)

def dualMomentForm {length copies : ℕ} (coordinate : Fin length)
    (item : DualMomentFamilyIndex length copies coordinate) :
    Submission.LinearForms.AffineForm (copies + 1) where
  constant := 0
  coefficient :=
    Fin.cases 1 fun stepVariable =>
      match item with
      | none => 0
      | some factor =>
          if stepVariable = factor.1 then apOffsetInt coordinate factor.2 else 0

@[simp] lemma dualMomentForm_evalMod_none {length copies modulus : ℕ}
    (coordinate : Fin length) (first : ZMod modulus)
    (remaining : Fin copies → ZMod modulus) :
    (dualMomentForm coordinate none).evalMod (Fin.cons first remaining) = first := by
  simp [dualMomentForm, Submission.LinearForms.AffineForm.evalMod, Fin.sum_univ_succ]

@[simp] lemma dualMomentForm_evalMod_some {length copies modulus : ℕ}
    (coordinate : Fin length) (factor : DualMomentIndex length copies coordinate)
    (first : ZMod modulus) (remaining : Fin copies → ZMod modulus) :
    (dualMomentForm coordinate (some factor)).evalMod (Fin.cons first remaining) =
      first + apOffset coordinate factor.2 * remaining factor.1 := by
  simp [dualMomentForm, Submission.LinearForms.AffineForm.evalMod, Fin.sum_univ_succ,
    apOffset]

lemma dualMomentForm_coefficientsBounded {length copies : ℕ}
    (hLength : 2 ≤ length) (coordinate : Fin length)
    (item : DualMomentFamilyIndex length copies coordinate) :
    Submission.LinearForms.AffineForm.CoefficientsBounded length
      (dualMomentForm coordinate item) := by
  constructor
  · simp [dualMomentForm]
  · intro formVariable
    refine Fin.cases ?_ (fun step => ?_) formVariable
    · simpa [dualMomentForm] using (show 1 ≤ length by omega)
    · cases item with
      | none => simp [dualMomentForm]
      | some factor =>
          simp only [dualMomentForm, Fin.cases_succ]
          split_ifs
          · exact (apOffsetInt_natAbs_lt coordinate factor.2).le
          · simp

lemma dualMomentForm_hasNonzeroLinearPartMod {length copies modulus : ℕ}
    (hLengthModulus : length < modulus) (coordinate : Fin length)
    (item : DualMomentFamilyIndex length copies coordinate) :
    Submission.LinearForms.AffineForm.HasNonzeroLinearPartMod
      (N := modulus) (dualMomentForm coordinate item) := by
  letI : Fact (1 < modulus) := ⟨by
    have hCoordinate := coordinate.isLt
    omega⟩
  refine ⟨0, ?_⟩
  simp [dualMomentForm]

lemma dualMomentForm_not_proportionalMod {length copies modulus : ℕ}
    (hModulus : 0 < modulus) (hLengthModulus : length < modulus)
    (coordinate : Fin length) (first second : DualMomentFamilyIndex length copies coordinate)
    (hDifferent : first ≠ second) :
    ¬Submission.LinearForms.AffineForm.LinearPartsProportionalMod
      (N := modulus) (dualMomentForm coordinate first) (dualMomentForm coordinate second) := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  intro hProportional
  cases first with
  | none =>
      cases second with
      | none => exact hDifferent rfl
      | some secondFactor =>
          have hCoefficient := hProportional 0 secondFactor.1.succ
          have hZero : apOffset (modulus := modulus) coordinate secondFactor.2 = 0 := by
            simpa [dualMomentForm, apOffset] using hCoefficient
          exact (apOffset_ne_zero hLengthModulus secondFactor.2.property) hZero
  | some firstFactor =>
      cases second with
      | none =>
          have hCoefficient := hProportional 0 firstFactor.1.succ
          have hZero : apOffset (modulus := modulus) coordinate firstFactor.2 = 0 := by
            symm
            simpa [dualMomentForm, apOffset] using hCoefficient
          exact (apOffset_ne_zero hLengthModulus firstFactor.2.property) hZero
      | some secondFactor =>
          by_cases hCopy : firstFactor.1 = secondFactor.1
          · have hCoefficient := hProportional 0 firstFactor.1.succ
            have hOffset : apOffset (modulus := modulus) coordinate secondFactor.2 =
                apOffset coordinate firstFactor.2 := by
              simpa [dualMomentForm, apOffset, hCopy] using hCoefficient
            have hIndexValue : (secondFactor.2 : Fin length) = firstFactor.2 :=
              apOffset_injective hLengthModulus coordinate hOffset
            have hIndex : firstFactor.2 = secondFactor.2 :=
              (Subtype.ext hIndexValue).symm
            have hFactor : firstFactor = secondFactor := Prod.ext hCopy hIndex
            apply hDifferent
            exact congrArg Option.some hFactor
          · have hCoefficient := hProportional 0 firstFactor.1.succ
            have hZero : apOffset (modulus := modulus) coordinate firstFactor.2 = 0 := by
              symm
              simpa [dualMomentForm, apOffset, hCopy] using hCoefficient
            exact (apOffset_ne_zero hLengthModulus firstFactor.2.property) hZero

lemma dualMomentForm_admissibleMod {length copies modulus : ℕ}
    (hModulus : 0 < modulus) (hLengthModulus : length < modulus)
    (coordinate : Fin length) :
    (∀ item : DualMomentFamilyIndex length copies coordinate,
      Submission.LinearForms.AffineForm.HasNonzeroLinearPartMod
        (N := modulus) (dualMomentForm coordinate item)) ∧
    ∀ (first second : DualMomentFamilyIndex length copies coordinate), first ≠ second →
      ¬Submission.LinearForms.AffineForm.LinearPartsProportionalMod
        (N := modulus) (dualMomentForm coordinate first)
          (dualMomentForm coordinate second) := by
  exact ⟨dualMomentForm_hasNonzeroLinearPartMod hLengthModulus coordinate,
    dualMomentForm_not_proportionalMod hModulus hLengthModulus coordinate⟩

def dualMomentBudget (length copies : ℕ) : ComplexityBudget where
  variableCount := copies + 1
  formCount := copies * length + 1
  coefficientBound := length
  correlationTermCount := copies * length + 1
  momentOrder := copies
  momentValueBound := 2 ^ (copies * length + 2)

lemma dualMomentFamily_card_le (length copies : ℕ) (coordinate : Fin length) :
    Fintype.card (DualMomentFamilyIndex length copies coordinate) ≤
      copies * length + 1 := by
  rw [show Fintype.card (DualMomentFamilyIndex length copies coordinate) =
      copies * Fintype.card {index : Fin length // index ≠ coordinate} + 1 by
    simp [DualMomentFamilyIndex, DualMomentIndex]]
  simpa using Nat.add_le_add_right
    (Nat.mul_le_mul_left copies (Fintype.card_subtype_le fun index : Fin length =>
      index ≠ coordinate)) 1

noncomputable def selectedDualMomentFamily {length copies : ℕ} (coordinate : Fin length)
    (selected : Finset (DualMomentFamilyIndex length copies coordinate)) :
    Fin selected.card → Submission.LinearForms.AffineForm (copies + 1) :=
  fun item => dualMomentForm coordinate (selected.equivFin.symm item).1

lemma selectedDualMomentFamily_isAdmissibleWithin {length copies modulus : ℕ}
    (hModulus : 0 < modulus) (hLength : 2 ≤ length)
    (hLengthModulus : length < modulus) (coordinate : Fin length)
    (selected : Finset (DualMomentFamilyIndex length copies coordinate)) :
    IsAdmissibleFamilyWithin (dualMomentBudget length copies) modulus
      (selectedDualMomentFamily coordinate selected) where
  arity_le := le_rfl
  forms_le := by
    rw [← Fintype.card_coe]
    exact (Fintype.card_subtype_le fun item :
      DualMomentFamilyIndex length copies coordinate => item ∈ selected).trans
        (dualMomentFamily_card_le length copies coordinate)
  coefficients_bounded := fun item =>
    dualMomentForm_coefficientsBounded hLength coordinate
      (selected.equivFin.symm item).1
  admissible_mod := by
    have hAdmissible := dualMomentForm_admissibleMod (copies := copies)
      hModulus hLengthModulus coordinate
    constructor
    · intro item
      exact hAdmissible.1 (selected.equivFin.symm item).1
    · intro first second hDifferent
      exact hAdmissible.2 (selected.equivFin.symm first).1
        (selected.equivFin.symm second).1 fun hEqual =>
          hDifferent (selected.equivFin.symm.injective (Subtype.ext hEqual))

theorem selectedDualMoment_configurationAverage_le_two {length copies modulus : ℕ}
    (hModulus : 0 < modulus) {budget : ComplexityBudget}
    {pseudorandomError : ℝ} {majorant : ZMod modulus → ℝ}
    (hPseudorandom :
      IsPseudorandomWithin length budget pseudorandomError modulus hModulus majorant)
    (hBudget : budget.LinearFormsDominates (dualMomentBudget length copies))
    (hError : pseudorandomError ≤ 1) (coordinate : Fin length)
    (selected : Finset (DualMomentFamilyIndex length copies coordinate)) :
    configurationAverage hModulus (fun point =>
      ∏ item ∈ selected,
        majorant ((dualMomentForm coordinate item).evalMod point)) ≤ 2 := by
  have hFamily := (selectedDualMomentFamily_isAdmissibleWithin hModulus
    hPseudorandom.two_le_length hPseudorandom.length_lt_modulus coordinate selected).monoLinearForms
      hBudget
  have hEstimate := hPseudorandom.linear_forms (copies + 1) selected.card
    (selectedDualMomentFamily coordinate selected) hFamily
  have hProducts : (fun point =>
      ∏ item : Fin selected.card,
        majorant (((selectedDualMomentFamily coordinate selected) item).evalMod point)) =
      (fun point => ∏ item ∈ selected,
        majorant ((dualMomentForm coordinate item).evalMod point)) := by
    funext point
    exact finsetProduct_equivFin selected
      (fun item => majorant ((dualMomentForm coordinate item).evalMod point))
  rw [hProducts] at hEstimate
  rw [abs_le] at hEstimate
  linarith

lemma configurationAverage_finset_sum {arity modulus : ℕ} {index : Type*}
    (hModulus : 0 < modulus) (indices : Finset index)
    (functions : index → (Fin arity → ZMod modulus) → ℝ) :
    configurationAverage hModulus
        (fun point => ∑ item ∈ indices, functions item point) =
      ∑ item ∈ indices, configurationAverage hModulus (functions item) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp
  | @insert item indices hItem induction =>
      simp only [Finset.sum_insert hItem]
      change configurationAverage hModulus
        (fun point => functions item point + ∑ other ∈ indices, functions other point) = _
      rw [configurationAverage_add, induction]

theorem dualMoment_majorantProduct_le {length copies modulus : ℕ}
    (hModulus : 0 < modulus) {budget : ComplexityBudget}
    {pseudorandomError : ℝ} {majorant : ZMod modulus → ℝ}
    (hPseudorandom :
      IsPseudorandomWithin length budget pseudorandomError modulus hModulus majorant)
    (hBudget : budget.LinearFormsDominates (dualMomentBudget length copies))
    (hError : pseudorandomError ≤ 1) (coordinate : Fin length) :
    configurationAverage hModulus (fun point =>
      ∏ item : DualMomentFamilyIndex length copies coordinate,
        (majorant ((dualMomentForm coordinate item).evalMod point) + 1)) ≤
      (2 : ℝ) ^ (copies * length + 2) := by
  classical
  let allForms : Finset (DualMomentFamilyIndex length copies coordinate) := Finset.univ
  have hExpansion : (fun point =>
      ∏ item : DualMomentFamilyIndex length copies coordinate,
        (majorant ((dualMomentForm coordinate item).evalMod point) + 1)) =
      (fun point => ∑ selected ∈ allForms.powerset,
        ∏ item ∈ selected,
          majorant ((dualMomentForm coordinate item).evalMod point)) := by
    funext point
    change (∏ item ∈ allForms,
      (majorant ((dualMomentForm coordinate item).evalMod point) + 1)) = _
    rw [Finset.prod_add]
    simp
  rw [hExpansion, configurationAverage_finset_sum]
  calc
    (∑ selected ∈ allForms.powerset,
        configurationAverage hModulus (fun point =>
          ∏ item ∈ selected,
            majorant ((dualMomentForm coordinate item).evalMod point))) ≤
      ∑ _selected ∈ allForms.powerset, (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro selected hSelected
        exact selectedDualMoment_configurationAverage_le_two hModulus hPseudorandom
          hBudget hError coordinate selected
    _ = (allForms.powerset.card : ℝ) * 2 := by simp
    _ ≤ ((2 ^ (copies * length + 1) : ℕ) : ℝ) * 2 := by
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      exact_mod_cast calc
        allForms.powerset.card = 2 ^ allForms.card := Finset.card_powerset allForms
        _ ≤ 2 ^ (copies * length + 1) :=
          Nat.pow_le_pow_right (by omega)
            (dualMomentFamily_card_le length copies coordinate)
    _ = (2 : ℝ) ^ (copies * length + 2) := by
      rw [show copies * length + 2 = (copies * length + 1) + 1 by omega, pow_succ]
      rw [pow_succ]
      push_cast
      ring

lemma configurationAverage_independentProduct {copies modulus : ℕ}
    (hModulus : 0 < modulus) (function : ZMod modulus → ℝ) :
    configurationAverage hModulus (fun point : Fin copies → ZMod modulus =>
      ∏ copy, function (point copy)) = (zmodAverage hModulus function) ^ copies := by
  induction copies with
  | zero => simp
  | succ copies induction =>
      rw [configurationAverage_succ_fubini]
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [show (fun first => configurationAverage hModulus (fun remaining =>
          function first * ∏ copy, function (remaining copy))) =
          (fun first => function first * configurationAverage hModulus (fun remaining =>
            ∏ copy, function (remaining copy))) by
        funext first
        rw [← configurationAverage_smul]]
      rw [induction]
      rw [show (fun first => function first * zmodAverage hModulus function ^ copies) =
          (fun first => zmodAverage hModulus function ^ copies * function first) by
        funext first
        ring, zmodAverage_smul, pow_succ]

noncomputable def dualAPEnvelope {length modulus : ℕ} (hModulus : 0 < modulus)
    (coordinate : Fin length) (majorant : ZMod modulus → ℝ)
    (value : ZMod modulus) : ℝ :=
  zmodAverage hModulus fun step =>
    ∏ index ∈ Finset.univ.erase coordinate,
      (majorant (value + apOffset coordinate index * step) + 1)

lemma abs_zmodAverage_le_average_abs {modulus : ℕ} (hModulus : 0 < modulus)
    (function : ZMod modulus → ℝ) :
    |zmodAverage hModulus function| ≤
      zmodAverage hModulus (fun value => |function value|) := by
  rw [abs_le]
  constructor
  · have hLower := zmodAverage_mono hModulus (fun value => neg_abs_le (function value))
    rw [show (fun value => -|function value|) =
        (fun value => (-1 : ℝ) * |function value|) by
      funext value
      ring, zmodAverage_smul] at hLower
    simpa using hLower
  · exact zmodAverage_mono hModulus (fun value => le_abs_self (function value))

lemma abs_dualAP_le_envelope {length modulus : ℕ} (hModulus : 0 < modulus)
    (coordinate : Fin length) {majorant : ZMod modulus → ℝ}
    (functions : Fin length → ZMod modulus → ℝ)
    (hFunctions : ∀ index value, |functions index value| ≤ majorant value + 1)
    (value : ZMod modulus) :
    |dualAP hModulus coordinate functions value| ≤
      dualAPEnvelope hModulus coordinate majorant value := by
  calc
    |dualAP hModulus coordinate functions value| ≤
        zmodAverage hModulus (fun step =>
          |∏ index ∈ Finset.univ.erase coordinate,
            functions index (value + apOffset coordinate index * step)|) := by
      exact abs_zmodAverage_le_average_abs hModulus _
    _ ≤ dualAPEnvelope hModulus coordinate majorant value := by
      apply zmodAverage_mono hModulus
      intro step
      rw [Finset.abs_prod]
      apply Finset.prod_le_prod₀
      · intro index hIndex
        exact abs_nonneg _
      · intro index hIndex
        exact hFunctions index _

lemma dualMomentFamily_product_eval {length copies modulus : ℕ}
    (coordinate : Fin length) (majorant : ZMod modulus → ℝ)
    (first : ZMod modulus) (remaining : Fin copies → ZMod modulus) :
    (∏ item : DualMomentFamilyIndex length copies coordinate,
      (majorant ((dualMomentForm coordinate item).evalMod (Fin.cons first remaining)) + 1)) =
      (majorant first + 1) * ∏ copy, ∏ index ∈ Finset.univ.erase coordinate,
        (majorant (first + apOffset coordinate index * remaining copy) + 1) := by
  rw [Fintype.prod_option, Fintype.prod_prod_type]
  simp only [dualMomentForm_evalMod_none, dualMomentForm_evalMod_some]
  congr 1
  apply Fintype.prod_congr
  intro copy
  exact (Finset.prod_subtype (Finset.univ.erase coordinate)
    (fun index => by simp) (fun index =>
      majorant (first + apOffset coordinate index * remaining copy) + 1)).symm

lemma dualMoment_majorantProduct_fubini {length copies modulus : ℕ}
    (hModulus : 0 < modulus) (coordinate : Fin length)
    (majorant : ZMod modulus → ℝ) :
    configurationAverage hModulus (fun point =>
      ∏ item : DualMomentFamilyIndex length copies coordinate,
        (majorant ((dualMomentForm coordinate item).evalMod point) + 1)) =
      zmodAverage hModulus (fun value =>
        (majorant value + 1) *
          dualAPEnvelope hModulus coordinate majorant value ^ copies) := by
  rw [configurationAverage_succ_fubini]
  apply congrArg (zmodAverage hModulus)
  funext value
  rw [show (fun remaining =>
      ∏ item : DualMomentFamilyIndex length copies coordinate,
        (majorant ((dualMomentForm coordinate item).evalMod
          (Fin.cons value remaining)) + 1)) =
      (fun remaining => (majorant value + 1) *
        ∏ copy, ∏ index ∈ Finset.univ.erase coordinate,
          (majorant (value + apOffset coordinate index * remaining copy) + 1)) by
    funext remaining
    exact dualMomentFamily_product_eval coordinate majorant value remaining]
  rw [configurationAverage_smul,
    configurationAverage_independentProduct (function := fun step =>
      ∏ index ∈ Finset.univ.erase coordinate,
        (majorant (value + apOffset coordinate index * step) + 1))]
  rfl

theorem dualAP_weightedMoment_le {length copies modulus : ℕ}
    (hModulus : 0 < modulus) {budget : ComplexityBudget}
    {pseudorandomError : ℝ} {majorant : ZMod modulus → ℝ}
    (hPseudorandom :
      IsPseudorandomWithin length budget pseudorandomError modulus hModulus majorant)
    (hBudget : budget.LinearFormsDominates (dualMomentBudget length copies))
    (hError : pseudorandomError ≤ 1)
    (coordinate : Fin length) (functions : Fin length → ZMod modulus → ℝ)
    (hFunctions : ∀ index value, |functions index value| ≤ majorant value + 1) :
    zmodAverage hModulus (fun value =>
      (majorant value + 1) * |dualAP hModulus coordinate functions value| ^ copies) ≤
      (2 : ℝ) ^ (copies * length + 2) := by
  calc
    zmodAverage hModulus (fun value =>
        (majorant value + 1) * |dualAP hModulus coordinate functions value| ^ copies) ≤
      zmodAverage hModulus (fun value =>
        (majorant value + 1) *
          dualAPEnvelope hModulus coordinate majorant value ^ copies) := by
      apply zmodAverage_mono hModulus
      intro value
      apply mul_le_mul_of_nonneg_left
      · exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_dualAP_le_envelope hModulus coordinate functions hFunctions value) copies
      · linarith [hPseudorandom.majorant_nonnegative value]
    _ = configurationAverage hModulus (fun point =>
        ∏ item : DualMomentFamilyIndex length copies coordinate,
          (majorant ((dualMomentForm coordinate item).evalMod point) + 1)) :=
      (dualMoment_majorantProduct_fubini hModulus coordinate majorant).symm
    _ ≤ (2 : ℝ) ^ (copies * length + 2) :=
      dualMoment_majorantProduct_le hModulus hPseudorandom hBudget hError coordinate

def boundedFunctionBox {length modulus : ℕ} (majorant : ZMod modulus → ℝ) :
    Set (Fin length → ZMod modulus → ℝ) :=
  {functions | ∀ index value, |functions index value| ≤ majorant value + 1}

lemma isCompact_boundedFunctionBox {length modulus : ℕ}
    (majorant : ZMod modulus → ℝ) :
    IsCompact (boundedFunctionBox (length := length) majorant) := by
  have hCompact : IsCompact
      {functions : Fin length → ZMod modulus → ℝ |
        ∀ index value, functions index value ∈
          Set.Icc (-(majorant value + 1)) (majorant value + 1)} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  convert hCompact using 1
  ext functions
  simp only [boundedFunctionBox, Set.mem_setOf_eq, Set.mem_Icc, abs_le]

lemma continuous_dualAP {length modulus : ℕ} (hModulus : 0 < modulus)
    (coordinate : Fin length) :
    Continuous (dualAP hModulus coordinate :
      (Fin length → ZMod modulus → ℝ) → ZMod modulus → ℝ) := by
  apply continuous_pi
  intro value
  simp only [dualAP, zmodAverage, typeAverage]
  fun_prop

def IsBoundedDualGenerator (length : ℕ) {modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) (generator : ZMod modulus → ℝ) : Prop :=
  ∃ (coordinate : Fin length) (functions : Fin length → ZMod modulus → ℝ),
    (∀ index value, |functions index value| ≤ majorant value + 1) ∧
      generator = dualAP hModulus coordinate functions

theorem IsBoundedDualGenerator.weightedMoment_le {length copies modulus : ℕ}
    (hModulus : 0 < modulus) {budget : ComplexityBudget}
    {pseudorandomError : ℝ} {majorant generator : ZMod modulus → ℝ}
    (hPseudorandom :
      IsPseudorandomWithin length budget pseudorandomError modulus hModulus majorant)
    (hBudget : budget.LinearFormsDominates (dualMomentBudget length copies))
    (hError : pseudorandomError ≤ 1)
    (hGenerator : IsBoundedDualGenerator length hModulus majorant generator) :
    zmodAverage hModulus (fun value =>
      (majorant value + 1) * |generator value| ^ copies) ≤
      (2 : ℝ) ^ (copies * length + 2) := by
  obtain ⟨coordinate, functions, hFunctions, rfl⟩ := hGenerator
  exact dualAP_weightedMoment_le hModulus hPseudorandom hBudget hError
    coordinate functions hFunctions

def boundedDualGeneratorSet (length : ℕ) {modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) : Set (ZMod modulus → ℝ) :=
  {generator | IsBoundedDualGenerator length hModulus majorant generator}

lemma isCompact_boundedDualGeneratorSet {length modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) :
    IsCompact (boundedDualGeneratorSet length hModulus majorant) := by
  have hRepresentation : boundedDualGeneratorSet length hModulus majorant =
      ⋃ coordinate : Fin length,
        dualAP hModulus coordinate '' boundedFunctionBox (length := length) majorant := by
    ext generator
    constructor
    · rintro ⟨coordinate, functions, hFunctions, rfl⟩
      exact Set.mem_iUnion.2 ⟨coordinate, ⟨functions, hFunctions, rfl⟩⟩
    · rw [Set.mem_iUnion]
      rintro ⟨coordinate, functions, hFunctions, rfl⟩
      exact ⟨coordinate, functions, hFunctions, rfl⟩
  rw [hRepresentation]
  apply isCompact_iUnion
  intro coordinate
  exact (isCompact_boundedFunctionBox majorant).image (continuous_dualAP hModulus coordinate)

def IsDualTest (length : ℕ) {modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) (test : ZMod modulus → ℝ) : Prop :=
  test = (fun _ => 1) ∨ test = (fun _ => -1) ∨
    ∃ generator, IsBoundedDualGenerator length hModulus majorant generator ∧
      (test = generator ∨ test = fun value => -generator value)

def dualTestSet (length : ℕ) {modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) : Set (ZMod modulus → ℝ) :=
  {test | IsDualTest length hModulus majorant test}

lemma isCompact_dualTestSet {length modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) : IsCompact (dualTestSet length hModulus majorant) := by
  let one : ZMod modulus → ℝ := fun _ => 1
  let negOne : ZMod modulus → ℝ := fun _ => -1
  let negate : (ZMod modulus → ℝ) → (ZMod modulus → ℝ) := fun test value => -test value
  have hNegate : Continuous negate := by
    fun_prop
  have hRepresentation : dualTestSet length hModulus majorant =
      {one, negOne} ∪ (boundedDualGeneratorSet length hModulus majorant ∪
        negate '' boundedDualGeneratorSet length hModulus majorant) := by
    ext test
    simp only [dualTestSet, Set.mem_setOf_eq, IsDualTest, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, boundedDualGeneratorSet, negate, one, negOne]
    aesop
  rw [hRepresentation]
  exact (isCompact_singleton.union isCompact_singleton).union
    ((isCompact_boundedDualGeneratorSet hModulus majorant).union
      ((isCompact_boundedDualGeneratorSet hModulus majorant).image hNegate))

def convexDualTestSet (length : ℕ) {modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) : Set (ZMod modulus → ℝ) :=
  closedConvexHull ℝ (dualTestSet length hModulus majorant)

lemma convex_convexDualTestSet {length modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) : Convex ℝ (convexDualTestSet length hModulus majorant) :=
  convex_closedConvexHull

lemma isCompact_convexDualTestSet {length modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) :
    IsCompact (convexDualTestSet length hModulus majorant) := by
  rw [convexDualTestSet, closedConvexHull_eq_closure_convexHull]
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  exact ((totallyBounded_convexHull).2
    (isCompact_dualTestSet hModulus majorant).totallyBounded).closure

lemma exists_convexDualTest_bound {length modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ test ∈ convexDualTestSet length hModulus majorant,
      ∀ value, |test value| ≤ bound := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  obtain ⟨bound, hBoundPositive, hBound⟩ :=
    (isCompact_convexDualTestSet hModulus majorant).isBounded.exists_pos_norm_le
  refine ⟨bound, hBoundPositive, ?_⟩
  intro test hTest value
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm test value).trans (hBound test hTest)

lemma dualTestSet_subset_convexDualTestSet {length modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) :
    dualTestSet length hModulus majorant ⊆ convexDualTestSet length hModulus majorant :=
  subset_closedConvexHull

noncomputable def weightedMomentFunctional {modulus : ℕ} (hModulus : 0 < modulus)
    (majorant test : ZMod modulus → ℝ) (copies : ℕ) : ℝ :=
  zmodAverage hModulus fun value => (majorant value + 1) * |test value| ^ copies

def weightedMomentSet {modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) (copies : ℕ) (bound : ℝ) :
    Set (ZMod modulus → ℝ) :=
  {test | weightedMomentFunctional hModulus majorant test copies ≤ bound}

lemma weightedMomentFunctional_continuous {modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) (copies : ℕ) :
    Continuous (fun test => weightedMomentFunctional hModulus majorant test copies) := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  simp only [weightedMomentFunctional, zmodAverage, typeAverage]
  fun_prop

lemma abs_combo_pow_le (copies : ℕ) {first second firstWeight secondWeight : ℝ}
    (hFirstWeight : 0 ≤ firstWeight) (hSecondWeight : 0 ≤ secondWeight)
    (hWeights : firstWeight + secondWeight = 1) :
    |firstWeight * first + secondWeight * second| ^ copies ≤
      firstWeight * |first| ^ copies + secondWeight * |second| ^ copies := by
  have hAbs : |firstWeight * first + secondWeight * second| ≤
      firstWeight * |first| + secondWeight * |second| := by
    calc
      |firstWeight * first + secondWeight * second| ≤
          |firstWeight * first| + |secondWeight * second| := abs_add_le _ _
      _ = firstWeight * |first| + secondWeight * |second| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hFirstWeight, abs_of_nonneg hSecondWeight]
  calc
    |firstWeight * first + secondWeight * second| ^ copies ≤
        (firstWeight * |first| + secondWeight * |second|) ^ copies :=
      pow_le_pow_left₀ (abs_nonneg _) hAbs copies
    _ ≤ firstWeight * |first| ^ copies + secondWeight * |second| ^ copies := by
      simpa only [smul_eq_mul] using
        (convexOn_pow copies).2 (abs_nonneg first) (abs_nonneg second)
          hFirstWeight hSecondWeight hWeights

lemma weightedMomentSet_convex {modulus : ℕ} (hModulus : 0 < modulus)
    {majorant : ZMod modulus → ℝ} (hMajorant : ∀ value, 0 ≤ majorant value)
    (copies : ℕ) (bound : ℝ) :
    Convex ℝ (weightedMomentSet hModulus majorant copies bound) := by
  intro first hFirst second hSecond firstWeight secondWeight
    hFirstWeight hSecondWeight hWeights
  change weightedMomentFunctional hModulus majorant
      (firstWeight • first + secondWeight • second) copies ≤ bound
  calc
    weightedMomentFunctional hModulus majorant
        (firstWeight • first + secondWeight • second) copies ≤
      zmodAverage hModulus (fun value => (majorant value + 1) *
        (firstWeight * |first value| ^ copies +
          secondWeight * |second value| ^ copies)) := by
      apply zmodAverage_mono hModulus
      intro value
      apply mul_le_mul_of_nonneg_left
      · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          abs_combo_pow_le copies hFirstWeight hSecondWeight hWeights
      · linarith [hMajorant value]
    _ = firstWeight * weightedMomentFunctional hModulus majorant first copies +
        secondWeight * weightedMomentFunctional hModulus majorant second copies := by
      rw [show (fun value => (majorant value + 1) *
          (firstWeight * |first value| ^ copies +
            secondWeight * |second value| ^ copies)) =
          (fun value => firstWeight * ((majorant value + 1) * |first value| ^ copies) +
            secondWeight * ((majorant value + 1) * |second value| ^ copies)) by
        funext value
        ring, zmodAverage_add, zmodAverage_smul, zmodAverage_smul]
      rfl
    _ ≤ firstWeight * bound + secondWeight * bound :=
      add_le_add (mul_le_mul_of_nonneg_left hFirst hFirstWeight)
        (mul_le_mul_of_nonneg_left hSecond hSecondWeight)
    _ = bound := by rw [← add_mul, hWeights, one_mul]

lemma weightedMomentSet_closed {modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) (copies : ℕ) (bound : ℝ) :
    IsClosed (weightedMomentSet hModulus majorant copies bound) := by
  exact isClosed_Iic.preimage
    (weightedMomentFunctional_continuous hModulus majorant copies)

lemma four_le_dualMomentBound (length copies : ℕ) :
    (4 : ℝ) ≤ (2 : ℝ) ^ (copies * length + 2) := by
  calc
    (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    _ ≤ (2 : ℝ) ^ (copies * length + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)

theorem IsDualTest.weightedMoment_le {length copies modulus : ℕ}
    (hModulus : 0 < modulus) {budget : ComplexityBudget}
    {pseudorandomError : ℝ} {majorant test : ZMod modulus → ℝ}
    (hPseudorandom :
      IsPseudorandomWithin length budget pseudorandomError modulus hModulus majorant)
    (hBudget : budget.LinearFormsDominates (dualMomentBudget length copies))
    (hError : pseudorandomError ≤ 1)
    (hTest : IsDualTest length hModulus majorant test) :
    weightedMomentFunctional hModulus majorant test copies ≤
      (2 : ℝ) ^ (copies * length + 2) := by
  have hMajorantMean : zmodAverage hModulus majorant ≤ 2 := by
    have hNormalized := hPseudorandom.normalized
    rw [abs_le] at hNormalized
    linarith
  rcases hTest with rfl | rfl | ⟨generator, hGenerator, rfl | rfl⟩
  · change zmodAverage hModulus (fun value =>
      (majorant value + 1) * |(1 : ℝ)| ^ copies) ≤ _
    simp only [abs_one, one_pow, mul_one, zmodAverage_add, zmodAverage_const]
    linarith [four_le_dualMomentBound length copies]
  · change zmodAverage hModulus (fun value =>
      (majorant value + 1) * |(-1 : ℝ)| ^ copies) ≤ _
    simp only [abs_neg, abs_one, one_pow, mul_one, zmodAverage_add, zmodAverage_const]
    linarith [four_le_dualMomentBound length copies]
  · exact hGenerator.weightedMoment_le hModulus hPseudorandom hBudget hError
  · simpa only [weightedMomentFunctional, abs_neg] using
      hGenerator.weightedMoment_le hModulus hPseudorandom hBudget hError

theorem convexDualTest_weightedMoment_le {length copies modulus : ℕ}
    (hModulus : 0 < modulus) {budget : ComplexityBudget}
    {pseudorandomError : ℝ} {majorant test : ZMod modulus → ℝ}
    (hPseudorandom :
      IsPseudorandomWithin length budget pseudorandomError modulus hModulus majorant)
    (hBudget : budget.LinearFormsDominates (dualMomentBudget length copies))
    (hError : pseudorandomError ≤ 1)
    (hTest : test ∈ convexDualTestSet length hModulus majorant) :
    weightedMomentFunctional hModulus majorant test copies ≤
      (2 : ℝ) ^ (copies * length + 2) := by
  let bound := (2 : ℝ) ^ (copies * length + 2)
  let admissibleSet := weightedMomentSet hModulus majorant copies bound
  have hBaseSubset : dualTestSet length hModulus majorant ⊆ admissibleSet := by
    intro baseTest hBaseTest
    exact hBaseTest.weightedMoment_le hModulus hPseudorandom hBudget hError
  exact closedConvexHull_min hBaseSubset
    (weightedMomentSet_convex hModulus hPseudorandom.majorant_nonnegative copies bound)
    (weightedMomentSet_closed hModulus majorant copies bound) hTest

def IsDualProductTest (length productBudget : ℕ) {modulus : ℕ}
    (hModulus : 0 < modulus) (majorant : ZMod modulus → ℝ)
    (test : ZMod modulus → ℝ) : Prop :=
  ∃ (terms : ℕ) (factors : Fin terms → ZMod modulus → ℝ),
    terms ≤ productBudget ∧
      (∀ index, IsDualTest length hModulus majorant (factors index)) ∧
        (test = (fun value => ∏ index, factors index value) ∨
          test = (fun value => -(∏ index, factors index value)))

lemma isDualTest_one {length modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) :
    IsDualTest length hModulus majorant (fun _ => 1) := by
  exact Or.inl rfl

lemma isDualTest_neg_one {length modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) :
    IsDualTest length hModulus majorant (fun _ => -1) := by
  exact Or.inr (Or.inl rfl)

lemma IsBoundedDualGenerator.isDualTest {length modulus : ℕ} (hModulus : 0 < modulus)
    {majorant : ZMod modulus → ℝ} {generator : ZMod modulus → ℝ}
    (hGenerator : IsBoundedDualGenerator length hModulus majorant generator) :
    IsDualTest length hModulus majorant generator := by
  exact Or.inr (Or.inr ⟨generator, hGenerator, Or.inl rfl⟩)

lemma IsDualTest.neg {length modulus : ℕ} {hModulus : 0 < modulus}
    {majorant : ZMod modulus → ℝ} {test : ZMod modulus → ℝ}
    (hTest : IsDualTest length hModulus majorant test) :
    IsDualTest length hModulus majorant (fun value => -test value) := by
  rcases hTest with hTest | hTest | ⟨generator, hGenerator, hTest | hTest⟩
  · right; left
    funext value
    rw [hTest]
  · left
    funext value
    rw [hTest]
    simp
  · exact Or.inr (Or.inr ⟨generator, hGenerator, Or.inr (by rw [hTest])⟩)
  · refine Or.inr (Or.inr ⟨generator, hGenerator, Or.inl ?_⟩)
    funext value
    rw [hTest]
    exact neg_neg _

lemma isDualProductTest_one {length productBudget modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) :
    IsDualProductTest length productBudget hModulus majorant (fun _ => 1) := by
  refine ⟨0, Fin.elim0, Nat.zero_le _, fun index => Fin.elim0 index, Or.inl ?_⟩
  funext value
  simp

lemma IsDualTest.isDualProductTest {length productBudget modulus : ℕ}
    {hModulus : 0 < modulus} {majorant test : ZMod modulus → ℝ}
    (hBudget : 1 ≤ productBudget) (hTest : IsDualTest length hModulus majorant test) :
    IsDualProductTest length productBudget hModulus majorant test := by
  refine ⟨1, ![test], hBudget, ?_, Or.inl ?_⟩
  · intro index
    fin_cases index
    simpa using hTest
  · funext value
    simp

lemma IsDualProductTest.neg {length productBudget modulus : ℕ} {hModulus : 0 < modulus}
    {majorant test : ZMod modulus → ℝ}
    (hTest : IsDualProductTest length productBudget hModulus majorant test) :
    IsDualProductTest length productBudget hModulus majorant (fun value => -test value) := by
  obtain ⟨terms, factors, hTerms, hFactors, hTest | hTest⟩ := hTest
  · refine ⟨terms, factors, hTerms, hFactors, Or.inr ?_⟩
    funext value
    rw [hTest]
  · refine ⟨terms, factors, hTerms, hFactors, Or.inl ?_⟩
    funext value
    rw [hTest]
    simp

lemma isDualProductTest_product {length productBudget modulus terms : ℕ}
    (hModulus : 0 < modulus) (majorant : ZMod modulus → ℝ)
    (factors : Fin terms → ZMod modulus → ℝ) (hTerms : terms ≤ productBudget)
    (hFactors : ∀ index, IsDualTest length hModulus majorant (factors index)) :
    IsDualProductTest length productBudget hModulus majorant
      (fun value => ∏ index, factors index value) :=
  ⟨terms, factors, hTerms, hFactors, Or.inl rfl⟩

lemma IsDualTest.pow_isDualProductTest {length productBudget modulus exponent : ℕ}
    {hModulus : 0 < modulus} {majorant test : ZMod modulus → ℝ}
    (hExponent : exponent ≤ productBudget)
    (hTest : IsDualTest length hModulus majorant test) :
    IsDualProductTest length productBudget hModulus majorant
      (fun value => test value ^ exponent) := by
  refine ⟨exponent, fun _ => test, hExponent, fun _ => hTest, Or.inl ?_⟩
  funext value
  simp

def DualProductControlAt (length productBudget : ℕ) {modulus : ℕ}
    (hModulus : 0 < modulus) (majorant : ZMod modulus → ℝ) (error : ℝ) : Prop :=
  ∀ test, IsDualProductTest length productBudget hModulus majorant test →
    |zmodAverage hModulus (fun value => (majorant value - 1) * test value)| ≤ error

lemma DualProductControlAt.power {length productBudget modulus exponent : ℕ}
    {hModulus : 0 < modulus} {majorant test : ZMod modulus → ℝ} {error : ℝ}
    (hControl : DualProductControlAt length productBudget hModulus majorant error)
    (hExponent : exponent ≤ productBudget)
    (hTest : IsDualTest length hModulus majorant test) :
    |zmodAverage hModulus (fun value =>
      (majorant value - 1) * test value ^ exponent)| ≤ error :=
  hControl _ (hTest.pow_isDualProductTest hExponent)

lemma zmodAverage_finset_sum {index : Type*} {modulus : ℕ} (hModulus : 0 < modulus)
    (indices : Finset index) (functions : index → ZMod modulus → ℝ) :
    zmodAverage hModulus (fun value => ∑ index ∈ indices, functions index value) =
      ∑ index ∈ indices, zmodAverage hModulus (functions index) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp
  | @insert index indices hIndex induction =>
      simp only [Finset.sum_insert hIndex]
      change zmodAverage hModulus
        (fun value => functions index value + ∑ item ∈ indices, functions item value) = _
      rw [zmodAverage_add, induction]

noncomputable def polynomialCoefficientMass (polynomial : ℝ[X]) : ℝ :=
  ∑ exponent ∈ polynomial.support, |polynomial.coeff exponent|

def PolynomialCorrelationControlAt (length : ℕ) {modulus : ℕ}
    (hModulus : 0 < modulus) (majorant : ZMod modulus → ℝ)
    (polynomial : ℝ[X]) (error : ℝ) : Prop :=
  ∀ test, test ∈ convexDualTestSet length hModulus majorant →
    |zmodAverage hModulus (fun value =>
      (majorant value - 1) * polynomial.eval (test value))| ≤ error

lemma polynomialCoefficientMass_nonnegative (polynomial : ℝ[X]) :
    0 ≤ polynomialCoefficientMass polynomial :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem basePolynomialCorrelation_of_dualProductControl
    {length productBudget modulus : ℕ} {hModulus : 0 < modulus}
    {majorant test : ZMod modulus → ℝ} {error : ℝ} (polynomial : ℝ[X])
    (hError : 0 ≤ error)
    (hDegree : polynomial.natDegree ≤ productBudget)
    (hControl : DualProductControlAt length productBudget hModulus majorant error)
    (hTest : IsDualTest length hModulus majorant test) :
    |zmodAverage hModulus (fun value =>
      (majorant value - 1) * polynomial.eval (test value))| ≤
        polynomialCoefficientMass polynomial * error := by
  classical
  have hPower : ∀ exponent ∈ polynomial.support,
      |zmodAverage hModulus (fun value =>
        (majorant value - 1) * test value ^ exponent)| ≤ error := by
    intro exponent hExponent
    apply hControl.power _ hTest
    exact (Polynomial.le_natDegree_of_mem_supp exponent hExponent).trans hDegree
  have hExpansion :
      zmodAverage hModulus (fun value =>
          (majorant value - 1) * polynomial.eval (test value)) =
        ∑ exponent ∈ polynomial.support, polynomial.coeff exponent *
          zmodAverage hModulus (fun value =>
            (majorant value - 1) * test value ^ exponent) := by
    rw [show (fun value => (majorant value - 1) * polynomial.eval (test value)) =
        (fun value => ∑ exponent ∈ polynomial.support,
          polynomial.coeff exponent *
            ((majorant value - 1) * test value ^ exponent)) by
      funext value
      rw [Polynomial.eval_eq_sum]
      rw [Polynomial.sum_def, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro exponent hExponent
      ring]
    rw [zmodAverage_finset_sum]
    apply Finset.sum_congr rfl
    intro exponent hExponent
    rw [show (fun value => polynomial.coeff exponent *
        ((majorant value - 1) * test value ^ exponent)) =
      (fun value => polynomial.coeff exponent *
        ((majorant value - 1) * test value ^ exponent)) by rfl,
      zmodAverage_smul]
  rw [hExpansion]
  calc
    |∑ exponent ∈ polynomial.support, polynomial.coeff exponent *
        zmodAverage hModulus (fun value =>
          (majorant value - 1) * test value ^ exponent)| ≤
      ∑ exponent ∈ polynomial.support,
        |polynomial.coeff exponent * zmodAverage hModulus (fun value =>
          (majorant value - 1) * test value ^ exponent)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ exponent ∈ polynomial.support, |polynomial.coeff exponent| * error := by
      apply Finset.sum_le_sum
      intro exponent hExponent
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hPower exponent hExponent) (abs_nonneg _)
    _ = polynomialCoefficientMass polynomial * error := by
      rw [polynomialCoefficientMass, Finset.sum_mul]

def functionListProduct {modulus : ℕ} (factors : List (ZMod modulus → ℝ)) :
    ZMod modulus → ℝ := fun value => (factors.map fun factor => factor value).prod

lemma functionListProduct_nil {modulus : ℕ} :
    functionListProduct ([] : List (ZMod modulus → ℝ)) = fun _ => 1 := by
  funext value
  simp [functionListProduct]

lemma functionListProduct_cons {modulus : ℕ} (factor : ZMod modulus → ℝ)
    (factors : List (ZMod modulus → ℝ)) :
    functionListProduct (factor :: factors) =
      fun value => factor value * functionListProduct factors value := by
  funext value
  simp [functionListProduct]

lemma functionListProduct_append {modulus : ℕ}
    (first second : List (ZMod modulus → ℝ)) :
    functionListProduct (first ++ second) =
      fun value => functionListProduct first value * functionListProduct second value := by
  funext value
  simp [functionListProduct, List.map_append, List.prod_append]

lemma isDualProductTest_functionListProduct {length productBudget modulus : ℕ}
    {hModulus : 0 < modulus} {majorant : ZMod modulus → ℝ}
    (factors : List (ZMod modulus → ℝ)) (hLength : factors.length ≤ productBudget)
    (hFactors : ∀ factor ∈ factors, IsDualTest length hModulus majorant factor) :
    IsDualProductTest length productBudget hModulus majorant
      (functionListProduct factors) := by
  let indexedFactors : Fin factors.length → ZMod modulus → ℝ := fun index => factors.get index
  refine ⟨factors.length, indexedFactors, hLength, ?_, Or.inl ?_⟩
  · intro index
    exact hFactors _ (List.get_mem factors index)
  · funext value
    simpa [functionListProduct, indexedFactors] using
      (Fin.prod_univ_fun_getElem factors (fun factor => factor value)).symm

lemma DualProductControlAt.controls_functionListProduct {length productBudget modulus : ℕ}
    {hModulus : 0 < modulus} {majorant : ZMod modulus → ℝ} {error : ℝ}
    (hControl : DualProductControlAt length productBudget hModulus majorant error)
    (factors : List (ZMod modulus → ℝ)) (hLength : factors.length ≤ productBudget)
    (hFactors : ∀ factor ∈ factors, IsDualTest length hModulus majorant factor) :
    |zmodAverage hModulus (fun value =>
      (majorant value - 1) * functionListProduct factors value)| ≤ error :=
  hControl _ (isDualProductTest_functionListProduct factors hLength hFactors)

lemma mixedCorrelation_cons_comm {modulus : ℕ} (hModulus : 0 < modulus)
    (majorant factor : ZMod modulus → ℝ)
    (first second : List (ZMod modulus → ℝ)) :
    zmodAverage hModulus (fun value => (majorant value - 1) *
        functionListProduct (factor :: (first ++ second)) value) =
      zmodAverage hModulus (fun value => (majorant value - 1) *
        functionListProduct (first ++ factor :: second) value) := by
  congr 1
  funext value
  simp only [functionListProduct_cons, functionListProduct_append]
  ring

noncomputable def headCorrelationLinear {modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) (factors : List (ZMod modulus → ℝ)) :
    (ZMod modulus → ℝ) →ₗ[ℝ] ℝ where
  toFun factor := zmodAverage hModulus fun value =>
    (majorant value - 1) * factor value * functionListProduct factors value
  map_add' first second := by
    rw [show (fun value => (majorant value - 1) * (first + second) value *
        functionListProduct factors value) =
      (fun value => (majorant value - 1) * first value * functionListProduct factors value +
        (majorant value - 1) * second value * functionListProduct factors value) by
      funext value
      simp only [Pi.add_apply]
      ring, zmodAverage_add]
  map_smul' scalar factor := by
    rw [show (fun value => (majorant value - 1) * (scalar • factor) value *
        functionListProduct factors value) =
      (fun value => scalar * ((majorant value - 1) * factor value *
        functionListProduct factors value)) by
      funext value
      simp only [Pi.smul_apply, smul_eq_mul]
      ring, zmodAverage_smul]
    simp only [RingHom.id_apply, smul_eq_mul]

lemma headCorrelationLinear_apply {modulus : ℕ} (hModulus : 0 < modulus)
    (majorant factor : ZMod modulus → ℝ) (factors : List (ZMod modulus → ℝ)) :
    headCorrelationLinear hModulus majorant factors factor =
      zmodAverage hModulus (fun value => (majorant value - 1) *
        functionListProduct (factor :: factors) value) := by
  change zmodAverage hModulus (fun value =>
    (majorant value - 1) * factor value * functionListProduct factors value) = _
  congr 1
  funext value
  rw [functionListProduct_cons]
  ring

theorem DualProductControlAt.closedConvexHull_list
    {length productBudget modulus : ℕ} {hModulus : 0 < modulus}
    {majorant : ZMod modulus → ℝ} {error : ℝ}
    (hControl : DualProductControlAt length productBudget hModulus majorant error)
    (hError : 0 ≤ error)
    (convexFactors baseFactors : List (ZMod modulus → ℝ))
    (hConvexFactors : ∀ factor ∈ convexFactors,
      factor ∈ convexDualTestSet length hModulus majorant)
    (hBaseFactors : ∀ factor ∈ baseFactors,
      IsDualTest length hModulus majorant factor)
    (hLength : convexFactors.length + baseFactors.length ≤ productBudget) :
    |zmodAverage hModulus (fun value => (majorant value - 1) *
      functionListProduct (convexFactors ++ baseFactors) value)| ≤ error := by
  induction convexFactors generalizing baseFactors with
  | nil =>
      simpa using hControl.controls_functionListProduct baseFactors
        (by simpa using hLength) hBaseFactors
  | cons factor convexFactors induction =>
      let remainingFactors := convexFactors ++ baseFactors
      let correlation := headCorrelationLinear hModulus majorant remainingFactors
      let admissibleSet : Set (ZMod modulus → ℝ) := correlation ⁻¹' Set.Icc (-error) error
      have hCorrelationContinuous : Continuous correlation := by
        letI : NeZero modulus := ⟨hModulus.ne'⟩
        exact correlation.continuous_of_finiteDimensional
      have hAdmissibleConvex : Convex ℝ admissibleSet :=
        (convex_Icc (-error) error).linear_preimage correlation
      have hAdmissibleClosed : IsClosed admissibleSet :=
        isClosed_Icc.preimage hCorrelationContinuous
      have hBaseSubset : dualTestSet length hModulus majorant ⊆ admissibleSet := by
        intro baseFactor hBaseFactor
        have hInduction := induction (baseFactor :: baseFactors)
          (fun item hItem => hConvexFactors item (by simp [hItem]))
          (by
            intro item hItem
            simp only [List.mem_cons] at hItem
            rcases hItem with rfl | hItem
            · exact hBaseFactor
            · exact hBaseFactors item hItem)
          (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hLength)
        have hReordered :
            zmodAverage hModulus (fun value => (majorant value - 1) *
                functionListProduct (baseFactor :: remainingFactors) value) =
              zmodAverage hModulus (fun value => (majorant value - 1) *
                functionListProduct (convexFactors ++ baseFactor :: baseFactors) value) := by
          exact mixedCorrelation_cons_comm hModulus majorant baseFactor convexFactors baseFactors
        change correlation baseFactor ∈ Set.Icc (-error) error
        rw [Set.mem_Icc, ← abs_le]
        rw [headCorrelationLinear_apply, hReordered]
        exact hInduction
      have hFactorConvex : factor ∈ convexDualTestSet length hModulus majorant :=
        hConvexFactors factor (by simp)
      have hFactorAdmissible : factor ∈ admissibleSet :=
        closedConvexHull_min hBaseSubset hAdmissibleConvex hAdmissibleClosed hFactorConvex
      have hAbsolute : |correlation factor| ≤ error := (abs_le.mpr hFactorAdmissible)
      rw [headCorrelationLinear_apply] at hAbsolute
      simpa only [remainingFactors, List.cons_append] using hAbsolute

lemma functionListProduct_replicate {modulus exponent : ℕ}
    (test : ZMod modulus → ℝ) :
    functionListProduct (List.replicate exponent test) =
      fun value => test value ^ exponent := by
  funext value
  simp [functionListProduct]

lemma DualProductControlAt.closedConvexHull_power
    {length productBudget modulus exponent : ℕ} {hModulus : 0 < modulus}
    {majorant test : ZMod modulus → ℝ} {error : ℝ}
    (hControl : DualProductControlAt length productBudget hModulus majorant error)
    (hError : 0 ≤ error) (hExponent : exponent ≤ productBudget)
    (hTest : test ∈ convexDualTestSet length hModulus majorant) :
    |zmodAverage hModulus (fun value =>
      (majorant value - 1) * test value ^ exponent)| ≤ error := by
  have hList := hControl.closedConvexHull_list hError
    (List.replicate exponent test) []
    (by
      intro factor hFactor
      exact List.eq_of_mem_replicate hFactor ▸ hTest)
    (by simp) (by simpa using hExponent)
  simpa only [List.append_nil, functionListProduct_replicate] using hList

theorem polynomialCorrelation_of_dualProductControl
    {length productBudget modulus : ℕ} {hModulus : 0 < modulus}
    {majorant : ZMod modulus → ℝ} {error : ℝ} (polynomial : ℝ[X])
    (hError : 0 ≤ error)
    (hDegree : polynomial.natDegree ≤ productBudget)
    (hControl : DualProductControlAt length productBudget hModulus majorant error) :
    PolynomialCorrelationControlAt length hModulus majorant polynomial
      (polynomialCoefficientMass polynomial * error) := by
  intro test hTest
  classical
  have hPower : ∀ exponent ∈ polynomial.support,
      |zmodAverage hModulus (fun value =>
        (majorant value - 1) * test value ^ exponent)| ≤ error := by
    intro exponent hExponent
    apply hControl.closedConvexHull_power hError _ hTest
    exact (Polynomial.le_natDegree_of_mem_supp exponent hExponent).trans hDegree
  have hExpansion :
      zmodAverage hModulus (fun value =>
          (majorant value - 1) * polynomial.eval (test value)) =
        ∑ exponent ∈ polynomial.support, polynomial.coeff exponent *
          zmodAverage hModulus (fun value =>
            (majorant value - 1) * test value ^ exponent) := by
    rw [show (fun value => (majorant value - 1) * polynomial.eval (test value)) =
        (fun value => ∑ exponent ∈ polynomial.support,
          polynomial.coeff exponent *
            ((majorant value - 1) * test value ^ exponent)) by
      funext value
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro exponent hExponent
      ring]
    rw [zmodAverage_finset_sum]
    apply Finset.sum_congr rfl
    intro exponent hExponent
    rw [zmodAverage_smul]
  rw [hExpansion]
  calc
    |∑ exponent ∈ polynomial.support, polynomial.coeff exponent *
        zmodAverage hModulus (fun value =>
          (majorant value - 1) * test value ^ exponent)| ≤
      ∑ exponent ∈ polynomial.support,
        |polynomial.coeff exponent * zmodAverage hModulus (fun value =>
          (majorant value - 1) * test value ^ exponent)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ exponent ∈ polynomial.support, |polynomial.coeff exponent| * error := by
      apply Finset.sum_le_sum
      intro exponent hExponent
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hPower exponent hExponent) (abs_nonneg _)
    _ = polynomialCoefficientMass polynomial * error := by
      rw [polynomialCoefficientMass, Finset.sum_mul]

def Discrepancy (length : ℕ) {modulus : ℕ} (hModulus : 0 < modulus)
    (majorant first second : ZMod modulus → ℝ) (tolerance : ℝ) : Prop :=
  ∀ test, IsDualTest length hModulus majorant test →
    |zmodAverage hModulus (fun value => (first value - second value) * test value)| ≤ tolerance

structure IsDenseModel (length : ℕ) {modulus : ℕ} (hModulus : 0 < modulus)
    (majorant sparse : ZMod modulus → ℝ) (density tolerance : ℝ)
    (model : ZMod modulus → ℝ) : Prop where
  nonnegative : ∀ value, 0 ≤ model value
  bounded : ∀ value, model value ≤ 1
  dense : density / 2 ≤ zmodAverage hModulus model
  discrepancy : Discrepancy length hModulus majorant sparse model tolerance

def modelCube (modulus : ℕ) : Set (ZMod modulus → ℝ) :=
  {model | ∀ value, model value ∈ Set.Icc 0 1}

lemma modelCube_nonempty (modulus : ℕ) : (modelCube modulus).Nonempty := by
  refine ⟨fun _ => 0, ?_⟩
  intro value
  exact ⟨le_rfl, zero_le_one⟩

lemma convex_modelCube (modulus : ℕ) : Convex ℝ (modelCube modulus) := by
  intro first hFirst second hSecond firstWeight secondWeight hFirstWeight hSecondWeight hWeights
  intro value
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1 (hFirst value) (hSecond value)
      hFirstWeight hSecondWeight hWeights)

lemma isCompact_modelCube (modulus : ℕ) : IsCompact (modelCube modulus) := by
  simpa only [modelCube, Set.mem_setOf_eq] using
    (isCompact_pi_infinite fun _ : ZMod modulus => isCompact_Icc)

noncomputable def averagePairingLinear {modulus : ℕ} (hModulus : 0 < modulus)
    (weight : ZMod modulus → ℝ) : (ZMod modulus → ℝ) →ₗ[ℝ] ℝ where
  toFun function := zmodAverage hModulus fun value => function value * weight value
  map_add' first second := by
    rw [show (fun value => (first + second) value * weight value) =
        (fun value => first value * weight value + second value * weight value) by
      funext value
      simp only [Pi.add_apply]
      ring]
    exact zmodAverage_add hModulus _ _
  map_smul' scalar function := by
    rw [show (fun value => (scalar • function) value * weight value) =
        (fun value => scalar * (function value * weight value)) by
      funext value
      simp only [Pi.smul_apply, smul_eq_mul]
      ring]
    exact zmodAverage_smul hModulus scalar _

noncomputable def averagePairing {modulus : ℕ} (hModulus : 0 < modulus)
    (first second : ZMod modulus → ℝ) : ℝ :=
  averagePairingLinear hModulus second first

lemma averagePairing_comm {modulus : ℕ} (hModulus : 0 < modulus)
    (first second : ZMod modulus → ℝ) :
    averagePairing hModulus first second = averagePairing hModulus second first := by
  change zmodAverage hModulus (fun value => first value * second value) =
    zmodAverage hModulus (fun value => second value * first value)
  congr 1
  funext value
  exact mul_comm _ _

lemma continuous_averagePairing_left {modulus : ℕ} (hModulus : 0 < modulus)
    (weight : ZMod modulus → ℝ) :
    Continuous (fun function => averagePairing hModulus function weight) := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  exact (averagePairingLinear hModulus weight).continuous_of_finiteDimensional

lemma continuous_averagePairing_right {modulus : ℕ} (hModulus : 0 < modulus)
    (function : ZMod modulus → ℝ) :
    Continuous (fun weight => averagePairing hModulus function weight) := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  simpa only [averagePairing_comm hModulus function] using
    continuous_averagePairing_left hModulus function

noncomputable def denseModelPayoff {modulus : ℕ} (hModulus : 0 < modulus)
    (sparse model test : ZMod modulus → ℝ) : ℝ :=
  averagePairing hModulus sparse test - averagePairing hModulus model test

lemma denseModelPayoff_affine_model {modulus : ℕ} (hModulus : 0 < modulus)
    (sparse first second test : ZMod modulus → ℝ) (firstWeight secondWeight : ℝ)
    (hWeights : firstWeight + secondWeight = 1) :
    denseModelPayoff hModulus sparse
        (firstWeight • first + secondWeight • second) test =
      firstWeight * denseModelPayoff hModulus sparse first test +
        secondWeight * denseModelPayoff hModulus sparse second test := by
  let pairing := averagePairingLinear hModulus test
  change pairing sparse - pairing (firstWeight • first + secondWeight • second) =
    firstWeight * (pairing sparse - pairing first) +
      secondWeight * (pairing sparse - pairing second)
  rw [map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  calc
    pairing sparse - (firstWeight * pairing first + secondWeight * pairing second) =
        (firstWeight + secondWeight) * pairing sparse -
          (firstWeight * pairing first + secondWeight * pairing second) := by rw [hWeights]; ring
    _ = firstWeight * (pairing sparse - pairing first) +
        secondWeight * (pairing sparse - pairing second) := by ring

lemma denseModelPayoff_affine_test {modulus : ℕ} (hModulus : 0 < modulus)
    (sparse model first second : ZMod modulus → ℝ) (firstWeight secondWeight : ℝ) :
    denseModelPayoff hModulus sparse model
        (firstWeight • first + secondWeight • second) =
      firstWeight * denseModelPayoff hModulus sparse model first +
        secondWeight * denseModelPayoff hModulus sparse model second := by
  simp only [denseModelPayoff]
  rw [averagePairing_comm hModulus sparse, averagePairing_comm hModulus model,
    averagePairing_comm hModulus sparse, averagePairing_comm hModulus model,
    averagePairing_comm hModulus sparse, averagePairing_comm hModulus model]
  let sparsePairing := averagePairingLinear hModulus sparse
  let modelPairing := averagePairingLinear hModulus model
  change sparsePairing (firstWeight • first + secondWeight • second) -
      modelPairing (firstWeight • first + secondWeight • second) =
    firstWeight * (sparsePairing first - modelPairing first) +
      secondWeight * (sparsePairing second - modelPairing second)
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  ring

lemma continuous_denseModelPayoff_model {modulus : ℕ} (hModulus : 0 < modulus)
    (sparse test : ZMod modulus → ℝ) :
    Continuous (fun model => denseModelPayoff hModulus sparse model test) := by
  exact continuous_const.sub (continuous_averagePairing_left hModulus test)

lemma continuous_denseModelPayoff_test {modulus : ℕ} (hModulus : 0 < modulus)
    (sparse model : ZMod modulus → ℝ) :
    Continuous (denseModelPayoff hModulus sparse model) := by
  exact (continuous_averagePairing_right hModulus sparse).sub
    (continuous_averagePairing_right hModulus model)

lemma quasiconvexOn_denseModelPayoff_model {modulus : ℕ} (hModulus : 0 < modulus)
    (sparse test : ZMod modulus → ℝ) :
    QuasiconvexOn ℝ (modelCube modulus)
      (fun model => denseModelPayoff hModulus sparse model test) := by
  apply ConvexOn.quasiconvexOn
  refine ⟨convex_modelCube modulus, ?_⟩
  intro first hFirst second hSecond firstWeight secondWeight hFirstWeight hSecondWeight hWeights
  change denseModelPayoff hModulus sparse
      (firstWeight • first + secondWeight • second) test ≤
    firstWeight * denseModelPayoff hModulus sparse first test +
      secondWeight * denseModelPayoff hModulus sparse second test
  rw [denseModelPayoff_affine_model hModulus sparse first second test
    firstWeight secondWeight hWeights]

lemma quasiconcaveOn_denseModelPayoff_test {length modulus : ℕ} (hModulus : 0 < modulus)
    (majorant sparse model : ZMod modulus → ℝ) :
    QuasiconcaveOn ℝ (convexDualTestSet length hModulus majorant)
      (denseModelPayoff hModulus sparse model) := by
  apply ConcaveOn.quasiconcaveOn
  refine ⟨convex_convexDualTestSet hModulus majorant, ?_⟩
  intro first hFirst second hSecond firstWeight secondWeight hFirstWeight hSecondWeight hWeights
  change firstWeight * denseModelPayoff hModulus sparse model first +
      secondWeight * denseModelPayoff hModulus sparse model second ≤
    denseModelPayoff hModulus sparse model
      (firstWeight • first + secondWeight • second)
  rw [denseModelPayoff_affine_test]

lemma denseModelPayoff_eq_average {modulus : ℕ} (hModulus : 0 < modulus)
    (sparse model test : ZMod modulus → ℝ) :
    denseModelPayoff hModulus sparse model test =
      zmodAverage hModulus (fun value => (sparse value - model value) * test value) := by
  change zmodAverage hModulus (fun value => sparse value * test value) -
      zmodAverage hModulus (fun value => model value * test value) = _
  rw [← zmodAverage_sub]
  congr 1
  funext value
  ring

lemma denseModelPayoff_neg_test {modulus : ℕ} (hModulus : 0 < modulus)
    (sparse model test : ZMod modulus → ℝ) :
    denseModelPayoff hModulus sparse model (fun value => -test value) =
      -denseModelPayoff hModulus sparse model test := by
  rw [denseModelPayoff_eq_average, denseModelPayoff_eq_average]
  rw [show (fun value => (sparse value - model value) * -test value) =
      (fun value => (-1 : ℝ) * ((sparse value - model value) * test value)) by
    funext value
    ring]
  rw [zmodAverage_smul]
  ring

lemma discrepancy_iff_payoff {length modulus : ℕ} (hModulus : 0 < modulus)
    (majorant sparse model : ZMod modulus → ℝ) (tolerance : ℝ) :
    Discrepancy length hModulus majorant sparse model tolerance ↔
      ∀ test, IsDualTest length hModulus majorant test →
        |denseModelPayoff hModulus sparse model test| ≤ tolerance := by
  simp only [Discrepancy, denseModelPayoff_eq_average]

def positivePartFunction {modulus : ℕ} (test : ZMod modulus → ℝ) :
    ZMod modulus → ℝ := fun value => max (test value) 0

noncomputable def positiveIndicator {modulus : ℕ} (test : ZMod modulus → ℝ) :
    ZMod modulus → ℝ := fun value => if 0 < test value then 1 else 0

lemma positiveIndicator_mem_modelCube {modulus : ℕ} (test : ZMod modulus → ℝ) :
    positiveIndicator test ∈ modelCube modulus := by
  intro value
  by_cases hPositive : 0 < test value
  · simp [positiveIndicator, hPositive]
  · simp [positiveIndicator, hPositive]

lemma denseModelPayoff_positiveIndicator_le {modulus : ℕ} (hModulus : 0 < modulus)
    {majorant sparse : ZMod modulus → ℝ} (test : ZMod modulus → ℝ)
    (hSparseNonnegative : ∀ value, 0 ≤ sparse value)
    (hSparseMajorized : ∀ value, sparse value ≤ majorant value) :
    denseModelPayoff hModulus sparse (positiveIndicator test) test ≤
      averagePairing hModulus (fun value => majorant value - 1) (positivePartFunction test) := by
  rw [denseModelPayoff_eq_average, averagePairing]
  apply zmodAverage_mono
  intro value
  by_cases hPositive : 0 < test value
  · simp only [positiveIndicator, hPositive, if_true, positivePartFunction,
      max_eq_left hPositive.le]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right (hSparseMajorized value) 1) hPositive.le
  · have hNonpositive : test value ≤ 0 := le_of_not_gt hPositive
    simp only [positiveIndicator, hPositive, if_false, positivePartFunction,
      max_eq_right hNonpositive, mul_zero]
    simpa only [sub_zero] using
      mul_nonpos_of_nonneg_of_nonpos (hSparseNonnegative value) hNonpositive

def PositivePartControlAt (length : ℕ) {modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) (error : ℝ) : Prop :=
  ∀ test, test ∈ convexDualTestSet length hModulus majorant →
    averagePairing hModulus (fun value => majorant value - 1)
      (positivePartFunction test) ≤ error

theorem exists_polynomialControl_implies_positivePartControl {length modulus : ℕ}
    (hModulus : 0 < modulus) {majorant : ZMod modulus → ℝ} {tolerance : ℝ}
    (hTolerance : 0 < tolerance)
    (hMajorantNonnegative : ∀ value, 0 ≤ majorant value)
    (hMajorantMean : zmodAverage hModulus majorant ≤ 2) :
    ∃ polynomial : ℝ[X],
      PolynomialCorrelationControlAt length hModulus majorant polynomial (tolerance / 4) →
        PositivePartControlAt length hModulus majorant tolerance := by
  obtain ⟨bound, hBoundPositive, hBound⟩ :=
    exists_convexDualTest_bound hModulus majorant
  have hContinuous : ContinuousOn (fun value : ℝ => max value 0) (Set.Icc (-bound) bound) :=
    (continuous_id.max continuous_const).continuousOn
  obtain ⟨polynomial, hPolynomial⟩ := exists_polynomial_near_of_continuousOn
    (-bound) bound (fun value : ℝ => max value 0) hContinuous (tolerance / 12) (by positivity)
  refine ⟨polynomial, ?_⟩
  intro hPolynomialControl test hTest
  let difference : ZMod modulus → ℝ := fun value =>
    (majorant value - 1) *
      (positivePartFunction test value - polynomial.eval (test value))
  have hDifferencePointwise : ∀ value,
      |difference value| ≤ (majorant value + 1) * (tolerance / 12) := by
    intro value
    have hTestInterval : test value ∈ Set.Icc (-bound) bound :=
      (abs_le.mp (hBound test hTest value))
    have hApproximation := hPolynomial (test value) hTestInterval
    have hApproximation' :
        |max (test value) 0 - polynomial.eval (test value)| ≤ tolerance / 12 := by
      simpa only [abs_sub_comm] using hApproximation.le
    have hMajorantAbs : |majorant value - 1| ≤ majorant value + 1 := by
      calc
        |majorant value - 1| ≤ |majorant value| + |(1 : ℝ)| := abs_sub _ _
        _ = majorant value + 1 := by simp [abs_of_nonneg (hMajorantNonnegative value)]
    dsimp only [difference, positivePartFunction]
    rw [abs_mul]
    exact mul_le_mul hMajorantAbs hApproximation' (abs_nonneg _)
      (by linarith [hMajorantNonnegative value])
  have hDifferenceAverage :
      |zmodAverage hModulus difference| ≤ tolerance / 4 := by
    calc
      |zmodAverage hModulus difference| ≤
          zmodAverage hModulus (fun value => |difference value|) :=
        abs_zmodAverage_le_average_abs hModulus difference
      _ ≤ zmodAverage hModulus
          (fun value => (majorant value + 1) * (tolerance / 12)) :=
        zmodAverage_mono hModulus hDifferencePointwise
      _ = (tolerance / 12) * (zmodAverage hModulus majorant + 1) := by
        rw [show (fun value => (majorant value + 1) * (tolerance / 12)) =
            (fun value => (tolerance / 12) * (majorant value + 1)) by
          funext value
          ring, zmodAverage_smul, zmodAverage_add, zmodAverage_const]
      _ ≤ tolerance / 4 := by nlinarith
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
    _ ≤ tolerance / 4 + tolerance / 4 := add_le_add hPolynomialAverage hDifferenceAverage
    _ ≤ tolerance := by linarith

lemma convexDualTestSet_nonempty {length modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) :
    (convexDualTestSet length hModulus majorant).Nonempty := by
  refine ⟨fun _ => 1, dualTestSet_subset_convexDualTestSet hModulus majorant ?_⟩
  exact isDualTest_one hModulus majorant

theorem exists_model_of_positivePartControl {length modulus : ℕ} (hModulus : 0 < modulus)
    {majorant sparse : ZMod modulus → ℝ} {tolerance : ℝ}
    (hTolerance : 0 < tolerance)
    (hControl : PositivePartControlAt length hModulus majorant tolerance)
    (hSparseNonnegative : ∀ value, 0 ≤ sparse value)
    (hSparseMajorized : ∀ value, sparse value ≤ majorant value) :
    ∃ model, model ∈ modelCube modulus ∧
      Discrepancy length hModulus majorant sparse model tolerance := by
  by_contra hNoModel
  have hFailure : ∀ model ∈ modelCube modulus,
      ∃ test, test ∈ dualTestSet length hModulus majorant ∧
        tolerance < denseModelPayoff hModulus sparse model test := by
    intro model hModel
    by_contra hNoTest
    have hUpper : ∀ test, IsDualTest length hModulus majorant test →
        denseModelPayoff hModulus sparse model test ≤ tolerance := by
      intro test hTest
      exact le_of_not_gt fun hLarger => hNoTest
        ⟨test, hTest, hLarger⟩
    have hAbsolute : ∀ test, IsDualTest length hModulus majorant test →
        |denseModelPayoff hModulus sparse model test| ≤ tolerance := by
      intro test hTest
      rw [abs_le]
      constructor
      · have hNegated := hUpper (fun value => -test value) hTest.neg
        rw [denseModelPayoff_neg_test] at hNegated
        linarith
      · exact hUpper test hTest
    apply hNoModel
    exact ⟨model, hModel, (discrepancy_iff_payoff hModulus majorant sparse model tolerance).2
      hAbsolute⟩
  obtain ⟨minimizer, hMinimizer, separatingTest, hSeparatingTest, hSaddle⟩ :=
    Sion.exists_isSaddlePointOn
      (X := modelCube modulus)
      (Y := convexDualTestSet length hModulus majorant)
      (f := denseModelPayoff hModulus sparse)
      (modelCube_nonempty modulus)
      (convex_modelCube modulus)
      (isCompact_modelCube modulus)
      (fun test _ =>
        (continuous_denseModelPayoff_model hModulus sparse test).continuousOn.lowerSemicontinuousOn)
      (fun test _ => quasiconvexOn_denseModelPayoff_model hModulus sparse test)
      (convex_convexDualTestSet hModulus majorant)
      (convexDualTestSet_nonempty hModulus majorant)
      (isCompact_convexDualTestSet hModulus majorant)
      (fun model _ =>
        (continuous_denseModelPayoff_test hModulus sparse model).continuousOn.upperSemicontinuousOn)
      (fun model _ => quasiconcaveOn_denseModelPayoff_test hModulus majorant sparse model)
  obtain ⟨test, hTest, hTestLarger⟩ := hFailure minimizer hMinimizer
  have hSeparatesMinimizer :
      tolerance < denseModelPayoff hModulus sparse minimizer separatingTest :=
    hTestLarger.trans_le (hSaddle minimizer hMinimizer test
      (dualTestSet_subset_convexDualTestSet hModulus majorant hTest))
  have hSeparatesIndicator :
      tolerance < denseModelPayoff hModulus sparse
        (positiveIndicator separatingTest) separatingTest :=
    hSeparatesMinimizer.trans_le
      (hSaddle (positiveIndicator separatingTest)
        (positiveIndicator_mem_modelCube separatingTest) separatingTest hSeparatingTest)
  have hDomination := denseModelPayoff_positiveIndicator_le hModulus separatingTest
    hSparseNonnegative hSparseMajorized
  have hControlled := hControl separatingTest hSeparatingTest
  linarith

theorem finite_dense_model_of_positivePartControl {length modulus : ℕ}
    (hModulus : 0 < modulus) {majorant sparse : ZMod modulus → ℝ}
    {density tolerance : ℝ} (hDensity : 0 < density) (hTolerance : 0 < tolerance)
    (hToleranceDensity : tolerance ≤ density / 2)
    (hControl : PositivePartControlAt length hModulus majorant tolerance)
    (hSparseNonnegative : ∀ value, 0 ≤ sparse value)
    (hSparseMajorized : ∀ value, sparse value ≤ majorant value)
    (hSparseMean : density ≤ zmodAverage hModulus sparse) :
    ∃ model, IsDenseModel length hModulus majorant sparse density tolerance model := by
  obtain ⟨model, hModel, hDiscrepancy⟩ :=
    exists_model_of_positivePartControl hModulus hTolerance hControl
      hSparseNonnegative hSparseMajorized
  refine ⟨model, fun value => (hModel value).1, fun value => (hModel value).2, ?_, hDiscrepancy⟩
  have hMeanDifference := hDiscrepancy (fun _ => 1) (isDualTest_one hModulus majorant)
  simp only [mul_one, zmodAverage_sub] at hMeanDifference
  have hUpperDifference := (abs_le.mp hMeanDifference).2
  linarith

theorem finite_dense_model_from_budgetedPseudorandom {length modulus : ℕ}
    (hModulus : 0 < modulus) {budget : ComplexityBudget}
    {pseudorandomError density tolerance : ℝ} {majorant sparse : ZMod modulus → ℝ}
    (hPseudorandom :
      IsPseudorandomWithin length budget pseudorandomError modulus hModulus majorant)
    (hPseudorandomError : pseudorandomError ≤ 1)
    (hDensity : 0 < density) (hTolerance : 0 < tolerance)
    (hToleranceDensity : tolerance ≤ density / 2)
    (hSparseNonnegative : ∀ value, 0 ≤ sparse value)
    (hSparseMajorized : ∀ value, sparse value ≤ majorant value)
    (hSparseMean : density ≤ zmodAverage hModulus sparse) :
    ∃ polynomial : ℝ[X],
      PolynomialCorrelationControlAt length hModulus majorant polynomial (tolerance / 4) →
        ∃ model,
          IsDenseModel length hModulus majorant sparse density tolerance model := by
  have hMajorantMean : zmodAverage hModulus majorant ≤ 2 := by
    have hNormalized := hPseudorandom.normalized
    rw [abs_le] at hNormalized
    linarith
  obtain ⟨polynomial, hPolynomial⟩ :=
    exists_polynomialControl_implies_positivePartControl hModulus hTolerance
      hPseudorandom.majorant_nonnegative hMajorantMean
  refine ⟨polynomial, fun hControl => ?_⟩
  exact finite_dense_model_of_positivePartControl hModulus hDensity hTolerance
    hToleranceDensity (hPolynomial hControl) hSparseNonnegative hSparseMajorized hSparseMean

theorem finite_dense_model_transference {length modulus : ℕ}
    (hModulus : 0 < modulus) {budget : ComplexityBudget}
    {pseudorandomError density tolerance : ℝ} {majorant sparse : ZMod modulus → ℝ}
    (hPseudorandom :
      IsPseudorandomWithin length budget pseudorandomError modulus hModulus majorant)
    (hPseudorandomError : pseudorandomError ≤ 1)
    (hDensity : 0 < density) (hTolerance : 0 < tolerance)
    (hToleranceDensity : tolerance ≤ density / 2)
    (hSparseNonnegative : ∀ value, 0 ≤ sparse value)
    (hSparseMajorized : ∀ value, sparse value ≤ majorant value)
    (hSparseMean : density ≤ zmodAverage hModulus sparse) :
    ∃ productBudget : ℕ, ∃ productError : ℝ, 0 < productError ∧
      (DualProductControlAt length productBudget hModulus majorant productError →
        ∃ model,
          IsDenseModel length hModulus majorant sparse density tolerance model) := by
  have hMajorantMean : zmodAverage hModulus majorant ≤ 2 := by
    have hNormalized := hPseudorandom.normalized
    rw [abs_le] at hNormalized
    linarith
  obtain ⟨polynomial, hPolynomialReduction⟩ :=
    exists_polynomialControl_implies_positivePartControl hModulus hTolerance
      hPseudorandom.majorant_nonnegative hMajorantMean
  let coefficientBound := max (polynomialCoefficientMass polynomial) 1
  let productError := tolerance / (4 * coefficientBound)
  have hCoefficientBoundPositive : 0 < coefficientBound := by
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hProductErrorPositive : 0 < productError := by
    exact div_pos hTolerance (mul_pos (by norm_num) hCoefficientBoundPositive)
  refine ⟨polynomial.natDegree, productError, hProductErrorPositive, fun hProductControl => ?_⟩
  have hPolynomialControl :
      PolynomialCorrelationControlAt length hModulus majorant polynomial (tolerance / 4) := by
    have hRawControl := polynomialCorrelation_of_dualProductControl polynomial
      hProductErrorPositive.le le_rfl hProductControl
    intro test hTest
    calc
      |zmodAverage hModulus (fun value =>
          (majorant value - 1) * polynomial.eval (test value))| ≤
        polynomialCoefficientMass polynomial * productError := hRawControl test hTest
      _ ≤ coefficientBound * productError := by
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hProductErrorPositive.le
      _ = tolerance / 4 := by
        dsimp only [productError]
        field_simp [hCoefficientBoundPositive.ne']
  have hPositivePartControl := hPolynomialReduction hPolynomialControl
  exact finite_dense_model_of_positivePartControl hModulus hDensity hTolerance
    hToleranceDensity hPositivePartControl hSparseNonnegative hSparseMajorized hSparseMean

theorem finite_dense_model_of_bounded {length modulus : ℕ} (hModulus : 0 < modulus)
    {majorant sparse : ZMod modulus → ℝ} {density tolerance : ℝ}
    (hDensity : 0 < density) (hTolerance : 0 ≤ tolerance)
    (hSparseNonnegative : ∀ value, 0 ≤ sparse value)
    (hSparseBounded : ∀ value, sparse value ≤ 1)
    (hSparseMean : density ≤ zmodAverage hModulus sparse) :
    ∃ model, IsDenseModel length hModulus majorant sparse density tolerance model := by
  refine ⟨sparse, hSparseNonnegative, hSparseBounded, ?_, ?_⟩
  · linarith
  · intro test _hTest
    have hZeroFunction :
        (fun value => (sparse value - sparse value) * test value) =
          (fun _ : ZMod modulus => 0) := by
      funext value
      rw [sub_self, zero_mul]
    rw [hZeroFunction, zmodAverage_const, abs_zero]
    exact hTolerance

end Submission.Transference
