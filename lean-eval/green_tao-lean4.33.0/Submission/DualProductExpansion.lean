import Submission.Transference

open scoped BigOperators

namespace Submission.DualProductExpansion

open Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.Pseudorandom
open Submission.Transference

abbrev MixedDualFactorIndex (length terms : ℕ)
    (coordinates : Fin terms → Fin length) :=
  (term : Fin terms) × {index : Fin length // index ≠ coordinates term}

abbrev MixedDualFamilyIndex (length terms : ℕ)
    (coordinates : Fin terms → Fin length) :=
  Option (MixedDualFactorIndex length terms coordinates)

def mixedDualForm {length terms : ℕ} (coordinates : Fin terms → Fin length)
    (item : MixedDualFamilyIndex length terms coordinates) : AffineForm (terms + 1) where
  constant := 0
  coefficient :=
    Fin.cases 1 fun stepVariable =>
      match item with
      | none => 0
      | some factor =>
          if stepVariable = factor.1 then
            apOffsetInt (coordinates factor.1) factor.2
          else 0

@[simp] lemma mixedDualForm_evalMod_none {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length) (first : ZMod modulus)
    (remaining : Fin terms → ZMod modulus) :
    (mixedDualForm coordinates none).evalMod (Fin.cons first remaining) = first := by
  simp [mixedDualForm, AffineForm.evalMod, Fin.sum_univ_succ]

@[simp] lemma mixedDualForm_evalMod_some {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (factor : MixedDualFactorIndex length terms coordinates)
    (first : ZMod modulus) (remaining : Fin terms → ZMod modulus) :
    (mixedDualForm coordinates (some factor)).evalMod (Fin.cons first remaining) =
      first + apOffset (coordinates factor.1) factor.2 * remaining factor.1 := by
  simp [mixedDualForm, AffineForm.evalMod, Fin.sum_univ_succ, apOffset]

lemma mixedDualForm_coefficientsBounded {length terms : ℕ}
    (hLength : 2 ≤ length) (coordinates : Fin terms → Fin length)
    (item : MixedDualFamilyIndex length terms coordinates) :
    AffineForm.CoefficientsBounded length (mixedDualForm coordinates item) := by
  constructor
  · simp [mixedDualForm]
  · intro formVariable
    refine Fin.cases ?_ (fun step => ?_) formVariable
    · simpa [mixedDualForm] using (show 1 ≤ length by omega)
    · cases item with
      | none => simp [mixedDualForm]
      | some factor =>
          simp only [mixedDualForm, Fin.cases_succ]
          split_ifs
          · exact (apOffsetInt_natAbs_lt (coordinates factor.1) factor.2).le
          · simp

lemma mixedDualForm_hasNonzeroLinearPartMod {length terms modulus : ℕ}
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    (coordinates : Fin terms → Fin length)
    (item : MixedDualFamilyIndex length terms coordinates) :
    AffineForm.HasNonzeroLinearPartMod (N := modulus) (mixedDualForm coordinates item) := by
  letI : Fact (1 < modulus) := ⟨by omega⟩
  refine ⟨0, ?_⟩
  simp [mixedDualForm]

lemma mixedDualForm_not_proportionalMod {length terms modulus : ℕ}
    (_hModulus : 0 < modulus) (hLengthModulus : length < modulus)
    (coordinates : Fin terms → Fin length)
    (first second : MixedDualFamilyIndex length terms coordinates)
    (hDifferent : first ≠ second) :
    ¬AffineForm.LinearPartsProportionalMod
      (N := modulus) (mixedDualForm coordinates first) (mixedDualForm coordinates second) := by
  letI : NeZero modulus := ⟨_hModulus.ne'⟩
  intro hProportional
  cases first with
  | none =>
      cases second with
      | none => exact hDifferent rfl
      | some secondFactor =>
          have hCoefficient := hProportional 0 secondFactor.1.succ
          have hZero : apOffset (modulus := modulus)
              (coordinates secondFactor.1) secondFactor.2 = 0 := by
            simpa [mixedDualForm, apOffset] using hCoefficient
          exact (apOffset_ne_zero hLengthModulus secondFactor.2.property) hZero
  | some firstFactor =>
      cases second with
      | none =>
          have hCoefficient := hProportional 0 firstFactor.1.succ
          have hZero : apOffset (modulus := modulus)
              (coordinates firstFactor.1) firstFactor.2 = 0 := by
            symm
            simpa [mixedDualForm, apOffset] using hCoefficient
          exact (apOffset_ne_zero hLengthModulus firstFactor.2.property) hZero
      | some secondFactor =>
          rcases firstFactor with ⟨firstTerm, firstIndex⟩
          rcases secondFactor with ⟨secondTerm, secondIndex⟩
          by_cases hTerm : firstTerm = secondTerm
          · have hCoefficient := hProportional 0 firstTerm.succ
            subst secondTerm
            have hOffset : apOffset (modulus := modulus)
                (coordinates firstTerm) secondIndex =
                apOffset (coordinates firstTerm) firstIndex := by
              simpa [mixedDualForm, apOffset] using hCoefficient
            have hIndexValue : (secondIndex : Fin length) = firstIndex :=
              apOffset_injective hLengthModulus (coordinates firstTerm) hOffset
            have hIndex : firstIndex = secondIndex :=
              (Subtype.ext hIndexValue).symm
            apply hDifferent
            exact congrArg Option.some (Sigma.ext rfl (heq_of_eq hIndex))
          · have hCoefficient := hProportional 0 firstTerm.succ
            have hZero : apOffset (modulus := modulus)
                (coordinates firstTerm) firstIndex = 0 := by
              symm
              simpa [mixedDualForm, apOffset, hTerm] using hCoefficient
            exact (apOffset_ne_zero hLengthModulus firstIndex.property) hZero

def mixedDualBudget (length terms : ℕ) : ComplexityBudget where
  variableCount := terms + 1
  formCount := terms * length + 1
  coefficientBound := length
  correlationTermCount := terms * length + 1
  momentOrder := terms
  momentValueBound := 2 ^ (terms * length + 2)

lemma mixedDualFamily_card_le (length terms : ℕ)
    (coordinates : Fin terms → Fin length) :
    Fintype.card (MixedDualFamilyIndex length terms coordinates) ≤
      terms * length + 1 := by
  rw [show Fintype.card (MixedDualFamilyIndex length terms coordinates) =
      (∑ term, Fintype.card {index : Fin length // index ≠ coordinates term}) + 1 by
    simp [MixedDualFamilyIndex, MixedDualFactorIndex, Fintype.card_sigma]]
  calc
    (∑ term, Fintype.card {index : Fin length // index ≠ coordinates term}) + 1 ≤
        (∑ _term : Fin terms, length) + 1 := by
      apply Nat.add_le_add_right
      apply Finset.sum_le_sum
      intro term hTerm
      simpa only [Fintype.card_fin] using
        (Fintype.card_subtype_le fun index : Fin length => index ≠ coordinates term)
    _ = terms * length + 1 := by simp

noncomputable def selectedMixedDualFamily {length terms : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected : Finset (MixedDualFamilyIndex length terms coordinates)) :
    Fin selected.card → AffineForm (terms + 1) :=
  fun item => mixedDualForm coordinates (selected.equivFin.symm item).1

lemma selectedMixedDualFamily_isAdmissibleWithin {length terms modulus : ℕ}
    (hModulus : 0 < modulus) (hLength : 2 ≤ length)
    (hLengthModulus : length < modulus) (coordinates : Fin terms → Fin length)
    (selected : Finset (MixedDualFamilyIndex length terms coordinates)) :
    IsAdmissibleFamilyWithin (mixedDualBudget length terms) modulus
      (selectedMixedDualFamily coordinates selected) where
  arity_le := le_rfl
  forms_le := by
    rw [← Fintype.card_coe]
    exact (Fintype.card_subtype_le fun item :
      MixedDualFamilyIndex length terms coordinates => item ∈ selected).trans
        (mixedDualFamily_card_le length terms coordinates)
  coefficients_bounded := fun item =>
    mixedDualForm_coefficientsBounded hLength coordinates
      (selected.equivFin.symm item).1
  admissible_mod := by
    constructor
    · intro item
      exact mixedDualForm_hasNonzeroLinearPartMod hLength hLengthModulus coordinates
        (selected.equivFin.symm item).1
    · intro first second hDifferent
      exact mixedDualForm_not_proportionalMod hModulus hLengthModulus coordinates
        (selected.equivFin.symm first).1 (selected.equivFin.symm second).1 fun hEqual =>
          hDifferent (selected.equivFin.symm.injective (Subtype.ext hEqual))

def recenterAtMixedFactorEquiv {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates) :
    (Fin (terms + 1) → ZMod modulus) ≃ (Fin (terms + 1) → ZMod modulus) where
  toFun point := Fin.cons
    ((mixedDualForm coordinates (some selected)).evalMod point) (Fin.tail point)
  invFun point := Fin.cons
    (point 0 - apOffset (coordinates selected.1) selected.2 * point selected.1.succ)
    (Fin.tail point)
  left_inv point := by
    rw [← Fin.cons_self_tail point, Fin.cons_inj]
    constructor
    · simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail_cons]
      simp [mixedDualForm, AffineForm.evalMod, Fin.sum_univ_succ, apOffset]
      rw [show Fin.tail point selected.1 = point selected.1.succ by rfl]
      ring
    · simp
  right_inv point := by
    rw [← Fin.cons_self_tail point, Fin.cons_inj]
    constructor
    · simp [mixedDualForm, AffineForm.evalMod, Fin.sum_univ_succ, apOffset]
    · simp

@[simp] lemma mixedDualForm_evalMod_recenter_selected {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates)
    (first : ZMod modulus) (remaining : Fin terms → ZMod modulus) :
    (mixedDualForm coordinates (some selected)).evalMod
        ((recenterAtMixedFactorEquiv coordinates selected).symm
          (Fin.cons first remaining)) = first := by
  simp [recenterAtMixedFactorEquiv, mixedDualForm, AffineForm.evalMod,
    Fin.sum_univ_succ, apOffset]

@[simp] lemma mixedDualForm_evalMod_recenter_none {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates)
    (first : ZMod modulus) (remaining : Fin terms → ZMod modulus) :
    (mixedDualForm coordinates none).evalMod
        ((recenterAtMixedFactorEquiv coordinates selected).symm
          (Fin.cons first remaining)) =
      first - apOffset (coordinates selected.1) selected.2 * remaining selected.1 := by
  simp [recenterAtMixedFactorEquiv, mixedDualForm, AffineForm.evalMod,
    Fin.sum_univ_succ, apOffset]

@[simp] lemma mixedDualForm_evalMod_recenter_some {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected other : MixedDualFactorIndex length terms coordinates)
    (first : ZMod modulus) (remaining : Fin terms → ZMod modulus) :
    (mixedDualForm coordinates (some other)).evalMod
        ((recenterAtMixedFactorEquiv coordinates selected).symm
          (Fin.cons first remaining)) =
      first - apOffset (coordinates selected.1) selected.2 * remaining selected.1 +
        apOffset (coordinates other.1) other.2 * remaining other.1 := by
  simp [recenterAtMixedFactorEquiv, mixedDualForm, AffineForm.evalMod,
    Fin.sum_univ_succ, apOffset]

def recenteredMixedDualCoefficient {length terms : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates)
    (item : MixedDualFamilyIndex length terms coordinates) (step : Fin terms) : ℤ :=
  (mixedDualForm coordinates item).coefficient step.succ -
    (mixedDualForm coordinates (some selected)).coefficient step.succ

abbrev RecenteredMixedDualIndex {length terms : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates) :=
  {item : MixedDualFamilyIndex length terms coordinates // item ≠ some selected}

abbrev DuplicatedMixedDualIndex {length terms : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates) :=
  Option (Bool × RecenteredMixedDualIndex coordinates selected)

def duplicatedMixedDualForm {length terms : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates)
    (item : DuplicatedMixedDualIndex coordinates selected) :
    AffineForm (1 + (terms + terms)) where
  constant := 0
  coefficient := Fin.addCases (fun _ => 1) <| Fin.addCases
    (fun step =>
      match item with
      | some (false, residual) =>
          recenteredMixedDualCoefficient coordinates selected residual.1 step
      | _ => 0)
    (fun step =>
      match item with
      | some (true, residual) =>
          recenteredMixedDualCoefficient coordinates selected residual.1 step
      | _ => 0)

@[simp] lemma duplicatedMixedDualForm_constant {length terms : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates)
    (item : DuplicatedMixedDualIndex coordinates selected) :
    (duplicatedMixedDualForm coordinates selected item).constant = 0 := rfl

@[simp] lemma duplicatedMixedDualForm_coefficient_zero {length terms : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates)
    (item : DuplicatedMixedDualIndex coordinates selected) :
    (duplicatedMixedDualForm coordinates selected item).coefficient
        (Fin.castAdd (terms + terms) 0) = 1 := by
  simp [duplicatedMixedDualForm]

@[simp] lemma duplicatedMixedDualForm_coefficient_left {length terms : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates)
    (item : DuplicatedMixedDualIndex coordinates selected) (step : Fin terms) :
    (duplicatedMixedDualForm coordinates selected item).coefficient
        (Fin.natAdd 1 (Fin.castAdd terms step)) =
      match item with
      | some (false, residual) =>
          recenteredMixedDualCoefficient coordinates selected residual.1 step
      | _ => 0 := by
  simp only [duplicatedMixedDualForm, Fin.addCases_right, Fin.addCases_left]

@[simp] lemma duplicatedMixedDualForm_coefficient_right {length terms : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates)
    (item : DuplicatedMixedDualIndex coordinates selected) (step : Fin terms) :
    (duplicatedMixedDualForm coordinates selected item).coefficient
        (Fin.natAdd 1 (Fin.natAdd terms step)) =
      match item with
      | some (true, residual) =>
          recenteredMixedDualCoefficient coordinates selected residual.1 step
      | _ => 0 := by
  simp only [duplicatedMixedDualForm, Fin.addCases_right]

@[simp] lemma recenteredMixedDualCoefficient_selected {length terms : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates) (step : Fin terms) :
    recenteredMixedDualCoefficient coordinates selected (some selected) step = 0 := by
  simp [recenteredMixedDualCoefficient]

lemma exists_recenteredMixedDualCoefficient_ne_mod {length terms modulus : ℕ}
    (hModulus : 0 < modulus) (hLengthModulus : length < modulus)
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates)
    (first second : MixedDualFamilyIndex length terms coordinates)
    (hDifferent : first ≠ second) :
    ∃ step : Fin terms,
      (recenteredMixedDualCoefficient coordinates selected first step : ZMod modulus) ≠
        recenteredMixedDualCoefficient coordinates selected second step := by
  by_contra hNoStep
  push Not at hNoStep
  apply mixedDualForm_not_proportionalMod hModulus hLengthModulus coordinates
    first second hDifferent
  intro left right
  have hCoefficients : ∀ coordinate,
      ((mixedDualForm coordinates first).coefficient coordinate : ZMod modulus) =
        (mixedDualForm coordinates second).coefficient coordinate := by
    intro coordinate
    refine Fin.cases ?_ (fun step => ?_) coordinate
    · simp [mixedDualForm]
    · have hCoefficient := hNoStep step
      simp only [recenteredMixedDualCoefficient, Int.cast_sub] at hCoefficient
      exact sub_left_inj.mp hCoefficient
  rw [hCoefficients left, hCoefficients right]
  exact mul_comm _ _

lemma exists_recenteredMixedDualCoefficient_ne_zero {length terms modulus : ℕ}
    (hModulus : 0 < modulus) (hLengthModulus : length < modulus)
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates)
    (residual : RecenteredMixedDualIndex coordinates selected) :
    ∃ step : Fin terms,
      (recenteredMixedDualCoefficient coordinates selected residual.1 step : ZMod modulus) ≠ 0 := by
  obtain ⟨step, hStep⟩ := exists_recenteredMixedDualCoefficient_ne_mod
    hModulus hLengthModulus coordinates selected residual.1 (some selected) residual.2
  exact ⟨step, by simpa using hStep⟩

lemma duplicatedMixedDualForm_hasNonzeroLinearPartMod {length terms modulus : ℕ}
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates)
    (item : DuplicatedMixedDualIndex coordinates selected) :
    AffineForm.HasNonzeroLinearPartMod (N := modulus)
      (duplicatedMixedDualForm coordinates selected item) := by
  letI : Fact (1 < modulus) := ⟨by omega⟩
  exact ⟨Fin.castAdd (terms + terms) 0, by simp⟩

lemma duplicatedMixedDualForm_not_proportionalMod {length terms modulus : ℕ}
    (hModulus : 0 < modulus) (hLengthModulus : length < modulus)
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates)
    (first second : DuplicatedMixedDualIndex coordinates selected)
    (hDifferent : first ≠ second) :
    ¬AffineForm.LinearPartsProportionalMod (N := modulus)
      (duplicatedMixedDualForm coordinates selected first)
      (duplicatedMixedDualForm coordinates selected second) := by
  intro hProportional
  have hCoefficients : ∀ coordinate,
      ((duplicatedMixedDualForm coordinates selected first).coefficient coordinate :
          ZMod modulus) =
        (duplicatedMixedDualForm coordinates selected second).coefficient coordinate := by
    intro coordinate
    have hCoefficient := hProportional (Fin.castAdd (terms + terms) 0) coordinate
    simpa only [duplicatedMixedDualForm_coefficient_zero, Int.cast_one, one_mul, mul_one]
      using hCoefficient.symm
  cases first with
  | none =>
      cases second with
      | none => exact hDifferent rfl
      | some second =>
          rcases second with ⟨secondCopy, secondResidual⟩
          obtain ⟨step, hStep⟩ := exists_recenteredMixedDualCoefficient_ne_zero
            hModulus hLengthModulus coordinates selected secondResidual
          cases secondCopy with
          | false =>
              have hCoefficient := hCoefficients
                (Fin.natAdd 1 (Fin.castAdd terms step))
              simp only [duplicatedMixedDualForm_coefficient_left, Int.cast_zero] at hCoefficient
              exact hStep hCoefficient.symm
          | true =>
              have hCoefficient := hCoefficients
                (Fin.natAdd 1 (Fin.natAdd terms step))
              simp only [duplicatedMixedDualForm_coefficient_right, Int.cast_zero] at hCoefficient
              exact hStep hCoefficient.symm

  | some first =>
      rcases first with ⟨firstCopy, firstResidual⟩
      cases second with
      | none =>
          obtain ⟨step, hStep⟩ := exists_recenteredMixedDualCoefficient_ne_zero
            hModulus hLengthModulus coordinates selected firstResidual
          cases firstCopy with
          | false =>
              have hCoefficient := hCoefficients
                (Fin.natAdd 1 (Fin.castAdd terms step))
              simp only [duplicatedMixedDualForm_coefficient_left, Int.cast_zero] at hCoefficient
              exact hStep hCoefficient
          | true =>
              have hCoefficient := hCoefficients
                (Fin.natAdd 1 (Fin.natAdd terms step))
              simp only [duplicatedMixedDualForm_coefficient_right, Int.cast_zero] at hCoefficient
              exact hStep hCoefficient
      | some second =>
          rcases second with ⟨secondCopy, secondResidual⟩
          by_cases hCopy : firstCopy = secondCopy
          · subst secondCopy
            by_cases hResidual : firstResidual = secondResidual
            · exact hDifferent (congrArg some (Prod.ext rfl hResidual))
            · obtain ⟨step, hStep⟩ := exists_recenteredMixedDualCoefficient_ne_mod
                hModulus hLengthModulus coordinates selected firstResidual.1
                  secondResidual.1 (fun hEqual => hResidual (Subtype.ext hEqual))
              cases firstCopy with
              | false =>
                  exact hStep (by simpa only [duplicatedMixedDualForm_coefficient_left] using
                    (hCoefficients (Fin.natAdd 1 (Fin.castAdd terms step))))
              | true =>
                  exact hStep (by simpa only [duplicatedMixedDualForm_coefficient_right] using
                    (hCoefficients (Fin.natAdd 1 (Fin.natAdd terms step))))
          · obtain ⟨step, hStep⟩ := exists_recenteredMixedDualCoefficient_ne_zero
              hModulus hLengthModulus coordinates selected firstResidual
            cases firstCopy with
            | false =>
                cases secondCopy with
                | false => exact (hCopy rfl).elim
                | true =>
                    have hCoefficient := hCoefficients
                      (Fin.natAdd 1 (Fin.castAdd terms step))
                    simp only [duplicatedMixedDualForm_coefficient_left,
                      Int.cast_zero] at hCoefficient
                    exact hStep hCoefficient
            | true =>
                cases secondCopy with
                | false =>
                    have hCoefficient := hCoefficients
                      (Fin.natAdd 1 (Fin.natAdd terms step))
                    simp only [duplicatedMixedDualForm_coefficient_right,
                      Int.cast_zero] at hCoefficient
                    exact hStep hCoefficient
                | true => exact (hCopy rfl).elim

lemma recenteredMixedDualCoefficient_natAbs_le {length terms : ℕ}
    (hLength : 2 ≤ length) (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates)
    (item : MixedDualFamilyIndex length terms coordinates) (step : Fin terms) :
    (recenteredMixedDualCoefficient coordinates selected item step).natAbs ≤
      length + length := by
  have hItem := mixedDualForm_coefficientsBounded hLength coordinates item
  have hSelected := mixedDualForm_coefficientsBounded hLength coordinates (some selected)
  exact (Int.natAbs_sub_le _ _).trans
    (Nat.add_le_add (hItem.2 step.succ) (hSelected.2 step.succ))

lemma duplicatedMixedDualForm_coefficientsBounded {length terms : ℕ}
    (hLength : 2 ≤ length) (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates)
    (item : DuplicatedMixedDualIndex coordinates selected) :
    AffineForm.CoefficientsBounded (length + length)
      (duplicatedMixedDualForm coordinates selected item) := by
  constructor
  · simp [duplicatedMixedDualForm]
  · intro coordinate
    refine Fin.addCases (fun _ => ?_) (fun remaining => ?_) coordinate
    · simpa [duplicatedMixedDualForm] using (show 1 ≤ length + length by omega)
    · refine Fin.addCases (fun step => ?_) (fun step => ?_) remaining
      · rw [duplicatedMixedDualForm_coefficient_left]
        cases item with
        | none => simp
        | some item =>
            rcases item with ⟨copy, residual⟩
            cases copy
            · exact recenteredMixedDualCoefficient_natAbs_le hLength coordinates selected
                residual.1 step
            · simp
      · rw [duplicatedMixedDualForm_coefficient_right]
        cases item with
        | none => simp
        | some item =>
            rcases item with ⟨copy, residual⟩
            cases copy
            · simp
            · exact recenteredMixedDualCoefficient_natAbs_le hLength coordinates selected
                residual.1 step

def duplicatedMixedDualBudget (length terms : ℕ) : ComplexityBudget where
  variableCount := 2 * terms + 1
  formCount := 2 * (terms * length) + 1
  coefficientBound := 2 * length
  correlationTermCount := 2 * (terms * length) + 1
  momentOrder := 2 * (terms * length) + 1
  momentValueBound := 2 ^ (2 * (terms * length) + 3)

lemma duplicatedMixedDualFamily_card_le {length terms : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates) :
    Fintype.card (DuplicatedMixedDualIndex coordinates selected) ≤
      2 * (terms * length) + 1 := by
  have hResidual :
      Fintype.card (RecenteredMixedDualIndex coordinates selected) ≤ terms * length := by
    have hStrict :
        Fintype.card (RecenteredMixedDualIndex coordinates selected) <
          Fintype.card (MixedDualFamilyIndex length terms coordinates) :=
      Fintype.card_subtype_lt (p := fun item : MixedDualFamilyIndex length terms coordinates =>
        item ≠ some selected) (x := some selected) (by simp)
    have hMixed := mixedDualFamily_card_le length terms coordinates
    omega
  simp only [DuplicatedMixedDualIndex, Fintype.card_option, Fintype.card_prod,
    Fintype.card_bool]
  omega

noncomputable def selectedDuplicatedMixedDualFamily {length terms : ℕ}
    (coordinates : Fin terms → Fin length)
    (selectedFactor : MixedDualFactorIndex length terms coordinates)
    (selectedForms : Finset (DuplicatedMixedDualIndex coordinates selectedFactor)) :
    Fin selectedForms.card → AffineForm (1 + (terms + terms)) :=
  fun item => duplicatedMixedDualForm coordinates selectedFactor
    (selectedForms.equivFin.symm item).1

lemma selectedDuplicatedMixedDualFamily_isAdmissibleWithin
    {length terms modulus : ℕ} (hModulus : 0 < modulus) (hLength : 2 ≤ length)
    (hLengthModulus : length < modulus) (coordinates : Fin terms → Fin length)
    (selectedFactor : MixedDualFactorIndex length terms coordinates)
    (selectedForms : Finset (DuplicatedMixedDualIndex coordinates selectedFactor)) :
    IsAdmissibleFamilyWithin (duplicatedMixedDualBudget length terms) modulus
      (selectedDuplicatedMixedDualFamily coordinates selectedFactor selectedForms) where
  arity_le := by simp [duplicatedMixedDualBudget]; omega
  forms_le := by
    rw [← Fintype.card_coe]
    exact (Fintype.card_subtype_le fun item :
      DuplicatedMixedDualIndex coordinates selectedFactor => item ∈ selectedForms).trans
        (duplicatedMixedDualFamily_card_le coordinates selectedFactor)
  coefficients_bounded := by
    intro item
    change AffineForm.CoefficientsBounded (2 * length)
      (duplicatedMixedDualForm coordinates selectedFactor
        (selectedForms.equivFin.symm item).1)
    simpa only [duplicatedMixedDualBudget, Nat.two_mul] using
      duplicatedMixedDualForm_coefficientsBounded hLength coordinates selectedFactor
        (selectedForms.equivFin.symm item).1
  admissible_mod := by
    constructor
    · intro item
      exact duplicatedMixedDualForm_hasNonzeroLinearPartMod hLength hLengthModulus
        coordinates selectedFactor (selectedForms.equivFin.symm item).1
    · intro first second hDifferent
      exact duplicatedMixedDualForm_not_proportionalMod hModulus hLengthModulus
        coordinates selectedFactor (selectedForms.equivFin.symm first).1
          (selectedForms.equivFin.symm second).1 fun hEqual =>
            hDifferent (selectedForms.equivFin.symm.injective (Subtype.ext hEqual))

def duplicatedMixedDualPoint {terms modulus : ℕ} (first : ZMod modulus)
    (remaining : (Fin terms → ZMod modulus) × (Fin terms → ZMod modulus)) :
    Fin (1 + (terms + terms)) → ZMod modulus :=
  Fin.addCases (fun _ => first) (Fin.addCases remaining.1 remaining.2)

@[simp] lemma duplicatedMixedDualPoint_center {terms modulus : ℕ}
    (first : ZMod modulus)
    (remaining : (Fin terms → ZMod modulus) × (Fin terms → ZMod modulus)) :
    duplicatedMixedDualPoint first remaining (Fin.castAdd (terms + terms) 0) = first := by
  simp only [duplicatedMixedDualPoint, Fin.addCases_left]

@[simp] lemma duplicatedMixedDualPoint_left {terms modulus : ℕ}
    (first : ZMod modulus)
    (remaining : (Fin terms → ZMod modulus) × (Fin terms → ZMod modulus))
    (step : Fin terms) :
    duplicatedMixedDualPoint first remaining
      (Fin.natAdd 1 (Fin.castAdd terms step)) = remaining.1 step := by
  simp only [duplicatedMixedDualPoint, Fin.addCases_right, Fin.addCases_left]

@[simp] lemma duplicatedMixedDualPoint_right {terms modulus : ℕ}
    (first : ZMod modulus)
    (remaining : (Fin terms → ZMod modulus) × (Fin terms → ZMod modulus))
    (step : Fin terms) :
    duplicatedMixedDualPoint first remaining
      (Fin.natAdd 1 (Fin.natAdd terms step)) = remaining.2 step := by
  simp only [duplicatedMixedDualPoint, Fin.addCases_right]

def duplicatedMixedDualPointEquiv {terms modulus : ℕ} :
    (Fin (1 + (terms + terms)) → ZMod modulus) ≃
      ZMod modulus × ((Fin terms → ZMod modulus) × (Fin terms → ZMod modulus)) where
  toFun point :=
    (point (Fin.castAdd (terms + terms) 0),
      (fun step => point (Fin.natAdd 1 (Fin.castAdd terms step)),
        fun step => point (Fin.natAdd 1 (Fin.natAdd terms step))))
  invFun pair := duplicatedMixedDualPoint pair.1 pair.2
  left_inv point := by
    funext coordinate
    refine Fin.addCases (fun center => ?_) (fun remaining => ?_) coordinate
    · have hCenter : center = 0 := Subsingleton.elim _ _
      subst center
      simp
    · refine Fin.addCases (fun step => ?_) (fun step => ?_) remaining
      · simp
      · exact duplicatedMixedDualPoint_right _ _ step
  right_inv pair := by
    rcases pair with ⟨first, left, right⟩
    apply Prod.ext
    · simp
    · apply Prod.ext
      · funext step
        simp
      · funext step
        exact duplicatedMixedDualPoint_right _ _ step

lemma mixedDualForm_evalMod_recenter {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates)
    (item : MixedDualFamilyIndex length terms coordinates)
    (first : ZMod modulus) (remaining : Fin terms → ZMod modulus) :
    (mixedDualForm coordinates item).evalMod
        ((recenterAtMixedFactorEquiv coordinates selected).symm
          (Fin.cons first remaining)) =
      first + ∑ step,
        (recenteredMixedDualCoefficient coordinates selected item step : ZMod modulus) *
          remaining step := by
  cases item with
  | none =>
      rw [mixedDualForm_evalMod_recenter_none]
      simp [recenteredMixedDualCoefficient, mixedDualForm, apOffset]
      ring
  | some other =>
      rw [mixedDualForm_evalMod_recenter_some]
      simp only [recenteredMixedDualCoefficient, Int.cast_sub, sub_mul]
      rw [Finset.sum_sub_distrib]
      simp [mixedDualForm, apOffset]
      ring

@[simp] lemma duplicatedMixedDualForm_evalMod_none {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates)
    (first : ZMod modulus)
    (remaining : (Fin terms → ZMod modulus) × (Fin terms → ZMod modulus)) :
    (duplicatedMixedDualForm coordinates selected none).evalMod
      (duplicatedMixedDualPoint first remaining) = first := by
  simp only [AffineForm.evalMod, Fin.sum_univ_add,
    Fin.sum_univ_one,
    duplicatedMixedDualForm_constant,
    duplicatedMixedDualForm_coefficient_zero,
    duplicatedMixedDualForm_coefficient_left,
    duplicatedMixedDualForm_coefficient_right, duplicatedMixedDualPoint,
    Fin.addCases_left, Fin.addCases_right, Int.cast_zero, Int.cast_one,
    zero_add, one_mul, zero_mul, Finset.sum_const_zero, add_zero]

@[simp] lemma duplicatedMixedDualForm_evalMod_false {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates)
    (residual : RecenteredMixedDualIndex coordinates selected)
    (first : ZMod modulus)
    (remaining : (Fin terms → ZMod modulus) × (Fin terms → ZMod modulus)) :
    (duplicatedMixedDualForm coordinates selected (some (false, residual))).evalMod
        (duplicatedMixedDualPoint first remaining) =
      (mixedDualForm coordinates residual.1).evalMod
        ((recenterAtMixedFactorEquiv coordinates selected).symm
          (Fin.cons first remaining.1)) := by
  rw [mixedDualForm_evalMod_recenter]
  simp only [AffineForm.evalMod, Fin.sum_univ_add,
    Fin.sum_univ_one,
    duplicatedMixedDualForm_constant,
    duplicatedMixedDualForm_coefficient_zero,
    duplicatedMixedDualForm_coefficient_left,
    duplicatedMixedDualForm_coefficient_right, duplicatedMixedDualPoint,
    Fin.addCases_left, Fin.addCases_right, Int.cast_zero, Int.cast_one,
    zero_add, one_mul, zero_mul, Finset.sum_const_zero, add_zero]

@[simp] lemma duplicatedMixedDualForm_evalMod_true {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates)
    (residual : RecenteredMixedDualIndex coordinates selected)
    (first : ZMod modulus)
    (remaining : (Fin terms → ZMod modulus) × (Fin terms → ZMod modulus)) :
    (duplicatedMixedDualForm coordinates selected (some (true, residual))).evalMod
        (duplicatedMixedDualPoint first remaining) =
      (mixedDualForm coordinates residual.1).evalMod
        ((recenterAtMixedFactorEquiv coordinates selected).symm
          (Fin.cons first remaining.2)) := by
  rw [mixedDualForm_evalMod_recenter]
  simp only [AffineForm.evalMod, Fin.sum_univ_add,
    Fin.sum_univ_one,
    duplicatedMixedDualForm_constant,
    duplicatedMixedDualForm_coefficient_zero,
    duplicatedMixedDualForm_coefficient_left,
    duplicatedMixedDualForm_coefficient_right, duplicatedMixedDualPoint,
    Fin.addCases_left, Fin.addCases_right, Int.cast_zero, Int.cast_one,
    zero_add, one_mul, zero_mul, Finset.sum_const_zero]

lemma configurationAverage_coordinateProduct {terms modulus : ℕ}
    (hModulus : 0 < modulus) (functions : Fin terms → ZMod modulus → ℝ) :
    configurationAverage hModulus (fun point : Fin terms → ZMod modulus =>
      ∏ term, functions term (point term)) =
      ∏ term, zmodAverage hModulus (functions term) := by
  induction terms with
  | zero => simp
  | succ terms induction =>
      rw [configurationAverage_succ_fubini]
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [show (fun first => configurationAverage hModulus (fun remaining =>
          functions 0 first * ∏ term, functions term.succ (remaining term))) =
          (fun first => functions 0 first * configurationAverage hModulus (fun remaining =>
            ∏ term, functions term.succ (remaining term))) by
        funext first
        rw [← configurationAverage_smul]]
      rw [induction]
      rw [show (fun first => functions 0 first *
          ∏ term : Fin terms, zmodAverage hModulus (functions term.succ)) =
          (fun first => (∏ term : Fin terms,
            zmodAverage hModulus (functions term.succ)) * functions 0 first) by
        funext first
        ring, zmodAverage_smul]
      ring

noncomputable def mixedDualConfiguration {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central : ZMod modulus → ℝ) (point : Fin (terms + 1) → ZMod modulus) : ℝ :=
  central ((mixedDualForm coordinates none).evalMod point) *
    ∏ term, ∏ index : {index : Fin length // index ≠ coordinates term},
      functions term index.1
        ((mixedDualForm coordinates (some ⟨term, index⟩)).evalMod point)

noncomputable def recenteredMixedDualBody {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central : ZMod modulus → ℝ)
    (selected : MixedDualFactorIndex length terms coordinates)
    (first : ZMod modulus) (remaining : Fin terms → ZMod modulus) : ℝ :=
  let point := (recenterAtMixedFactorEquiv coordinates selected).symm
    (Fin.cons first remaining)
  central ((mixedDualForm coordinates none).evalMod point) *
    ∏ factor ∈ (Finset.univ :
      Finset (MixedDualFactorIndex length terms coordinates)).erase selected,
      functions factor.1 factor.2
        ((mixedDualForm coordinates (some factor)).evalMod point)

lemma mixedDualConfiguration_recenter_factor {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central : ZMod modulus → ℝ)
    (selected : MixedDualFactorIndex length terms coordinates)
    (first : ZMod modulus) (remaining : Fin terms → ZMod modulus) :
    mixedDualConfiguration coordinates functions central
        ((recenterAtMixedFactorEquiv coordinates selected).symm
          (Fin.cons first remaining)) =
      functions selected.1 selected.2 first *
        recenteredMixedDualBody coordinates functions central selected first remaining := by
  classical
  rw [mixedDualConfiguration, recenteredMixedDualBody]
  let factorFunction : MixedDualFactorIndex length terms coordinates → ℝ := fun factor =>
    functions factor.1 factor.2
      ((mixedDualForm coordinates (some factor)).evalMod
        ((recenterAtMixedFactorEquiv coordinates selected).symm
          (Fin.cons first remaining)))
  have hFlatten :
      (∏ term, ∏ index : {index : Fin length // index ≠ coordinates term},
        functions term index.1
          ((mixedDualForm coordinates (some ⟨term, index⟩)).evalMod
            ((recenterAtMixedFactorEquiv coordinates selected).symm
              (Fin.cons first remaining)))) =
        ∏ factor, factorFunction factor :=
    (Fintype.prod_sigma factorFunction).symm
  rw [hFlatten]
  have hProduct := Finset.mul_prod_erase
    (Finset.univ : Finset (MixedDualFactorIndex length terms coordinates))
    factorFunction (Finset.mem_univ selected)
  have hSelected : factorFunction selected =
      functions selected.1 selected.2 first := by
    simp [factorFunction]
  rw [← hProduct]
  rw [hSelected]
  ring

theorem mixedDualConfiguration_factor_fubini {length terms modulus : ℕ}
    (hModulus : 0 < modulus) (coordinates : Fin terms → Fin length)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central : ZMod modulus → ℝ)
    (selected : MixedDualFactorIndex length terms coordinates) :
    configurationAverage hModulus (mixedDualConfiguration coordinates functions central) =
      zmodAverage hModulus (fun first =>
        functions selected.1 selected.2 first *
          configurationAverage hModulus
            (recenteredMixedDualBody coordinates functions central selected first)) := by
  rw [← configurationAverage_equiv hModulus
    (recenterAtMixedFactorEquiv coordinates selected).symm
    (mixedDualConfiguration coordinates functions central)]
  rw [configurationAverage_succ_fubini]
  apply congrArg (zmodAverage hModulus)
  funext first
  rw [show (fun remaining => mixedDualConfiguration coordinates functions central
      ((recenterAtMixedFactorEquiv coordinates selected).symm
        (Fin.cons first remaining))) =
      (fun remaining => functions selected.1 selected.2 first *
        recenteredMixedDualBody coordinates functions central selected first remaining) by
    funext remaining
    exact mixedDualConfiguration_recenter_factor coordinates functions central selected
      first remaining]
  rw [configurationAverage_smul]

theorem mixedDualConfiguration_factor_cauchy {length terms modulus : ℕ} [NeZero modulus]
    (hModulus : 0 < modulus) (coordinates : Fin terms → Fin length)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central : ZMod modulus → ℝ)
    (selected : MixedDualFactorIndex length terms coordinates) :
    configurationAverage hModulus (mixedDualConfiguration coordinates functions central) ^ 2 ≤
      zmodAverage hModulus (fun first =>
        functions selected.1 selected.2 first ^ 2) *
      zmodAverage hModulus (fun first =>
        typeAverage (by
          simpa only [Fintype.card_prod] using
            Nat.mul_pos (Fintype.card_pos : 0 < Fintype.card (Fin terms → ZMod modulus))
              (Fintype.card_pos : 0 < Fintype.card (Fin terms → ZMod modulus)))
          (fun pair : (Fin terms → ZMod modulus) × (Fin terms → ZMod modulus) =>
            recenteredMixedDualBody coordinates functions central selected first pair.1 *
              recenteredMixedDualBody coordinates functions central selected first pair.2)) := by
  rw [mixedDualConfiguration_factor_fubini hModulus coordinates functions central selected]
  exact zmodAverage_fiber_cauchy hModulus Fintype.card_pos
    (functions selected.1 selected.2)
    (recenteredMixedDualBody coordinates functions central selected)

theorem mixedDualConfiguration_factor_weightedCauchy
    {length terms modulus : ℕ} [NeZero modulus]
    (hModulus : 0 < modulus) (coordinates : Fin terms → Fin length)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central majorant : ZMod modulus → ℝ)
    (hMajorant : ∀ value, 0 ≤ majorant value)
    (hFunctions : ∀ term index value,
      |functions term index value| ≤ majorant value + 1)
    (selected : MixedDualFactorIndex length terms coordinates) :
    configurationAverage hModulus (mixedDualConfiguration coordinates functions central) ^ 2 ≤
      zmodAverage hModulus (fun value => majorant value + 1) *
      zmodAverage hModulus (fun first => (majorant first + 1) *
        typeAverage (by
          simpa only [Fintype.card_prod] using
            Nat.mul_pos (Fintype.card_pos : 0 < Fintype.card (Fin terms → ZMod modulus))
              (Fintype.card_pos : 0 < Fintype.card (Fin terms → ZMod modulus)))
          (fun pair : (Fin terms → ZMod modulus) × (Fin terms → ZMod modulus) =>
            recenteredMixedDualBody coordinates functions central selected first pair.1 *
              recenteredMixedDualBody coordinates functions central selected first pair.2)) := by
  rw [mixedDualConfiguration_factor_fubini hModulus coordinates functions central selected]
  exact zmodAverage_weighted_fiber_cauchy hModulus Fintype.card_pos
    (fun value => majorant value + 1) (functions selected.1 selected.2)
    (recenteredMixedDualBody coordinates functions central selected)
    (fun value => by linarith [hMajorant value]) (hFunctions selected.1 selected.2)

def recenteredMixedDualIndexEquiv {length terms : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates) :
    RecenteredMixedDualIndex coordinates selected ≃
      Option {factor : MixedDualFactorIndex length terms coordinates // factor ≠ selected} where
  toFun residual :=
    match hItem : residual.1 with
    | none => none
    | some factor => some ⟨factor, fun hEqual => residual.2 (by simp [hItem, hEqual])⟩
  invFun item :=
    match item with
    | none => ⟨none, by simp⟩
    | some factor => ⟨some factor.1, fun hEqual => factor.2 (Option.some.inj hEqual)⟩
  left_inv residual := by
    rcases residual with ⟨item, hItem⟩
    cases item <;> simp
  right_inv item := by
    cases item with
    | none => rfl
    | some factor => exact congrArg some (Subtype.ext rfl)

noncomputable def recenteredMixedDualFactorValue {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central : ZMod modulus → ℝ)
    (selected : MixedDualFactorIndex length terms coordinates)
    (residual : RecenteredMixedDualIndex coordinates selected)
    (first : ZMod modulus) (remaining : Fin terms → ZMod modulus) : ℝ :=
  let point := (recenterAtMixedFactorEquiv coordinates selected).symm
    (Fin.cons first remaining)
  match residual.1 with
  | none => central ((mixedDualForm coordinates none).evalMod point)
  | some factor => functions factor.1 factor.2
      ((mixedDualForm coordinates (some factor)).evalMod point)

lemma recenteredMixedDualBody_eq_residualProduct {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central : ZMod modulus → ℝ)
    (selected : MixedDualFactorIndex length terms coordinates)
    (first : ZMod modulus) (remaining : Fin terms → ZMod modulus) :
    recenteredMixedDualBody coordinates functions central selected first remaining =
      ∏ residual : RecenteredMixedDualIndex coordinates selected,
        recenteredMixedDualFactorValue coordinates functions central selected residual
          first remaining := by
  classical
  rw [Fintype.prod_equiv (recenteredMixedDualIndexEquiv coordinates selected)
    (fun residual => recenteredMixedDualFactorValue coordinates functions central selected
      residual first remaining)
    (fun item =>
      match item with
      | none => central ((mixedDualForm coordinates none).evalMod
          ((recenterAtMixedFactorEquiv coordinates selected).symm
            (Fin.cons first remaining)))
      | some factor => functions factor.1.1 factor.1.2
          ((mixedDualForm coordinates (some factor.1)).evalMod
            ((recenterAtMixedFactorEquiv coordinates selected).symm
              (Fin.cons first remaining)))) ?_]
  · rw [Fintype.prod_option]
    simp only
    simp only [recenteredMixedDualBody]
    rw [Finset.prod_subtype (p := fun factor => factor ≠ selected)
      (Finset.univ.erase selected) (fun factor => by simp)]
  · intro residual
    rcases residual with ⟨item, hItem⟩
    cases item <;> rfl

noncomputable def duplicatedMixedDualConfiguration {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central majorant : ZMod modulus → ℝ)
    (selected : MixedDualFactorIndex length terms coordinates)
    (point : Fin (1 + (terms + terms)) → ZMod modulus) : ℝ :=
  ∏ item : DuplicatedMixedDualIndex coordinates selected,
    let value := (duplicatedMixedDualForm coordinates selected item).evalMod point
    match item with
    | none => majorant value + 1
    | some (_, residual) =>
        match residual.1 with
        | none => central value
        | some factor => functions factor.1 factor.2 value

lemma duplicatedMixedDualConfiguration_eval {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central majorant : ZMod modulus → ℝ)
    (selected : MixedDualFactorIndex length terms coordinates)
    (first : ZMod modulus)
    (remaining : (Fin terms → ZMod modulus) × (Fin terms → ZMod modulus)) :
    duplicatedMixedDualConfiguration coordinates functions central majorant selected
        (duplicatedMixedDualPoint first remaining) =
      (majorant first + 1) *
        recenteredMixedDualBody coordinates functions central selected first remaining.1 *
          recenteredMixedDualBody coordinates functions central selected first remaining.2 := by
  classical
  have hResidualProduct (rest : Fin terms → ZMod modulus) :
      (∏ residual : RecenteredMixedDualIndex coordinates selected,
        match residual.1 with
        | none => central ((mixedDualForm coordinates residual.1).evalMod
            ((recenterAtMixedFactorEquiv coordinates selected).symm
              (Fin.cons first rest)))
        | some factor => functions factor.1 factor.2
            ((mixedDualForm coordinates residual.1).evalMod
              ((recenterAtMixedFactorEquiv coordinates selected).symm
                (Fin.cons first rest)))) =
        ∏ residual : RecenteredMixedDualIndex coordinates selected,
          recenteredMixedDualFactorValue coordinates functions central selected residual
            first rest := by
    apply Fintype.prod_congr
    intro residual
    rcases residual with ⟨item, hItem⟩
    cases item <;> rfl
  rw [duplicatedMixedDualConfiguration, Fintype.prod_option,
    Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [duplicatedMixedDualForm_evalMod_none,
    duplicatedMixedDualForm_evalMod_false, duplicatedMixedDualForm_evalMod_true]
  rw [hResidualProduct remaining.2, hResidualProduct remaining.1,
    ← recenteredMixedDualBody_eq_residualProduct,
    ← recenteredMixedDualBody_eq_residualProduct]
  ring

lemma duplicatedMixedDualConfiguration_average {length terms modulus : ℕ} [NeZero modulus]
    (hModulus : 0 < modulus) (coordinates : Fin terms → Fin length)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central majorant : ZMod modulus → ℝ)
    (selected : MixedDualFactorIndex length terms coordinates) :
    configurationAverage hModulus
        (duplicatedMixedDualConfiguration coordinates functions central majorant selected) =
      zmodAverage hModulus (fun first => (majorant first + 1) *
        typeAverage (by
          simpa only [Fintype.card_prod] using
            Nat.mul_pos (Fintype.card_pos : 0 < Fintype.card (Fin terms → ZMod modulus))
              (Fintype.card_pos : 0 < Fintype.card (Fin terms → ZMod modulus)))
          (fun remaining :
              (Fin terms → ZMod modulus) × (Fin terms → ZMod modulus) =>
            recenteredMixedDualBody coordinates functions central selected first remaining.1 *
              recenteredMixedDualBody coordinates functions central selected first remaining.2)) := by
  let equivalence := duplicatedMixedDualPointEquiv (terms := terms) (modulus := modulus)
  let body := fun first
      (remaining : (Fin terms → ZMod modulus) × (Fin terms → ZMod modulus)) =>
    recenteredMixedDualBody coordinates functions central selected first remaining.1 *
      recenteredMixedDualBody coordinates functions central selected first remaining.2
  have hConfiguration : duplicatedMixedDualConfiguration coordinates functions central
      majorant selected = fun point =>
        (majorant (equivalence point).1 + 1) *
          body (equivalence point).1 (equivalence point).2 := by
    funext point
    have hPoint := equivalence.left_inv point
    change duplicatedMixedDualPoint
      (equivalence point).1 (equivalence point).2 = point at hPoint
    rw [← hPoint, duplicatedMixedDualConfiguration_eval]
    have hPair := equivalence.right_inv (equivalence point)
    change equivalence (duplicatedMixedDualPoint
      (equivalence point).1 (equivalence point).2) = equivalence point at hPair
    rw [hPair]
    dsimp only [body]
    ring
  rw [hConfiguration]
  simpa only [zmodAverage, body, equivalence] using
    configurationAverage_fubini_mul hModulus
      (Fintype.card_pos : 0 < Fintype.card (ZMod modulus))
      (Fintype.card_pos : 0 < Fintype.card
        ((Fin terms → ZMod modulus) × (Fin terms → ZMod modulus)))
      equivalence (fun first => majorant first + 1) body

theorem mixedDualConfiguration_factor_cauchy_as_configuration
    {length terms modulus : ℕ} [NeZero modulus]
    (hModulus : 0 < modulus) (coordinates : Fin terms → Fin length)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central majorant : ZMod modulus → ℝ)
    (hMajorant : ∀ value, 0 ≤ majorant value)
    (hFunctions : ∀ term index value,
      |functions term index value| ≤ majorant value + 1)
    (selected : MixedDualFactorIndex length terms coordinates) :
    configurationAverage hModulus (mixedDualConfiguration coordinates functions central) ^ 2 ≤
      zmodAverage hModulus (fun value => majorant value + 1) *
        configurationAverage hModulus
          (duplicatedMixedDualConfiguration coordinates functions central majorant selected) := by
  rw [duplicatedMixedDualConfiguration_average]
  exact mixedDualConfiguration_factor_weightedCauchy hModulus coordinates functions central
    majorant hMajorant hFunctions selected

noncomputable def groupedMixedDualConfiguration {length terms modulus arity : ℕ}
    {copy : Type*} [Fintype copy] (coordinates : Fin terms → Fin length)
    (forms : MixedDualFactorIndex length terms coordinates → copy → AffineForm arity)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (active : Finset (MixedDualFactorIndex length terms coordinates))
    (pure : (Fin arity → ZMod modulus) → ℝ) (point : Fin arity → ZMod modulus) : ℝ :=
  pure point * ∏ factor ∈ active, ∏ address : copy,
    functions factor.1 factor.2 ((forms factor address).evalMod point)

def initialGroupedMixedDualForm {length terms : ℕ}
    (coordinates : Fin terms → Fin length)
    (factor : MixedDualFactorIndex length terms coordinates) (_address : Unit) :
    AffineForm (terms + 1) :=
  mixedDualForm coordinates (some factor)

noncomputable def initialGroupedMixedDualPure {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length) (central : ZMod modulus → ℝ)
    (point : Fin (terms + 1) → ZMod modulus) : ℝ :=
  central ((mixedDualForm coordinates none).evalMod point)

lemma groupedMixedDualConfiguration_initial {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central : ZMod modulus → ℝ) :
    groupedMixedDualConfiguration coordinates (initialGroupedMixedDualForm coordinates)
        functions Finset.univ (initialGroupedMixedDualPure coordinates central) =
      mixedDualConfiguration coordinates functions central := by
  funext point
  simp only [groupedMixedDualConfiguration, initialGroupedMixedDualForm,
    initialGroupedMixedDualPure, Fintype.prod_unique]
  rw [mixedDualConfiguration, Fintype.prod_sigma]

noncomputable def groupedMixedDualPoint {copy : Type*} [Fintype copy]
    {restArity modulus : ℕ} (center : copy → ZMod modulus)
    (remaining : Fin restArity → ZMod modulus) :
    Fin (Fintype.card copy + restArity) → ZMod modulus :=
  Fin.addCases (fun index => center ((Fintype.equivFin copy).symm index)) remaining

structure GroupedMixedDualRecenter {length terms modulus arity : ℕ}
    {copy : Type*} [Fintype copy] (coordinates : Fin terms → Fin length)
    (forms : MixedDualFactorIndex length terms coordinates → copy → AffineForm arity)
    (selected : MixedDualFactorIndex length terms coordinates) where
  restArity : ℕ
  pointEquiv : (Fin arity → ZMod modulus) ≃
    (copy → ZMod modulus) × (Fin restArity → ZMod modulus)
  selected_eval : ∀ point address,
    (forms selected address).evalMod point = (pointEquiv point).1 address
  recenteredForm : MixedDualFactorIndex length terms coordinates → copy →
    AffineForm (Fintype.card copy + restArity)
  recentered_eval : ∀ center remaining factor address,
    (recenteredForm factor address).evalMod (groupedMixedDualPoint center remaining) =
      (forms factor address).evalMod (pointEquiv.symm (center, remaining))

noncomputable def initialGroupedMixedDualPointEquiv {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates) :
    (Fin (terms + 1) → ZMod modulus) ≃
      (Unit → ZMod modulus) × (Fin terms → ZMod modulus) :=
  (recenterAtMixedFactorEquiv coordinates selected).trans <|
    ((Fin.consEquiv fun _ => ZMod modulus).symm.trans <|
      Equiv.prodCongr (Equiv.funUnique Unit (ZMod modulus)).symm (Equiv.refl _))

def initialGroupedMixedDualRecenteredForm {length terms : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected factor : MixedDualFactorIndex length terms coordinates) (_address : Unit) :
    AffineForm (Fintype.card Unit + terms) where
  constant := 0
  coefficient := Fin.addCases (fun _ => 1)
    (recenteredMixedDualCoefficient coordinates selected (some factor))

noncomputable def initialGroupedMixedDualRecenter {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates) :
    GroupedMixedDualRecenter (modulus := modulus) coordinates
      (initialGroupedMixedDualForm coordinates) selected where
  restArity := terms
  pointEquiv := initialGroupedMixedDualPointEquiv coordinates selected
  selected_eval point address := by
    cases address
    simp [initialGroupedMixedDualForm, initialGroupedMixedDualPointEquiv,
      recenterAtMixedFactorEquiv]
  recenteredForm := initialGroupedMixedDualRecenteredForm coordinates selected
  recentered_eval center remaining factor address := by
    cases address
    change (initialGroupedMixedDualRecenteredForm coordinates selected factor ()).evalMod
        (groupedMixedDualPoint center remaining) =
      (mixedDualForm coordinates (some factor)).evalMod _
    rw [show (initialGroupedMixedDualPointEquiv coordinates selected).symm
        (center, remaining) =
        (recenterAtMixedFactorEquiv coordinates selected).symm
          (Fin.cons (center ()) remaining) by
      simp [initialGroupedMixedDualPointEquiv]
      rfl]
    rw [mixedDualForm_evalMod_recenter]
    simp only [initialGroupedMixedDualRecenteredForm, groupedMixedDualPoint,
      AffineForm.evalMod]
    have hCenterSum :
        (∑ index : Fin (Fintype.card Unit),
          center ((Fintype.equivFin Unit).symm index)) = center () := by
      rw [(Fintype.equivFin Unit).symm.sum_comp center]
      exact Fintype.sum_unique _
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, Int.cast_one, one_mul,
      Int.cast_zero, zero_add]
    exact congrArg (fun value => value +
      ∑ step, (recenteredMixedDualCoefficient coordinates selected (some factor) step :
        ZMod modulus) * remaining step) hCenterSum

def duplicatedGroupedMixedDualForm {centerArity restArity : ℕ}
    (side : Bool) (form : AffineForm (centerArity + restArity)) :
    AffineForm (centerArity + (restArity + restArity)) where
  constant := form.constant
  coefficient := Fin.addCases
    (fun center => form.coefficient (Fin.castAdd restArity center))
    (Fin.addCases
      (fun remaining => if side then 0 else
        form.coefficient (Fin.natAdd centerArity remaining))
      (fun remaining => if side then
        form.coefficient (Fin.natAdd centerArity remaining) else 0))

noncomputable def groupedDuplicatedMixedDualPoint {copy : Type*} [Fintype copy]
    {restArity modulus : ℕ} (center : copy → ZMod modulus)
    (remaining : (Fin restArity → ZMod modulus) × (Fin restArity → ZMod modulus)) :
    Fin (Fintype.card copy + (restArity + restArity)) → ZMod modulus :=
  Fin.addCases (fun index => center ((Fintype.equivFin copy).symm index))
    (Fin.addCases remaining.1 remaining.2)

noncomputable def groupedDuplicatedMixedDualPointEquiv {copy : Type*} [Fintype copy]
    {restArity modulus : ℕ} :
    (Fin (Fintype.card copy + (restArity + restArity)) → ZMod modulus) ≃
      (copy → ZMod modulus) ×
        ((Fin restArity → ZMod modulus) × (Fin restArity → ZMod modulus)) where
  toFun point :=
    (fun address => point (Fin.castAdd (restArity + restArity) (Fintype.equivFin copy address)),
      (fun index => point (Fin.natAdd (Fintype.card copy) (Fin.castAdd restArity index)),
        fun index => point (Fin.natAdd (Fintype.card copy) (Fin.natAdd restArity index))))
  invFun pair := groupedDuplicatedMixedDualPoint pair.1 pair.2
  left_inv point := by
    funext coordinate
    refine Fin.addCases (fun center => ?_) (fun remaining => ?_) coordinate
    · simp only [groupedDuplicatedMixedDualPoint, Fin.addCases_left,
        Equiv.apply_symm_apply]
    · refine Fin.addCases (fun index => ?_) (fun index => ?_) remaining
      · simp only [groupedDuplicatedMixedDualPoint, Fin.addCases_right,
          Fin.addCases_left]
      · simp only [groupedDuplicatedMixedDualPoint, Fin.addCases_right]
  right_inv pair := by
    rcases pair with ⟨center, left, right⟩
    apply Prod.ext
    · funext address
      simp only [groupedDuplicatedMixedDualPoint, Fin.addCases_left,
        Equiv.symm_apply_apply]
    · apply Prod.ext <;> funext index <;>
        simp only [groupedDuplicatedMixedDualPoint, Fin.addCases_right,
          Fin.addCases_left]

@[simp] lemma duplicatedGroupedMixedDualForm_eval {copy : Type*} [Fintype copy]
    {restArity modulus : ℕ} (side : Bool)
    (form : AffineForm (Fintype.card copy + restArity))
    (center : copy → ZMod modulus)
    (remaining : (Fin restArity → ZMod modulus) × (Fin restArity → ZMod modulus)) :
    (duplicatedGroupedMixedDualForm side form).evalMod
        (groupedDuplicatedMixedDualPoint center remaining) =
      form.evalMod (groupedMixedDualPoint center (if side then remaining.2 else remaining.1)) := by
  cases side <;>
    simp only [duplicatedGroupedMixedDualForm, AffineForm.evalMod,
      groupedDuplicatedMixedDualPoint, groupedMixedDualPoint, Fin.sum_univ_add,
      Fin.addCases_left, Fin.addCases_right, Bool.false_eq_true, ↓reduceIte,
      Int.cast_zero, zero_mul, Finset.sum_const_zero] <;> ring

noncomputable def groupedMixedDualSuccessorForm {length terms modulus arity : ℕ}
    {copy : Type*} [Fintype copy] {coordinates : Fin terms → Fin length}
    {forms : MixedDualFactorIndex length terms coordinates → copy → AffineForm arity}
    {selected : MixedDualFactorIndex length terms coordinates}
    (recenter : GroupedMixedDualRecenter (modulus := modulus) coordinates forms selected)
    (factor : MixedDualFactorIndex length terms coordinates) (address : Bool × copy) :
    AffineForm (Fintype.card copy + (recenter.restArity + recenter.restArity)) :=
  duplicatedGroupedMixedDualForm address.1 (recenter.recenteredForm factor address.2)

noncomputable def groupedMixedDualWeight {modulus : ℕ} {copy : Type*} [Fintype copy]
    (majorant : ZMod modulus → ℝ) (center : copy → ZMod modulus) : ℝ :=
  ∏ address : copy, (majorant (center address) + 1)

noncomputable def groupedMixedDualSuccessorPure {length terms modulus arity : ℕ}
    {copy : Type*} [Fintype copy] {coordinates : Fin terms → Fin length}
    {forms : MixedDualFactorIndex length terms coordinates → copy → AffineForm arity}
    {selected : MixedDualFactorIndex length terms coordinates}
    (recenter : GroupedMixedDualRecenter (modulus := modulus) coordinates forms selected)
    (majorant : ZMod modulus → ℝ) (pure : (Fin arity → ZMod modulus) → ℝ)
    (point : Fin (Fintype.card copy + (recenter.restArity + recenter.restArity)) →
      ZMod modulus) : ℝ :=
  let decoded := groupedDuplicatedMixedDualPointEquiv point
  groupedMixedDualWeight majorant decoded.1 *
    pure (recenter.pointEquiv.symm (decoded.1, decoded.2.1)) *
      pure (recenter.pointEquiv.symm (decoded.1, decoded.2.2))

noncomputable def groupedMixedDualBody {length terms modulus arity : ℕ}
    {copy : Type*} [Fintype copy] {coordinates : Fin terms → Fin length}
    {forms : MixedDualFactorIndex length terms coordinates → copy → AffineForm arity}
    {selected : MixedDualFactorIndex length terms coordinates}
    (recenter : GroupedMixedDualRecenter (modulus := modulus) coordinates forms selected)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (active : Finset (MixedDualFactorIndex length terms coordinates))
    (pure : (Fin arity → ZMod modulus) → ℝ) (center : copy → ZMod modulus)
    (remaining : Fin recenter.restArity → ZMod modulus) : ℝ :=
  let point := recenter.pointEquiv.symm (center, remaining)
  pure point * ∏ factor ∈ active.erase selected, ∏ address : copy,
    functions factor.1 factor.2 ((forms factor address).evalMod point)

lemma groupedMixedDualSuccessorConfiguration_eval {length terms modulus arity : ℕ}
    {copy : Type*} [Fintype copy] {coordinates : Fin terms → Fin length}
    {forms : MixedDualFactorIndex length terms coordinates → copy → AffineForm arity}
    {selected : MixedDualFactorIndex length terms coordinates}
    (recenter : GroupedMixedDualRecenter (modulus := modulus) coordinates forms selected)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (majorant : ZMod modulus → ℝ)
    (active : Finset (MixedDualFactorIndex length terms coordinates))
    (pure : (Fin arity → ZMod modulus) → ℝ) (center : copy → ZMod modulus)
    (remaining : (Fin recenter.restArity → ZMod modulus) ×
      (Fin recenter.restArity → ZMod modulus)) :
    groupedMixedDualConfiguration coordinates
        (groupedMixedDualSuccessorForm recenter) functions (active.erase selected)
        (groupedMixedDualSuccessorPure recenter majorant pure)
        (groupedDuplicatedMixedDualPoint center remaining) =
      groupedMixedDualWeight majorant center *
        groupedMixedDualBody recenter functions active pure center remaining.1 *
          groupedMixedDualBody recenter functions active pure center remaining.2 := by
  classical
  have hDecoded : groupedDuplicatedMixedDualPointEquiv
      (groupedDuplicatedMixedDualPoint center remaining) = (center, remaining) :=
    (groupedDuplicatedMixedDualPointEquiv
      (copy := copy) (restArity := recenter.restArity) (modulus := modulus)).right_inv
        (center, remaining)
  rw [groupedMixedDualConfiguration, groupedMixedDualSuccessorPure, hDecoded]
  dsimp only [groupedMixedDualSuccessorForm, groupedMixedDualBody]
  simp only [duplicatedGroupedMixedDualForm_eval, Bool.false_eq_true, ↓reduceIte,
    recenter.recentered_eval, Fintype.prod_prod_type, Fintype.prod_bool]
  rw [Finset.prod_mul_distrib]
  ring

lemma groupedMixedDualSuccessorConfiguration_average {length terms modulus arity : ℕ}
    [NeZero modulus] {copy : Type*} [Fintype copy] [DecidableEq copy]
    {coordinates : Fin terms → Fin length}
    {forms : MixedDualFactorIndex length terms coordinates → copy → AffineForm arity}
    {selected : MixedDualFactorIndex length terms coordinates}
    (hModulus : 0 < modulus)
    (recenter : GroupedMixedDualRecenter (modulus := modulus) coordinates forms selected)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (majorant : ZMod modulus → ℝ)
    (active : Finset (MixedDualFactorIndex length terms coordinates))
    (pure : (Fin arity → ZMod modulus) → ℝ) :
    configurationAverage hModulus
        (groupedMixedDualConfiguration coordinates
          (groupedMixedDualSuccessorForm recenter) functions (active.erase selected)
          (groupedMixedDualSuccessorPure recenter majorant pure)) =
      typeAverage (Fintype.card_pos : 0 < Fintype.card (copy → ZMod modulus))
        (fun center => groupedMixedDualWeight majorant center *
          typeAverage (Fintype.card_pos : 0 < Fintype.card
              ((Fin recenter.restArity → ZMod modulus) ×
                (Fin recenter.restArity → ZMod modulus)))
            (fun remaining =>
              groupedMixedDualBody recenter functions active pure center remaining.1 *
                groupedMixedDualBody recenter functions active pure center remaining.2)) := by
  let equivalence := groupedDuplicatedMixedDualPointEquiv
    (copy := copy) (restArity := recenter.restArity) (modulus := modulus)
  change typeAverage _ (groupedMixedDualConfiguration coordinates
    (groupedMixedDualSuccessorForm recenter) functions (active.erase selected)
    (groupedMixedDualSuccessorPure recenter majorant pure)) = _
  calc
    _ = typeAverage (Fintype.card_pos : 0 < Fintype.card
        ((copy → ZMod modulus) × ((Fin recenter.restArity → ZMod modulus) ×
          (Fin recenter.restArity → ZMod modulus))))
        (fun pair => groupedMixedDualConfiguration coordinates
          (groupedMixedDualSuccessorForm recenter) functions (active.erase selected)
          (groupedMixedDualSuccessorPure recenter majorant pure)
          (equivalence.symm pair)) := by
      simpa only [Equiv.symm_apply_apply] using typeAverage_equiv
        (Fintype.card_pos : 0 < Fintype.card
          (Fin (Fintype.card copy + (recenter.restArity + recenter.restArity)) →
            ZMod modulus))
        (Fintype.card_pos : 0 < Fintype.card
          ((copy → ZMod modulus) × ((Fin recenter.restArity → ZMod modulus) ×
            (Fin recenter.restArity → ZMod modulus)))) equivalence
        (fun pair => groupedMixedDualConfiguration coordinates
          (groupedMixedDualSuccessorForm recenter) functions (active.erase selected)
          (groupedMixedDualSuccessorPure recenter majorant pure)
          (equivalence.symm pair))
    _ = _ := by
      rw [show (fun pair => groupedMixedDualConfiguration coordinates
          (groupedMixedDualSuccessorForm recenter) functions (active.erase selected)
          (groupedMixedDualSuccessorPure recenter majorant pure)
          (equivalence.symm pair)) =
          (fun pair => groupedMixedDualWeight majorant pair.1 *
            (groupedMixedDualBody recenter functions active pure pair.1 pair.2.1 *
              groupedMixedDualBody recenter functions active pure pair.1 pair.2.2)) by
        funext pair
        change groupedMixedDualConfiguration coordinates
          (groupedMixedDualSuccessorForm recenter) functions (active.erase selected)
          (groupedMixedDualSuccessorPure recenter majorant pure)
          (groupedDuplicatedMixedDualPoint pair.1 pair.2) = _
        simpa only [mul_assoc] using
          groupedMixedDualSuccessorConfiguration_eval recenter functions majorant active
            pure pair.1 pair.2]
      change typeAverage _ (fun
          (pair : (copy → ZMod modulus) ×
            ((Fin recenter.restArity → ZMod modulus) ×
              (Fin recenter.restArity → ZMod modulus))) =>
        (fun (center : copy → ZMod modulus)
            (remaining : (Fin recenter.restArity → ZMod modulus) ×
              (Fin recenter.restArity → ZMod modulus)) =>
          groupedMixedDualWeight majorant center *
          (groupedMixedDualBody recenter functions active pure center remaining.1 *
            groupedMixedDualBody recenter functions active pure center remaining.2))
          pair.1 pair.2) = _
      calc
        _ = typeAverage (Fintype.card_pos : 0 < Fintype.card (copy → ZMod modulus))
            (fun center => typeAverage (Fintype.card_pos : 0 < Fintype.card
                ((Fin recenter.restArity → ZMod modulus) ×
                  (Fin recenter.restArity → ZMod modulus)))
              (fun remaining => groupedMixedDualWeight majorant center *
                (groupedMixedDualBody recenter functions active pure center remaining.1 *
                  groupedMixedDualBody recenter functions active pure center remaining.2))) := by
          simpa only [] using typeAverage_product
            (Fintype.card_pos : 0 < Fintype.card (copy → ZMod modulus))
            (Fintype.card_pos : 0 < Fintype.card
              ((Fin recenter.restArity → ZMod modulus) ×
                (Fin recenter.restArity → ZMod modulus)))
            (fun center remaining => groupedMixedDualWeight majorant center *
              (groupedMixedDualBody recenter functions active pure center remaining.1 *
                groupedMixedDualBody recenter functions active pure center remaining.2))
        _ = _ := by
          apply congrArg
            (typeAverage (Fintype.card_pos : 0 < Fintype.card (copy → ZMod modulus)))
          funext center
          rw [← typeAverage_smul]

lemma groupedMixedDual_active_card_erase_lt {length terms : ℕ}
    {coordinates : Fin terms → Fin length}
    (active : Finset (MixedDualFactorIndex length terms coordinates))
    (selected : MixedDualFactorIndex length terms coordinates)
    (hSelected : selected ∈ active) :
    (active.erase selected).card < active.card :=
  Finset.card_erase_lt_of_mem hSelected

theorem groupedMixedDual_eliminate {length terms modulus arity : ℕ} [NeZero modulus]
    {copy : Type*} [Fintype copy] [DecidableEq copy] (hModulus : 0 < modulus)
    {coordinates : Fin terms → Fin length}
    {forms : MixedDualFactorIndex length terms coordinates → copy → AffineForm arity}
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (majorant : ZMod modulus → ℝ)
    (hMajorant : ∀ value, 0 ≤ majorant value)
    (hFunctions : ∀ term index value,
      |functions term index value| ≤ majorant value + 1)
    (active : Finset (MixedDualFactorIndex length terms coordinates))
    (pure : (Fin arity → ZMod modulus) → ℝ)
    (selected : MixedDualFactorIndex length terms coordinates)
    (hSelected : selected ∈ active)
    (recenter : GroupedMixedDualRecenter (modulus := modulus) coordinates forms selected) :
    configurationAverage hModulus
        (groupedMixedDualConfiguration coordinates forms functions active pure) ^ 2 ≤
      typeAverage (Fintype.card_pos : 0 < Fintype.card (copy → ZMod modulus))
          (groupedMixedDualWeight majorant) *
        configurationAverage hModulus
          (groupedMixedDualConfiguration coordinates
            (groupedMixedDualSuccessorForm recenter) functions (active.erase selected)
            (groupedMixedDualSuccessorPure recenter majorant pure)) := by
  let copyDecidableEq : DecidableEq copy := inferInstance
  classical
  letI : DecidableEq copy := copyDecidableEq
  let selectedFactor : (copy → ZMod modulus) → ℝ := fun center =>
    ∏ address : copy, functions selected.1 selected.2 (center address)
  let body := groupedMixedDualBody recenter functions active pure
  have hSplit : groupedMixedDualConfiguration coordinates forms functions active pure =
      fun point => selectedFactor (recenter.pointEquiv point).1 *
        body (recenter.pointEquiv point).1 (recenter.pointEquiv point).2 := by
    funext point
    have hSelectedValues :
        (∏ address : copy,
          functions selected.1 selected.2 ((forms selected address).evalMod point)) =
          selectedFactor (recenter.pointEquiv point).1 := by
      apply Fintype.prod_congr
      intro address
      rw [recenter.selected_eval]
    dsimp only [groupedMixedDualConfiguration, groupedMixedDualBody, body]
    simp only [Prod.eta, Equiv.symm_apply_apply]
    rw [← Finset.mul_prod_erase active _ hSelected, hSelectedValues]
    ring
  have hFubini :
      configurationAverage hModulus
          (groupedMixedDualConfiguration coordinates forms functions active pure) =
        typeAverage (Fintype.card_pos : 0 < Fintype.card (copy → ZMod modulus))
          (fun center => selectedFactor center *
            typeAverage (Fintype.card_pos : 0 < Fintype.card
                (Fin recenter.restArity → ZMod modulus))
              (body center)) := by
    rw [hSplit]
    change typeAverage _ (fun point =>
      (fun pair => selectedFactor pair.1 * body pair.1 pair.2)
        (recenter.pointEquiv point)) = _
    calc
      _ = typeAverage (Fintype.card_pos : 0 < Fintype.card
          ((copy → ZMod modulus) × (Fin recenter.restArity → ZMod modulus)))
          (fun pair => selectedFactor pair.1 * body pair.1 pair.2) :=
        typeAverage_equiv
          (Fintype.card_pos : 0 < Fintype.card (Fin arity → ZMod modulus))
          (Fintype.card_pos : 0 < Fintype.card
            ((copy → ZMod modulus) × (Fin recenter.restArity → ZMod modulus)))
          recenter.pointEquiv (fun pair => selectedFactor pair.1 * body pair.1 pair.2)
      _ = _ := by
        calc
          _ = typeAverage (Fintype.card_pos : 0 < Fintype.card (copy → ZMod modulus))
              (fun center => typeAverage (Fintype.card_pos : 0 < Fintype.card
                  (Fin recenter.restArity → ZMod modulus))
                (fun remaining => selectedFactor center * body center remaining)) := by
            simpa only [] using typeAverage_product
              (Fintype.card_pos : 0 < Fintype.card (copy → ZMod modulus))
              (Fintype.card_pos : 0 < Fintype.card
                (Fin recenter.restArity → ZMod modulus))
              (fun center remaining => selectedFactor center * body center remaining)
          _ = _ := by
            apply congrArg
              (typeAverage (Fintype.card_pos : 0 < Fintype.card (copy → ZMod modulus)))
            funext center
            rw [← typeAverage_smul]
  rw [hFubini, groupedMixedDualSuccessorConfiguration_average hModulus recenter
    functions majorant active pure]
  exact typeAverage_weighted_fiber_cauchy
    (Fintype.card_pos : 0 < Fintype.card (copy → ZMod modulus))
    (Fintype.card_pos : 0 < Fintype.card (Fin recenter.restArity → ZMod modulus))
    (groupedMixedDualWeight majorant) selectedFactor body
    (fun center => by
      dsimp only [groupedMixedDualWeight]
      apply Finset.prod_nonneg
      intro address hAddress
      linarith [hMajorant (center address)])
    (fun center => by
      dsimp only [selectedFactor, groupedMixedDualWeight]
      rw [abs_prod]
      change Finset.univ.prod (fun address : copy =>
          |functions selected.1 selected.2 (center address)|) ≤
        Finset.univ.prod (fun address : copy => majorant (center address) + 1)
      apply Finset.prod_le_prod
      · intro address hAddress
        exact abs_nonneg _
      · intro address hAddress
        exact hFunctions selected.1 selected.2 (center address))

theorem configurationAverage_signedProduct_le {arity modulus : ℕ}
    {index : Type*} [Fintype index] (hModulus : 0 < modulus)
    (values : index → (Fin arity → ZMod modulus) → ℝ) (sign : index → ℝ)
    (error : ℝ)
    (hSign : ∀ item, |sign item| ≤ 1)
    (hCancellation : ∏ item, (1 + sign item) = 0)
    (hSelected : ∀ selected : Finset index,
      |configurationAverage hModulus (fun point =>
        ∏ item ∈ selected, values item point) - 1| ≤ error) :
    |configurationAverage hModulus (fun point =>
      ∏ item, (values item point + sign item))| ≤
        (2 : ℝ) ^ Fintype.card index * error := by
  classical
  let allItems : Finset index := Finset.univ
  let coefficient : Finset index → ℝ := fun selected =>
    ∏ item ∈ allItems \ selected, sign item
  let selectedAverage : Finset index → ℝ := fun selected =>
    configurationAverage hModulus (fun point =>
      ∏ item ∈ selected, values item point)
  have hExpansion : (fun point => ∏ item, (values item point + sign item)) =
      (fun point => ∑ selected ∈ allItems.powerset,
        coefficient selected * ∏ item ∈ selected, values item point) := by
    funext point
    change (∏ item ∈ allItems, (values item point + sign item)) = _
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro selected hSelectedSet
    dsimp only [coefficient]
    ring
  rw [hExpansion, configurationAverage_finset_sum]
  simp_rw [configurationAverage_smul]
  change |∑ selected ∈ allItems.powerset,
    coefficient selected * selectedAverage selected| ≤ _
  have hCoefficientSum : ∑ selected ∈ allItems.powerset, coefficient selected = 0 := by
    calc
      ∑ selected ∈ allItems.powerset, coefficient selected =
          ∑ selected ∈ allItems.powerset,
            (∏ _item ∈ selected, (1 : ℝ)) *
              ∏ item ∈ allItems \ selected, sign item := by
            apply Finset.sum_congr rfl
            intro selected hSelectedSet
            simp [coefficient]
      _ = ∏ item ∈ allItems, ((1 : ℝ) + sign item) :=
        (Finset.prod_add (fun _item => (1 : ℝ)) sign allItems).symm
      _ = ∏ item, ((1 : ℝ) + sign item) := by simp [allItems]
      _ = 0 := hCancellation
  have hCentered :
      (∑ selected ∈ allItems.powerset,
        coefficient selected * selectedAverage selected) =
      ∑ selected ∈ allItems.powerset,
        coefficient selected * (selectedAverage selected - 1) := by
    calc
      (∑ selected ∈ allItems.powerset,
          coefficient selected * selectedAverage selected) =
        ∑ selected ∈ allItems.powerset,
          (coefficient selected * (selectedAverage selected - 1) +
            coefficient selected) := by
              apply Finset.sum_congr rfl
              intro selected hSelectedSet
              ring
      _ = (∑ selected ∈ allItems.powerset,
          coefficient selected * (selectedAverage selected - 1)) +
            ∑ selected ∈ allItems.powerset, coefficient selected := by
              rw [Finset.sum_add_distrib]
      _ = ∑ selected ∈ allItems.powerset,
          coefficient selected * (selectedAverage selected - 1) := by
            rw [hCoefficientSum, add_zero]
  rw [hCentered]
  calc
    |∑ selected ∈ allItems.powerset,
        coefficient selected * (selectedAverage selected - 1)| ≤
      ∑ selected ∈ allItems.powerset,
        |coefficient selected * (selectedAverage selected - 1)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _selected ∈ allItems.powerset, error := by
      apply Finset.sum_le_sum
      intro selected hSelectedSet
      rw [abs_mul]
      have hCoefficient : |coefficient selected| ≤ 1 := by
        dsimp only [coefficient]
        rw [Finset.abs_prod]
        exact Finset.prod_le_one (fun _ _ => abs_nonneg _)
          (fun item hItem => hSign item)
      exact calc
        |coefficient selected| * |selectedAverage selected - 1| ≤
            1 * error := mul_le_mul hCoefficient (hSelected selected)
              (abs_nonneg _) (by norm_num)
        _ = error := one_mul error
    _ = (allItems.powerset.card : ℝ) * error := by simp
    _ = (2 : ℝ) ^ Fintype.card index * error := by
      rw [Finset.card_powerset]
      simp [allItems]

def duplicatedMixedDualSign {length terms : ℕ}
    {coordinates : Fin terms → Fin length}
    {selected : MixedDualFactorIndex length terms coordinates}
    (item : DuplicatedMixedDualIndex coordinates selected) : ℝ :=
  match item with
  | none => 1
  | some (_, residual) =>
      match residual.1 with
      | none => -1
      | some _ => 1

noncomputable def duplicatedMixedDualPureConfiguration {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates)
    (majorant : ZMod modulus → ℝ)
    (point : Fin (1 + (terms + terms)) → ZMod modulus) : ℝ :=
  ∏ item : DuplicatedMixedDualIndex coordinates selected,
    (majorant ((duplicatedMixedDualForm coordinates selected item).evalMod point) +
      duplicatedMixedDualSign item)

theorem duplicatedMixedDualPureConfiguration_le {length terms modulus : ℕ}
    (hModulus : 0 < modulus) {budget : ComplexityBudget}
    {pseudorandomError : ℝ} {majorant : ZMod modulus → ℝ}
    (hPseudorandom :
      IsPseudorandomWithin length budget pseudorandomError modulus hModulus majorant)
    (hBudget : budget.LinearFormsDominates (duplicatedMixedDualBudget length terms))
    (coordinates : Fin terms → Fin length)
    (selected : MixedDualFactorIndex length terms coordinates) :
    |configurationAverage hModulus
      (duplicatedMixedDualPureConfiguration coordinates selected majorant)| ≤
        (2 : ℝ) ^ Fintype.card (DuplicatedMixedDualIndex coordinates selected) *
          pseudorandomError := by
  classical
  apply configurationAverage_signedProduct_le hModulus
    (fun item point => majorant
      ((duplicatedMixedDualForm coordinates selected item).evalMod point))
    duplicatedMixedDualSign pseudorandomError
  · intro item
    cases item with
    | none => simp [duplicatedMixedDualSign]
    | some item =>
        rcases item with ⟨copy, residual⟩
        cases hItem : residual.1 <;> simp [duplicatedMixedDualSign, hItem]
  · let centralResidual : RecenteredMixedDualIndex coordinates selected :=
      ⟨none, by simp⟩
    let centralItem : DuplicatedMixedDualIndex coordinates selected :=
      some (false, centralResidual)
    rw [show (∏ item : DuplicatedMixedDualIndex coordinates selected,
        (1 + duplicatedMixedDualSign item)) =
      ∏ item ∈ (Finset.univ :
        Finset (DuplicatedMixedDualIndex coordinates selected)),
          (1 + duplicatedMixedDualSign item) by simp]
    apply Finset.prod_eq_zero (Finset.mem_univ centralItem)
    simp [centralItem, centralResidual, duplicatedMixedDualSign]
  · intro selectedForms
    have hFamily := (selectedDuplicatedMixedDualFamily_isAdmissibleWithin hModulus
      hPseudorandom.two_le_length hPseudorandom.length_lt_modulus coordinates selected
        selectedForms).monoLinearForms hBudget
    have hEstimate := hPseudorandom.linear_forms
      (1 + (terms + terms)) selectedForms.card
        (selectedDuplicatedMixedDualFamily coordinates selected selectedForms) hFamily
    have hProducts : (fun point =>
        ∏ item : Fin selectedForms.card,
          majorant (((selectedDuplicatedMixedDualFamily coordinates selected selectedForms)
            item).evalMod point)) =
      (fun point => ∏ item ∈ selectedForms,
        majorant ((duplicatedMixedDualForm coordinates selected item).evalMod point)) := by
      funext point
      exact finsetProduct_equivFin selectedForms (fun item =>
        majorant ((duplicatedMixedDualForm coordinates selected item).evalMod point))
    rw [hProducts] at hEstimate
    exact hEstimate

lemma mixedDualConfiguration_cons {length terms modulus : ℕ}
    (coordinates : Fin terms → Fin length)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central : ZMod modulus → ℝ) (first : ZMod modulus)
    (remaining : Fin terms → ZMod modulus) :
    mixedDualConfiguration coordinates functions central (Fin.cons first remaining) =
      central first * ∏ term,
        ∏ index : {index : Fin length // index ≠ coordinates term},
          functions term index.1
            (first + apOffset (coordinates term) index.1 * remaining term) := by
  simp only [mixedDualConfiguration, mixedDualForm_evalMod_none]
  congr 1
  apply Fintype.prod_congr
  intro term
  apply Fintype.prod_congr
  intro index
  simp only [mixedDualForm_evalMod_some]

theorem mixedDualConfiguration_fubini {length terms modulus : ℕ}
    (hModulus : 0 < modulus) (coordinates : Fin terms → Fin length)
    (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ)
    (central : ZMod modulus → ℝ) :
    configurationAverage hModulus
        (mixedDualConfiguration coordinates functions central) =
      zmodAverage hModulus (fun value => central value *
        ∏ term, dualAP hModulus (coordinates term) (functions term) value) := by
  rw [configurationAverage_succ_fubini]
  apply congrArg (zmodAverage hModulus)
  funext value
  rw [show (fun remaining =>
      mixedDualConfiguration coordinates functions central (Fin.cons value remaining)) =
      (fun remaining => central value *
        ∏ term, ∏ index : {index : Fin length // index ≠ coordinates term},
          functions term index.1
            (value + apOffset (coordinates term) index.1 * remaining term)) by
    funext remaining
    exact mixedDualConfiguration_cons coordinates functions central value remaining]
  rw [configurationAverage_smul,
    configurationAverage_coordinateProduct (functions := fun term step =>
      ∏ index : {index : Fin length // index ≠ coordinates term},
        functions term index.1
          (value + apOffset (coordinates term) index.1 * step))]
  congr 1
  apply Fintype.prod_congr
  intro term
  simp only [dualAP]
  apply congrArg (zmodAverage hModulus)
  funext step
  exact (Finset.prod_subtype (Finset.univ.erase (coordinates term))
    (fun index => by simp) (fun index =>
      functions term index (value + apOffset (coordinates term) index * step))).symm

lemma dualAP_one {length modulus : ℕ} (hModulus : 0 < modulus)
    (coordinate : Fin length) :
    dualAP hModulus coordinate (fun _ _ => 1) = (fun _ => 1) := by
  funext value
  simp [dualAP, zmodAverage_const]

lemma IsDualTest.exists_signedBoundedGenerator {length modulus : ℕ}
    (hModulus : 0 < modulus) {majorant test : ZMod modulus → ℝ}
    (hLength : 2 ≤ length) (hMajorant : ∀ value, 0 ≤ majorant value)
    (hTest : IsDualTest length hModulus majorant test) :
    ∃ (sign : ℝ) (coordinate : Fin length)
        (functions : Fin length → ZMod modulus → ℝ),
      |sign| = 1 ∧
      (∀ index value, |functions index value| ≤ majorant value + 1) ∧
      test = fun value => sign * dualAP hModulus coordinate functions value := by
  let coordinate : Fin length := ⟨0, by omega⟩
  rcases hTest with rfl | rfl | ⟨generator, hGenerator, rfl | rfl⟩
  · refine ⟨1, coordinate, fun _ _ => 1, by simp, ?_, ?_⟩
    · intro index value
      simp only [abs_one]
      linarith [hMajorant value]
    · rw [dualAP_one hModulus coordinate]
      simp
  · refine ⟨-1, coordinate, fun _ _ => 1, by simp, ?_, ?_⟩
    · intro index value
      simp only [abs_one]
      linarith [hMajorant value]
    · rw [dualAP_one hModulus coordinate]
      simp
  · obtain ⟨generatorCoordinate, functions, hFunctions, hGenerator⟩ := hGenerator
    refine ⟨1, generatorCoordinate, functions, by simp, hFunctions, ?_⟩
    rw [hGenerator]
    simp
  · obtain ⟨generatorCoordinate, functions, hFunctions, hGenerator⟩ := hGenerator
    refine ⟨-1, generatorCoordinate, functions, by simp, hFunctions, ?_⟩
    rw [hGenerator]
    funext value
    ring

structure SignedDualProductRepresentation (length terms : ℕ) {modulus : ℕ}
    (hModulus : 0 < modulus) (majorant test : ZMod modulus → ℝ) where
  sign : ℝ
  coordinates : Fin terms → Fin length
  functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ
  sign_abs : |sign| = 1
  functions_bounded :
    ∀ term index value, |functions term index value| ≤ majorant value + 1
  representation :
    test = fun value => sign *
      ∏ term, dualAP hModulus (coordinates term) (functions term) value

theorem IsDualProductTest.exists_signedRepresentation
    {length productBudget modulus : ℕ} {hModulus : 0 < modulus}
    {majorant test : ZMod modulus → ℝ}
    (hLength : 2 ≤ length) (hMajorant : ∀ value, 0 ≤ majorant value)
    (hTest : IsDualProductTest length productBudget hModulus majorant test) :
    ∃ terms : ℕ,
      ∃ _representation : SignedDualProductRepresentation
          length terms hModulus majorant test,
        terms ≤ productBudget := by
  classical
  obtain ⟨terms, factors, hTerms, hFactors, hTest | hTest⟩ := hTest
  · have hRepresentations := fun term =>
      IsDualTest.exists_signedBoundedGenerator hModulus hLength hMajorant (hFactors term)
    choose signs coordinates functions hSigns hFunctions hFactor using hRepresentations
    refine ⟨terms, {
      sign := ∏ term, signs term
      coordinates := coordinates
      functions := functions
      sign_abs := ?_
      functions_bounded := hFunctions
      representation := ?_ }, hTerms⟩
    · rw [abs_prod]
      simp_rw [hSigns]
      simp
    · rw [hTest]
      funext value
      calc
        (∏ term, factors term value) =
            ∏ term, signs term *
              dualAP hModulus (coordinates term) (functions term) value := by
          apply Fintype.prod_congr
          intro term
          exact congrFun (hFactor term) value
        _ = (∏ term, signs term) *
            ∏ term, dualAP hModulus (coordinates term) (functions term) value := by
          rw [Finset.prod_mul_distrib]
  · have hRepresentations := fun term =>
      IsDualTest.exists_signedBoundedGenerator hModulus hLength hMajorant (hFactors term)
    choose signs coordinates functions hSigns hFunctions hFactor using hRepresentations
    refine ⟨terms, {
      sign := -(∏ term, signs term)
      coordinates := coordinates
      functions := functions
      sign_abs := ?_
      functions_bounded := hFunctions
      representation := ?_ }, hTerms⟩
    · rw [abs_neg, abs_prod]
      simp_rw [hSigns]
      simp
    · rw [hTest]
      funext value
      calc
        -(∏ term, factors term value) =
            -(∏ term, signs term *
              dualAP hModulus (coordinates term) (functions term) value) := by
          congr 1
          apply Fintype.prod_congr
          intro term
          exact congrFun (hFactor term) value
        _ = -(∏ term, signs term) *
            ∏ term, dualAP hModulus (coordinates term) (functions term) value := by
          rw [Finset.prod_mul_distrib]
          ring

lemma SignedDualProductRepresentation.correlation_eq_configuration
    {length terms modulus : ℕ} {hModulus : 0 < modulus}
    {majorant test : ZMod modulus → ℝ}
    (representation :
      SignedDualProductRepresentation length terms hModulus majorant test) :
    zmodAverage hModulus (fun value => (majorant value - 1) * test value) =
      representation.sign * configurationAverage hModulus
        (mixedDualConfiguration representation.coordinates representation.functions
          (fun value => majorant value - 1)) := by
  calc
    zmodAverage hModulus (fun value => (majorant value - 1) * test value) =
        zmodAverage hModulus (fun value => (majorant value - 1) *
          (representation.sign * ∏ term,
            dualAP hModulus (representation.coordinates term)
              (representation.functions term) value)) := by
      apply congrArg (zmodAverage hModulus)
      funext value
      rw [congrFun representation.representation value]
    _ = representation.sign * zmodAverage hModulus (fun value =>
          (majorant value - 1) * ∏ term,
            dualAP hModulus (representation.coordinates term)
              (representation.functions term) value) := by
      rw [← zmodAverage_smul]
      apply congrArg (zmodAverage hModulus)
      funext value
      ring
    _ = representation.sign * configurationAverage hModulus
        (mixedDualConfiguration representation.coordinates representation.functions
          (fun value => majorant value - 1)) := by
      rw [mixedDualConfiguration_fubini]

lemma SignedDualProductRepresentation.abs_correlation_eq
    {length terms modulus : ℕ} {hModulus : 0 < modulus}
    {majorant test : ZMod modulus → ℝ}
    (representation :
      SignedDualProductRepresentation length terms hModulus majorant test) :
    |zmodAverage hModulus (fun value => (majorant value - 1) * test value)| =
      |configurationAverage hModulus
        (mixedDualConfiguration representation.coordinates representation.functions
          (fun value => majorant value - 1))| := by
  rw [representation.correlation_eq_configuration, abs_mul, representation.sign_abs, one_mul]

def MixedDualCorrelationControlAt (length productBudget : ℕ) {modulus : ℕ}
    (hModulus : 0 < modulus) (majorant : ZMod modulus → ℝ) (error : ℝ) : Prop :=
  ∀ (terms : ℕ), terms ≤ productBudget →
    ∀ (coordinates : Fin terms → Fin length)
      (functions : (term : Fin terms) → Fin length → ZMod modulus → ℝ),
      (∀ term index value, |functions term index value| ≤ majorant value + 1) →
      |configurationAverage hModulus
        (mixedDualConfiguration coordinates functions
          (fun value => majorant value - 1))| ≤ error

theorem dualProductControl_of_mixedDualCorrelationControl
    {length productBudget modulus : ℕ} (hModulus : 0 < modulus)
    {majorant : ZMod modulus → ℝ} {error : ℝ} (hLength : 2 ≤ length)
    (hMajorant : ∀ value, 0 ≤ majorant value)
    (hControl :
      MixedDualCorrelationControlAt length productBudget hModulus majorant error) :
    DualProductControlAt length productBudget hModulus majorant error := by
  intro test hTest
  obtain ⟨terms, representation, hTerms⟩ :=
    IsDualProductTest.exists_signedRepresentation hLength hMajorant hTest
  rw [representation.abs_correlation_eq]
  exact hControl terms hTerms representation.coordinates representation.functions
    representation.functions_bounded

theorem dualProductControl_zero_of_pseudorandomWithin
    {length modulus : ℕ} (hModulus : 0 < modulus) {budget : ComplexityBudget}
    {pseudorandomError : ℝ} {majorant : ZMod modulus → ℝ}
    (hPseudorandom :
      IsPseudorandomWithin length budget pseudorandomError modulus hModulus majorant) :
    DualProductControlAt length 0 hModulus majorant pseudorandomError := by
  intro test hTest
  obtain ⟨terms, factors, hTerms, hFactors, hTest | hTest⟩ := hTest
  · have hTermsZero : terms = 0 := Nat.eq_zero_of_le_zero hTerms
    subst terms
    rw [hTest]
    simpa only [Fintype.prod_empty, mul_one, zmodAverage_sub, zmodAverage_const] using
      hPseudorandom.normalized
  · have hTermsZero : terms = 0 := Nat.eq_zero_of_le_zero hTerms
    subst terms
    rw [hTest]
    simp only [Fintype.prod_empty]
    rw [show (fun value => (majorant value - 1) * -1) =
        (fun value => (-1 : ℝ) * (majorant value - 1)) by
      funext value
      ring, zmodAverage_smul, abs_mul]
    simpa only [abs_neg, abs_one, one_mul, zmodAverage_sub, zmodAverage_const] using
      hPseudorandom.normalized

end Submission.DualProductExpansion
