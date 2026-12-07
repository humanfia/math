import Submission.SieveHyperplane

open scoped BigOperators

namespace Submission.SieveHyperplanePair

open Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.SieveCanonical
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveHyperplane
open Submission.SieveLocalPrime
open Submission.SievePrimewise

def affinePairEquiv {prime : ℕ} [Fact prime.Prime]
    (firstX firstY firstConstant secondX secondY secondConstant : ZMod prime)
    (hDeterminant : firstX * secondY - firstY * secondX ≠ 0) :
    ZMod prime × ZMod prime ≃ ZMod prime × ZMod prime where
  toFun point :=
    (firstX * point.1 + firstY * point.2 + firstConstant,
      secondX * point.1 + secondY * point.2 + secondConstant)
  invFun value :=
    ((firstX * secondY - firstY * secondX)⁻¹ *
        (secondY * (value.1 - firstConstant) - firstY * (value.2 - secondConstant)),
      (firstX * secondY - firstY * secondX)⁻¹ *
        (-secondX * (value.1 - firstConstant) + firstX * (value.2 - secondConstant)))
  left_inv point := by
    apply Prod.ext <;> dsimp
    · rw [show secondY *
            (firstX * point.1 + firstY * point.2 + firstConstant - firstConstant) -
          firstY *
            (secondX * point.1 + secondY * point.2 + secondConstant - secondConstant) =
          (firstX * secondY - firstY * secondX) * point.1 by ring]
      simp [hDeterminant]
    · rw [show -secondX *
            (firstX * point.1 + firstY * point.2 + firstConstant - firstConstant) +
          firstX *
            (secondX * point.1 + secondY * point.2 + secondConstant - secondConstant) =
          (firstX * secondY - firstY * secondX) * point.2 by ring]
      simp [hDeterminant]
  right_inv value := by
    apply Prod.ext <;> dsimp
    · rw [show firstX *
            ((firstX * secondY - firstY * secondX)⁻¹ *
              (secondY * (value.1 - firstConstant) -
                firstY * (value.2 - secondConstant))) +
          firstY *
            ((firstX * secondY - firstY * secondX)⁻¹ *
              (-secondX * (value.1 - firstConstant) +
                firstX * (value.2 - secondConstant))) + firstConstant =
          (firstX * secondY - firstY * secondX)⁻¹ *
              (firstX * secondY - firstY * secondX) *
              (value.1 - firstConstant) + firstConstant by ring]
      simp [hDeterminant]
    · rw [show secondX *
            ((firstX * secondY - firstY * secondX)⁻¹ *
              (secondY * (value.1 - firstConstant) -
                firstY * (value.2 - secondConstant))) +
          secondY *
            ((firstX * secondY - firstY * secondX)⁻¹ *
              (-secondX * (value.1 - firstConstant) +
                firstX * (value.2 - secondConstant))) + secondConstant =
          (firstX * secondY - firstY * secondX)⁻¹ *
              (firstX * secondY - firstY * secondX) *
              (value.2 - secondConstant) + secondConstant by ring]
      simp [hDeterminant]

def configurationPairEquiv {remaining : ℕ} (α : Type*)
    (first : Fin (remaining + 2)) (second : Fin (remaining + 1)) :
    (Fin (remaining + 2) → α) ≃ (Fin remaining → α) × (α × α) :=
  ((Fin.insertNthEquiv (fun _ : Fin (remaining + 2) => α) first).symm.trans
      (Equiv.prodCongr (Equiv.refl α)
        (Fin.insertNthEquiv (fun _ : Fin (remaining + 1) => α) second).symm)).trans
    ((Equiv.prodAssoc α α (Fin remaining → α)).symm.trans
      (Equiv.prodComm (α × α) (Fin remaining → α)))

@[simp] lemma configurationPairEquiv_insertNth {remaining : ℕ} (α : Type*)
    (first : Fin (remaining + 2)) (second : Fin (remaining + 1))
    (firstValue secondValue : α) (rest : Fin remaining → α) :
    configurationPairEquiv α first second
        (first.insertNth firstValue (second.insertNth secondValue rest)) =
      (rest, (firstValue, secondValue)) := by
  simp [configurationPairEquiv]

lemma configurationPairEquiv_symm {remaining : ℕ} (α : Type*)
    (first : Fin (remaining + 2)) (second : Fin (remaining + 1))
    (point : (Fin remaining → α) × (α × α)) :
    (configurationPairEquiv α first second).symm point =
      first.insertNth point.2.1 (second.insertNth point.2.2 point.1) := by
  apply (configurationPairEquiv α first second).injective
  simp

lemma evalMod_insertTwo
    {remaining modulus : ℕ} (form : AffineForm (remaining + 2))
    (first : Fin (remaining + 2)) (second : Fin (remaining + 1))
    (firstValue secondValue : ZMod modulus) (rest : Fin remaining → ZMod modulus) :
    form.evalMod (first.insertNth firstValue (second.insertNth secondValue rest)) =
      (form.coefficient first : ZMod modulus) * firstValue +
        (form.coefficient (first.succAbove second) : ZMod modulus) * secondValue +
        (form.constant + ∑ index,
          (form.coefficient (first.succAbove (second.succAbove index)) : ZMod modulus) *
            rest index) := by
  unfold AffineForm.evalMod
  rw [Fin.sum_univ_succAbove _ first, Fin.sum_univ_succAbove _ second]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

theorem configurationAverage_affine_zero_pair
    {arity prime : ℕ} (hPrime : prime.Prime)
    (firstForm secondForm : AffineForm arity)
    (hNonproportional :
      ¬AffineForm.LinearPartsProportionalMod (N := prime) firstForm secondForm) :
    configurationAverage hPrime.pos (fun point =>
        (if firstForm.evalMod point = 0 then 1 else 0) *
          if secondForm.evalMod point = 0 then 1 else 0) =
      (1 / prime) ^ 2 := by
  letI : Fact prime.Prime := ⟨hPrime⟩
  simp only [AffineForm.LinearPartsProportionalMod] at hNonproportional
  push Not at hNonproportional
  obtain ⟨firstCoordinate, secondCoordinate, hMinor⟩ := hNonproportional
  have hCoordinates : secondCoordinate ≠ firstCoordinate := by
    intro hEqual
    subst secondCoordinate
    exact hMinor rfl
  cases arity with
  | zero => exact Fin.elim0 firstCoordinate
  | succ predecessor =>
      cases predecessor with
      | zero =>
          exact False.elim (hCoordinates ((Fin.eq_zero secondCoordinate).trans
            (Fin.eq_zero firstCoordinate).symm))
      | succ remaining =>
          obtain ⟨second, hSecond⟩ := Fin.exists_succAbove_eq hCoordinates
          let split := configurationPairEquiv (ZMod prime) firstCoordinate second
          let zeroIndicator : ZMod prime → ℝ := fun value => if value = 0 then 1 else 0
          let fiberFunction (rest : Fin remaining → ZMod prime)
              (pair : ZMod prime × ZMod prime) : ℝ :=
            zeroIndicator
                (firstForm.evalMod
                  (firstCoordinate.insertNth pair.1 (second.insertNth pair.2 rest))) *
              zeroIndicator
                (secondForm.evalMod
                  (firstCoordinate.insertNth pair.1 (second.insertNth pair.2 rest)))
          have hSplitFunction :
              (fun point : Fin (remaining + 2) → ZMod prime =>
                (if firstForm.evalMod point = 0 then 1 else 0) *
                  if secondForm.evalMod point = 0 then 1 else 0) =
              fun point => fiberFunction (split point).1 (split point).2 := by
            funext point
            change zeroIndicator (firstForm.evalMod point) *
                zeroIndicator (secondForm.evalMod point) =
              zeroIndicator
                  (firstForm.evalMod
                    (firstCoordinate.insertNth (split point).2.1
                      (second.insertNth (split point).2.2 (split point).1))) *
                zeroIndicator
                  (secondForm.evalMod
                    (firstCoordinate.insertNth (split point).2.1
                      (second.insertNth (split point).2.2 (split point).1)))
            rw [← configurationPairEquiv_symm]
            exact congrArg
              (fun configuration =>
                zeroIndicator (firstForm.evalMod configuration) *
                  zeroIndicator (secondForm.evalMod configuration))
              (split.symm_apply_apply point).symm
          let hPairCard : 0 < Fintype.card (ZMod prime × ZMod prime) := by
            simpa only [Fintype.card_prod] using
              Nat.mul_pos (Fintype.card_pos : 0 < Fintype.card (ZMod prime))
                (Fintype.card_pos : 0 < Fintype.card (ZMod prime))
          have hFiber (rest : Fin remaining → ZMod prime) :
              typeAverage hPairCard (fiberFunction rest) = (1 / prime) ^ 2 := by
            have hSecondCoordinate : firstCoordinate.succAbove second = secondCoordinate :=
              hSecond
            let firstConstant : ZMod prime :=
              firstForm.constant + ∑ index,
                (firstForm.coefficient
                    (firstCoordinate.succAbove (second.succAbove index)) : ZMod prime) *
                  rest index
            let secondConstant : ZMod prime :=
              secondForm.constant + ∑ index,
                (secondForm.coefficient
                    (firstCoordinate.succAbove (second.succAbove index)) : ZMod prime) *
                  rest index
            have hDeterminant :
                (firstForm.coefficient firstCoordinate : ZMod prime) *
                      secondForm.coefficient (firstCoordinate.succAbove second) -
                    (firstForm.coefficient (firstCoordinate.succAbove second) : ZMod prime) *
                      secondForm.coefficient firstCoordinate ≠ 0 := by
              rw [hSecondCoordinate]
              exact sub_ne_zero.mpr hMinor
            let pairEquiv := affinePairEquiv
              (firstForm.coefficient firstCoordinate)
              (firstForm.coefficient (firstCoordinate.succAbove second)) firstConstant
              (secondForm.coefficient firstCoordinate)
              (secondForm.coefficient (firstCoordinate.succAbove second)) secondConstant
              hDeterminant
            have hFiberAsPair : fiberFunction rest = fun pair =>
                zeroIndicator (pairEquiv pair).1 * zeroIndicator (pairEquiv pair).2 := by
              funext pair
              dsimp [fiberFunction, pairEquiv, affinePairEquiv, firstConstant,
                secondConstant, zeroIndicator]
              rw [evalMod_insertTwo, evalMod_insertTwo]
            rw [hFiberAsPair]
            calc
              typeAverage _ (fun pair =>
                  zeroIndicator (pairEquiv pair).1 * zeroIndicator (pairEquiv pair).2) =
                  typeAverage hPairCard
                    (fun pair : ZMod prime × ZMod prime =>
                      zeroIndicator pair.1 * zeroIndicator pair.2) :=
                by simpa only [] using
                  (typeAverage_equiv hPairCard hPairCard pairEquiv
                    (fun pair : ZMod prime × ZMod prime =>
                      zeroIndicator pair.1 * zeroIndicator pair.2))
              _ = zmodAverage hPrime.pos zeroIndicator *
                    zmodAverage hPrime.pos zeroIndicator := by
                exact typeAverage_independentProduct Fintype.card_pos Fintype.card_pos
                  zeroIndicator zeroIndicator
              _ = (1 / prime) ^ 2 := by
                rw [zmodAverage_singleton_indicator hPrime.pos 0]
                ring
          rw [hSplitFunction]
          rw [configurationAverage_fubini hPrime.pos Fintype.card_pos
            hPairCard split fiberFunction]
          simp_rw [hFiber]
          exact typeAverage_const Fintype.card_pos _

def wTrickedAffineForm {arity : ℕ} (wModulus residue : ℕ)
    (form : AffineForm arity) : AffineForm arity where
  constant := (wModulus : ℤ) * form.constant + residue
  coefficient index := (wModulus : ℤ) * form.coefficient index

@[simp] lemma wTrickedAffineForm_evalMod
    {arity modulus : ℕ} (wModulus residue : ℕ) (form : AffineForm arity)
    (point : Fin arity → ZMod modulus) :
    (wTrickedAffineForm wModulus residue form).evalMod point =
      (wModulus : ZMod modulus) * form.evalMod point + residue := by
  simp only [wTrickedAffineForm, AffineForm.evalMod]
  push_cast
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

lemma wTrickedAffineForms_not_proportional
    {arity prime wModulus residue : ℕ} (hPrime : prime.Prime)
    (hPrimeW : ¬prime ∣ wModulus) (firstForm secondForm : AffineForm arity)
    (hNonproportional :
      ¬AffineForm.LinearPartsProportionalMod (N := prime) firstForm secondForm) :
    ¬AffineForm.LinearPartsProportionalMod (N := prime)
      (wTrickedAffineForm wModulus residue firstForm)
      (wTrickedAffineForm wModulus residue secondForm) := by
  letI : Fact prime.Prime := ⟨hPrime⟩
  have hWNonzero : (wModulus : ZMod prime) ≠ 0 := by
    intro hZero
    exact hPrimeW ((ZMod.natCast_eq_zero_iff wModulus prime).mp hZero)
  intro hScaled
  apply hNonproportional
  intro left right
  have h := hScaled left right
  simp only [wTrickedAffineForm, Int.cast_mul, Int.cast_natCast] at h
  have hWSquare : (wModulus : ZMod prime) ^ 2 ≠ 0 := pow_ne_zero _ hWNonzero
  apply mul_left_cancel₀ hWSquare
  calc
    (wModulus : ZMod prime) ^ 2 *
          ((firstForm.coefficient left : ZMod prime) * secondForm.coefficient right) =
        ((wModulus : ZMod prime) * firstForm.coefficient left) *
          ((wModulus : ZMod prime) * secondForm.coefficient right) := by ring
    _ = ((wModulus : ZMod prime) * firstForm.coefficient right) *
          ((wModulus : ZMod prime) * secondForm.coefficient left) := h
    _ = (wModulus : ZMod prime) ^ 2 *
          ((firstForm.coefficient right : ZMod prime) * secondForm.coefficient left) := by ring

theorem configurationAverage_wTricked_divisibilityIndicator_pair
    {arity prime wModulus residue : ℕ} (hPrime : prime.Prime)
    (hPrimeW : ¬prime ∣ wModulus) (firstForm secondForm : AffineForm arity)
    (hNonproportional :
      ¬AffineForm.LinearPartsProportionalMod (N := prime) firstForm secondForm) :
    configurationAverage hPrime.pos (fun point =>
        divisibilityIndicator prime
            (wModulus * (firstForm.evalMod point).val + residue) *
          divisibilityIndicator prime
            (wModulus * (secondForm.evalMod point).val + residue)) =
      (1 / prime) ^ 2 := by
  letI : NeZero prime := ⟨hPrime.ne_zero⟩
  have hPointwise :
      (fun point : Fin arity → ZMod prime =>
        divisibilityIndicator prime
            (wModulus * (firstForm.evalMod point).val + residue) *
          divisibilityIndicator prime
            (wModulus * (secondForm.evalMod point).val + residue)) =
      fun point =>
        (if (wTrickedAffineForm wModulus residue firstForm).evalMod point = 0 then 1 else 0) *
          if (wTrickedAffineForm wModulus residue secondForm).evalMod point = 0 then 1 else 0 := by
    funext point
    have hIndicator (form : AffineForm arity) :
        divisibilityIndicator prime (wModulus * (form.evalMod point).val + residue) =
          if (wTrickedAffineForm wModulus residue form).evalMod point = 0 then 1 else 0 := by
      unfold divisibilityIndicator
      have hCondition :
          prime ∣ wModulus * (form.evalMod point).val + residue ↔
            (wTrickedAffineForm wModulus residue form).evalMod point = 0 := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        rw [ZMod.natCast_zmod_val, wTrickedAffineForm_evalMod]
      by_cases hDvd : prime ∣ wModulus * (form.evalMod point).val + residue
      · rw [if_pos hDvd, if_pos (hCondition.mp hDvd)]
      · rw [if_neg hDvd, if_neg (mt hCondition.mpr hDvd)]
    rw [hIndicator firstForm, hIndicator secondForm]
  rw [hPointwise]
  exact configurationAverage_affine_zero_pair hPrime _ _
    (wTrickedAffineForms_not_proportional hPrime hPrimeW firstForm secondForm
      hNonproportional)

theorem primeDensity_le_one_div_sq_of_two_le_selected
    {arity forms level prime wModulus residue : ℕ}
    (hPrime : prime.Prime) (hPrimeW : ¬prime ∣ wModulus)
    (family : Fin forms → AffineForm arity)
    (hFamily : AffineForm.AdmissibleFamilyMod (N := prime) family)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (hTwo : 2 ≤ (primeSelectedIndices prime assignment).card) :
    sieveConfigurationDensity hPrime.pos wModulus residue family
        (primePowerAssignment prime assignment) ≤ (1 / prime) ^ 2 := by
  have hOne : 1 < (primeSelectedIndices prime assignment).card := by omega
  obtain ⟨first, hFirst, second, hSecond, hNe⟩ :=
    Finset.one_lt_card.mp hOne
  have hSecondErase : second ∈ (primeSelectedIndices prime assignment).erase first := by
    simp [hSecond, hNe.symm]
  unfold sieveConfigurationDensity simultaneousDivisibilityDensity
  calc
    configurationAverage hPrime.pos (fun point =>
        assignmentIndicator (primePowerAssignment prime assignment)
          (wTrickedFormValue wModulus residue family point)) ≤
        configurationAverage hPrime.pos (fun point =>
          divisibilityIndicator prime
              (wModulus * ((family first).evalMod point).val + residue) *
            divisibilityIndicator prime
              (wModulus * ((family second).evalMod point).val + residue)) := by
      apply configurationAverage_mono
      intro point
      rw [assignmentIndicator_primePowerAssignment hPrime assignment hAssignment]
      rw [← Finset.insert_erase hFirst, Finset.prod_insert (Finset.notMem_erase _ _)]
      rw [← Finset.insert_erase hSecondErase,
        Finset.prod_insert (Finset.notMem_erase _ _)]
      have hRemainingLeOne :
          (∏ index ∈ (primeSelectedIndices prime assignment).erase first |>.erase second,
            divisibilityIndicator prime
              (wModulus * ((family index).evalMod point).val + residue)) ≤ 1 := by
        apply Finset.prod_le_one₀
        · intro index hIndex
          exact divisibilityIndicator_nonnegative _ _
        · intro index hIndex
          exact divisibilityIndicator_le_one _ _
      have hFirstNonnegative := divisibilityIndicator_nonnegative prime
        (wModulus * ((family first).evalMod point).val + residue)
      have hSecondNonnegative := divisibilityIndicator_nonnegative prime
        (wModulus * ((family second).evalMod point).val + residue)
      simp only [wTrickedFormValue] at *
      calc
        divisibilityIndicator prime
              (wModulus * ((family first).evalMod point).val + residue) *
            (divisibilityIndicator prime
                (wModulus * ((family second).evalMod point).val + residue) *
              ∏ index ∈ (primeSelectedIndices prime assignment).erase first |>.erase second,
                divisibilityIndicator prime
                  (wModulus * ((family index).evalMod point).val + residue)) =
            (divisibilityIndicator prime
                (wModulus * ((family first).evalMod point).val + residue) *
              divisibilityIndicator prime
                (wModulus * ((family second).evalMod point).val + residue)) *
              (∏ index ∈ (primeSelectedIndices prime assignment).erase first |>.erase second,
                divisibilityIndicator prime
                  (wModulus * ((family index).evalMod point).val + residue)) := by ring
        _ ≤ (divisibilityIndicator prime
                (wModulus * ((family first).evalMod point).val + residue) *
              divisibilityIndicator prime
                (wModulus * ((family second).evalMod point).val + residue)) * 1 :=
          mul_le_mul_of_nonneg_left hRemainingLeOne
            (mul_nonneg hFirstNonnegative hSecondNonnegative)
        _ = divisibilityIndicator prime
                (wModulus * ((family first).evalMod point).val + residue) *
              divisibilityIndicator prime
                (wModulus * ((family second).evalMod point).val + residue) := by ring
    _ = (1 / prime) ^ 2 :=
      configurationAverage_wTricked_divisibilityIndicator_pair hPrime hPrimeW
        (family first) (family second) (hFamily.2 first second hNe)

end Submission.SieveHyperplanePair
