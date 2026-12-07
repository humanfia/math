import Submission.APStrongLinearFormsAddress
import Submission.CutCauchyAPCube

open scoped BigOperators

namespace Submission.APStrongLinearFormsProduct

noncomputable section

open Submission.LinearForms.AffineForm
open Submission.APLinearForms
open Submission.APLinearFormsCenteredBox
open Submission.CutCauchyEnvironment
open Submission.CutCauchyTerminal
open Submission.CutCauchyAPCube
open Submission.APStrongLinearFormsPartial
open Submission.APStrongLinearFormsAddress

def pairedAPAddressValue {length modulus : ℕ} (address : APBlowupAddress length)
    (point : Fin length → CoordinatePair modulus) : ZMod modulus :=
  ∑ index : Fin length,
    if hIndex : index ≠ address.1 then
      (((index.val : ℤ) - address.1.val : ℤ) : ZMod modulus) *
        pairValue (point index) (address.2 ⟨index, hIndex⟩)
    else 0

lemma apBlowupForm_evalMod_eq_pairedAPAddressValue
    {length modulus : ℕ} (address : APBlowupAddress length)
    (point : Fin (length * 2) → ZMod modulus) :
    (apBlowupForm address).evalMod point =
      pairedAPAddressValue address (apBlowupPointEquiv length modulus point) := by
  simp only [evalMod, apBlowupForm_constant, Int.cast_zero, zero_add]
  rw [show (∑ flatCoordinate : Fin (length * 2),
      (apBlowupForm address).coefficient flatCoordinate * point flatCoordinate) =
      ∑ coordinateCopy : Fin length × Fin 2,
        (apBlowupForm address).coefficient
            (apBlowupCoordinate coordinateCopy.1 coordinateCopy.2) *
          point (apBlowupCoordinate coordinateCopy.1 coordinateCopy.2) by
    exact Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun flatCoordinate => by
      simp only [apBlowupCoordinate]
      rw [finProdFinEquiv.apply_symm_apply])]
  rw [Fintype.sum_prod_type]
  unfold pairedAPAddressValue
  apply Fintype.sum_congr
  intro index
  by_cases hIndex : index = address.1
  · subst index
    simp [Fin.sum_univ_two, apBlowupForm_coefficient_omitted]
  · rw [dif_pos hIndex, Fin.sum_univ_two]
    rcases show address.2 ⟨index, hIndex⟩ = 0 ∨
        address.2 ⟨index, hIndex⟩ = 1 by omega with hCopy | hCopy
    · have hSelected := apBlowupForm_coefficient_selected address index hIndex
      have hUnselected := apBlowupForm_coefficient_unselected address index hIndex 1
        (by simpa [hCopy])
      simp [hCopy] at hSelected hUnselected
      rw [hSelected, hUnselected, Int.cast_zero, zero_mul, add_zero]
      rw [apBlowupPointEquiv_apply_pairValue]
      rw [hCopy]
    · have hSelected := apBlowupForm_coefficient_selected address index hIndex
      have hUnselected := apBlowupForm_coefficient_unselected address index hIndex 0
        (by simpa [hCopy])
      simp [hCopy] at hSelected hUnselected
      rw [hUnselected, hSelected, Int.cast_zero, zero_mul, zero_add]
      rw [apBlowupPointEquiv_apply_pairValue]
      rw [hCopy]

def selectCoordinatePair {modulus : ℕ} (pair : CoordinatePair modulus)
    (copy : Fin 2) : CoordinatePair modulus :=
  (pairValue pair copy, pair.2)

def selectPairPoint {length modulus : ℕ} (point : Fin length → CoordinatePair modulus)
    (index : Fin length) (copy : Fin 2) : Fin length → CoordinatePair modulus :=
  Function.update point index (selectCoordinatePair (point index) copy)

@[simp] lemma selectPairPoint_selected_first {length modulus : ℕ}
    (point : Fin length → CoordinatePair modulus) (index : Fin length) (copy : Fin 2) :
    (selectPairPoint point index copy index).1 = pairValue (point index) copy := by
  simp [selectPairPoint, selectCoordinatePair, Function.update]

@[simp] lemma selectPairPoint_other {length modulus : ℕ}
    (point : Fin length → CoordinatePair modulus) (index other : Fin length)
    (hOther : other ≠ index) (copy : Fin 2) :
    selectPairPoint point index copy other = point other := by
  simp [selectPairPoint, Function.update, hOther]

lemma pairedAPAddressValue_setAPAddressCopy
    {length modulus : ℕ} (address : APBlowupAddress length)
    (index : Fin length) (hIndex : index ≠ address.1)
    (hZero : address.2 ⟨index, hIndex⟩ = 0) (copy : Fin 2)
    (point : Fin length → CoordinatePair modulus) :
    pairedAPAddressValue (setAPAddressCopy address index hIndex copy) point =
      pairedAPAddressValue address (selectPairPoint point index copy) := by
  unfold pairedAPAddressValue
  apply Fintype.sum_congr
  intro coordinate
  by_cases hCoordinate : coordinate = address.1
  · subst coordinate
    simp
  · rw [dif_pos (by simpa using hCoordinate), dif_pos hCoordinate]
    by_cases hSame : coordinate = index
    · subst coordinate
      rw [setAPAddressCopy_selected]
      simp [selectPairPoint, selectCoordinatePair, Function.update, hZero]
    · simp [setAPAddressCopy, Function.update, Subtype.ext_iff, hSame,
        selectPairPoint]

def partialCenteredProduct {length modulus : ℕ} (central : Fin length)
    (duplicated : Finset (Fin length)) (majorant : ZMod modulus → ℝ)
    (point : Fin length → CoordinatePair modulus) : ℝ :=
  ∏ address ∈ partialOmissionAddresses length central duplicated central,
    (majorant (pairedAPAddressValue address point) - 1)

def partialInputFactor {length modulus : ℕ} (central : Fin length)
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (address : APBlowupAddress length) (point : Fin length → CoordinatePair modulus) : ℝ :=
  if hOmitted : address.1 ≠ central then
    functions (addressCentralCopy central address hOmitted) address.1
      (pairedAPAddressValue address point)
  else 1

def partialEnvelopeFactor {length modulus : ℕ} (central : Fin length)
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ)
    (address : APBlowupAddress length) (point : Fin length → CoordinatePair modulus) : ℝ :=
  if hOmitted : address.1 ≠ central then
    if useMajorant (addressCentralCopy central address hOmitted) address.1 then
      majorant (pairedAPAddressValue address point)
    else 1
  else 1

def partialStrongProduct {length modulus : ℕ} (central : Fin length)
    (duplicated : Finset (Fin length))
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ)
    (point : Fin length → CoordinatePair modulus) : ℝ :=
  partialCenteredProduct central duplicated majorant point *
    ∏ omitted ∈ (Finset.univ : Finset (Fin length)).erase central,
      ∏ address ∈ partialOmissionAddresses length central duplicated omitted,
        if omitted ∈ duplicated then
          partialEnvelopeFactor central useMajorant majorant address point
        else partialInputFactor central functions address point

end

end Submission.APStrongLinearFormsProduct
