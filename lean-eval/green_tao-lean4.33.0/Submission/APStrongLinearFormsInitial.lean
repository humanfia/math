import Submission.APStrongLinearFormsConclusion

namespace Submission.APStrongLinearFormsInitial

noncomputable section

open scoped BigOperators

open Submission.APLinearForms
open Submission.APStrongLinearFormsPartial
open Submission.APStrongLinearFormsProduct
open Submission.CutCauchyEnvironment
open Submission.CutCauchyTerminal

def emptyPartialAddress {length : ℕ} (central omitted : Fin length) (copy : Fin 2) :
    APBlowupAddress length :=
  ⟨omitted, fun index => if index.1 = central then copy else 0⟩

@[simp] lemma emptyPartialAddress_omitted {length : ℕ}
    (central omitted : Fin length) (copy : Fin 2) :
    (emptyPartialAddress central omitted copy).1 = omitted := rfl

lemma emptyPartialAddress_mem {length : ℕ} (central omitted : Fin length)
    (copy : Fin 2) :
    emptyPartialAddress central omitted copy ∈
      partialOmissionAddresses length central ∅ omitted := by
  rw [mem_partialOmissionAddresses_iff]
  refine ⟨rfl, ?_⟩
  intro index hCentral hEmpty
  simp [emptyPartialAddress, hCentral]

lemma emptyPartialAddress_eq_of_mem {length : ℕ} (central omitted : Fin length)
    {address : APBlowupAddress length}
    (hAddress : address ∈ partialOmissionAddresses length central ∅ omitted)
    (hAddressNe : address.1 ≠ central) :
    address = emptyPartialAddress central omitted
      (addressCentralCopy central address hAddressNe) := by
  rcases address with ⟨addressOmitted, selection⟩
  rw [mem_partialOmissionAddresses_iff] at hAddress
  dsimp only at hAddress
  have hAddressOmitted := hAddress.1
  subst omitted
  apply Sigma.ext
  · rfl
  apply heq_of_eq
  funext index
  by_cases hIndex : index.1 = central
  · have hIndexEq : index = ⟨central, Ne.symm hAddressNe⟩ := by
      apply Subtype.ext
      exact hIndex
    subst index
    simp [emptyPartialAddress, addressCentralCopy]
  · rw [show (emptyPartialAddress central addressOmitted
        (addressCentralCopy central ⟨addressOmitted, selection⟩ hAddressNe)).2 index = 0 by
      simp [emptyPartialAddress, hIndex]]
    exact hAddress.2 index hIndex (by simp)

lemma emptyPartialAddress_central_eq {length : ℕ} (central : Fin length)
    (copy : Fin 2) :
    emptyPartialAddress central central copy = emptyPartialAddress central central 0 := by
  apply Sigma.ext
  · rfl
  apply heq_of_eq
  funext index
  have hIndex : index.1 ≠ central := by
    simpa only [emptyPartialAddress_omitted] using index.2
  simp [emptyPartialAddress, hIndex]

lemma partialOmissionAddresses_empty_central {length : ℕ} (central : Fin length) :
    partialOmissionAddresses length central ∅ central =
      {emptyPartialAddress central central 0} := by
  ext address
  constructor
  · intro hAddress
    simp only [Finset.mem_singleton]
    rcases address with ⟨addressOmitted, selection⟩
    rw [mem_partialOmissionAddresses_iff] at hAddress
    dsimp only at hAddress
    have hAddressOmitted := hAddress.1
    subst central
    apply Sigma.ext
    · rfl
    apply heq_of_eq
    funext index
    have hIndex : index.1 ≠ addressOmitted := by
      simpa only [emptyPartialAddress_omitted] using index.2
    rw [show (emptyPartialAddress addressOmitted addressOmitted 0).2 index = 0 by
      simp [emptyPartialAddress, hIndex]]
    exact hAddress.2 index hIndex (by simp)
  · intro hAddress
    rw [Finset.mem_singleton] at hAddress
    subst address
    exact emptyPartialAddress_mem central central 0

def emptyPartialAddressEquiv {length : ℕ} (central omitted : Fin length)
    (hOmitted : omitted ≠ central) :
    Fin 2 ≃ {address // address ∈ partialOmissionAddresses length central ∅ omitted} where
  toFun copy := ⟨emptyPartialAddress central omitted copy,
    emptyPartialAddress_mem central omitted copy⟩
  invFun address := addressCentralCopy central address.1 (by
    have hAddress := (mem_partialOmissionAddresses_iff.mp address.2).1
    simpa [hAddress] using hOmitted)
  left_inv copy := by
    simp [addressCentralCopy, emptyPartialAddress]
  right_inv address := by
    apply Subtype.ext
    exact (emptyPartialAddress_eq_of_mem central omitted address.2 (by
      have hAddress := (mem_partialOmissionAddresses_iff.mp address.2).1
      simpa [hAddress] using hOmitted)).symm

def selectedSimplexPoint {length modulus : ℕ} (central : Fin length) (copy : Fin 2)
    (point : Fin length → CoordinatePair modulus) : Fin length → ZMod modulus :=
  fun index => if index = central then pairValue (point index) copy else (point index).1

def initialSimplexValue {length modulus : ℕ} (omitted : Fin length)
    (point : Fin length → ZMod modulus) : ZMod modulus :=
  ∑ index, ((index.val : ZMod modulus) - omitted.val) * point index

@[simp] lemma selectedSimplexPoint_central {length modulus : ℕ}
    (central : Fin length) (copy : Fin 2)
    (point : Fin length → CoordinatePair modulus) :
    selectedSimplexPoint central copy point central = pairValue (point central) copy := by
  simp [selectedSimplexPoint]

lemma selectedSimplexPoint_other {length modulus : ℕ}
    (central index : Fin length) (hIndex : index ≠ central) (copy : Fin 2)
    (point : Fin length → CoordinatePair modulus) :
    selectedSimplexPoint central copy point index = (point index).1 := by
  simp [selectedSimplexPoint, hIndex]

lemma pairedAPAddressValue_emptyPartialAddress {length modulus : ℕ}
    (central omitted : Fin length) (copy : Fin 2)
    (point : Fin length → CoordinatePair modulus) :
    pairedAPAddressValue (emptyPartialAddress central omitted copy) point =
      initialSimplexValue omitted (selectedSimplexPoint central copy point) := by
  unfold pairedAPAddressValue initialSimplexValue
  apply Fintype.sum_congr
  intro index
  simp only [emptyPartialAddress_omitted]
  by_cases hOmitted : index = omitted
  · subst index
    simp
  · change (if hIndex : index ≠ omitted then
        (((index.val : ℤ) - omitted.val : ℤ) : ZMod modulus) *
          pairValue (point index)
            ((emptyPartialAddress central omitted copy).2 ⟨index, hIndex⟩)
      else 0) =
        ((index.val : ZMod modulus) - omitted.val) *
          selectedSimplexPoint central copy point index
    rw [dif_pos hOmitted]
    by_cases hCentral : index = central
    · subst index
      simp [emptyPartialAddress, selectedSimplexPoint]
    · simp [emptyPartialAddress, selectedSimplexPoint, hCentral]

lemma pairedAPAddressValue_emptyPartialAddress_central {length modulus : ℕ}
    (central : Fin length) (copy : Fin 2)
    (point : Fin length → CoordinatePair modulus) :
    pairedAPAddressValue (emptyPartialAddress central central 0) point =
      initialSimplexValue central (selectedSimplexPoint central copy point) := by
  rw [pairedAPAddressValue_emptyPartialAddress central central 0]
  unfold initialSimplexValue selectedSimplexPoint
  apply Fintype.sum_congr
  intro index
  by_cases hIndex : index = central
  · subst index
    simp
  · simp [hIndex]

lemma partialCenteredProduct_empty {length modulus : ℕ} (central : Fin length)
    (majorant : ZMod modulus → ℝ) (point : Fin length → CoordinatePair modulus) :
    partialCenteredProduct central ∅ majorant point =
      majorant (initialSimplexValue central
        (selectedSimplexPoint central 0 point)) - 1 := by
  unfold partialCenteredProduct
  rw [partialOmissionAddresses_empty_central]
  simp only [Finset.prod_singleton]
  rw [pairedAPAddressValue_emptyPartialAddress_central central 0]

lemma partialInputProduct_empty {length modulus : ℕ} (central omitted : Fin length)
    (hOmitted : omitted ≠ central)
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (point : Fin length → CoordinatePair modulus) :
    (∏ address ∈ partialOmissionAddresses length central ∅ omitted,
        partialInputFactor central functions address point) =
      ∏ copy : Fin 2, functions copy omitted
        (initialSimplexValue omitted (selectedSimplexPoint central copy point)) := by
  let addresses := partialOmissionAddresses length central ∅ omitted
  let addressFactor : APBlowupAddress length → ℝ := fun address =>
    partialInputFactor central functions address point
  let copyFactor : Fin 2 → ℝ := fun copy =>
    functions copy omitted
      (initialSimplexValue omitted (selectedSimplexPoint central copy point))
  calc
    (∏ address ∈ partialOmissionAddresses length central ∅ omitted,
        partialInputFactor central functions address point) =
        ∏ address : {address // address ∈ addresses}, addressFactor address := by
      exact Finset.prod_subtype addresses (fun _ => Iff.rfl) addressFactor
    _ = ∏ copy : Fin 2, copyFactor copy := by
      symm
      apply Fintype.prod_equiv (emptyPartialAddressEquiv central omitted hOmitted)
      intro copy
      change copyFactor copy =
        addressFactor (emptyPartialAddress central omitted copy)
      dsimp only [copyFactor, addressFactor]
      symm
      unfold partialInputFactor
      simp only [emptyPartialAddress_omitted]
      change (if hAddress : omitted ≠ central then
          functions (addressCentralCopy central
              (emptyPartialAddress central omitted copy) hAddress) omitted
            (pairedAPAddressValue (emptyPartialAddress central omitted copy) point)
        else 1) =
          functions copy omitted
            (initialSimplexValue omitted (selectedSimplexPoint central copy point))
      rw [dif_pos hOmitted]
      rw [show addressCentralCopy central (emptyPartialAddress central omitted copy)
          hOmitted = copy by
        simp [addressCentralCopy, emptyPartialAddress]]
      rw [pairedAPAddressValue_emptyPartialAddress]
    _ = ∏ copy : Fin 2, functions copy omitted
          (initialSimplexValue omitted
            (selectedSimplexPoint central copy point)) := rfl

theorem partialStrongProduct_empty {length modulus : ℕ} (central : Fin length)
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (useMajorant : Fin 2 → Fin length → Bool)
    (majorant : ZMod modulus → ℝ) (point : Fin length → CoordinatePair modulus) :
    partialStrongProduct central ∅ functions useMajorant majorant point =
      (majorant (initialSimplexValue central
          (selectedSimplexPoint central 0 point)) - 1) *
        ∏ copy : Fin 2,
          ∏ omitted ∈ (Finset.univ : Finset (Fin length)).erase central,
            functions copy omitted
              (initialSimplexValue omitted
                (selectedSimplexPoint central copy point)) := by
  unfold partialStrongProduct
  rw [partialCenteredProduct_empty]
  simp only [Finset.notMem_empty, ↓reduceIte]
  congr 1
  calc
    (∏ omitted ∈ (Finset.univ : Finset (Fin length)).erase central,
        ∏ address ∈ partialOmissionAddresses length central ∅ omitted,
          partialInputFactor central functions address point) =
        ∏ omitted ∈ (Finset.univ : Finset (Fin length)).erase central,
          ∏ copy : Fin 2, functions copy omitted
            (initialSimplexValue omitted
              (selectedSimplexPoint central copy point)) := by
      apply Finset.prod_congr rfl
      intro omitted hOmitted
      exact partialInputProduct_empty central omitted
        (Finset.ne_of_mem_erase hOmitted) functions point
    _ = ∏ copy : Fin 2,
          ∏ omitted ∈ (Finset.univ : Finset (Fin length)).erase central,
            functions copy omitted
              (initialSimplexValue omitted
                (selectedSimplexPoint central copy point)) := by
      rw [show (∏ omitted ∈ (Finset.univ : Finset (Fin length)).erase central,
          ∏ copy : Fin 2, functions copy omitted
            (initialSimplexValue omitted
              (selectedSimplexPoint central copy point))) =
          ∏ omitted ∈ (Finset.univ : Finset (Fin length)).erase central,
            ∏ copy ∈ (Finset.univ : Finset (Fin 2)), functions copy omitted
              (initialSimplexValue omitted
                (selectedSimplexPoint central copy point)) by simp]
      rw [Finset.prod_comm]

end

end Submission.APStrongLinearFormsInitial
