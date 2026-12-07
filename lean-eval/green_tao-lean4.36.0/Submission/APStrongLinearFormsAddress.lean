import Submission.APStrongLinearFormsPartial

noncomputable section

namespace Submission.APStrongLinearFormsAddress

open Submission.APLinearForms
open Submission.APStrongLinearFormsPartial

def setAPAddressCopy {length : ℕ} (address : APBlowupAddress length)
    (index : Fin length) (hIndex : index ≠ address.1) (copy : Fin 2) :
    APBlowupAddress length :=
  ⟨address.1, Function.update address.2 ⟨index, hIndex⟩ copy⟩

@[simp] lemma setAPAddressCopy_omitted {length : ℕ} (address : APBlowupAddress length)
    (index : Fin length) (hIndex : index ≠ address.1) (copy : Fin 2) :
    (setAPAddressCopy address index hIndex copy).1 = address.1 := rfl

@[simp] lemma setAPAddressCopy_selected {length : ℕ}
    (address : APBlowupAddress length) (index : Fin length)
    (hIndex : index ≠ address.1) (copy : Fin 2) :
    (setAPAddressCopy address index hIndex copy).2 ⟨index, hIndex⟩ = copy := by
  simp [setAPAddressCopy, Function.update]

lemma setAPAddressCopy_other {length : ℕ} (address : APBlowupAddress length)
    (index : Fin length) (hIndex : index ≠ address.1) (copy : Fin 2)
    (other : {other : Fin length // other ≠ address.1}) (hOther : other.1 ≠ index) :
    (setAPAddressCopy address index hIndex copy).2 other = address.2 other := by
  simp [setAPAddressCopy, Function.update, Subtype.ext_iff, hOther]

lemma setAPAddressCopy_eq_self {length : ℕ} (address : APBlowupAddress length)
    (index : Fin length) (hIndex : index ≠ address.1) (copy : Fin 2)
    (hValue : address.2 ⟨index, hIndex⟩ = copy) :
    setAPAddressCopy address index hIndex copy = address := by
  unfold setAPAddressCopy
  apply Sigma.ext
  · rfl
  apply heq_of_eq
  rw [← hValue]
  exact Function.update_eq_self ⟨index, hIndex⟩ address.2

lemma setAPAddressCopy_twice {length : ℕ} (address : APBlowupAddress length)
    (index : Fin length) (hIndex : index ≠ address.1) (first second : Fin 2) :
    setAPAddressCopy (setAPAddressCopy address index hIndex first) index
        (by simpa using hIndex) second =
      setAPAddressCopy address index hIndex second := by
  unfold setAPAddressCopy
  apply Sigma.ext
  · rfl
  apply heq_of_eq
  simpa only using Function.update_idem (a := (⟨index, hIndex⟩ :
    {candidate : Fin length // candidate ≠ address.1})) first second address.2

noncomputable def extendPartialAddressEquiv
    {length : ℕ} (central next omitted : Fin length)
    (duplicated : Finset (Fin length))
    (hNextCentral : next ≠ central) (hNextDuplicated : next ∉ duplicated)
    (hNextOmitted : next ≠ omitted) :
    ↥(partialOmissionAddresses length central duplicated omitted) × Fin 2 ≃
      ↥(partialOmissionAddresses length central (insert next duplicated) omitted) := by
  classical
  let extend :
      ↥(partialOmissionAddresses length central duplicated omitted) × Fin 2 →
        ↥(partialOmissionAddresses length central (insert next duplicated) omitted) :=
    fun state => by
      let address := state.1.1
      have hOmitted : address.1 = omitted :=
        (mem_partialOmissionAddresses_iff.mp state.1.2).1
      have hIndex : next ≠ address.1 := by simpa [hOmitted] using hNextOmitted
      let result := setAPAddressCopy address next hIndex state.2
      refine ⟨result, mem_partialOmissionAddresses_iff.mpr ⟨?_, ?_⟩⟩
      · exact hOmitted
      · intro index hCentral hOutside
        have hOther : index.1 ≠ next := by
          intro hEqual
          exact hOutside (Finset.mem_insert.mpr (Or.inl hEqual))
        rw [setAPAddressCopy_other address next hIndex state.2 index hOther]
        exact (mem_partialOmissionAddresses_iff.mp state.1.2).2 index hCentral
          (fun hMember => hOutside (Finset.mem_insert_of_mem hMember))
  let reset :
      ↥(partialOmissionAddresses length central (insert next duplicated) omitted) →
        ↥(partialOmissionAddresses length central duplicated omitted) × Fin 2 :=
    fun target => by
      let address := target.1
      have hOmitted : address.1 = omitted :=
        (mem_partialOmissionAddresses_iff.mp target.2).1
      have hIndex : next ≠ address.1 := by simpa [hOmitted] using hNextOmitted
      let base := setAPAddressCopy address next hIndex 0
      have hBase : base ∈ partialOmissionAddresses length central duplicated omitted := by
        rw [mem_partialOmissionAddresses_iff]
        refine ⟨hOmitted, ?_⟩
        intro index hCentral hOutside
        by_cases hSame : index.1 = next
        · have hSubtype : index = ⟨next, by simpa [base] using hIndex⟩ :=
            Subtype.ext hSame
          subst index
          exact setAPAddressCopy_selected address next hIndex 0
        · rw [setAPAddressCopy_other address next hIndex 0 index hSame]
          exact (mem_partialOmissionAddresses_iff.mp target.2).2 index hCentral (by
            simp only [Finset.mem_insert]
            exact not_or_intro hSame hOutside)
      exact (⟨base, hBase⟩,
        address.2 ⟨next, hIndex⟩)
  refine {
    toFun := extend
    invFun := reset
    left_inv := ?_
    right_inv := ?_ }
  · intro state
    have hOmitted : state.1.1.1 = omitted :=
      (mem_partialOmissionAddresses_iff.mp state.1.2).1
    have hIndex : next ≠ state.1.1.1 := by simpa [hOmitted] using hNextOmitted
    have hZero : state.1.1.2 ⟨next, hIndex⟩ = 0 :=
      (mem_partialOmissionAddresses_iff.mp state.1.2).2
        ⟨next, hIndex⟩ hNextCentral hNextDuplicated
    apply Prod.ext
    · apply Subtype.ext
      dsimp only [reset, extend]
      rw [setAPAddressCopy_twice]
      exact setAPAddressCopy_eq_self state.1.1 next hIndex 0 hZero
    · dsimp only [reset, extend]
      simp only [setAPAddressCopy_selected]
  · intro target
    have hOmitted : target.1.1 = omitted :=
      (mem_partialOmissionAddresses_iff.mp target.2).1
    have hIndex : next ≠ target.1.1 := by simpa [hOmitted] using hNextOmitted
    apply Subtype.ext
    dsimp only [extend, reset]
    rw [setAPAddressCopy_twice]
    exact setAPAddressCopy_eq_self target.1 next hIndex
      (target.1.2 ⟨next, hIndex⟩) rfl

end Submission.APStrongLinearFormsAddress
