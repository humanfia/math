import Submission.APStrongLinearFormsBox

noncomputable section

namespace Submission.APStrongLinearFormsPartial

open Submission.APLinearForms
open Submission.APLinearFormsCenteredBox

def IsPartialAPAddress {length : ℕ} (central : Fin length)
    (duplicated : Finset (Fin length)) (address : APBlowupAddress length) : Prop :=
  ∀ index : {index : Fin length // index ≠ address.1},
    index.1 ≠ central → index.1 ∉ duplicated → address.2 index = 0

noncomputable def partialOmissionAddresses (length : ℕ) (central : Fin length)
    (duplicated : Finset (Fin length)) (omitted : Fin length) :
    Finset (APBlowupAddress length) := by
  classical
  exact (fixedOmissionAddresses length omitted).filter
    (IsPartialAPAddress central duplicated)

lemma mem_partialOmissionAddresses_iff {length : ℕ} {central omitted : Fin length}
    {duplicated : Finset (Fin length)} {address : APBlowupAddress length} :
    address ∈ partialOmissionAddresses length central duplicated omitted ↔
      address.1 = omitted ∧ IsPartialAPAddress central duplicated address := by
  classical
  simp [partialOmissionAddresses, fixedOmissionAddresses]

lemma partialOmissionAddresses_subset_fixed {length : ℕ} (central : Fin length)
    (duplicated : Finset (Fin length)) (omitted : Fin length) :
    partialOmissionAddresses length central duplicated omitted ⊆
      fixedOmissionAddresses length omitted := by
  classical
  intro address hAddress
  exact (Finset.mem_filter.mp hAddress).1

lemma partialOmissionAddresses_mono {length : ℕ} (central : Fin length)
    {first second : Finset (Fin length)} (hSubset : first ⊆ second)
    (omitted : Fin length) :
    partialOmissionAddresses length central first omitted ⊆
      partialOmissionAddresses length central second omitted := by
  classical
  intro address hAddress
  rw [mem_partialOmissionAddresses_iff] at hAddress ⊢
  refine ⟨hAddress.1, ?_⟩
  intro index hCentral hSecond
  exact hAddress.2 index hCentral (fun hFirst => hSecond (hSubset hFirst))

lemma partialOmissionAddresses_terminal {length : ℕ} (central omitted : Fin length) :
    partialOmissionAddresses length central (Finset.univ.erase central) omitted =
      fixedOmissionAddresses length omitted := by
  classical
  apply Finset.Subset.antisymm
  · exact partialOmissionAddresses_subset_fixed central _ omitted
  · intro address hAddress
    rw [mem_partialOmissionAddresses_iff]
    refine ⟨(Finset.mem_filter.mp hAddress).2, ?_⟩
    intro index hCentral hOutside
    exfalso
    exact hOutside (Finset.mem_erase.mpr ⟨hCentral, Finset.mem_univ _⟩)

def addressCentralCopy {length : ℕ} (central : Fin length)
    (address : APBlowupAddress length) (hOmitted : address.1 ≠ central) : Fin 2 :=
  address.2 ⟨central, Ne.symm hOmitted⟩

def envelopeAddressSelected {length : ℕ} (central : Fin length)
    (useMajorant : Fin 2 → Fin length → Bool) (address : APBlowupAddress length) : Prop :=
  ∃ hOmitted : address.1 ≠ central,
    useMajorant (addressCentralCopy central address hOmitted) address.1 = true

noncomputable def terminalEnvelopeAddresses {length : ℕ} (central : Fin length)
    (useMajorant : Fin 2 → Fin length → Bool) : Finset (APBlowupAddress length) := by
  classical
  exact Finset.univ.filter (envelopeAddressSelected central useMajorant)

lemma terminalEnvelopeAddresses_omitted_ne {length : ℕ} {central : Fin length}
    {useMajorant : Fin 2 → Fin length → Bool} {address : APBlowupAddress length}
    (hAddress : address ∈ terminalEnvelopeAddresses central useMajorant) :
    address.1 ≠ central := by
  classical
  rcases (Finset.mem_filter.mp hAddress).2 with ⟨hOmitted, _⟩
  exact hOmitted

lemma terminalEnvelopeAddresses_disjoint_fixed {length : ℕ} (central : Fin length)
    (useMajorant : Fin 2 → Fin length → Bool) :
    Disjoint (terminalEnvelopeAddresses central useMajorant)
      (fixedOmissionAddresses length central) := by
  classical
  rw [Finset.disjoint_left]
  intro address hEnvelope hCentral
  have hNe := terminalEnvelopeAddresses_omitted_ne hEnvelope
  have hEq := (Finset.mem_filter.mp hCentral).2
  exact hNe hEq

noncomputable def partialEnvelopeAddresses {length : ℕ} (central : Fin length)
    (duplicated : Finset (Fin length)) (omitted : Fin length)
    (useMajorant : Fin 2 → Fin length → Bool) :
    Finset (APBlowupAddress length) := by
  classical
  exact (partialOmissionAddresses length central duplicated omitted).filter
    (envelopeAddressSelected central useMajorant)

lemma partialEnvelopeAddresses_subset_terminal {length : ℕ} (central : Fin length)
    (duplicated : Finset (Fin length)) (omitted : Fin length)
    (useMajorant : Fin 2 → Fin length → Bool) :
    partialEnvelopeAddresses central duplicated omitted useMajorant ⊆
      terminalEnvelopeAddresses central useMajorant := by
  classical
  intro address hAddress
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hAddress).2⟩

end Submission.APStrongLinearFormsPartial
