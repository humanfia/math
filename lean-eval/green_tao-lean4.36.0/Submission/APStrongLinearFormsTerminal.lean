import Submission.APStrongLinearFormsIteration

open scoped BigOperators

namespace Submission.APStrongLinearFormsTerminal

noncomputable section

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.APLinearFormsBudget
open Submission.APLinearForms
open Submission.APLinearFormsCenteredBox
open Submission.APStrongLinearFormsBox
open Submission.CutCauchyEnvironment
open Submission.CutCauchyAPCube
open Submission.APStrongLinearFormsPartial
open Submission.APStrongLinearFormsProduct
open Submission.APStrongLinearFormsStep

noncomputable def fixedOmissionAddressSigmaEquiv (length : ℕ) :
    (Σ omitted : Fin length, ↥(fixedOmissionAddresses length omitted)) ≃
      APBlowupAddress length where
  toFun state := state.2.1
  invFun address := ⟨address.1, ⟨address, by simp [fixedOmissionAddresses]⟩⟩
  left_inv state := by
    rcases state with ⟨omitted, address, hAddress⟩
    have hOmitted : address.1 = omitted :=
      (Finset.mem_filter.mp hAddress).2
    subst omitted
    rfl
  right_inv address := rfl

lemma terminalEnvelopeOuterProduct_eq_selected
    {length modulus : ℕ} (central : Fin length)
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ)
    (point : Fin length → CoordinatePair modulus) :
    (∏ omitted ∈ (Finset.univ : Finset (Fin length)).erase central,
      ∏ address ∈ fixedOmissionAddresses length omitted,
        partialEnvelopeFactor central useMajorant majorant address point) =
      ∏ address ∈ terminalEnvelopeAddresses central useMajorant,
        majorant (pairedAPAddressValue address point) := by
  classical
  let fiberProduct : Fin length → ℝ := fun omitted =>
    ∏ address ∈ fixedOmissionAddresses length omitted,
      partialEnvelopeFactor central useMajorant majorant address point
  have hCentralFiber : fiberProduct central = 1 := by
    unfold fiberProduct
    apply Finset.prod_eq_one
    intro address hAddress
    unfold partialEnvelopeFactor
    have hOmitted : address.1 = central := (Finset.mem_filter.mp hAddress).2
    rw [dif_neg (by simpa [hOmitted])]
  calc
    (∏ omitted ∈ (Finset.univ : Finset (Fin length)).erase central,
        ∏ address ∈ fixedOmissionAddresses length omitted,
          partialEnvelopeFactor central useMajorant majorant address point) =
        (∏ omitted ∈ (Finset.univ : Finset (Fin length)).erase central,
          fiberProduct omitted) * fiberProduct central := by
      rw [hCentralFiber, mul_one]
    _ = ∏ omitted ∈ (Finset.univ : Finset (Fin length)), fiberProduct omitted :=
      Finset.prod_erase_mul Finset.univ fiberProduct (Finset.mem_univ central)
    _ = ∏ omitted : Fin length, fiberProduct omitted := by simp
    _ = ∏ omitted : Fin length,
          ∏ address : ↥(fixedOmissionAddresses length omitted),
            partialEnvelopeFactor central useMajorant majorant address.1 point := by
      apply Finset.prod_congr rfl
      intro omitted hOmitted
      exact Finset.prod_subtype (fixedOmissionAddresses length omitted)
        (fun _ => Iff.rfl) _
    _ = ∏ state : Σ omitted : Fin length,
          ↥(fixedOmissionAddresses length omitted),
            partialEnvelopeFactor central useMajorant majorant state.2.1 point := by
      rw [Fintype.prod_sigma]
    _ = ∏ address : APBlowupAddress length,
          partialEnvelopeFactor central useMajorant majorant address point := by
      exact Fintype.prod_equiv (fixedOmissionAddressSigmaEquiv length)
        (fun state => partialEnvelopeFactor central useMajorant majorant state.2.1 point)
        (fun address => partialEnvelopeFactor central useMajorant majorant address point)
        (fun _ => rfl)
    _ = ∏ address ∈ terminalEnvelopeAddresses central useMajorant,
          majorant (pairedAPAddressValue address point) := by
      unfold terminalEnvelopeAddresses
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro address hAddress
      unfold partialEnvelopeFactor
      by_cases hCentral : address.1 ≠ central
      · rw [dif_pos hCentral]
        have hSelected : envelopeAddressSelected central useMajorant address ↔
            useMajorant (addressCentralCopy central address hCentral) address.1 = true := by
          constructor
          · rintro ⟨hAddressCentral, hUse⟩
            simpa only using hUse
          · intro hUse
            exact ⟨hCentral, hUse⟩
        by_cases hUse :
            useMajorant (addressCentralCopy central address hCentral) address.1 = true
        · rw [if_pos hUse, if_pos (hSelected.mpr hUse)]
        · rw [if_neg hUse, if_neg (fun hEnvelope => hUse (hSelected.mp hEnvelope))]
      · rw [dif_neg hCentral]
        rw [if_neg]
        rintro ⟨hAddressCentral, hUse⟩
        exact hCentral hAddressCentral

lemma partialStrongProduct_terminal
    {length modulus : ℕ} (central : Fin length)
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (useMajorant : Fin 2 → Fin length → Bool) (majorant : ZMod modulus → ℝ)
    (point : Fin length → CoordinatePair modulus) :
    partialStrongProduct central ((Finset.univ : Finset (Fin length)).erase central)
        functions useMajorant majorant point =
      (∏ address ∈ fixedOmissionAddresses length central,
        (majorant (pairedAPAddressValue address point) - 1)) *
      ∏ address ∈ terminalEnvelopeAddresses central useMajorant,
        majorant (pairedAPAddressValue address point) := by
  classical
  unfold partialStrongProduct partialCenteredProduct
  rw [partialOmissionAddresses_terminal]
  apply congrArg₂ (· * ·) rfl
  calc
    (∏ omitted ∈ (Finset.univ : Finset (Fin length)).erase central,
        ∏ address ∈ partialOmissionAddresses length central
            ((Finset.univ : Finset (Fin length)).erase central) omitted,
          if omitted ∈ (Finset.univ : Finset (Fin length)).erase central then
            partialEnvelopeFactor central useMajorant majorant address point
          else partialInputFactor central functions address point) =
        ∏ omitted ∈ (Finset.univ : Finset (Fin length)).erase central,
          ∏ address ∈ fixedOmissionAddresses length omitted,
            partialEnvelopeFactor central useMajorant majorant address point := by
      apply Finset.prod_congr rfl
      intro omitted hOmitted
      rw [partialOmissionAddresses_terminal]
      simp only [hOmitted, ↓reduceIte]
    _ = _ := terminalEnvelopeOuterProduct_eq_selected central useMajorant majorant point

lemma pairedTerminalAverage_eq_configurationAverage
    {length modulus : ℕ} [NeZero modulus] (hModulus : 0 < modulus)
    (central : Fin length) (useMajorant : Fin 2 → Fin length → Bool)
    (majorant : ZMod modulus → ℝ) :
    typeAverage Fintype.card_pos (fun point : Fin length → CoordinatePair modulus =>
        (∏ address ∈ fixedOmissionAddresses length central,
          (majorant (pairedAPAddressValue address point) - 1)) *
        ∏ address ∈ terminalEnvelopeAddresses central useMajorant,
          majorant (pairedAPAddressValue address point)) =
      configurationAverage hModulus (fun point : Fin (length * 2) → ZMod modulus =>
        (∏ address ∈ fixedOmissionAddresses length central,
          (majorant ((apBlowupForm address).evalMod point) - 1)) *
        ∏ address ∈ terminalEnvelopeAddresses central useMajorant,
          majorant ((apBlowupForm address).evalMod point)) := by
  let paired := apBlowupPointEquiv length modulus
  have hPointwise :
      (fun point : Fin (length * 2) → ZMod modulus =>
        (∏ address ∈ fixedOmissionAddresses length central,
          (majorant ((apBlowupForm address).evalMod point) - 1)) *
        ∏ address ∈ terminalEnvelopeAddresses central useMajorant,
          majorant ((apBlowupForm address).evalMod point)) =
      fun point =>
        (∏ address ∈ fixedOmissionAddresses length central,
          (majorant (pairedAPAddressValue address (paired point)) - 1)) *
        ∏ address ∈ terminalEnvelopeAddresses central useMajorant,
          majorant (pairedAPAddressValue address (paired point)) := by
    funext point
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro address hAddress
      apply congrArg (fun value => majorant value - 1)
      exact apBlowupForm_evalMod_eq_pairedAPAddressValue address point
    · apply Finset.prod_congr rfl
      intro address hAddress
      apply congrArg majorant
      exact apBlowupForm_evalMod_eq_pairedAPAddressValue address point
  unfold configurationAverage
  rw [hPointwise]
  exact (typeAverage_equiv Fintype.card_pos Fintype.card_pos paired _).symm

theorem partialStrongAverage_terminal_abs_le
    {length modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    {error : ℝ} (hError : 0 ≤ error) {majorant : ZMod modulus → ℝ}
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (central : Fin length)
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (useMajorant : Fin 2 → Fin length → Bool) :
    letI : NeZero modulus := ⟨(Fact.out : modulus.Prime).ne_zero⟩
    |partialStrongAverage central ((Finset.univ : Finset (Fin length)).erase central)
      functions useMajorant majorant| ≤
        (centeredBoxExpansionCount length : ℝ) * error := by
  letI : NeZero modulus := ⟨(Fact.out : modulus.Prime).ne_zero⟩
  unfold partialStrongAverage
  rw [show partialStrongProduct central
      ((Finset.univ : Finset (Fin length)).erase central) functions useMajorant majorant =
      (fun point =>
        (∏ address ∈ fixedOmissionAddresses length central,
          (majorant (pairedAPAddressValue address point) - 1)) *
        ∏ address ∈ terminalEnvelopeAddresses central useMajorant,
          majorant (pairedAPAddressValue address point)) by
    funext point
    exact partialStrongProduct_terminal central functions useMajorant majorant point]
  rw [pairedTerminalAverage_eq_configurationAverage
    (Fact.out : modulus.Prime).pos]
  exact fixedOmission_centered_weighted_configurationAverage_abs_le
    hLength hLengthModulus hError hLinearForms central
    (terminalEnvelopeAddresses central useMajorant)
    (terminalEnvelopeAddresses_disjoint_fixed central useMajorant)

end

end Submission.APStrongLinearFormsTerminal
