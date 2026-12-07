import Submission.APStrongLinearFormsTerminal

namespace Submission.APStrongLinearFormsConclusion

noncomputable section

open Submission.Pseudorandom
open Submission.APLinearFormsBudget
open Submission.APLinearFormsCenteredBox
open Submission.APStrongLinearFormsStep
open Submission.APStrongLinearFormsIteration
open Submission.APStrongLinearFormsTerminal

theorem partialStrongAverage_empty_highPower_le
    {length modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    {error : ℝ} (hErrorNonnegative : 0 ≤ error) (hError : error ≤ 1)
    {majorant : ZMod modulus → ℝ}
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (central : Fin length)
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (useMajorant : Fin 2 → Fin length → Bool)
    (hMajorant : ∀ value, 0 ≤ majorant value)
    (hFunctions : ∀ copy coordinate value,
      |functions copy coordinate value| ≤
        if useMajorant copy coordinate then majorant value else 1) :
    letI : NeZero modulus := ⟨(Fact.out : modulus.Prime).ne_zero⟩
    let terminal := (Finset.univ : Finset (Fin length)).erase central
    partialStrongAverage central ∅ functions useMajorant majorant ^ (2 ^ terminal.card) ≤
      (2 : ℝ) ^ (2 ^ terminal.card - 1) *
        ((centeredBoxExpansionCount length : ℝ) * error) := by
  letI : NeZero modulus := ⟨(Fact.out : modulus.Prime).ne_zero⟩
  let terminal := (Finset.univ : Finset (Fin length)).erase central
  have hIteration := partialStrongAverage_empty_pow_le hLength hLengthModulus hError
    hLinearForms central terminal (fun _ hMember => hMember) functions useMajorant
    hMajorant hFunctions
  have hTerminalAbs := partialStrongAverage_terminal_abs_le hLength hLengthModulus
    hErrorNonnegative hLinearForms central functions useMajorant
  have hTerminal :
      partialStrongAverage central terminal functions useMajorant majorant ≤
        (centeredBoxExpansionCount length : ℝ) * error := by
    exact (le_abs_self _).trans hTerminalAbs
  exact hIteration.trans (mul_le_mul_of_nonneg_left hTerminal (by positivity))

theorem partialStrongAverage_empty_abs_le
    {length modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    {error tolerance : ℝ} (hErrorNonnegative : 0 ≤ error) (hError : error ≤ 1)
    (hTolerance : 0 ≤ tolerance)
    {majorant : ZMod modulus → ℝ}
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (central : Fin length)
    (functions : Fin 2 → Fin length → ZMod modulus → ℝ)
    (useMajorant : Fin 2 → Fin length → Bool)
    (hMajorant : ∀ value, 0 ≤ majorant value)
    (hFunctions : ∀ copy coordinate value,
      |functions copy coordinate value| ≤
        if useMajorant copy coordinate then majorant value else 1)
    (hPowerTolerance :
      (2 : ℝ) ^ (2 ^ ((Finset.univ : Finset (Fin length)).erase central).card - 1) *
          ((centeredBoxExpansionCount length : ℝ) * error) ≤
        tolerance ^ (2 ^ ((Finset.univ : Finset (Fin length)).erase central).card)) :
    letI : NeZero modulus := ⟨(Fact.out : modulus.Prime).ne_zero⟩
    |partialStrongAverage central ∅ functions useMajorant majorant| ≤ tolerance := by
  letI : NeZero modulus := ⟨(Fact.out : modulus.Prime).ne_zero⟩
  let terminal := (Finset.univ : Finset (Fin length)).erase central
  let exponent := 2 ^ terminal.card
  have hHighPower := partialStrongAverage_empty_highPower_le hLength hLengthModulus
    hErrorNonnegative hError hLinearForms central functions useMajorant hMajorant hFunctions
  have hPowerBound :
      partialStrongAverage central ∅ functions useMajorant majorant ^ exponent ≤
        tolerance ^ exponent := hHighPower.trans hPowerTolerance
  have hTerminalCard : terminal.card = length - 1 := by
    simp [terminal]
  have hCardPositive : 0 < terminal.card := by
    rw [hTerminalCard]
    omega
  have hExponentNonzero : exponent ≠ 0 := by
    exact (Nat.two_pow_pos terminal.card).ne'
  have hEven : Even exponent := by
    exact Nat.even_pow.mpr ⟨even_two, by omega⟩
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) hTolerance hExponentNonzero).mp
  rw [show |partialStrongAverage central ∅ functions useMajorant majorant| ^ exponent =
      partialStrongAverage central ∅ functions useMajorant majorant ^ exponent by
    rw [← abs_pow, abs_of_nonneg (hEven.pow_nonneg _)]]
  exact hPowerBound

end

end Submission.APStrongLinearFormsConclusion
