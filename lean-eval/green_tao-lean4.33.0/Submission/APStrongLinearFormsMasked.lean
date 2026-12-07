import Submission.APStrongLinearFormsDual
import Submission.APMaskedFamily

namespace Submission.APStrongLinearFormsMasked

noncomputable section

open Submission.Pseudorandom
open Submission.FiniteAverage
open Submission.Transference
open Submission.APLinearFormsBudget
open Submission.APLinearFormsCenteredBox
open Submission.APMaskedDualMoment
open Submission.APMaskedFamily
open Submission.APStrongLinearFormsConclusion
open Submission.APStrongLinearFormsDual

def selectedDualFunctions {length modulus : ℕ} (chooseSparse : Fin 2 → Bool)
    (sparse model : Fin length → ZMod modulus → ℝ) :
    Fin 2 → Fin length → ZMod modulus → ℝ :=
  fun copy index => if chooseSparse copy then sparse index else model index

def selectedDualUseMajorant {length : ℕ} (chooseSparse : Fin 2 → Bool)
    (active : Finset (Fin length)) : Fin 2 → Fin length → Bool :=
  fun copy index => chooseSparse copy && decide (index ∈ active)

lemma selectedDualFunctions_abs_le
    {rank modulus : ℕ} {active : Finset (Fin (rank + 2))}
    {majorant : ZMod modulus → ℝ}
    {sparse model : Fin (rank + 2) → ZMod modulus → ℝ}
    {pairTolerance : ℝ} {hModulus : 0 < modulus}
    (hFamily : IsMaskedFamily hModulus active majorant sparse model pairTolerance)
    (chooseSparse : Fin 2 → Bool) :
    ∀ copy index value,
      |selectedDualFunctions chooseSparse sparse model copy index value| ≤
        if selectedDualUseMajorant chooseSparse active copy index then
          majorant value else 1 := by
  intro copy index value
  by_cases hSparse : chooseSparse copy = true
  · by_cases hActive : index ∈ active
    · rw [show selectedDualFunctions chooseSparse sparse model copy index value =
          sparse index value by simp [selectedDualFunctions, hSparse]]
      rw [abs_of_nonneg (hFamily.sparse_nonnegative index value)]
      rw [show selectedDualUseMajorant chooseSparse active copy index = true by
        simp [selectedDualUseMajorant, hSparse, hActive]]
      simp only [if_true]
      simpa [maskedMajorant, hActive] using hFamily.sparse_majorized index value
    · rw [show selectedDualFunctions chooseSparse sparse model copy index value =
          sparse index value by simp [selectedDualFunctions, hSparse]]
      rw [abs_of_nonneg (hFamily.sparse_nonnegative index value)]
      rw [show selectedDualUseMajorant chooseSparse active copy index = false by
        simp [selectedDualUseMajorant, hSparse, hActive]]
      simpa [maskedMajorant, hActive] using hFamily.sparse_majorized index value
  · have hModel : chooseSparse copy = false := by
      exact Bool.eq_false_of_not_eq_true hSparse
    rw [show selectedDualFunctions chooseSparse sparse model copy index value =
        model index value by simp [selectedDualFunctions, hModel]]
    rw [abs_of_nonneg (hFamily.model_nonnegative index value)]
    rw [show selectedDualUseMajorant chooseSparse active copy index = false by
      simp [selectedDualUseMajorant, hModel]]
    exact hFamily.model_bounded index value

theorem weightedSelectedDualProduct_abs_le
    {rank modulus : ℕ} [Fact modulus.Prime]
    (hRank : 0 < rank) (hLengthModulus : rank + 2 < modulus)
    {error tolerance pairTolerance : ℝ}
    (hErrorNonnegative : 0 ≤ error) (hError : error ≤ 1)
    (hTolerance : 0 ≤ tolerance)
    {active : Finset (Fin (rank + 2))} {majorant : ZMod modulus → ℝ}
    {sparse model : Fin (rank + 2) → ZMod modulus → ℝ}
    (hMajorantNonnegative : ∀ value, 0 ≤ majorant value)
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget (rank + 2))
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (hFamily : IsMaskedFamily (Fact.out : modulus.Prime).pos
      active majorant sparse model pairTolerance)
    (coordinate : Fin (rank + 2)) (chooseSparse : Fin 2 → Bool)
    (hPowerTolerance :
      (2 : ℝ) ^
            (2 ^ ((Finset.univ : Finset (Fin (rank + 2))).erase coordinate).card - 1) *
          ((centeredBoxExpansionCount (rank + 2) : ℝ) * error) ≤
        tolerance ^
          (2 ^ ((Finset.univ : Finset (Fin (rank + 2))).erase coordinate).card)) :
    |zmodAverage (Fact.out : modulus.Prime).pos (fun value =>
      (majorant value - 1) *
        dualAP (Fact.out : modulus.Prime).pos coordinate
          (selectedDualFunctions chooseSparse sparse model 0) value *
        dualAP (Fact.out : modulus.Prime).pos coordinate
          (selectedDualFunctions chooseSparse sparse model 1) value)| ≤ tolerance := by
  letI : NeZero modulus := ⟨(Fact.out : modulus.Prime).ne_zero⟩
  let functions := selectedDualFunctions chooseSparse sparse model
  let useMajorant := selectedDualUseMajorant chooseSparse active
  have hFunctions : ∀ copy index value,
      |functions copy index value| ≤
        if useMajorant copy index then majorant value else 1 := by
    exact selectedDualFunctions_abs_le hFamily chooseSparse
  have hStrong := partialStrongAverage_empty_abs_le (by omega) hLengthModulus
    hErrorNonnegative hError hTolerance hLinearForms coordinate functions useMajorant
    hMajorantNonnegative hFunctions hPowerTolerance
  rw [partialStrongAverage_empty_eq_weightedDualProduct (by omega)] at hStrong
  exact hStrong

end

end Submission.APStrongLinearFormsMasked
