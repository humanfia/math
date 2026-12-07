import Mathlib.NumberTheory.Harmonic.Bounds
import Submission.SieveShiftedEulerZModMoment

noncomputable section

open scoped BigOperators

namespace Submission.SieveShiftedEulerZeroGrowth

open Finset
open Submission.SieveAllocationPrimeDecay
open Submission.SieveShiftedEulerMomentExpansion
open Submission.SieveSignedPrimeOuter

def normalizedAllocationLocalWeightNat (terms : ℕ) : ℕ :=
  2 * 128 ^ terms

lemma normalizedAllocationLocalWeightConstant_eq_cast (terms : ℕ) :
    normalizedAllocationLocalWeightConstant terms =
      (normalizedAllocationLocalWeightNat terms : ℝ) := by
  unfold normalizedAllocationLocalWeightConstant
    normalizedAllocationLocalWeightNat
  push_cast
  rfl

def shiftedPairEulerZeroGrowthExponent (terms : ℕ) : ℕ :=
  (2 * terms) * normalizedAllocationLocalWeightNat terms

lemma assignmentPrimeRange_subset_harmonicRange (level terms : ℕ) :
    assignmentPrimeRange level terms ⊆
      Icc 1 (level ^ (2 * terms)) := by
  intro prime hPrime
  change prime ∈ (Icc 2 (level ^ (2 * terms))).filter Nat.Prime at hPrime
  have hData := Finset.mem_filter.mp hPrime
  have hTwo : 2 ≤ prime := (Finset.mem_Icc.mp hData.1).1
  exact Finset.mem_Icc.mpr
    ⟨(by omega : 1 ≤ prime), (Finset.mem_Icc.mp hData.1).2⟩

theorem sum_assignmentPrimeRange_inv_le_harmonic (level terms : ℕ) :
    (∑ prime ∈ assignmentPrimeRange level terms,
        (1 : ℝ) / prime) ≤
      (harmonic (level ^ (2 * terms)) : ℝ) := by
  calc
    (∑ prime ∈ assignmentPrimeRange level terms,
        (1 : ℝ) / prime) ≤
      ∑ value ∈ Icc 1 (level ^ (2 * terms)),
        (1 : ℝ) / value := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (assignmentPrimeRange_subset_harmonicRange level terms)
      intro value hValue hNotPrime
      positivity
    _ = (harmonic (level ^ (2 * terms)) : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      simp only [one_div]

theorem shiftedPairNaturalEulerProduct_zero_le_exp_harmonic
    (level terms : ℕ) :
    shiftedPairNaturalEulerProduct terms
        (assignmentPrimeRange level terms) 0 ≤
      Real.exp (normalizedAllocationLocalWeightConstant terms *
        (harmonic (level ^ (2 * terms)) : ℝ)) := by
  unfold shiftedPairNaturalEulerProduct
  simp only [Nat.dvd_zero, ↓reduceIte]
  have hProduct := Real.prod_one_add_le_exp_sum
    (assignmentPrimeRange level terms)
    (f := fun prime => normalizedAllocationLocalWeightConstant terms *
      ((1 : ℝ) / prime))
    (fun prime => mul_nonneg
      (normalizedAllocationLocalWeightConstant_nonnegative terms)
      (by positivity))
  calc
    (∏ prime ∈ assignmentPrimeRange level terms,
        (1 + normalizedAllocationLocalWeightConstant terms *
          ((1 : ℝ) / prime))) ≤
      Real.exp (∑ prime ∈ assignmentPrimeRange level terms,
        normalizedAllocationLocalWeightConstant terms *
          ((1 : ℝ) / prime)) := hProduct
    _ = Real.exp (normalizedAllocationLocalWeightConstant terms *
        ∑ prime ∈ assignmentPrimeRange level terms,
          ((1 : ℝ) / prime)) := by
      rw [Finset.mul_sum]
    _ ≤ Real.exp (normalizedAllocationLocalWeightConstant terms *
        (harmonic (level ^ (2 * terms)) : ℝ)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left
        (sum_assignmentPrimeRange_inv_le_harmonic level terms)
        (normalizedAllocationLocalWeightConstant_nonnegative terms)

theorem shiftedPairNaturalEulerProduct_zero_le_levelPower
    {level terms : ℕ} (hLevel : 1 ≤ level) :
    shiftedPairNaturalEulerProduct terms
        (assignmentPrimeRange level terms) 0 ≤
      Real.exp (normalizedAllocationLocalWeightConstant terms) *
        (level : ℝ) ^ shiftedPairEulerZeroGrowthExponent terms := by
  let rangeBound := level ^ (2 * terms)
  let weightNat := normalizedAllocationLocalWeightNat terms
  have hRangeBound : 0 < rangeBound := by
    dsimp only [rangeBound]
    positivity
  calc
    shiftedPairNaturalEulerProduct terms
        (assignmentPrimeRange level terms) 0 ≤
      Real.exp (normalizedAllocationLocalWeightConstant terms *
        (harmonic rangeBound : ℝ)) := by
      simpa [rangeBound] using
        shiftedPairNaturalEulerProduct_zero_le_exp_harmonic level terms
    _ ≤ Real.exp (normalizedAllocationLocalWeightConstant terms *
        (1 + Real.log rangeBound)) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left
      · exact harmonic_le_one_add_log rangeBound
      · exact normalizedAllocationLocalWeightConstant_nonnegative terms
    _ = Real.exp (normalizedAllocationLocalWeightConstant terms) *
        (level : ℝ) ^ shiftedPairEulerZeroGrowthExponent terms := by
      rw [mul_add, mul_one, Real.exp_add,
        normalizedAllocationLocalWeightConstant_eq_cast]
      apply congrArg (fun value =>
        Real.exp (weightNat : ℝ) * value)
      change Real.exp (weightNat * Real.log rangeBound) =
        (level : ℝ) ^ shiftedPairEulerZeroGrowthExponent terms
      rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hRangeBound)]
      dsimp only [rangeBound, shiftedPairEulerZeroGrowthExponent, weightNat]
      push_cast
      simp only [← pow_mul, Nat.mul_assoc]

end Submission.SieveShiftedEulerZeroGrowth
