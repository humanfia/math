import Submission.SieveWrapDecomposition

open scoped BigOperators

namespace Submission.SieveEulerLocalProduct

open Submission.LinearForms
open Submission.SieveEffective
open Submission.SieveExceptionalPrime
open Submission.SieveExpansion
open Submission.SieveLocal
open Submission.SieveLocalEstimate
open Submission.SieveLocalPrime
open Submission.SievePrimewise
open Submission.SieveQuotientAverage

noncomputable def primeLocalCardinalityBound {forms : ℕ} (prime : ℕ)
    (assignment : Fin forms → ℕ × ℕ) : ℝ :=
  if (primeSelectedIndices prime assignment).card = 0 then 1
  else if (primeSelectedIndices prime assignment).card = 1 then (1 : ℝ) / prime
  else ((1 : ℝ) / prime) ^ 2

lemma primeLocalCardinalityBound_nonnegative
    {forms prime : ℕ} (assignment : Fin forms → ℕ × ℕ) :
    0 ≤ primeLocalCardinalityBound prime assignment := by
  unfold primeLocalCardinalityBound
  split_ifs <;> positivity

theorem assignmentLocalDensity_le_primeLocalProduct
    {arity forms level ambient bound w residue : ℕ}
    (hBound : coefficientExceptionalPrimeBound bound ≤ w)
    (hResidue : residue.Coprime (primorial w))
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded bound family)
    (hAmbient : AffineForm.AdmissibleFamilyMod (N := ambient) family)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms) :
    assignmentLocalDensity (primorial w) residue family assignment
        (mem_squarefreeDivisorAssignments.mp hAssignment).1 ≤
      ∏ prime : (assignmentLcm assignment).primeFactors,
        primeLocalCardinalityBound prime assignment := by
  let hDivisorAssignment := (mem_squarefreeDivisorAssignments.mp hAssignment).1
  unfold assignmentLocalDensity
  rw [sieveConfigurationDensity_primewise family assignment hDivisorAssignment]
  apply Finset.prod_le_prod₀
  · intro prime hPrimeMember
    exact simultaneousDivisibilityDensity_nonnegative _ _ _
  · intro prime hPrimeMember
    rw [squarefree_primeLocalDensity_eq_primeDensity family assignment hAssignment prime]
    exact primeDensity_le_cardinality_bound_primorial
      (Nat.prime_of_mem_primeFactors prime.property) hBound hResidue family hBounded
      hAmbient assignment hAssignment

end Submission.SieveEulerLocalProduct
