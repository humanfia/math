import Submission.SieveDensityCRT

open scoped BigOperators

namespace Submission.SieveDensityProduct

open Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.SieveDensityCRT
open Submission.SieveExpansion
open Submission.SieveIndicatorCRT

def multiplyAssignmentFamily {placeType : Type*} [DecidableEq placeType] {forms : ℕ}
    (indices : Finset placeType)
    (assignments : placeType → Fin forms → ℕ × ℕ) : Fin forms → ℕ × ℕ :=
  fun index =>
    (∏ place ∈ indices, (assignments place index).1,
      ∏ place ∈ indices, (assignments place index).2)

lemma multiplyAssignmentFamily_empty {placeType : Type*} [DecidableEq placeType] {forms : ℕ}
    (assignments : placeType → Fin forms → ℕ × ℕ) :
    multiplyAssignmentFamily ∅ assignments = fun _ => (1, 1) := by
  funext index
  simp [multiplyAssignmentFamily]

lemma multiplyAssignmentFamily_insert {placeType : Type*} [DecidableEq placeType] {forms : ℕ}
    (place : placeType) (indices : Finset placeType) (hPlace : place ∉ indices)
    (assignments : placeType → Fin forms → ℕ × ℕ) :
    multiplyAssignmentFamily (insert place indices) assignments =
      multiplyAssignments (assignments place)
        (multiplyAssignmentFamily indices assignments) := by
  funext index
  simp [multiplyAssignmentFamily, multiplyAssignments, multiplyDivisorPairs, hPlace]

lemma multiplyAssignmentFamily_fst_dvd
    {placeType : Type*} [DecidableEq placeType] {forms : ℕ} (indices : Finset placeType)
    (modulus : placeType → ℕ)
    (assignments : placeType → Fin forms → ℕ × ℕ)
    (hDivides : ∀ place index, (assignments place index).1 ∣ modulus place)
    (index : Fin forms) :
    (multiplyAssignmentFamily indices assignments index).1 ∣
      ∏ place ∈ indices, modulus place := by
  exact Finset.prod_dvd_prod_of_dvd
    (fun place => (assignments place index).1) modulus
    (fun place hPlace => hDivides place index)

lemma multiplyAssignmentFamily_snd_dvd
    {placeType : Type*} [DecidableEq placeType] {forms : ℕ} (indices : Finset placeType)
    (modulus : placeType → ℕ)
    (assignments : placeType → Fin forms → ℕ × ℕ)
    (hDivides : ∀ place index, (assignments place index).2 ∣ modulus place)
    (index : Fin forms) :
    (multiplyAssignmentFamily indices assignments index).2 ∣
      ∏ place ∈ indices, modulus place := by
  exact Finset.prod_dvd_prod_of_dvd
    (fun place => (assignments place index).2) modulus
    (fun place hPlace => hDivides place index)

lemma sieveConfigurationDensity_one_assignment
    {arity forms wModulus residue : ℕ}
    (family : Fin forms → AffineForm arity) :
    sieveConfigurationDensity Nat.zero_lt_one wModulus residue family
      (fun _ => (1, 1)) = 1 := by
  unfold sieveConfigurationDensity simultaneousDivisibilityDensity
  have hPointwise :
      (fun point : Fin arity → ZMod 1 =>
        assignmentIndicator (fun _ : Fin forms => (1, 1))
          (wTrickedFormValue wModulus residue family point)) = fun _ => 1 := by
    funext point
    simp [assignmentIndicator, divisorPairIndicator, divisibilityIndicator]
  rw [hPointwise, configurationAverage_const]

theorem sieveConfigurationDensity_finset_crt
    {placeType : Type*} [DecidableEq placeType]
    {arity forms wModulus residue : ℕ}
    (indices : Finset placeType)
    (modulus : placeType → ℕ) (hPositive : ∀ place, 0 < modulus place)
    (hCoprime : ∀ first ∈ indices, ∀ second ∈ indices,
      first ≠ second → (modulus first).Coprime (modulus second))
    (assignments : placeType → Fin forms → ℕ × ℕ)
    (hFirstDivides : ∀ place index, (assignments place index).1 ∣ modulus place)
    (hSecondDivides : ∀ place index, (assignments place index).2 ∣ modulus place)
    (family : Fin forms → AffineForm arity) :
    sieveConfigurationDensity
        (Finset.prod_pos (s := indices) fun place _ => hPositive place)
        wModulus residue family (multiplyAssignmentFamily indices assignments) =
      ∏ place ∈ indices,
        sieveConfigurationDensity (hPositive place) wModulus residue family
          (assignments place) := by
  classical
  revert hCoprime
  induction indices using Finset.induction_on with
  | empty =>
      intro hCoprime
      simpa [multiplyAssignmentFamily_empty] using
        sieveConfigurationDensity_one_assignment
          (wModulus := wModulus) (residue := residue) family
  | @insert place indices hPlace ih =>
      intro hCoprime
      have hTailCoprime : ∀ first ∈ indices, ∀ second ∈ indices,
          first ≠ second → (modulus first).Coprime (modulus second) := by
        intro first hFirst second hSecond hNe
        exact hCoprime first (mem_insert_of_mem hFirst) second
          (mem_insert_of_mem hSecond) hNe
      have hPlaceCoprime : (modulus place).Coprime (∏ other ∈ indices, modulus other) := by
        rw [Nat.coprime_prod_right_iff]
        intro other hOther
        exact hCoprime place (mem_insert_self place indices) other
          (mem_insert_of_mem hOther) (Ne.symm fun hEq => hPlace (hEq ▸ hOther))
      have hTailPositive : 0 < ∏ other ∈ indices, modulus other :=
        Finset.prod_pos fun other _ => hPositive other
      have hFirstTail : ∀ index,
          (multiplyAssignmentFamily indices assignments index).1 ∣
            ∏ other ∈ indices, modulus other :=
        multiplyAssignmentFamily_fst_dvd indices modulus assignments hFirstDivides
      have hSecondTail : ∀ index,
          (multiplyAssignmentFamily indices assignments index).2 ∣
            ∏ other ∈ indices, modulus other :=
        multiplyAssignmentFamily_snd_dvd indices modulus assignments hSecondDivides
      have hFactorization := simultaneousDivisibilityDensity_multiply_crt
        (wModulus := wModulus) (residue := residue)
        (hPositive place) hTailPositive hPlaceCoprime
        (assignments place) (multiplyAssignmentFamily indices assignments)
        (hFirstDivides place) (hSecondDivides place) hFirstTail hSecondTail family
      rw [ih hTailCoprime] at hFactorization
      simpa only [multiplyAssignmentFamily_insert place indices hPlace,
        Finset.prod_insert hPlace] using hFactorization

end Submission.SieveDensityProduct
