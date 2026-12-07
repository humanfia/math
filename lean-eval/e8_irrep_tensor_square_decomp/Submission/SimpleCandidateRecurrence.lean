import Submission.TensorCoefficientCertificate
import Submission.E8SimpleCasimir
import Submission.SimpleCandidateSupport

namespace Submission.SimpleCandidateRecurrence

open LieModule Module
open Submission.E8Complex Submission.E8HighestWeight
open Submission.E8WeightCombinatorics Submission.E8WeightLabels
open Submission.E8WeylReduce Submission.TensorHighestWeights
open Submission.TensorRecurrenceData

noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 200000

abbrev L := E8HighestWeight.E8Lie
abbrev H := E8HighestWeight.e8Basis.cartan

variable {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
  [LieRingModule L N] [LieModule ℂ L N] [FiniteDimensional ℂ N]

def multiplicityVector (d : Fin 40) : Nat :=
  E8FreudenthalFormula.multiplicity (M := N) (candidateWeight d)

def valueAtNat (m : Fin 40 → Nat) (j : Nat) : Int :=
  if hj : j < 40 then m ⟨j, hj⟩ else 0

theorem shiftedIndex_lt (d : Fin 40) (a : E8RootSystem.Index)
    (ha : a ∈ HighestWeightData.positiveRoots)
    (k : Nat) (hk : k < 16) {j : Nat}
    (hj : shiftedIndex d a k = some j) :
    j < 40 := by
  have hcert :=
    TensorShiftCertificate.shifted_certificate d ⟨a, ha⟩ ⟨k, hk⟩
  have hindex :
      labelIndex
          (E8WeylReduce.PackedLabel.ofLabel
            (reducePacked 100
              (shiftLabel (label d).get a (k + 1)))) =
        some j := hj
  rw [hindex] at hcert
  exact hcert.2.1.1

theorem sum_single_shiftedIndex (m : Fin 40 → Nat)
    (d : Fin 40) (a : E8RootSystem.Index)
    (ha : a ∈ HighestWeightData.positiveRoots)
    (k : Nat) (hk : k < 16) :
    (match shiftedIndex d a k with
      | none => 0
      | some j =>
          valueAtNat m j *
            (2 * shiftedValue d a (k + 1))) =
      ∑ j : Fin 40, (m j : Int) *
        (if shiftedIndex d a k = some j then
          2 * shiftedValue d a (k + 1)
        else 0) := by
  cases hindex : shiftedIndex d a k with
  | none =>
      simp [hindex]
  | some q =>
      have hq : q < 40 :=
        shiftedIndex_lt d a ha k hk hindex
      rw [Finset.sum_eq_single ⟨q, hq⟩]
      · simp [hindex, valueAtNat, hq]
      · intro j _ hjq
        have hneq : (some q : Option Nat) ≠ some (j : Nat) := by
          intro heq
          apply hjq
          exact Fin.ext (Option.some.inj heq)
        simp [hindex, hneq]
      · simp

theorem shifted_rootCoroot (d : Fin 40)
    (a : E8RootSystem.Index) (k : Nat) :
    FreudenthalTrace.shiftWeight H
        (AdjointHighestWeight.rootWeight a)
        (candidateWeight d) (k + 1)
          (E8FreudenthalScratch.rootCoroot a) =
      (shiftedValue d a (k + 1) : ℂ) := by
  rw [candidateWeight_eq_dataWeight, TensorCasimirData.weight,
    E8WeylReduce.shiftWeight_weightOfLabel,
    E8TargetCharacter.weightOfLabel_rootCoroot]
  rfl

theorem raw_sum_eq_coefficients (m : Fin 40 → Nat) (d : Fin 40) :
    (∑ a ∈ HighestWeightData.positiveRoots,
      ∑ k ∈ Finset.range 16,
        (match shiftedIndex d a k with
        | none => 0
        | some j => valueAtNat m j) *
          (2 * shiftedValue d a (k + 1))) =
      ∑ j : Fin 40, (m j : Int) *
        TensorCoefficientCertificate.coefficient d j := by
  calc
    (∑ a ∈ HighestWeightData.positiveRoots,
        ∑ k ∈ Finset.range 16,
          (match shiftedIndex d a k with
          | none => 0
          | some j => valueAtNat m j) *
            (2 * shiftedValue d a (k + 1))) =
        ∑ a ∈ HighestWeightData.positiveRoots,
          ∑ k ∈ Finset.range 16,
            ∑ j : Fin 40, (m j : Int) *
              (if shiftedIndex d a k = some j then
                2 * shiftedValue d a (k + 1)
              else 0) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro k hk
      have hk16 : k < 16 := Finset.mem_range.mp hk
      exact sum_single_shiftedIndex m d a ha k hk16
    _ = ∑ j : Fin 40, (m j : Int) *
          (∑ a ∈ HighestWeightData.positiveRoots,
            ∑ k ∈ Finset.range 16,
              if shiftedIndex d a k = some j then
                2 * shiftedValue d a (k + 1)
              else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm, Finset.mul_sum]
    _ = _ := rfl

theorem recurrence
    (hU : Probe.E8Unitary N)
    (irreducible : LieModule.IsIrreducible ℂ L N)
    (h : Fin 40) {v : N} (hv : v ≠ 0)
    (hvWeight : ∀ x : H,
      ⁅(x : L), v⁆ = candidateWeight h x • v)
    (hvRaise : ∀ i, ⁅E8HighestWeight.e8Basis.e i, v⁆ = 0)
    (d : Fin 40) :
    ((casimir h : Int) - casimir d) *
        multiplicityVector (N := N) d =
      ∑ j : Fin 40,
        (multiplicityVector (N := N) j : Int) *
          TensorCoefficientCertificate.coefficient d j := by
  have hscalar :=
    E8SimpleCasimir.scaledCasimir_scalar_of_highest
      irreducible hv hvWeight hvRaise
  rw [candidateWeight_eq_dataWeight,
    TensorCasimirData.scalar_eq_casimir] at hscalar
  have hraw :=
    E8FreudenthalFormula.recurrence
      (M := N) (candidateWeight d)
      (fun i m hm => by
        simpa [E8FreudenthalFormula.dynkinValue] using
          E8UnitaryWeights.simpleCartan_lie_eq_smul_of_mem_genWeightSpace
            hU (candidateWeight d) hm
              (E8Complex.simpleEquiv i))
      (casimir h : ℂ) hscalar (fun _ => 16)
      (fun a ha => by
        rw [E8TargetCharacter.killingRootWeight_eq_adjointRootWeight]
        exact SimpleCandidateSupport.shifted_sixteen_space_eq_bot
          irreducible h hv hvWeight hvRaise d a ha)
  rw [candidateWeight_eq_dataWeight,
    TensorCasimirData.scalar_eq_casimir] at hraw
  have hraw' :
      (((casimir h : Int) - casimir d : Int) : ℂ) *
          multiplicityVector (N := N) d =
        ((∑ a ∈ HighestWeightData.positiveRoots,
          ∑ k ∈ Finset.range 16,
            (match shiftedIndex d a k with
            | none => 0
            | some j =>
                valueAtNat (multiplicityVector (N := N)) j) *
              (2 * shiftedValue d a (k + 1)) : Int) : ℂ) := by
    rw [show
        ((((casimir h : Int) - casimir d : Int) : ℂ) *
          multiplicityVector (N := N) d) =
        ((casimir h : ℂ) - casimir d) *
          E8FreudenthalFormula.multiplicity (M := N)
            (candidateWeight d) by
      simp [multiplicityVector]]
    rw [hraw]
    push_cast
    apply congrArg
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro k hk
    have hk16 : k < 16 := Finset.mem_range.mp hk
    rw [E8TargetCharacter.killingRootWeight_eq_adjointRootWeight,
      SimpleCandidateSupport.shifted_multiplicity
        irreducible h hv hvWeight hvRaise d a ha k hk16,
      shifted_rootCoroot]
    cases hindex : shiftedIndex d a k with
    | none => simp [hindex]
    | some j =>
        have hj : j < 40 :=
          shiftedIndex_lt d a ha k hk16 hindex
        simp [hindex, valueAtNat, hj, multiplicityVector]
        ring
  have hrawInt :
      ((casimir h : Int) - casimir d) *
          multiplicityVector (N := N) d =
        ∑ a ∈ HighestWeightData.positiveRoots,
          ∑ k ∈ Finset.range 16,
            (match shiftedIndex d a k with
            | none => 0
            | some j =>
                valueAtNat (multiplicityVector (N := N)) j) *
              (2 * shiftedValue d a (k + 1)) := by
    exact_mod_cast hraw'
  rw [hrawInt, raw_sum_eq_coefficients]

theorem highest_multiplicity
    (irreducible : LieModule.IsIrreducible ℂ L N)
    (h : Fin 40) {v : N} (hv : v ≠ 0)
    (hvWeight : ∀ x : H,
      ⁅(x : L), v⁆ = candidateWeight h x • v)
    (hvRaise : ∀ i, ⁅E8HighestWeight.e8Basis.e i, v⁆ = 0) :
    multiplicityVector (N := N) h = 1 := by
  have htop :=
    SimpleCandidateSupport.loweringCyclic_eq_top
      irreducible h hv hvWeight hvRaise
  exact HighestWeightCyclic.finrank_genWeightSpace_eq_one_of_loweringCyclic_eq_top
    E8HighestWeight.e8Basis v (candidateWeight h)
      hvWeight hv htop

end

end Submission.SimpleCandidateRecurrence
