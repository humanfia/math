import Submission.E8TargetCharacterRecurrenceBase
import Submission.E8RecurrenceCertificate
import Submission.E8LhsCertificate

namespace Submission.E8TargetCharacter

open LieModule
open Submission.E8Complex Submission.E8HighestWeight
open Submission.E8WeightCombinatorics Submission.E8WeightLabels
open Submission.E8WeylReduce
open Submission.E8ShiftCertificate Submission.E8RecurrenceCertificate

noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 200000

local instance recurrenceComplementAddCommGroup : AddCommGroup M :=
  E8TargetWeights.targetComplementAddCommGroup

local instance recurrenceComplementModule : Module ℂ M :=
  E8TargetWeights.targetComplementModule

local instance recurrenceComplementFinite : FiniteDimensional ℂ M :=
  E8TargetWeights.targetComplementFinite

local instance (priority := 20000) recurrenceAmbientNormed :
    NormedAddCommGroup AdjointHighestWeight.TargetAmbient :=
  UnitaryTarget.targetAmbientMetricNormedAddCommGroup

local instance (priority := 20000) recurrenceAmbientInner :
    InnerProductSpace ℂ AdjointHighestWeight.TargetAmbient :=
  UnitaryTarget.targetAmbientMetricInnerProductSpace

local instance recurrenceCyclicInner :
    InnerProductSpace ℂ UnitaryTarget.TargetCyclic :=
  UnitaryTarget.targetCyclicInner

local instance recurrenceComplementInner : InnerProductSpace ℂ M :=
  UnitaryTarget.targetComplementInner

theorem recurrenceScalar_eq_lhsCoefficient (d : Fin 10) :
    (160 : ℂ) -
          E8FreudenthalFormula.cartanQuadratic
            (weightOfLabel (ambientLabel d)) -
          E8FreudenthalFormula.rootLinear
            (weightOfLabel (ambientLabel d)) =
      (lhsCoefficient d : ℂ) := by
  rw [E8FreudenthalFormula.cartanQuadratic,
    E8FreudenthalFormula.rootLinear, lhsCoefficient]
  simp_rw [dynkinValue_weightOfLabel, weightOfLabel_rootCoroot]
  push_cast
  ring

def rowEvaluation (row : CoeffRow) : ℂ :=
  ∑ n : Fin 10, (row.get n : ℂ) * (multiplicities n : ℂ)

def rowEvaluationHom : CoeffRow →+ ℂ where
  toFun := rowEvaluation
  map_zero' := by
    unfold rowEvaluation
    rw [show (0 : CoeffRow) =
        ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ by rfl]
    apply Finset.sum_eq_zero
    intro n _
    fin_cases n <;> norm_num [CoeffRow.get]
  map_add' x y := by
    unfold rowEvaluation
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    have hget : (x + y).get n = x.get n + y.get n := by
      fin_cases n <;> rfl
    rw [hget, Int.cast_add, add_mul]

theorem rowEvaluation_single (n : Fin 10) (v : ℤ) :
    rowEvaluationHom (CoeffRow.single n v) =
      (v : ℂ) * (multiplicities n : ℂ) := by
  fin_cases n <;>
    simp [rowEvaluationHom, rowEvaluation, CoeffRow.single,
      CoeffRow.ofFun, CoeffRow.get, Fin.sum_univ_succ]

theorem rowEvaluation_rhsTerm (d : Fin 10)
    (a : E8RootSystem.Index) (k : ℕ) :
    rowEvaluationHom (rhsTerm d a k) =
      2 * (lookup multiplicities
          (reducePacked 100
            (shiftLabel (ambientLabel d) a (k + 1))) : ℂ) *
        (shiftedRootValue d a k : ℂ) := by
  unfold rhsTerm
  cases hidx : ambientIndex
      (reducePacked 100
        (shiftLabel (ambientLabel d) a (k + 1))) with
  | none =>
      simp [lookup, hidx]
  | some n =>
      rw [rowEvaluation_single]
      simp only [lookup, hidx]
      push_cast
      ring

theorem rowEvaluation_rhsRow (d : Fin 10) :
    rowEvaluationHom (rhsRow d) =
      2 * ∑ a ∈ HighestWeightData.positiveRoots,
        ∑ k ∈ Finset.range 8,
          (lookup multiplicities
              (reducePacked 100
                (shiftLabel (ambientLabel d) a (k + 1))) : ℂ) *
            (shiftedRootValue d a k : ℂ) := by
  rw [rhsRow, map_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_sum]
  simp_rw [rowEvaluation_rhsTerm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem recurrence_rhs_eq_row (d : Fin 10) :
    2 * ∑ a ∈ HighestWeightData.positiveRoots,
        ∑ k ∈ Finset.range 8,
          E8FreudenthalFormula.multiplicity (M := M)
              (FreudenthalTrace.shiftWeight H
                (E8Killing.rootWeight a)
                (weightOfLabel (ambientLabel d)) (Nat.succ k)) *
            FreudenthalTrace.shiftWeight H
              (E8Killing.rootWeight a)
              (weightOfLabel (ambientLabel d)) (Nat.succ k)
                (E8FreudenthalScratch.rootCoroot a) =
      rowEvaluationHom (rhsRow d) := by
  rw [rowEvaluation_rhsRow]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < 8 := Finset.mem_range.mp hk
  rw [killingRootWeight_eq_adjointRootWeight,
    show Nat.succ k = k + 1 by omega,
    shifted_multiplicity_eq_lookup d a ha k hk',
    shiftedWeight_rootCoroot]

theorem recurrence_row (d : Fin 10) :
    (lhsCoefficient d : ℂ) * (multiplicities d : ℂ) =
      rowEvaluationHom (rhsRow d) := by
  have h := raw_recurrence d
  rw [recurrenceScalar_eq_lhsCoefficient,
    recurrence_rhs_eq_row] at h
  exact h

end

end Submission.E8TargetCharacter
