import Submission.E8FreudenthalFormula
import Submission.E8WeightLabels
import Submission.TensorRecurrenceData

namespace Submission.TensorCasimirData

open Submission.E8Complex Submission.E8HighestWeight
open Submission.E8WeightCombinatorics Submission.E8WeightLabels
open Submission.TensorRecurrenceData

noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev H := E8HighestWeight.e8Basis.cartan

def weight (i : Nat) : Module.Dual ℂ H :=
  weightOfLabel (label i).get

def scalarInt (i : Nat) : ℤ :=
  (∑ p : Fin 8, ∑ q : Fin 8,
    AmbientDominant.inverseCartan p q *
      (label i).get p * (label i).get q) +
  ∑ a ∈ HighestWeightData.positiveRoots,
    ∑ p : Fin 8, E8RootSystem.simpleCoeff a p * (label i).get p

theorem dynkin_weight (i : Nat) (p : Fin 8) :
    dynkinValue (weight i) p = ((label i).get p : ℂ) := by
  rw [weight, dynkinValue_weightOfLabel]

theorem weight_rootCoroot (i : Nat) (a : E8RootSystem.Index) :
    weight i (E8FreudenthalScratch.rootCoroot a) =
      ((∑ p : Fin 8,
        E8RootSystem.simpleCoeff a p * (label i).get p : ℤ) : ℂ) := by
  rw [weight, E8WeightCombinatorics.apply_rootCoroot]
  simp_rw [dynkinValue_weightOfLabel]
  push_cast
  rfl

theorem scalar_eq_scalarInt (i : Nat) :
    E8FreudenthalFormula.cartanQuadratic (weight i) +
        E8FreudenthalFormula.rootLinear (weight i) =
      (scalarInt i : ℂ) := by
  rw [E8FreudenthalFormula.cartanQuadratic,
    E8FreudenthalFormula.rootLinear, scalarInt]
  simp_rw [dynkin_weight, weight_rootCoroot]
  push_cast
  ring

set_option maxRecDepth 1000000 in
theorem scalarInt_eq_casimir (i : Fin 40) :
    scalarInt i = casimir i := by
  fin_cases i <;>
    norm_num [scalarInt, casimir, label, packedOfNatArray,
      TensorSquareData.summands, AmbientDominant.inverseCartan,
      HighestWeightData.positiveRoots, E8RootSystem.simpleCoeff,
      E8RootSystem.simple, E8RootSystem.dotInt,
      E8RootSystem.latticeRoot, E8RootSystem.latticeRootValue,
      E8RootSystem.pairRoot, E8RootSystem.halfRoot, E8RootSystem.sign,
      Fin.sum_univ_succ] <;>
    decide

theorem scalar_eq_casimir (i : Fin 40) :
    E8FreudenthalFormula.cartanQuadratic (weight i) +
        E8FreudenthalFormula.rootLinear (weight i) =
      (casimir i : ℂ) := by
  rw [scalar_eq_scalarInt]
  exact_mod_cast scalarInt_eq_casimir i

end

end Submission.TensorCasimirData
