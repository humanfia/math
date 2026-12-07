import Submission.E8TargetCharacterBase

namespace Submission.E8TargetCharacter

open LieModule
open Submission.E8Complex Submission.E8HighestWeight
open Submission.E8WeightCombinatorics Submission.E8WeightLabels
open Submission.E8WeylReduce

noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 200000

local instance recurrenceBaseComplementAddCommGroup : AddCommGroup M :=
  E8TargetWeights.targetComplementAddCommGroup

local instance recurrenceBaseComplementModule : Module ℂ M :=
  E8TargetWeights.targetComplementModule

local instance recurrenceBaseComplementFinite : FiniteDimensional ℂ M :=
  E8TargetWeights.targetComplementFinite

local instance (priority := 20000) recurrenceBaseAmbientNormed :
    NormedAddCommGroup AdjointHighestWeight.TargetAmbient :=
  UnitaryTarget.targetAmbientMetricNormedAddCommGroup

local instance (priority := 20000) recurrenceBaseAmbientInner :
    InnerProductSpace ℂ AdjointHighestWeight.TargetAmbient :=
  UnitaryTarget.targetAmbientMetricInnerProductSpace

local instance recurrenceBaseCyclicInner :
    InnerProductSpace ℂ UnitaryTarget.TargetCyclic :=
  UnitaryTarget.targetCyclicInner

local instance recurrenceBaseComplementInner : InnerProductSpace ℂ M :=
  UnitaryTarget.targetComplementInner

theorem killingRootWeight_eq_adjointRootWeight
    (a : E8RootSystem.Index) :
    (E8Killing.rootWeight a : Module.Dual ℂ H) =
      AdjointHighestWeight.rootWeight a := by
  apply weight_ext
  intro i
  change E8Killing.rootWeight a
      (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i)) =
    AdjointHighestWeight.rootWeight a
      (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i))
  rw [E8Killing.rootWeight_h'_simple,
    AdjointHighestWeight.rootWeight_h']
  exact (E8Complex.e8Pairing.algebraMap_pairingIn ℤ a
    (E8RootSystem.simple i)).symm

theorem raw_recurrence (d : Fin 10) :
    ((160 : ℂ) -
          E8FreudenthalFormula.cartanQuadratic
            (weightOfLabel (ambientLabel d)) -
          E8FreudenthalFormula.rootLinear
            (weightOfLabel (ambientLabel d))) *
        E8FreudenthalFormula.multiplicity (M := M)
          (weightOfLabel (ambientLabel d)) =
      2 * ∑ a ∈ HighestWeightData.positiveRoots,
        ∑ k ∈ Finset.range 8,
          E8FreudenthalFormula.multiplicity (M := M)
              (FreudenthalTrace.shiftWeight H
                (E8Killing.rootWeight a)
                (weightOfLabel (ambientLabel d)) (Nat.succ k)) *
            FreudenthalTrace.shiftWeight H
              (E8Killing.rootWeight a)
              (weightOfLabel (ambientLabel d)) (Nat.succ k)
                (E8FreudenthalScratch.rootCoroot a) := by
  exact E8FreudenthalFormula.recurrence
    (M := M) (weightOfLabel (ambientLabel d))
      (fun i m hm ↦ simpleCartan_eigen _ i m hm) 160
      E8TargetCasimir.scaledCasimir_scalar (fun _ ↦ 8)
      (fun a ha ↦ by
        rw [killingRootWeight_eq_adjointRootWeight]
        exact shifted_eight_space_eq_bot d a ha)

def lhsCoefficient (d : Fin 10) : ℤ :=
  160 -
    (∑ i : Fin 8, ∑ j : Fin 8,
      (AmbientDominant.inverseCartan i j : ℤ) *
        ambientLabel d i * ambientLabel d j) -
    (∑ a ∈ HighestWeightData.positiveRoots,
      ∑ i : Fin 8, E8RootSystem.simpleCoeff a i * ambientLabel d i)

def expectedLhsCoefficient : Fin 10 → ℤ :=
  ![160, 100, 36, -32, 40, -26, -20, 16, 64, 0]

end

end Submission.E8TargetCharacter
