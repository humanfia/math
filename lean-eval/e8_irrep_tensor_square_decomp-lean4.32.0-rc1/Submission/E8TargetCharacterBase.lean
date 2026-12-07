import Submission.E8ShiftCertificate
import Submission.E8RecurrenceBase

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

abbrev L := E8HighestWeight.E8Lie
abbrev H := E8HighestWeight.e8Basis.cartan
abbrev M := E8TargetWeights.M

local instance targetComplementAddCommGroup : AddCommGroup M :=
  E8TargetWeights.targetComplementAddCommGroup

local instance targetComplementModule : Module ℂ M :=
  E8TargetWeights.targetComplementModule

local instance targetComplementFinite : FiniteDimensional ℂ M :=
  E8TargetWeights.targetComplementFinite

local instance (priority := 20000) targetAmbientNormed :
    NormedAddCommGroup AdjointHighestWeight.TargetAmbient :=
  UnitaryTarget.targetAmbientMetricNormedAddCommGroup

local instance (priority := 20000) targetAmbientInner :
    InnerProductSpace ℂ AdjointHighestWeight.TargetAmbient :=
  UnitaryTarget.targetAmbientMetricInnerProductSpace

local instance targetCyclicInner :
    InnerProductSpace ℂ UnitaryTarget.TargetCyclic :=
  UnitaryTarget.targetCyclicInner

local instance targetComplementInner : InnerProductSpace ℂ M :=
  UnitaryTarget.targetComplementInner

local instance targetComplementIrreducible :
    LieModule.IsIrreducible ℂ L M :=
  UnitaryTarget.targetComplement_isIrreducible

theorem highestVector_lieSpan_eq_top :
    LieSubmodule.lieSpan ℂ L {E8TargetCasimir.highestVector} = ⊤ := by
  letI : Nontrivial (LieSubmodule.lieSpan ℂ L
      {E8TargetCasimir.highestVector}) := by
    let v : LieSubmodule.lieSpan ℂ L
        {E8TargetCasimir.highestVector} :=
      ⟨E8TargetCasimir.highestVector,
        LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
    exact ⟨⟨v, 0, fun h ↦ E8TargetCasimir.highestVector_ne_zero
      (congrArg Subtype.val h)⟩⟩
  apply LieSubmodule.eq_top_of_isIrreducible

theorem highestVector_loweringCyclic_eq_top :
    (HighestWeightCyclic.loweringCyclic E8HighestWeight.e8Basis
        E8TargetCasimir.highestVector : Submodule ℂ M) = ⊤ := by
  apply HighestWeightCyclic.loweringCyclic_eq_top_of_cyclic
    E8HighestWeight.e8Basis E8TargetCasimir.highestVector
    AdjointHighestWeight.targetWeight
  · exact E8TargetCasimir.highestVector_weight
  · exact E8TargetCasimir.highestVector_raising
  · exact highestVector_lieSpan_eq_top

theorem targetWeight_eq_ambientLabel_nine :
    (AdjointHighestWeight.targetWeight : Module.Dual ℂ H) =
      weightOfLabel (ambientLabel 9) := by
  have hamb (i : Fin 8) : ambientLabel 9 i =
      ((![1, 0, 0, 0, 0, 0, 0, 1] : Fin 8 → ℤ) i) := by
    fin_cases i <;> decide
  apply weight_ext
  intro i
  rw [dynkinValue_weightOfLabel]
  change AdjointHighestWeight.targetWeight
      (E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i)) = _
  rw [AdjointHighestWeight.targetWeight_dynkin, hamb]
  fin_cases i <;> norm_num

def multiplicities : Fin 10 → ℕ := fun n =>
  E8FreudenthalFormula.multiplicity (M := M)
    (weightOfLabel (ambientLabel n))

theorem multiplicities_nine : multiplicities 9 = 1 := by
  rw [multiplicities, ← targetWeight_eq_ambientLabel_nine]
  exact HighestWeightCyclic.finrank_genWeightSpace_eq_one_of_loweringCyclic_eq_top
    E8HighestWeight.e8Basis E8TargetCasimir.highestVector
      AdjointHighestWeight.targetWeight E8TargetCasimir.highestVector_weight
      E8TargetCasimir.highestVector_ne_zero highestVector_loweringCyclic_eq_top

theorem simpleCartan_eigen
    (chi : Module.Dual ℂ H) (i : Fin 8) (m : M)
    (hm : m ∈ genWeightSpace M chi) :
    ⁅(E8HighestWeight.e8Basis.h'
        (E8Complex.simpleEquiv i) : L), m⁆ = dynkinValue chi i • m := by
  simpa [dynkinValue] using
    E8UnitaryWeights.simpleCartan_lie_eq_smul_of_mem_genWeightSpace
      (M := M) UnitaryTarget.targetComplementUnitary chi hm
        (E8Complex.simpleEquiv i)

theorem weightOfLabel_rootCoroot (l : ZLabel)
    (a : E8RootSystem.Index) :
    weightOfLabel l (E8FreudenthalScratch.rootCoroot a) =
      ((∑ i : Fin 8, E8RootSystem.simpleCoeff a i * l i : ℤ) : ℂ) := by
  rw [E8WeightCombinatorics.apply_rootCoroot]
  simp_rw [dynkinValue_weightOfLabel]
  push_cast
  rfl

theorem shiftedWeight_rootCoroot (d : Fin 10)
    (a : E8RootSystem.Index) (k : ℕ) :
    FreudenthalTrace.shiftWeight H
        (AdjointHighestWeight.rootWeight a)
        (weightOfLabel (ambientLabel d)) (k + 1)
          (E8FreudenthalScratch.rootCoroot a) =
      (shiftedRootValue d a k : ℂ) := by
  rw [shiftWeight_weightOfLabel, weightOfLabel_rootCoroot]
  rfl

theorem shifted_multiplicity_eq_lookup (d : Fin 10)
    (a : E8RootSystem.Index)
    (ha : a ∈ HighestWeightData.positiveRoots)
    (k : ℕ) (hk : k < 8) :
    E8FreudenthalFormula.multiplicity (M := M)
        (FreudenthalTrace.shiftWeight H
          (AdjointHighestWeight.rootWeight a)
          (weightOfLabel (ambientLabel d)) (k + 1)) =
      lookup multiplicities
        (reducePacked 100
          (shiftLabel (ambientLabel d) a (k + 1))) := by
  rw [shiftWeight_weightOfLabel, reducePacked_eq_reduce]
  apply multiplicity_eq_lookup multiplicities (fun _ ↦ rfl) 100
  intro i
  exact shifted_reduce_dominant d a ha k hk i

theorem shifted_eight_multiplicity_zero (d : Fin 10)
    (a : E8RootSystem.Index)
    (ha : a ∈ HighestWeightData.positiveRoots) :
    E8FreudenthalFormula.multiplicity (M := M)
        (FreudenthalTrace.shiftWeight H
          (AdjointHighestWeight.rootWeight a)
          (weightOfLabel (ambientLabel d)) 8) = 0 := by
  rw [shiftWeight_weightOfLabel]
  apply multiplicity_eq_zero_of_reduce_not_ambient 100
  · intro i
    simpa using shifted_reduce_dominant d a ha 7 (by decide) i
  · exact shifted_eight_reduce_not_ambient d a ha

theorem shifted_eight_space_eq_bot (d : Fin 10)
    (a : E8RootSystem.Index)
    (ha : a ∈ HighestWeightData.positiveRoots) :
    genWeightSpace M
        (FreudenthalTrace.shiftWeight H
          (AdjointHighestWeight.rootWeight a)
          (weightOfLabel (ambientLabel d)) 8) = ⊥ := by
  have hzero := shifted_eight_multiplicity_zero d a ha
  by_contra hne
  letI : Nontrivial (genWeightSpace M
      (FreudenthalTrace.shiftWeight H
        (AdjointHighestWeight.rootWeight a)
        (weightOfLabel (ambientLabel d)) 8)) :=
    (LieSubmodule.nontrivial_iff_ne_bot (R := ℂ) (L := H) (M := M)).mpr hne
  have hpos : 0 < Module.finrank ℂ (genWeightSpace M
      (FreudenthalTrace.shiftWeight H
        (AdjointHighestWeight.rootWeight a)
        (weightOfLabel (ambientLabel d)) 8)) := Module.finrank_pos
  exact (Nat.ne_of_gt hpos) hzero

end

end Submission.E8TargetCharacter
