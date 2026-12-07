import Submission.E8AmbientWeights
import Submission.E8FreudenthalFormula
import Submission.E8TargetCasimir
import Submission.E8UnitaryWeights

namespace Submission.E8TargetWeights

open LieModule
open Submission.E8Complex Submission.E8HighestWeight
open Submission.E8WeightCombinatorics Submission.E8AmbientWeights
open Submission.AmbientTriple

noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance 100] LieRing.ofAssociativeRing

abbrev L := E8HighestWeight.E8Lie
abbrev H := E8HighestWeight.e8Basis.cartan
abbrev M := UnitaryTarget.targetComplement

local instance targetAmbientAddCommGroup :
    AddCommGroup AdjointHighestWeight.TargetAmbient :=
  E8TargetCasimir.targetAmbientAddCommGroup

local instance targetAmbientModule :
    Module ℂ AdjointHighestWeight.TargetAmbient :=
  E8TargetCasimir.targetAmbientModule

local instance (priority := 20000) targetAmbientLieRingModule :
    LieRingModule L AdjointHighestWeight.TargetAmbient :=
  E8TargetCasimir.targetAmbientLieRingModule

local instance (priority := 20000) targetAmbientLieModule :
    LieModule ℂ L AdjointHighestWeight.TargetAmbient :=
  E8TargetCasimir.targetAmbientLieModule

local instance targetCyclicAddCommGroup :
    AddCommGroup UnitaryTarget.TargetCyclic :=
  E8TargetCasimir.targetCyclicAddCommGroup

local instance targetCyclicModule : Module ℂ UnitaryTarget.TargetCyclic :=
  E8TargetCasimir.targetCyclicModule

local instance targetComplementAddCommGroup : AddCommGroup M :=
  E8TargetCasimir.targetComplementAddCommGroup

local instance targetComplementModule : Module ℂ M :=
  E8TargetCasimir.targetComplementModule

local instance targetComplementFinite : FiniteDimensional ℂ M :=
  E8TargetCasimir.targetComplementFinite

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

theorem target_eigenvector_has_triple
    (χ : Module.Dual ℂ H) {m : M} (hm : m ≠ 0)
    (hmχ : m ∈ genWeightSpace M χ) :
    ∃ p q r : E8AmbientWeights.AdjointIndex, ∀ i : Fin 8,
      dynkinValue χ i =
        (tripleLabel (indexWeight p) (indexWeight q) (indexWeight r) i : ℂ) := by
  let mAmbient : AdjointHighestWeight.TargetAmbient :=
    ((m : UnitaryTarget.TargetCyclic) :
      AdjointHighestWeight.TargetAmbient)
  have hmAmbient : mAmbient ≠ 0 := by
    intro hzero
    apply hm
    apply Subtype.ext
    apply Subtype.ext
    exact hzero
  have hEigen (i : Fin 8) :
      ⁅(E8HighestWeight.e8Basis.h' (E8Complex.simpleEquiv i) : L),
          mAmbient⁆ = dynkinValue χ i • mAmbient := by
    have hi := E8UnitaryWeights.simpleCartan_lie_eq_smul_of_mem_genWeightSpace
      (M := M) UnitaryTarget.targetComplementUnitary χ hmχ
        (E8Complex.simpleEquiv i)
    have hi' := congrArg
      (fun z : M => ((z : UnitaryTarget.TargetCyclic) :
        AdjointHighestWeight.TargetAmbient)) hi
    change LieModule.toEnd ℂ E8AmbientWeights.MatrixLie
        AdjointHighestWeight.TargetAmbient
          (((E8HighestWeight.e8Basis.h'
            (E8Complex.simpleEquiv i) : H) : L) :
              E8AmbientWeights.MatrixLie) mAmbient =
      dynkinValue χ i • mAmbient
    calc
      LieModule.toEnd ℂ E8AmbientWeights.MatrixLie
          AdjointHighestWeight.TargetAmbient
            (((E8HighestWeight.e8Basis.h'
              (E8Complex.simpleEquiv i) : H) : L) :
                E8AmbientWeights.MatrixLie) mAmbient =
          LieModule.toEnd ℂ L AdjointHighestWeight.TargetAmbient
            ((E8HighestWeight.e8Basis.h'
              (E8Complex.simpleEquiv i) : H) : L) mAmbient :=
        (lieSubalgebra_action_eq_matrix_action
          ((E8HighestWeight.e8Basis.h'
            (E8Complex.simpleEquiv i) : H) : L) mAmbient).symm
      _ = dynkinValue χ i • mAmbient := by
        simpa [mAmbient, dynkinValue] using hi'
  exact exists_triple_of_eigenvector mAmbient hmAmbient χ hEigen

theorem dominant_label_mem_of_eigenvector
    (χ : Module.Dual ℂ H) {m : M} (hm : m ≠ 0)
    (hmχ : m ∈ genWeightSpace M χ)
    (l : AmbientDominant.Label)
    (hl : ∀ i : Fin 8, dynkinValue χ i = (l i : ℂ)) :
    l ∈ AmbientDominant.dominantLabels := by
  obtain ⟨p, q, r, hpqr⟩ := target_eigenvector_has_triple χ hm hmχ
  have hlabel (i : Fin 8) :
      tripleLabel (indexWeight p) (indexWeight q) (indexWeight r) i =
        (l i : ℤ) := by
    exact_mod_cast (hpqr i).symm.trans (hl i)
  have hnonneg (i : Fin 8) :
      0 ≤ tripleLabel (indexWeight p) (indexWeight q) (indexWeight r) i := by
    rw [hlabel]
    exact Int.natCast_nonneg (l i)
  have hnat : dominantNatLabel (indexWeight p) (indexWeight q)
      (indexWeight r) = l := by
    funext i
    simp [dominantNatLabel, hlabel]
  rw [← hnat]
  exact dominant_triple_mem (indexWeight p) (indexWeight q)
    (indexWeight r) hnonneg

theorem dominant_label_mem_of_multiplicity_ne_zero
    (χ : Module.Dual ℂ H) (l : AmbientDominant.Label)
    (hmult : E8FreudenthalFormula.multiplicity (M := M) χ ≠ 0)
    (hl : ∀ i : Fin 8, dynkinValue χ i = (l i : ℂ)) :
    l ∈ AmbientDominant.dominantLabels := by
  have hspace : genWeightSpace M χ ≠ ⊥ := by
    intro hbot
    apply hmult
    rw [E8FreudenthalFormula.multiplicity, hbot]
    exact Module.finrank_zero_iff.mpr inferInstance
  letI : Nontrivial (genWeightSpace M χ) :=
    (LieSubmodule.nontrivial_iff_ne_bot
      (N := genWeightSpace M χ) ℂ H M).mpr hspace
  obtain ⟨m, hm⟩ := exists_ne (0 : genWeightSpace M χ)
  have hmval : (m : M) ≠ 0 := by
    intro hzero
    apply hm
    exact Subtype.ext hzero
  exact dominant_label_mem_of_eigenvector χ hmval m.property l hl

end

end Submission.E8TargetWeights
