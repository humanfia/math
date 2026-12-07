import Submission.TensorCharacterUniqueness
import Submission.HighestWeightClassification

namespace Submission.TensorSimpleLabel

open LieModule Module
open Submission.E8Complex Submission.E8HighestWeight
open Submission.TensorHighestWeights
open scoped TensorProduct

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

abbrev T := M ⊗[ℂ] M

local instance targetTensorNormed : NormedAddCommGroup T :=
  TensorProduct.instNormedAddCommGroup

local instance targetTensorInnerProduct : InnerProductSpace ℂ T :=
  TensorProduct.instInnerProductSpace

structure Datum (S : LieSubmodule ℂ L T) where
  weight : Module.Dual ℂ H
  vector : S
  vector_ne : vector ≠ 0
  weight_eq : ∀ x : H,
    ⁅(x : L), vector⁆ = weight x • vector
  raising : ∀ i, ⁅E8HighestWeight.e8Basis.e i, vector⁆ = 0
  label : Fin 40
  weight_label : weight = candidateWeight label

theorem exists_datum (S : LieSubmodule ℂ L T)
    (irreducible : LieModule.IsIrreducible ℂ L S) :
    Nonempty (Datum S) := by
  letI : Nontrivial S :=
    LieModule.nontrivial_of_isIrreducible ℂ L S
  obtain ⟨χ, v, hv, hvWeight, hvRaise, hdom⟩ :=
    HighestWeight.exists_dominant_highest_weight_vector
      (M := S) E8HighestWeight.e8Basis
        E8HighestWeight.heightCoeff
        E8HighestWeight.heightCoeff_cartan
  let l : TensorDominant.Label := fun i =>
    Classical.choose (hdom (E8Complex.simpleEquiv i))
  have hl (i : Fin 8) :
      (χ : Module.Dual ℂ H)
          (E8HighestWeight.e8Basis.h'
            (E8Complex.simpleEquiv i)) =
        l i :=
    Classical.choose_spec (hdom (E8Complex.simpleEquiv i))
  have hvAmbient : (v : T) ≠ 0 := by
    intro hzero
    apply hv
    exact Subtype.ext hzero
  have hvWeightAmbient :
      ∀ x : H, ⁅(x : L), (v : T)⁆ =
        (χ : Module.Dual ℂ H) x • (v : T) := by
    intro x
    exact congrArg Subtype.val (hvWeight x)
  have hvRaiseAmbient :
      ∀ i, ⁅E8HighestWeight.e8Basis.e i, (v : T)⁆ = 0 := by
    intro i
    exact congrArg Subtype.val (hvRaise i)
  obtain ⟨label, hlabel⟩ :=
    TensorHighestWeights.exists_candidate_of_highest
      hvAmbient hvWeightAmbient hvRaiseAmbient l hl
  exact ⟨{
    weight := χ
    vector := v
    vector_ne := hv
    weight_eq := hvWeight
    raising := hvRaise
    label := label
    weight_label := hlabel
  }⟩

def datum (S : LieSubmodule ℂ L T)
    (irreducible : LieModule.IsIrreducible ℂ L S) : Datum S :=
  Classical.choice (exists_datum S irreducible)

noncomputable def submoduleNormedAddCommGroup
    (S : LieSubmodule ℂ L T) : NormedAddCommGroup S :=
  NormedAddCommGroup.induced S T S.incl.toLinearMap
    (fun _ _ h => Subtype.ext h)

noncomputable def submoduleInnerProductSpace
    (S : LieSubmodule ℂ L T) :
    @InnerProductSpace ℂ S _
      (submoduleNormedAddCommGroup S).toSeminormedAddCommGroup :=
  InnerProductSpace.induced S.incl.toLinearMap

theorem submoduleUnitary (S : LieSubmodule ℂ L T) :
    @Probe.E8Unitary S (submoduleNormedAddCommGroup S)
      (submoduleInnerProductSpace S) _ _ := by
  constructor
  intro i x y
  exact UnitaryTarget.targetTensorUnitary.adjoint i (x : T) (y : T)

theorem character_recurrence (S : LieSubmodule ℂ L T)
    (irreducible : LieModule.IsIrreducible ℂ L S)
    (d : Fin 40) :
    let q := datum S irreducible
    ((TensorRecurrenceData.casimir q.label : Int) -
        TensorRecurrenceData.casimir d) *
      E8FreudenthalFormula.multiplicity (M := S)
        (candidateWeight d) =
      ∑ j : Fin 40,
        (E8FreudenthalFormula.multiplicity (M := S)
          (candidateWeight j) : Int) *
            TensorCoefficientCertificate.coefficient d j := by
  let q := datum S irreducible
  letI : NormedAddCommGroup S := submoduleNormedAddCommGroup S
  letI : InnerProductSpace ℂ S := submoduleInnerProductSpace S
  have hweight :
      ∀ x : H, ⁅(x : L), q.vector⁆ =
        candidateWeight q.label x • q.vector := by
    intro x
    rw [q.weight_eq, q.weight_label]
  exact SimpleCandidateRecurrence.recurrence
    (submoduleUnitary S) irreducible q.label q.vector_ne
      hweight q.raising d

theorem character_highest_boundary
    (S : LieSubmodule ℂ L T)
    (irreducible : LieModule.IsIrreducible ℂ L S) :
    let q := datum S irreducible
    E8FreudenthalFormula.multiplicity (M := S)
        (candidateWeight q.label) = 1 ∧
      ∀ d : Fin 40, d ≠ q.label →
        TensorRecurrenceData.casimir q.label ≤
          TensorRecurrenceData.casimir d →
        E8FreudenthalFormula.multiplicity (M := S)
          (candidateWeight d) = 0 := by
  let q := datum S irreducible
  have hweight :
      ∀ x : H, ⁅(x : L), q.vector⁆ =
        candidateWeight q.label x • q.vector := by
    intro x
    rw [q.weight_eq, q.weight_label]
  constructor
  · exact SimpleCandidateRecurrence.highest_multiplicity
      irreducible q.label q.vector_ne hweight q.raising
  · intro d hne hcas
    exact SimpleCandidateSupport.multiplicity_eq_zero_of_casimir_le
      irreducible q.label q.vector_ne hweight q.raising d hne hcas

end

end Submission.TensorSimpleLabel
