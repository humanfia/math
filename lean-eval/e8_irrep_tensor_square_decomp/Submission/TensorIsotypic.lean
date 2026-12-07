import Submission.LieIsotypicCertificate
import Submission.TensorCharacterCertificate
import Submission.TensorCharacterCounts
import Submission.TensorMultiplicityCertificate
import Submission.TensorSemisimpleDecomposition

namespace Submission.TensorIsotypic

open LieModule Module
open Submission.E8HighestWeight Submission.EnvelopingModule
open Submission.TensorCharacterCertificate
open Submission.TensorCharacterConvolution
open Submission.TensorHighestWeights Submission.TensorRecurrenceData
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 200000

abbrev L := E8HighestWeight.E8Lie
abbrev H := E8HighestWeight.e8Basis.cartan
abbrev M := E8TargetWeights.M
abbrev T := M ⊗[ℂ] M
abbrev U := UniversalEnvelopingAlgebra ℂ L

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

local instance targetTensorNormed : NormedAddCommGroup T :=
  TensorProduct.instNormedAddCommGroup

local instance targetTensorInnerProduct : InnerProductSpace ℂ T :=
  TensorProduct.instInnerProductSpace

abbrev DecompositionIndex := TensorSemisimpleDecomposition.Index

noncomputable def decompositionLabel (i : DecompositionIndex) : Fin 40 :=
  (TensorSimpleLabel.datum
    (TensorSemisimpleDecomposition.lieSummand i)
    (TensorSemisimpleDecomposition.lieSummand_irreducible i)).label

theorem summand_character (i : DecompositionIndex) (d : Fin 40) :
    (E8FreudenthalFormula.multiplicity
      (M := TensorSemisimpleDecomposition.lieSummand i)
      (candidateWeight d) : Int) =
      characterValue (decompositionLabel i) d := by
  have h := congrFun
    (simple_character_eq
      (TensorSemisimpleDecomposition.lieSummand i)
      (TensorSemisimpleDecomposition.lieSummand_irreducible i)) d
  exact h

def decompositionCount (h : Fin 40) : Nat :=
  TensorCharacterCounts.count decompositionLabel h

theorem target_character_decomposition (d : Fin 40) :
    (TensorMultiplicityCertificate.expected[d.val]! : Int) =
      ∑ h : Fin 40,
        (decompositionCount h : Int) * characterValue h d := by
  have hNat :
      TensorMultiplicityCertificate.expected[d.val]! =
        ∑ i : DecompositionIndex,
          E8FreudenthalFormula.multiplicity
            (M := TensorSemisimpleDecomposition.lieSummand i)
            (candidateWeight d) := by
    calc
      TensorMultiplicityCertificate.expected[d.val]! =
          tensorMultiplicity (label d) :=
        (TensorMultiplicityCertificate.tensorMultiplicity_candidate d).symm
      _ = Module.finrank ℂ
          (genWeightSpace T (candidateWeight d)) :=
        (candidate_multiplicity d).symm
      _ = ∑ i : DecompositionIndex,
          Module.finrank ℂ
            (genWeightSpace
              (TensorSemisimpleDecomposition.lieSummand i)
              (candidateWeight d)) :=
        TensorSemisimpleDecomposition.finrank_genWeightSpace_eq_sum
          (candidateWeight d)
      _ = _ := rfl
  calc
    (TensorMultiplicityCertificate.expected[d.val]! : Int) =
        ∑ i : DecompositionIndex,
          (E8FreudenthalFormula.multiplicity
            (M := TensorSemisimpleDecomposition.lieSummand i)
            (candidateWeight d) : Int) := by
      exact_mod_cast hNat
    _ = ∑ i : DecompositionIndex,
        characterValue (decompositionLabel i) d := by
      apply Finset.sum_congr rfl
      intro i _
      exact summand_character i d
    _ = ∑ h : Fin 40,
        (decompositionCount h : Int) * characterValue h d := by
      exact TensorCharacterCounts.sum_by_label
        decompositionLabel (fun h => characterValue h d)

theorem expected_character_decomposition (d : Fin 40) :
    (TensorMultiplicityCertificate.expected[d.val]! : Int) =
      ∑ h : Fin 40,
        (expectedHighestMultiplicity h : Int) * characterValue h d := by
  have hlookup := congrArg
    (fun a : Array Int => a[d.val]!)
    TensorMultiplicityCertificate.expected_eq_recurrenceData
  have hcast :
      (TensorMultiplicityCertificate.expected[d.val]! : Int) =
        expectedTensorMultiplicities[d.val]! := by
    simpa using hlookup
  rw [hcast]
  exact TensorCharacterCertificate.reconstruction d

theorem decompositionCount_eq_expected :
    (fun h => (decompositionCount h : Int)) =
      fun h => (expectedHighestMultiplicity h : Int) := by
  apply TensorCharacterCounts.coefficient_vector_unique
    characterValue
    (fun d => (TensorMultiplicityCertificate.expected[d.val]! : Int))
  · intro h
    exact (TensorCharacterCertificate.boundary_table h).1
  · intro h d hne hle
    exact (TensorCharacterCertificate.boundary_table h).2 d hne hle
  · exact target_character_decomposition
  · exact expected_character_decomposition

theorem expectedHighestMultiplicity_eq_datum (h : Fin 40) :
    expectedHighestMultiplicity h =
      (TensorSquareData.datum h).multiplicity := by
  fin_cases h <;> rfl

theorem decompositionCount_positive (h : Fin 40) :
    0 < decompositionCount h := by
  have hcount := congrFun decompositionCount_eq_expected h
  have hcountNat :
      decompositionCount h = expectedHighestMultiplicity h := by
    exact_mod_cast hcount
  rw [hcountNat, expectedHighestMultiplicity_eq_datum]
  exact TensorSquareData.datum_multiplicity_positive h

theorem exists_decomposition_index (h : Fin 40) :
    ∃ i : DecompositionIndex, decompositionLabel i = h := by
  have hcard :
      0 < (Finset.univ.filter fun i : DecompositionIndex =>
        decompositionLabel i = h).card := by
    exact decompositionCount_positive h
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

abbrev SimpleIndex :=
  {S : Submodule U T // IsSimpleModule U S}

noncomputable def family (j : SimpleIndex) : LieSubmodule ℂ L T :=
  EnvelopingModule.toLieSubmodule j.1

theorem family_irreducible (j : SimpleIndex) :
    LieModule.IsIrreducible ℂ L (family j) := by
  letI : IsSimpleModule U j.1 := j.2
  letI : Nontrivial j.1 := IsSimpleModule.nontrivial U j.1
  exact EnvelopingModule.isSimpleModule_iff_isIrreducible.mp inferInstance

theorem family_span :
    sSup (Set.range family) = ⊤ := by
  letI : IsSemisimpleModule U T :=
    UnitaryTarget.targetTensor_isSemisimple
  let e :=
    EnvelopingModule.submoduleOrderIso (R := ℂ) (L := L) (M := T)
  rw [sSup_range]
  calc
    (⨆ j : SimpleIndex, family j) =
        e (⨆ j : SimpleIndex, (j.1 : Submodule U T)) :=
      (e.map_iSup (fun j : SimpleIndex => (j.1 : Submodule U T))).symm
    _ = e (sSup {S : Submodule U T | IsSimpleModule U S}) := by
      rw [sSup_eq_iSup']
    _ = e ⊤ := by
      rw [IsSemisimpleModule.sSup_simples_eq_top U T]
    _ = ⊤ := e.map_top

noncomputable def familyLabel (j : SimpleIndex) : Fin 40 :=
  (TensorSimpleLabel.datum (family j) (family_irreducible j)).label

noncomputable def decompositionSimpleIndex
    (i : DecompositionIndex) : SimpleIndex :=
  ⟨TensorSemisimpleDecomposition.decomposition.summand i,
    TensorSemisimpleDecomposition.decomposition.simple i⟩

theorem familyLabel_decompositionSimpleIndex (i : DecompositionIndex) :
    familyLabel (decompositionSimpleIndex i) = decompositionLabel i := by
  rfl

noncomputable def representative (h : Fin 40) : SimpleIndex :=
  decompositionSimpleIndex
    (Classical.choose (exists_decomposition_index h))

theorem familyLabel_representative (h : Fin 40) :
    familyLabel (representative h) = h := by
  rw [representative, familyLabel_decompositionSimpleIndex]
  exact Classical.choose_spec (exists_decomposition_index h)

theorem multiplicity_ne_zero_of_equiv (j k : SimpleIndex)
    (e : family j ≃ₗ⁅ℂ,L⁆ family k) :
    E8FreudenthalFormula.multiplicity (M := family k)
      (candidateWeight (familyLabel j)) ≠ 0 := by
  let q := TensorSimpleLabel.datum (family j) (family_irreducible j)
  let w : family k := e q.vector
  have hw : w ≠ 0 := by
    exact e.injective.ne q.vector_ne
  have hwWeight :
      ∀ x : H, ⁅(x : L), w⁆ =
        candidateWeight (familyLabel j) x • w := by
    intro x
    rw [← e.map_lie, q.weight_eq, q.weight_label, map_smul]
  have hwMem :
      w ∈ genWeightSpace (family k)
        (candidateWeight (familyLabel j)) :=
    HighestWeightCyclic.mem_genWeightSpace_of_weight
      E8HighestWeight.e8Basis w
        (candidateWeight (familyLabel j)) hwWeight
  intro hzero
  rw [E8FreudenthalFormula.multiplicity] at hzero
  have wz :
      (⟨w, hwMem⟩ :
        genWeightSpace (family k)
          (candidateWeight (familyLabel j))) = 0 :=
    Module.finrank_zero_iff_forall_zero.mp hzero _
  exact hw (congrArg Subtype.val wz)

theorem family_classify (j k : SimpleIndex) :
    Nonempty (family j ≃ₗ⁅ℂ,L⁆ family k) ↔
      familyLabel j = familyLabel k := by
  constructor
  · rintro ⟨e⟩
    let qj :=
      TensorSimpleLabel.datum (family j) (family_irreducible j)
    let qk :=
      TensorSimpleLabel.datum (family k) (family_irreducible k)
    have hweightJ :
        ∀ x : H, ⁅(x : L), qj.vector⁆ =
          candidateWeight (familyLabel j) x • qj.vector := by
      intro x
      rw [qj.weight_eq, qj.weight_label]
    have hweightK :
        ∀ x : H, ⁅(x : L), qk.vector⁆ =
          candidateWeight (familyLabel k) x • qk.vector := by
      intro x
      rw [qk.weight_eq, qk.weight_label]
    have hjk (r : Fin 8) :
        TensorDominant.inverseCoordinate
            (TensorDominant.label (familyLabel j)) r ≤
          TensorDominant.inverseCoordinate
            (TensorDominant.label (familyLabel k)) r :=
      SimpleCandidateSupport.inverseCoordinate_le_of_candidate_multiplicity_ne_zero
        (family_irreducible k) (familyLabel k) qk.vector_ne
          hweightK qk.raising (familyLabel j)
          (multiplicity_ne_zero_of_equiv j k e) r
    have hkj (r : Fin 8) :
        TensorDominant.inverseCoordinate
            (TensorDominant.label (familyLabel k)) r ≤
          TensorDominant.inverseCoordinate
            (TensorDominant.label (familyLabel j)) r :=
      SimpleCandidateSupport.inverseCoordinate_le_of_candidate_multiplicity_ne_zero
        (family_irreducible j) (familyLabel j) qj.vector_ne
          hweightJ qj.raising (familyLabel k)
          (multiplicity_ne_zero_of_equiv k j e.symm) r
    exact TensorDominant.label_eq_of_inverseCoordinate_le
      (familyLabel j) (familyLabel k) hjk hkj
  · intro hlabel
    let qj :=
      TensorSimpleLabel.datum (family j) (family_irreducible j)
    let qk :=
      TensorSimpleLabel.datum (family k) (family_irreducible k)
    apply HighestWeightClassification.nonempty_equiv_of_highest
      E8HighestWeight.e8Basis (family_irreducible j)
        (family_irreducible k)
        (candidateWeight (familyLabel j))
        qj.vector qk.vector qj.vector_ne qk.vector_ne
    · intro x
      rw [qj.weight_eq, qj.weight_label]
    · intro x
      rw [qk.weight_eq, qk.weight_label, hlabel]
    · exact qj.raising
    · exact qk.raising

theorem isotypic_ncard :
    (LeanEval.RepresentationTheory.isotypicComponents U T).ncard = 40 := by
  exact LieIsotypicCertificate.ncard_eq_fin
    40 family family_irreducible family_span familyLabel representative
      familyLabel_representative family_classify

end

end Submission.TensorIsotypic
