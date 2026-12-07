import Submission.E8OrbitSemantics
import Submission.TensorHighestWeights
import Submission.TensorWeightBasis

namespace Submission.TensorCharacterConvolution

open LieModule Module
open Submission.E8Complex Submission.E8HighestWeight
open Submission.E8OrbitData Submission.E8OrbitSemantics
open Submission.E8WeightLabels Submission.E8WeylReduce
open Submission.TensorHighestWeights Submission.TensorRecurrenceData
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

local instance dualDecidableEq : DecidableEq (Module.Dual ℂ H) :=
  Classical.decEq _

def add (p q : PackedLabel) : PackedLabel :=
  ⟨p.c0 + q.c0, p.c1 + q.c1, p.c2 + q.c2, p.c3 + q.c3,
    p.c4 + q.c4, p.c5 + q.c5, p.c6 + q.c6, p.c7 + q.c7⟩

def sub (p q : PackedLabel) : PackedLabel :=
  ⟨p.c0 - q.c0, p.c1 - q.c1, p.c2 - q.c2, p.c3 - q.c3,
    p.c4 - q.c4, p.c5 - q.c5, p.c6 - q.c6, p.c7 - q.c7⟩

theorem add_eq_iff_eq_sub (p q r : PackedLabel) :
    add q r = p ↔ r = sub p q := by
  rcases p with ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩
  rcases q with ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩
  rcases r with ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
  simp only [add, sub, PackedLabel.mk.injEq]
  omega

theorem weightOfLabel_add (p q : PackedLabel) :
    weightOfLabel p.get + weightOfLabel q.get =
      weightOfLabel (add p q).get := by
  apply E8WeightCombinatorics.weight_ext
  intro i
  change E8WeightCombinatorics.dynkinValue (weightOfLabel p.get) i +
      E8WeightCombinatorics.dynkinValue (weightOfLabel q.get) i =
    E8WeightCombinatorics.dynkinValue
      (weightOfLabel (add p q).get) i
  simp only [dynkinValue_weightOfLabel]
  fin_cases i <;> simp [add, PackedLabel.get]

def lookupMultiplicity (p : PackedLabel) : Nat :=
  let i := orbitMap.getD (packedKey p) orbitNodes.size
  if _ : i < orbitNodes.size then
    if orbitNodes[i]!.label = p then
      nodeMultiplicity orbitNodes[i]!
    else 0
  else 0

theorem orbitNode_runtime_eq_safe (i : OrbitIndex) :
    orbitNodes[(i : Nat)]! = orbitNodes[i] := by
  simp [i.isLt]

theorem orbitMap_lookup_safe (i : OrbitIndex) :
    orbitMap.getD (packedKey orbitNodes[i].label) orbitNodes.size =
      (i : Nat) := by
  simpa only [orbitNode_runtime_eq_safe] using
    (E8OrbitSemantics.validIndex_facts (i : Nat) i.isLt).1

private theorem lookupMultiplicity_eq_sum_safe (p : PackedLabel) :
    lookupMultiplicity p =
      ∑ i : OrbitIndex,
        if orbitNodes[i].label = p then
          nodeMultiplicity orbitNodes[i]
        else 0 := by
  classical
  let k := orbitMap.getD (packedKey p) orbitNodes.size
  change (if _ : k < orbitNodes.size then
      if orbitNodes[k]!.label = p then
        nodeMultiplicity orbitNodes[k]!
      else 0
    else 0) =
      ∑ i : OrbitIndex,
        if orbitNodes[i].label = p then
          nodeMultiplicity orbitNodes[i]
        else 0
  by_cases hk : k < orbitNodes.size
  · let k' : OrbitIndex := ⟨k, hk⟩
    by_cases hp : orbitNodes[k]!.label = p
    · have hp' : orbitNodes[k'].label = p := by
        simpa [k', hk] using hp
      have hunique (i : OrbitIndex)
          (hi : orbitNodes[i].label = p) : i = k' := by
        apply Fin.ext
        have hvalid := orbitMap_lookup_safe i
        rw [hi] at hvalid
        simpa [k] using hvalid.symm
      rw [dif_pos hk, if_pos hp]
      rw [Finset.sum_eq_single k']
      · rw [if_pos hp']
        simp [k', hk]
      · intro i _ hik
        have hne : orbitNodes[i].label ≠ p := by
          intro hi
          exact hik (hunique i hi)
        simp only [if_neg hne]
      · simp
    · have hall (i : OrbitIndex) :
          orbitNodes[i].label ≠ p := by
        intro hi
        have hvalid := orbitMap_lookup_safe i
        rw [hi] at hvalid
        have hik : (i : Nat) = k := by
          simpa [k] using hvalid.symm
        have hik' : i = k' := by
          apply Fin.ext
          exact hik
        apply hp
        subst i
        simpa [k', hk] using hi
      rw [dif_pos hk, if_neg hp]
      symm
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (hall i)
  · have hall (i : OrbitIndex) :
        orbitNodes[i].label ≠ p := by
      intro hi
      have hvalid := orbitMap_lookup_safe i
      rw [hi] at hvalid
      apply hk
      have hik : k = (i : Nat) := by
        simpa [k] using hvalid
      exact hik ▸ i.isLt
    rw [dif_neg hk]
    symm
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (hall i)

theorem lookupMultiplicity_eq_sum (p : PackedLabel) :
    lookupMultiplicity p =
      ∑ i : OrbitIndex,
        if orbitNodes[(i : Nat)]!.label = p then
          nodeMultiplicity orbitNodes[(i : Nat)]!
        else 0 := by
  simpa only [orbitNode_runtime_eq_safe] using
    lookupMultiplicity_eq_sum_safe p

def tensorMultiplicity (p : PackedLabel) : Nat :=
  ∑ i : OrbitIndex,
    nodeMultiplicity orbitNodes[(i : Nat)]! *
      lookupMultiplicity (sub p orbitNodes[(i : Nat)]!.label)

abbrev OrbitBasisIndex :=
  Σ i : OrbitIndex,
    Module.Free.ChooseBasisIndex ℂ
      (genWeightSpace M (orbitWeight i : Module.Dual ℂ H))

noncomputable local instance orbitWeightBasisFintype
    (i : OrbitIndex) :
    Fintype
      (Module.Free.ChooseBasisIndex ℂ
        (genWeightSpace M
          (orbitWeight i : Module.Dual ℂ H))) :=
  Module.Free.ChooseBasisIndex.fintype ℂ _

noncomputable def orbitBasisIndexEquiv :
    OrbitBasisIndex ≃ TensorWeightBasis.WeightIndex (M := M) :=
  Equiv.sigmaCongr orbitWeightEquiv fun _ => Equiv.refl _

noncomputable local instance orbitBasisIndexFintype :
    Fintype OrbitBasisIndex :=
  inferInstance

noncomputable local instance targetWeightIndexFintype :
    Fintype (TensorWeightBasis.WeightIndex (M := M)) :=
  Fintype.ofEquiv OrbitBasisIndex orbitBasisIndexEquiv

def orbitIndexWeight (a : OrbitBasisIndex × OrbitBasisIndex) :
    Module.Dual ℂ H :=
  (orbitWeight a.1.1 : Module.Dual ℂ H) +
    (orbitWeight a.2.1 : Module.Dual ℂ H)

noncomputable def tensorIndexFiberEquiv (ν : Module.Dual ℂ H) :
    {a : OrbitBasisIndex × OrbitBasisIndex //
      orbitIndexWeight a = ν} ≃
    {a : TensorWeightBasis.TensorIndex (M := M) //
      TensorWeightBasis.indexWeight (M := M) a = ν} := by
  let e := orbitBasisIndexEquiv.prodCongr orbitBasisIndexEquiv
  exact Equiv.subtypeEquiv e fun _ => Iff.rfl

/-
noncomputable def orbitFiberBlockEquiv (ν : Module.Dual ℂ H) :
    {a : OrbitBasisIndex × OrbitBasisIndex //
      orbitIndexWeight a = ν} ≃
      Σ i : OrbitIndex, Σ j : OrbitIndex,
        {_a :
          Module.Free.ChooseBasisIndex ℂ
              (genWeightSpace M
                (orbitWeight i : Module.Dual ℂ H)) ×
            Module.Free.ChooseBasisIndex ℂ
              (genWeightSpace M
                (orbitWeight j : Module.Dual ℂ H)) //
          (orbitWeight i : Module.Dual ℂ H) +
            (orbitWeight j : Module.Dual ℂ H) = ν} where
  toFun a :=
    ⟨a.1.1.1, a.1.2.1,
      ⟨(a.1.1.2, a.1.2.2), a.2⟩⟩
  invFun a :=
    ⟨(⟨a.1, a.2.2.1.1⟩, ⟨a.2.1, a.2.2.1.2⟩), a.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_orbit_index_fiber (ν : Module.Dual ℂ H) :
    Fintype.card
        {a : OrbitBasisIndex × OrbitBasisIndex //
          orbitIndexWeight a = ν} =
      ∑ i : OrbitIndex, ∑ j : OrbitIndex,
        if (orbitWeight i : Module.Dual ℂ H) +
            (orbitWeight j : Module.Dual ℂ H) = ν then
          nodeMultiplicity orbitNodes[(i : Nat)]! *
            nodeMultiplicity orbitNodes[(j : Nat)]!
        else 0 := by
  classical
  rw [Fintype.card_congr (orbitFiberBlockEquiv ν),
    Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h :
      (orbitWeight i : Module.Dual ℂ H) +
        (orbitWeight j : Module.Dual ℂ H) = ν
  · simp only [h, ↓reduceIte]
    rw [show
        Fintype.card
            {a :
              Module.Free.ChooseBasisIndex ℂ
                  (genWeightSpace M
                    (orbitWeight i : Module.Dual ℂ H)) ×
                Module.Free.ChooseBasisIndex ℂ
                  (genWeightSpace M
                    (orbitWeight j : Module.Dual ℂ H)) //
              (orbitWeight i : Module.Dual ℂ H) +
                (orbitWeight j : Module.Dual ℂ H) = ν} =
          Fintype.card
              (Module.Free.ChooseBasisIndex ℂ
                (genWeightSpace M
                  (orbitWeight i : Module.Dual ℂ H))) *
            Fintype.card
              (Module.Free.ChooseBasisIndex ℂ
                (genWeightSpace M
                  (orbitWeight j : Module.Dual ℂ H))) by
        simp [h]]
    rw [← Module.finrank_eq_card_chooseBasisIndex,
      ← Module.finrank_eq_card_chooseBasisIndex]
    exact congrArg₂ (· * ·)
      E8OrbitSemantics.orbitNodeMultiplicity_runtime
      E8OrbitSemantics.orbitNodeMultiplicity_runtime
  · simp [h]

theorem finrank_tensor_genWeightSpace_eq_double_sum
    (ν : Module.Dual ℂ H) :
    Module.finrank ℂ (genWeightSpace T ν) =
      ∑ i : OrbitIndex, ∑ j : OrbitIndex,
        if (orbitWeight i : Module.Dual ℂ H) +
            (orbitWeight j : Module.Dual ℂ H) = ν then
          nodeMultiplicity orbitNodes[(i : Nat)]! *
            nodeMultiplicity orbitNodes[(j : Nat)]!
        else 0 := by
  rw [TensorWeightBasis.finrank_tensor_genWeightSpace_eq_card
    UnitaryTarget.targetComplementUnitary]
  rw [← Fintype.card_congr (tensorIndexFiberEquiv ν)]
  exact card_orbit_index_fiber ν

theorem orbit_weight_sum_eq_iff (i j : OrbitIndex)
    (p : PackedLabel) :
    (orbitWeight i : Module.Dual ℂ H) +
          (orbitWeight j : Module.Dual ℂ H) =
        weightOfLabel p.get ↔
      add orbitNodes[(i : Nat)]!.label
        orbitNodes[(j : Nat)]!.label = p := by
  rw [show (orbitWeight i : Module.Dual ℂ H) =
      weightOfLabel orbitNodes[(i : Nat)]!.label.get by rfl,
    show (orbitWeight j : Module.Dual ℂ H) =
      weightOfLabel orbitNodes[(j : Nat)]!.label.get by rfl,
    weightOfLabel_add]
  constructor
  · intro h
    have hget :=
      E8WeightLabels.weightOfLabel_injective h
    have hpacked := congrArg PackedLabel.ofLabel hget
    simpa using hpacked
  · intro h
    rw [h]

theorem finrank_tensor_genWeightSpace_eq_tensorMultiplicity
    (p : PackedLabel) :
    Module.finrank ℂ
        (genWeightSpace T (weightOfLabel p.get)) =
      tensorMultiplicity p := by
  rw [finrank_tensor_genWeightSpace_eq_double_sum]
  simp_rw [orbit_weight_sum_eq_iff, add_eq_iff_eq_sub]
  rw [tensorMultiplicity]
  apply Finset.sum_congr rfl
  intro i _
  rw [lookupMultiplicity_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : orbitNodes[(j : Nat)]!.label =
      sub p orbitNodes[(i : Nat)]!.label
  · simp [h]
  · simp [h]

theorem candidate_multiplicity (d : Fin 40) :
    Module.finrank ℂ (genWeightSpace T (candidateWeight d)) =
      tensorMultiplicity (label d) := by
  rw [candidateWeight_eq_dataWeight, TensorCasimirData.weight]
  exact finrank_tensor_genWeightSpace_eq_tensorMultiplicity (label d)

end

end Submission.TensorCharacterConvolution
-/

end

end Submission.TensorCharacterConvolution
