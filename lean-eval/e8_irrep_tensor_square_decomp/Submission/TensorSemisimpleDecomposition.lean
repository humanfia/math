import Submission.TensorSimpleLabel
import Mathlib.Algebra.Lie.DirectSum

namespace Submission.TensorSemisimpleDecomposition

open LieModule Module
open Submission.E8Complex Submission.E8HighestWeight
open Submission.EnvelopingModule Submission.TensorHighestWeights
open scoped DirectSum TensorProduct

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

structure Decomposition where
  count : Nat
  summand : Fin count → Submodule U T
  equiv : T ≃ₗ[U] ⨁ i : Fin count, summand i
  simple : ∀ i, IsSimpleModule U (summand i)

theorem exists_decomposition : Nonempty Decomposition := by
  letI : IsSemisimpleModule U T :=
    UnitaryTarget.targetTensor_isSemisimple
  letI : Module.Finite U T :=
    Module.Finite.of_restrictScalars_finite ℂ U T
  obtain ⟨n, S, e, hS⟩ :=
    IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp U T
  exact ⟨{
    count := n
    summand := S
    equiv := e
    simple := hS
  }⟩

def decomposition : Decomposition :=
  Classical.choice exists_decomposition

abbrev Index := Fin decomposition.count

noncomputable def lieSummand (i : Index) : LieSubmodule ℂ L T :=
  EnvelopingModule.toLieSubmodule (decomposition.summand i)

theorem lieSummand_irreducible (i : Index) :
    LieModule.IsIrreducible ℂ L (lieSummand i) := by
  letI : IsSimpleModule U (decomposition.summand i) :=
    decomposition.simple i
  letI : Nontrivial (decomposition.summand i) :=
    IsSimpleModule.nontrivial U (decomposition.summand i)
  exact EnvelopingModule.isSimpleModule_iff_isIrreducible.mp inferInstance

noncomputable def componentEquiv (i : Index) :
    lieSummand i ≃ₗ[U] decomposition.summand i := by
  let e :=
    EnvelopingModule.lieSubmoduleEquivToSubmodule (lieSummand i)
  have h :
      EnvelopingModule.toSubmodule (lieSummand i) =
        decomposition.summand i :=
    (EnvelopingModule.submoduleOrderIso
      (R := ℂ) (L := L) (M := T)).symm_apply_apply
        (decomposition.summand i)
  exact e.trans (LinearEquiv.ofEq _ _ h)

noncomputable def envelopingEquiv :
    T ≃ₗ[U] ⨁ i : Index, lieSummand i :=
  decomposition.equiv.trans
    (DFinsupp.mapRange.linearEquiv componentEquiv).symm

noncomputable def lieEquiv :
    T ≃ₗ⁅ℂ,L⁆ ⨁ i : Index, lieSummand i :=
  EnvelopingModule.toLieModuleEquiv envelopingEquiv

noncomputable def directSumGenWeightSpaceEquiv
    (χ : Module.Dual ℂ H) :
    genWeightSpace (⨁ i : Index, lieSummand i) χ ≃ₗ[ℂ]
      ⨁ i : Index, genWeightSpace (lieSummand i) χ where
  toFun z :=
    DFinsupp.mapRange
      (fun i x =>
        ⟨x,
          LieModule.map_genWeightSpace_le
            (DirectSum.lieModuleComponent ℂ Index L lieSummand i)
              z.property⟩)
      (fun _ => rfl) z
  invFun z :=
    ⟨DFinsupp.mapRange (fun _ x => (x : lieSummand _))
        (fun _ => rfl) z, by
      apply HighestWeightCyclic.mem_genWeightSpace_of_weight
      intro x
      apply DFinsupp.ext
      intro i
      change ⁅x, ((z i : genWeightSpace (lieSummand i) χ) :
        lieSummand i)⁆ = χ x • (z i : lieSummand i)
      apply Subtype.ext
      have hmem :
          ((z i : genWeightSpace (lieSummand i) χ) :
              lieSummand i) ∈
            genWeightSpace (lieSummand i) χ :=
        (z i).property
      have hmap :
          (((z i : genWeightSpace (lieSummand i) χ) :
              lieSummand i) : T) ∈
            genWeightSpace T χ :=
        LieModule.map_genWeightSpace_le (lieSummand i).incl hmem
      exact TensorWeightBasis.cartan_lie_eq_smul_of_mem_genWeightSpace
        UnitaryTarget.targetTensorUnitary χ hmap x⟩
  left_inv z := by
    apply Subtype.ext
    apply DFinsupp.ext
    intro i
    rfl
  right_inv z := by
    apply DFinsupp.ext
    intro i
    rfl
  map_add' z w := by
    apply DFinsupp.ext
    intro i
    rfl
  map_smul' c z := by
    apply DFinsupp.ext
    intro i
    rfl

theorem finrank_genWeightSpace_eq_sum (χ : Module.Dual ℂ H) :
    Module.finrank ℂ (genWeightSpace T χ) =
      ∑ i : Index,
        Module.finrank ℂ (genWeightSpace (lieSummand i) χ) := by
  let e := lieEquiv
  let emap :
      genWeightSpace T χ ≃ₗ⁅ℂ,L⁆
        (genWeightSpace T χ).map e :=
    LieSubmodule.equivMapOfInjective
      (genWeightSpace T χ) e.injective
  have hmap :
      (genWeightSpace T χ).map e =
        genWeightSpace (⨁ i : Index, lieSummand i) χ :=
    LieModule.map_genWeightSpace_eq e
  calc
    Module.finrank ℂ (genWeightSpace T χ) =
        Module.finrank ℂ ((genWeightSpace T χ).map e) :=
      LinearEquiv.finrank_eq emap.toLinearEquiv
    _ = Module.finrank ℂ
          (genWeightSpace (⨁ i : Index, lieSummand i) χ) := by
      rw [hmap]
    _ = Module.finrank ℂ
          (⨁ i : Index, genWeightSpace (lieSummand i) χ) :=
      LinearEquiv.finrank_eq (directSumGenWeightSpaceEquiv χ)
    _ = Module.finrank ℂ
          (∀ i : Index, genWeightSpace (lieSummand i) χ) :=
      LinearEquiv.finrank_eq
        (DirectSum.linearEquivFunOnFintype ℂ Index
          fun i => genWeightSpace (lieSummand i) χ)
    _ = _ := Module.finrank_pi_fintype ℂ

end

end Submission.TensorSemisimpleDecomposition
