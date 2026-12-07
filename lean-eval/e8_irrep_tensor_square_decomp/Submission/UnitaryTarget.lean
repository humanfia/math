import Submission.AdjointHighestWeight
import Submission.Probe
import Submission.UnitarySemisimple
import Mathlib.RingTheory.TensorProduct.Finite

namespace Submission.UnitaryTarget

open Submission.AdjointHighestWeight Submission.E8Complex
open Submission.E8HighestWeight Submission.Probe
open scoped TensorProduct

noncomputable section

set_option synthInstance.maxHeartbeats 200000

local instance (priority := 10000) adjointMetricSeminormed :
    SeminormedAddCommGroup E8Complex.AdjointSpace :=
  Probe.adjointMetricSeminormed

local instance (priority := 10000) adjointMetricNormed :
    NormedAddCommGroup E8Complex.AdjointSpace :=
  Probe.adjointMetricNormed

local instance (priority := 10000) adjointMetricInner :
    InnerProductSpace ℂ E8Complex.AdjointSpace :=
  Probe.adjointMetricInner

abbrev AdjointSquare :=
  E8Complex.AdjointSpace ⊗[ℂ] E8Complex.AdjointSpace

local instance (priority := 30000) adjointSquareTensorInner :
    Inner ℂ AdjointSquare :=
  TensorProduct.instInner

local instance (priority := 30000) targetAmbientTensorInner :
    Inner ℂ TargetAmbient :=
  TensorProduct.instInner

noncomputable def targetAmbientMetricEquiv :
    TargetAmbient ≃ₗ[ℂ] TargetAmbient :=
  LinearEquiv.refl ℂ TargetAmbient

@[implicit_reducible]
noncomputable def targetAmbientMetricSeminormedAddCommGroup :
    SeminormedAddCommGroup TargetAmbient :=
  SeminormedAddCommGroup.induced TargetAmbient TargetAmbient
    targetAmbientMetricEquiv

@[implicit_reducible]
noncomputable def targetAmbientMetricNormedAddCommGroup :
    NormedAddCommGroup TargetAmbient :=
  NormedAddCommGroup.induced TargetAmbient TargetAmbient
    targetAmbientMetricEquiv targetAmbientMetricEquiv.injective

@[implicit_reducible]
noncomputable def targetAmbientMetricInnerProductSpace :
    @InnerProductSpace ℂ TargetAmbient _
      targetAmbientMetricSeminormedAddCommGroup := by
  exact InnerProductSpace.induced targetAmbientMetricEquiv.toLinearMap

local instance (priority := 20000) targetAmbientMetricSeminormed :
    SeminormedAddCommGroup TargetAmbient :=
  targetAmbientMetricNormedAddCommGroup.toSeminormedAddCommGroup

local instance (priority := 20000) targetAmbientMetricNormed :
    NormedAddCommGroup TargetAmbient :=
  targetAmbientMetricNormedAddCommGroup

local instance (priority := 20000) targetAmbientMetricInner :
    InnerProductSpace ℂ TargetAmbient :=
  targetAmbientMetricInnerProductSpace

local instance (priority := 20000) adjointSquareLieRingModule :
    LieRingModule E8Lie AdjointSquare :=
  TensorProduct.LieModule.lieRingModule

local instance (priority := 20000) adjointSquareLieModule :
    LieModule ℂ E8Lie AdjointSquare :=
  TensorProduct.LieModule.lieModule

theorem adjointSquareUnitary : E8Unitary AdjointSquare := by
  constructor
  intro i x y
  simpa [adjointSquareTensorInner, adjointSquareLieRingModule,
    adjointSquareLieModule] using
    (E8Unitary.tensorProduct adjoint_E8Unitary
      adjoint_E8Unitary).adjoint i x y

local instance (priority := 20000) targetAmbientLieRingModule :
    LieRingModule E8Lie TargetAmbient :=
  TensorProduct.LieModule.lieRingModule

local instance (priority := 20000) targetAmbientLieModule :
    LieModule ℂ E8Lie TargetAmbient :=
  TensorProduct.LieModule.lieModule

set_option maxHeartbeats 0 in
theorem targetAmbientUnitary : E8Unitary TargetAmbient := by
  constructor
  intro i x y
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m n =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul m' n' =>
          induction m using TensorProduct.induction_on with
          | zero => simp
          | tmul a b =>
              induction m' using TensorProduct.induction_on with
              | zero => simp
              | tmul a' b' =>
                  have ha := adjoint_E8Unitary.adjoint i a a'
                  have hb := adjoint_E8Unitary.adjoint i b b'
                  have hn := adjoint_E8Unitary.adjoint i n n'
                  simp only [TensorProduct.LieModule.lie_tmul_right,
                    TensorProduct.add_tmul, inner_add_left,
                    inner_add_right]
                  change
                    (inner ℂ ⁅e8Basis.e i, a⁆ a' * inner ℂ b b') *
                          inner ℂ n n' +
                        (inner ℂ a a' * inner ℂ ⁅e8Basis.e i, b⁆ b') *
                            inner ℂ n n' +
                      (inner ℂ a a' * inner ℂ b b') *
                        inner ℂ ⁅e8Basis.e i, n⁆ n' =
                    (inner ℂ a ⁅e8Basis.f i, a'⁆ * inner ℂ b b') *
                          inner ℂ n n' +
                        (inner ℂ a a' * inner ℂ b ⁅e8Basis.f i, b'⁆) *
                            inner ℂ n n' +
                      (inner ℂ a a' * inner ℂ b b') *
                        inner ℂ n ⁅e8Basis.f i, n'⁆
                  rw [ha, hb, hn]
              | add u v hu hv =>
                  simp only [TensorProduct.add_tmul, lie_add,
                    inner_add_right]
                  rw [hu, hv]
          | add u v hu hv =>
              simp only [TensorProduct.add_tmul, lie_add,
                inner_add_left]
              rw [hu, hv]
      | add y z hy hz =>
          simp only [lie_add, inner_add_right]
          rw [hy, hz]
  | add x z hx hz =>
      simp only [lie_add, inner_add_left]
      rw [hx, hz]

abbrev TargetCyclic :=
  HighestWeightQuotient.cyclicSubmodule
    (R := ℂ) (L := E8Lie) targetVector

noncomputable def targetKernelAmbient : LieSubmodule ℂ E8Lie TargetAmbient :=
  targetKernel.map TargetCyclic.incl

noncomputable def targetOrthogonalAmbient :
    LieSubmodule ℂ E8Lie TargetAmbient :=
  E8Unitary.orthogonalLieSubmodule targetAmbientUnitary targetKernelAmbient

noncomputable def targetComplement : LieSubmodule ℂ E8Lie TargetCyclic :=
  targetOrthogonalAmbient.comap TargetCyclic.incl

theorem targetKernelAmbient_hasOrthogonalProjection :
    targetKernelAmbient.toSubmodule.HasOrthogonalProjection := by
  letI : CompleteSpace targetKernelAmbient.toSubmodule :=
    FiniteDimensional.complete ℂ targetKernelAmbient.toSubmodule
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace
    targetKernelAmbient.toSubmodule

theorem targetKernelAmbient_isCompl_targetOrthogonal :
    IsCompl targetKernelAmbient.toSubmodule
      targetOrthogonalAmbient.toSubmodule := by
  letI := targetKernelAmbient_hasOrthogonalProjection
  exact E8Unitary.isCompl_orthogonalLieSubmodule
    targetAmbientUnitary targetKernelAmbient

set_option maxHeartbeats 0 in
theorem targetKernel_isCompl_targetComplement :
    IsCompl targetKernel.toSubmodule targetComplement.toSubmodule := by
  letI := targetKernelAmbient_hasOrthogonalProjection
  have hle : targetKernelAmbient.toSubmodule ≤ TargetCyclic.toSubmodule := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (LieSubmodule.mem_map _).mp hx
    exact y.property
  have hsup : targetKernelAmbient.toSubmodule ⊔
      (targetKernelAmbient.toSubmodule)ᗮ ⊓ TargetCyclic.toSubmodule =
        TargetCyclic.toSubmodule :=
    Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hxKernel hxComplement
    apply Subtype.ext
    apply Submodule.disjoint_def.mp
      targetKernelAmbient_isCompl_targetOrthogonal.disjoint (x : TargetAmbient)
    · exact LieSubmodule.mem_map_of_mem hxKernel
    · exact hxComplement
  · rw [codisjoint_iff]
    apply top_unique
    intro x _
    have hx : (x : TargetAmbient) ∈ targetKernelAmbient.toSubmodule ⊔
        (targetKernelAmbient.toSubmodule)ᗮ ⊓ TargetCyclic.toSubmodule := by
      rw [hsup]
      exact x.property
    obtain ⟨n, hn, c, hc, hsum⟩ := Submodule.mem_sup.mp hx
    obtain ⟨n', hn', hnEq⟩ := (LieSubmodule.mem_map _).mp hn
    let c' : TargetCyclic := ⟨c, hc.2⟩
    have hc' : c' ∈ targetComplement := hc.1
    apply Submodule.mem_sup.mpr
    refine ⟨n', hn', c', hc', ?_⟩
    apply Subtype.ext
    exact (congrArg (fun z : TargetAmbient ↦ z + c) hnEq).trans hsum

noncomputable def targetComplementEquiv :
    targetComplement ≃ₗ⁅ℂ,E8Lie⁆ TargetModule := by
  let e := (targetKernel.toSubmodule.quotientEquivOfIsCompl
    targetComplement.toSubmodule targetKernel_isCompl_targetComplement).symm
  exact
    { e with
      map_lie' := by
        intro x m
        change LieSubmodule.Quotient.mk' targetKernel
            ⁅x, (m : TargetCyclic)⁆ =
          ⁅x, LieSubmodule.Quotient.mk' targetKernel
            (m : TargetCyclic)⁆
        exact (LieSubmodule.Quotient.mk' targetKernel).map_lie x
          (m : TargetCyclic) }

theorem targetComplement_isIrreducible :
    LieModule.IsIrreducible ℂ E8Lie targetComplement := by
  letI : LieModule.IsIrreducible ℂ E8Lie TargetModule :=
    targetModule_isIrreducible
  exact (LieSubmodule.orderIsoMapComap targetComplementEquiv).isSimpleOrder

theorem targetComplement_finrank :
    Module.finrank ℂ targetComplement = Module.finrank ℂ TargetModule :=
  LinearEquiv.finrank_eq
    (LieModuleEquiv.toLinearEquiv targetComplementEquiv)

local instance targetCyclicInner : InnerProductSpace ℂ TargetCyclic :=
  InnerProductSpace.induced TargetCyclic.incl.toLinearMap

local instance targetComplementInner : InnerProductSpace ℂ targetComplement :=
  InnerProductSpace.induced targetComplement.incl.toLinearMap

theorem targetComplementUnitary : E8Unitary targetComplement := by
  constructor
  intro i x y
  exact targetAmbientUnitary.adjoint i (x : TargetAmbient) (y : TargetAmbient)

abbrev TargetTensor := targetComplement ⊗[ℂ] targetComplement

theorem targetTensorUnitary : E8Unitary TargetTensor :=
  E8Unitary.tensorProduct targetComplementUnitary targetComplementUnitary

theorem targetTensor_isSemisimple :
    IsSemisimpleModule (UniversalEnvelopingAlgebra ℂ E8Lie) TargetTensor := by
  letI : FiniteDimensional ℂ TargetTensor :=
    Module.Finite.tensorProduct ℂ targetComplement targetComplement
  exact UnitarySemisimple.enveloping_isSemisimple targetTensorUnitary

end

end Submission.UnitaryTarget
