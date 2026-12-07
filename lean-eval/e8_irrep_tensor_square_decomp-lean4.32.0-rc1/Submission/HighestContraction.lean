import Submission.E8TargetCharacterBase
import Submission.TensorWeightBasis

namespace Submission.HighestContraction

open LieModule Module
open Submission.E8Complex Submission.E8HighestWeight
open Submission.E8TargetWeights Submission.E8TargetCharacter
open Submission.HighestWeightCyclic Submission.Probe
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

abbrev highestVector : M := E8TargetCasimir.highestVector
abbrev highestWeight : Module.Dual ℂ H :=
  AdjointHighestWeight.targetWeight

/-- Contract the first tensor factor against the target highest vector. -/
def contractionBilinear : M →ₗ[ℂ] M →ₗ[ℂ] M where
  toFun u := inner ℂ highestVector u • LinearMap.id
  map_add' u v := by
    ext w
    simp [add_smul]
  map_smul' c u := by
    ext w
    simp [mul_smul]

def contraction : T →ₗ[ℂ] M :=
  TensorProduct.lift contractionBilinear

@[simp]
theorem contraction_tmul (u w : M) :
    contraction (u ⊗ₜ[ℂ] w) = inner ℂ highestVector u • w := by
  simp [contraction, contractionBilinear]

theorem inner_contraction (z : T) (w : M) :
    inner ℂ w (contraction z) =
      inner ℂ (highestVector ⊗ₜ[ℂ] w) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u n =>
      simp [TensorProduct.inner_tmul, mul_comm]
  | add x y hx hy =>
      simp only [map_add, inner_add_right, hx, hy]

theorem star_highestWeight_simpleCartan
    (i : E8Complex.simpleBase.support) :
    starRingEnd ℂ
        (highestWeight
          (E8HighestWeight.e8Basis.h' i)) =
      highestWeight (E8HighestWeight.e8Basis.h' i) := by
  change starRingEnd ℂ
      (AdjointHighestWeight.targetWeight
        (E8HighestWeight.e8Basis.h' i)) =
    AdjointHighestWeight.targetWeight
      (E8HighestWeight.e8Basis.h' i)
  obtain ⟨i, rfl⟩ := E8Complex.simpleEquiv.surjective i
  rw [AdjointHighestWeight.targetWeight_dynkin]
  fin_cases i <;> norm_num

theorem contraction_simpleCartan (i : E8Complex.simpleBase.support)
    (z : T) :
    contraction
        ⁅(E8HighestWeight.e8Basis.h' i : L), z⁆ =
      ⁅(E8HighestWeight.e8Basis.h' i : L), contraction z⁆ +
        highestWeight (E8HighestWeight.e8Basis.h' i) • contraction z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u w =>
      rw [TensorProduct.LieModule.lie_tmul_right, map_add,
        contraction_tmul, contraction_tmul, contraction_tmul]
      have hsymmetric :=
        E8UnitaryWeights.simpleCartan_symmetric
          UnitaryTarget.targetComplementUnitary i highestVector u
      rw [E8TargetCasimir.highestVector_weight] at hsymmetric
      rw [← hsymmetric, inner_smul_left,
        star_highestWeight_simpleCartan]
      simp only [lie_smul]
      module
  | add x y hx hy =>
      simp only [lie_add, map_add, hx, hy]
      module

theorem contraction_weight {χ : Module.Dual ℂ H} {z : T}
    (hzWeight : ∀ x : H, ⁅(x : L), z⁆ = χ x • z) :
    ∀ x : H,
      ⁅(x : L), contraction z⁆ =
        (χ - highestWeight) x • contraction z := by
  let f : H →ₗ[ℂ] M :=
    { toFun := fun x => ⁅(x : L), contraction z⁆
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp }
  let g : H →ₗ[ℂ] M :=
    { toFun := fun x =>
        (χ - highestWeight) x • contraction z
      map_add' := by
        intro x y
        simp only [map_add, LinearMap.sub_apply]
        module
      map_smul' := by
        intro c x
        simp only [map_smul, LinearMap.sub_apply, RingHom.id_apply]
        module }
  have hfg : f = g := by
    apply E8WeightLabels.cartanBasis.ext
    intro i
    rw [E8WeightLabels.cartanBasis_apply]
    let j := E8Complex.simpleEquiv i
    have hz := congrArg contraction
      (hzWeight (E8HighestWeight.e8Basis.h' j))
    rw [map_smul, contraction_simpleCartan] at hz
    change
      ⁅(E8HighestWeight.e8Basis.h' j : L), contraction z⁆ =
        (χ (E8HighestWeight.e8Basis.h' j) -
          highestWeight (E8HighestWeight.e8Basis.h' j)) •
            contraction z
    rw [sub_smul]
    exact eq_sub_of_add_eq hz
  intro x
  exact DFunLike.congr_fun hfg x

/-- First-factor vectors whose pure tensors are all orthogonal to `z`. -/
def firstOrthogonal (z : T) : Submodule ℂ M where
  carrier := {u | ∀ w : M, inner ℂ (u ⊗ₜ[ℂ] w) z = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv w
    simp [TensorProduct.add_tmul, inner_add_left, hu w, hv w]
  smul_mem' := by
    intro c u hu w
    rw [← TensorProduct.smul_tmul', inner_smul_left, hu w,
      mul_zero]

theorem highestVector_mem_firstOrthogonal {z : T}
    (hz : contraction z = 0) :
    highestVector ∈ firstOrthogonal z := by
  intro w
  rw [← inner_contraction]
  simp [hz]

theorem f_mem_stabilizer_firstOrthogonal {z : T}
    (hzRaise : ∀ i, ⁅E8HighestWeight.e8Basis.e i, z⁆ = 0)
    (i : E8Complex.simpleBase.support) :
    E8HighestWeight.e8Basis.f i ∈
      HighestWeightCyclic.stabilizer (firstOrthogonal z) := by
  intro u hu w
  have hAdj := UnitaryTarget.targetTensorUnitary.f_adjoint i
    (u ⊗ₜ[ℂ] w) z
  simp only [TensorProduct.LieModule.lie_tmul_right, inner_add_left,
    hzRaise i, inner_zero_right] at hAdj
  have huw := hu (⁅E8HighestWeight.e8Basis.f i, w⁆)
  exact eq_neg_of_add_eq_zero_left hAdj |>.trans (by simp [huw])

theorem contraction_ne_zero_of_highest {z : T} (hz : z ≠ 0)
    (hzRaise : ∀ i, ⁅E8HighestWeight.e8Basis.e i, z⁆ = 0) :
    contraction z ≠ 0 := by
  intro hzero
  have hv : highestVector ∈ firstOrthogonal z :=
    highestVector_mem_firstOrthogonal hzero
  have hBorel :
      HighestWeightCyclic.lowerNilpotent
          E8HighestWeight.e8Basis ≤
        HighestWeightCyclic.stabilizer (L := L)
          (firstOrthogonal z) := by
    apply LieSubalgebra.lieSpan_le.mpr
    rintro _ ⟨i, rfl⟩
    exact f_mem_stabilizer_firstOrthogonal hzRaise i
  let K : LieSubmodule ℂ
      (HighestWeightCyclic.lowerNilpotent E8HighestWeight.e8Basis) M :=
    { __ := firstOrthogonal z
      lie_mem := by
        intro x u hu
        exact hBorel x.property u hu }
  have hcyclic :
      HighestWeightCyclic.loweringCyclic E8HighestWeight.e8Basis
          highestVector ≤ K := by
    rw [HighestWeightCyclic.loweringCyclic, LieSubmodule.lieSpan_le]
    intro u hu
    have huv : u = highestVector := by simpa using hu
    subst u
    exact hv
  have hKtop : (K : Submodule ℂ M) = ⊤ := by
    apply top_unique
    rw [← E8TargetCharacter.highestVector_loweringCyclic_eq_top]
    exact hcyclic
  have hall (u w : M) : inner ℂ (u ⊗ₜ[ℂ] w) z = 0 := by
    have hu : u ∈ (K : Submodule ℂ M) := by
      rw [hKtop]
      trivial
    exact hu w
  let z' := z
  have hself : inner ℂ z' z = 0 := by
    induction z' using TensorProduct.induction_on with
    | zero => simp
    | tmul u w => exact hall u w
    | add x y hx hy => simp only [inner_add_left, hx, hy, add_zero]
  apply hz
  have hz' : z' = 0 :=
    (inner_self_eq_zero (𝕜 := ℂ)).mp hself
  simpa [z'] using hz'

end

end Submission.HighestContraction
