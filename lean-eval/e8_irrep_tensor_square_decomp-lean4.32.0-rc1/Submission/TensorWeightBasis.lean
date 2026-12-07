import Submission.E8UnitaryWeights
import Submission.E8WeightLabels
import Submission.FormalCharacter
import Mathlib.LinearAlgebra.TensorProduct.Basis

namespace Submission.TensorWeightBasis

open LieModule
open Module
open Submission.E8Complex Submission.E8HighestWeight
open Submission.E8WeightLabels Submission.Probe
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev L := E8HighestWeight.E8Lie
abbrev H := E8HighestWeight.e8Basis.cartan

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  [LieRingModule L M] [LieModule ℂ L M] [FiniteDimensional ℂ M]

local instance weightDecidableEq : DecidableEq (Weight ℂ H M) :=
  Classical.decEq _

local instance dualDecidableEq : DecidableEq (Module.Dual ℂ H) :=
  Classical.decEq _

/-- In a unitary E₈-module, a generalized weight vector is an honest
simultaneous eigenvector for the whole Cartan subalgebra. -/
theorem cartan_lie_eq_smul_of_mem_genWeightSpace
    (hU : E8Unitary M) (χ : Module.Dual ℂ H) {m : M}
    (hm : m ∈ genWeightSpace M χ) (x : H) :
    ⁅(x : L), m⁆ = χ x • m := by
  let f : H →ₗ[ℂ] M :=
    { toFun := fun y => ⁅(y : L), m⁆
      map_add' := by intro y z; simp
      map_smul' := by intro c y; simp }
  let g : H →ₗ[ℂ] M :=
    { toFun := fun y => χ y • m
      map_add' := by intro y z; simp [add_smul]
      map_smul' := by intro c y; simp [mul_smul] }
  have hfg : f = g := by
    apply cartanBasis.ext
    intro i
    change ⁅(cartanBasis i : L), m⁆ = χ (cartanBasis i) • m
    rw [cartanBasis_apply]
    exact E8UnitaryWeights.simpleCartan_lie_eq_smul_of_mem_genWeightSpace
      hU χ hm (E8Complex.simpleEquiv i)
  exact DFunLike.congr_fun hfg x

abbrev WeightIndex :=
  Σ χ : Weight ℂ H M,
    Module.Free.ChooseBasisIndex ℂ (genWeightSpace M χ)

theorem weightInternal :
    DirectSum.IsInternal
      (fun χ : Weight ℂ H M => (genWeightSpace M χ : Submodule ℂ M)) :=
  by
    classical
    exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (LieSubmodule.iSupIndep_toSubmodule.mpr <|
        iSupIndep_genWeightSpace' ℂ H M)
      (LieSubmodule.iSup_toSubmodule_eq_top.mpr <|
        iSup_genWeightSpace_eq_top' ℂ H M)

noncomputable def weightBasis : Basis (WeightIndex (M := M)) ℂ M :=
  by
    classical
    exact weightInternal.collectedBasis fun χ =>
      Module.Free.chooseBasis ℂ (genWeightSpace M χ)

theorem weightBasis_mem (a : WeightIndex (M := M)) :
    weightBasis (M := M) a ∈ genWeightSpace M a.1 := by
  exact weightInternal.collectedBasis_mem
    (fun χ => Module.Free.chooseBasis ℂ (genWeightSpace M χ)) a

theorem weightBasis_eigen (hU : E8Unitary M)
    (a : WeightIndex (M := M)) (x : H) :
    ⁅(x : L), weightBasis (M := M) a⁆ =
      a.1 x • weightBasis (M := M) a :=
  cartan_lie_eq_smul_of_mem_genWeightSpace hU a.1
    (weightBasis_mem (M := M) a) x

abbrev TensorIndex :=
  WeightIndex (M := M) × WeightIndex (M := M)

noncomputable def tensorWeightBasis :
    Basis (TensorIndex (M := M)) ℂ (M ⊗[ℂ] M) :=
  (weightBasis (M := M)).tensorProduct (weightBasis (M := M))

def indexWeight (a : TensorIndex (M := M)) : Module.Dual ℂ H :=
  (a.1.1 : Module.Dual ℂ H) + (a.2.1 : Module.Dual ℂ H)

theorem tensorWeightBasis_eigen (hU : E8Unitary M)
    (a : TensorIndex (M := M)) (x : H) :
    ⁅(x : L), tensorWeightBasis (M := M) a⁆ =
      indexWeight (M := M) a x • tensorWeightBasis (M := M) a := by
  rw [tensorWeightBasis, Basis.tensorProduct_apply',
    TensorProduct.LieModule.lie_tmul_right,
    weightBasis_eigen hU, weightBasis_eigen hU]
  rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  simp [indexWeight, add_smul]

noncomputable def cartanDiagonal (x : H) :
    Module.End ℂ (M ⊗[ℂ] M) :=
  (tensorWeightBasis (M := M)).constr ℂ fun a =>
    indexWeight (M := M) a x • tensorWeightBasis (M := M) a

theorem cartanAction_eq_diagonal (hU : E8Unitary M) (x : H) :
    LieModule.toEnd ℂ L (M ⊗[ℂ] M) (x : L) =
      cartanDiagonal (M := M) x := by
  apply (tensorWeightBasis (M := M)).ext
  intro a
  rw [cartanDiagonal, Basis.constr_basis]
  exact tensorWeightBasis_eigen hU a x

theorem tensorWeightBasis_repr_cartanAction (hU : E8Unitary M)
    (x : H) (z : M ⊗[ℂ] M) (a : TensorIndex (M := M)) :
    (tensorWeightBasis (M := M)).repr ⁅(x : L), z⁆ a =
      indexWeight (M := M) a x *
        (tensorWeightBasis (M := M)).repr z a := by
  classical
  let b := tensorWeightBasis (M := M)
  let f : (M ⊗[ℂ] M) →ₗ[ℂ] ℂ :=
    (b.coord a).comp (LieModule.toEnd ℂ L (M ⊗[ℂ] M) (x : L))
  let g : (M ⊗[ℂ] M) →ₗ[ℂ] ℂ :=
    indexWeight (M := M) a x • b.coord a
  have hfg : f = g := by
    apply b.ext
    intro j
    simp only [f, g, LinearMap.comp_apply, LieModule.toEnd_apply_apply,
      LinearMap.smul_apply]
    rw [tensorWeightBasis_eigen hU]
    by_cases hja : j = a
    · subst j
      simp [b, Basis.coord_apply, smul_eq_mul]
    · have haj : a ≠ j := Ne.symm hja
      change (b.coord a)
          (indexWeight (M := M) j x • b j) =
        indexWeight (M := M) a x • b.coord a (b j)
      simp [Basis.coord_apply, haj]
  have hz := DFunLike.congr_fun hfg z
  simpa [f, g, b, Basis.coord_apply, smul_eq_mul] using hz

/-- The span of tensor-product weight-basis vectors of a prescribed total
weight. -/
def tensorWeightSpan (ν : Module.Dual ℂ H) : Submodule ℂ (M ⊗[ℂ] M) :=
  Submodule.span ℂ
    (tensorWeightBasis (M := M) ''
      {a : TensorIndex (M := M) | indexWeight (M := M) a = ν})

theorem tensorWeightSpan_le_genWeightSpace (hU : E8Unitary M)
    (ν : Module.Dual ℂ H) :
    tensorWeightSpan (M := M) ν ≤ genWeightSpace (M ⊗[ℂ] M) ν := by
  rw [tensorWeightSpan, Submodule.span_le]
  rintro z ⟨a, ha, rfl⟩
  apply LieModule.weightSpace_le_genWeightSpace
  rw [LieModule.mem_weightSpace]
  intro x
  change ⁅(x : L), tensorWeightBasis (M := M) a⁆ =
    ν x • tensorWeightBasis (M := M) a
  change indexWeight (M := M) a = ν at ha
  rw [tensorWeightBasis_eigen hU, ha]

theorem genWeightSpace_le_tensorWeightSpan (hU : E8Unitary M)
    (ν : Module.Dual ℂ H) :
    (genWeightSpace (M ⊗[ℂ] M) ν : Submodule ℂ (M ⊗[ℂ] M)) ≤
      tensorWeightSpan (M := M) ν := by
  intro z hz
  rw [tensorWeightSpan, Basis.mem_span_image]
  intro a ha
  change indexWeight (M := M) a = ν
  by_contra hne
  have hneFun :
      (indexWeight (M := M) a : H → ℂ) ≠ (ν : H → ℂ) := by
    intro h
    exact hne (LinearMap.coe_injective h)
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hneFun
  have hEigen :
      ⁅(x : L), z⁆ = ν x • z :=
    cartan_lie_eq_smul_of_mem_genWeightSpace
      (E8Unitary.tensorProduct hU hU) ν hz x
  have hcoord := congrArg
    (fun y : M ⊗[ℂ] M =>
      (tensorWeightBasis (M := M)).repr y a) hEigen
  rw [tensorWeightBasis_repr_cartanAction hU] at hcoord
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hcoord
  have hcoeff :
      (tensorWeightBasis (M := M)).repr z a ≠ 0 :=
    Finsupp.mem_support_iff.mp ha
  exact hx (mul_right_cancel₀ hcoeff hcoord)

theorem tensorWeightSpan_eq_genWeightSpace (hU : E8Unitary M)
    (ν : Module.Dual ℂ H) :
    tensorWeightSpan (M := M) ν =
      (genWeightSpace (M ⊗[ℂ] M) ν : Submodule ℂ (M ⊗[ℂ] M)) :=
  le_antisymm (tensorWeightSpan_le_genWeightSpace hU ν)
    (genWeightSpace_le_tensorWeightSpan hU ν)

theorem finrank_tensor_genWeightSpace_eq_card (hU : E8Unitary M)
    (ν : Module.Dual ℂ H) :
    Module.finrank ℂ (genWeightSpace (M ⊗[ℂ] M) ν) =
      Fintype.card
        {a : TensorIndex (M := M) // indexWeight (M := M) a = ν} := by
  let e :
      genWeightSpace (M ⊗[ℂ] M) ν ≃ₗ[ℂ]
        (genWeightSpace (M ⊗[ℂ] M) ν :
          Submodule ℂ (M ⊗[ℂ] M)) :=
    { toFun := fun z => ⟨z, z.property⟩
      invFun := fun z => ⟨z, z.property⟩
      left_inv := fun z => Subtype.ext rfl
      right_inv := fun z => Subtype.ext rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfinrank :
      Module.finrank ℂ (tensorWeightSpan (M := M) ν) =
        Module.finrank ℂ
          (genWeightSpace (M ⊗[ℂ] M) ν : Submodule ℂ (M ⊗[ℂ] M)) := by
    rw [tensorWeightSpan_eq_genWeightSpace hU ν]
  calc
    Module.finrank ℂ (genWeightSpace (M ⊗[ℂ] M) ν) =
        Module.finrank ℂ
          (genWeightSpace (M ⊗[ℂ] M) ν :
            Submodule ℂ (M ⊗[ℂ] M)) :=
      LinearEquiv.finrank_eq e
    _ = Module.finrank ℂ (tensorWeightSpan (M := M) ν) :=
      hfinrank.symm
    _ = Fintype.card
          {a : TensorIndex (M := M) //
            indexWeight (M := M) a = ν} :=
      by
        let b := tensorWeightBasis (M := M)
        let s : Set (TensorIndex (M := M)) :=
          {a | indexWeight (M := M) a = ν}
        let b' : s → M ⊗[ℂ] M := fun a => b a
        have hli : LinearIndependent ℂ b' :=
          b.linearIndependent.comp Subtype.val
            Subtype.val_injective
        have hrange : Set.range b' = b '' s := by
          ext z
          constructor
          · rintro ⟨a, rfl⟩
            exact ⟨a, a.property, rfl⟩
          · rintro ⟨a, ha, rfl⟩
            exact ⟨⟨a, ha⟩, rfl⟩
        calc
          Module.finrank ℂ (tensorWeightSpan (M := M) ν) =
              Module.finrank ℂ (Submodule.span ℂ (Set.range b')) := by
            rw [tensorWeightSpan, hrange]
          _ = Fintype.card s :=
            finrank_span_eq_card hli
          _ = Fintype.card
              {a : TensorIndex (M := M) //
                indexWeight (M := M) a = ν} := rfl

end

end Submission.TensorWeightBasis
