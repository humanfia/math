import Submission.Obl.Mazur__hecke_translate_unramified_stalk.OverringTests
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.HopfImage
import Submission.Obl.Mazur__raynaud_faithfully_flat_at_five.WittBase
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk.HopfScalars
open Coalgebra Bialgebra TensorProduct IsLocalRing
open Submission.Lib.ModularCuspChart
open Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
noncomputable section
set_option backward.isDefEq.respectTransparency false
private theorem extend_scalar_eq {k L C D Z : Type*} [Field k] [Field L] [Algebra k L]
    [CommRing C] [Bialgebra k C] [CommRing D] [Bialgebra k D] [CommRing Z] [Algebra k Z]
    (φ : C →ₐc[k] D) (f : D →ₐ[k] Z) (h : ∀ c, f (φ c) = algebraMap k Z (counit (R := k) c))
    (x : L ⊗[k] C) : extendMap L f (Bialgebra.TensorProduct.map (BialgHom.id L L) φ x) =
      algebraMap L (L ⊗[k] Z) (counit (R := L) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul l c =>
    change l ⊗ₜ[k] f (φ c) = _
    rw [h, TensorProduct.counit_tmul, Algebra.TensorProduct.algebraMap_apply]
    change l ⊗ₜ[k] algebraMap k Z (counit c) = (counit (R := k) c • l) ⊗ₜ[k] 1
    rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
private theorem reflect_scalar {R k W L B C D : Type*} [CommRing R] [Field k] [CommRing W] [Field L]
    [Algebra R k] [Algebra R W] [Algebra R L] [Algebra k L] [Algebra W L]
    [IsScalarTower R k L] [IsScalarTower R W L] [IsAlgClosed L]
    [CommRing B] [HopfAlgebra R B] [CommRing D] [Algebra R D] [CommRing C] [HopfAlgebra k C]
    [FiniteDimensional k C] [IsCocomm k C]
    (φ : C →ₐc[k] k ⊗[R] B) (j : B →ₐ[R] D)
    (h : ∀ x, extendMap k j (φ x) = algebraMap k (k ⊗[R] D) (counit (R := k) x))
    (test : let f := extendMap L (extendMap W j)
      (∀ x, IsPrimitiveElem L x → f x = 0 → x = 0) ∧ (∀ g, IsGroupLikeElem L g → f g = 1 → g = 1)) :
    ∀ x, φ x = algebraMap k (k ⊗[R] B) (counit (R := k) x) := by
  let e := viaBialg (R := R) k W L B
  let ψ := e.toBialgHom.comp (Bialgebra.TensorProduct.map (BialgHom.id L L) φ)
  let f := extendMap L (extendMap W j)
  have hf (x : L ⊗[k] C) : f (ψ x) = algebraMap L _ (counit (R := L) x) := by
    change extendMap L (extendMap W j) (via (R := R) k W L B _) = _
    rw [via_natural]
    exact (congrArg (via (R := R) k W L D) (extend_scalar_eq φ (extendMap k j) h x)).trans
      ((via (R := R) k W L D).commutes _)
  have he (x : L ⊗[k] C) := HopfImage.eq_counit_of_character_tests ψ (b := x)
    (by
      rintro _ ⟨z,rfl⟩ hz
      apply test.1 _ hz
      rw [hf, ← CoalgHomClass.counit_comp_apply ψ, hz.counit_eq_zero, map_zero])
    (by
      rintro _ ⟨z,rfl⟩ hz
      apply test.2 _ hz
      rw [hf, ← CoalgHomClass.counit_comp_apply ψ, hz.counit_eq_one, map_one])
  intro x
  apply Algebra.TensorProduct.includeRight_injective (algebraMap k L).injective
  apply e.injective
  have hs := he ((1 : L) ⊗ₜ[k] x)
  change e ((1 : L) ⊗ₜ[k] φ x) = _ at hs
  refine hs.trans ?_
  change _ = e (Algebra.TensorProduct.includeRight (algebraMap k _ (counit (R := k) x)))
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k L]
  refine Eq.trans ?_ (e.toAlgEquiv.commutes _).symm
  congr 1
  simp only [TensorProduct.counit_tmul, counit_one, Algebra.smul_def, mul_one]
/-- Any finite Hopf image whose functions become scalar in an integral finite
free overring of the marked algebra already consists of scalars. -/
theorem scalar_of_finite_overring {B D C : Type*} [CommRing B] [CommRing D] [HopfAlgebra BaseRing B]
    [Algebra BaseRing D] [Module.Free BaseRing B] [Module.Finite BaseRing B]
    [Module.Free BaseRing D] [Module.Finite BaseRing D] [CommRing C]
    [HopfAlgebra (ResidueField BaseRing) C] [IsCocomm (ResidueField BaseRing) C]
    [FiniteDimensional (ResidueField BaseRing) C]
    (φ : C →ₐc[ResidueField BaseRing] (ResidueField BaseRing) ⊗[BaseRing] B)
    (j : B →ₐ[BaseRing] D) (hj : Function.Injective j)
    (h : ∀ x, extendMap (ResidueField BaseRing) j (φ x) =
      algebraMap (ResidueField BaseRing) _ (counit (R := ResidueField BaseRing) x)) :
    ∀ x, φ x = algebraMap (ResidueField BaseRing) _ (counit (R := ResidueField BaseRing) x) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let W := WittBase
  let k := ResidueField BaseRing
  let L := ResidueField W
  let : Algebra BaseRing W := toWitt.toAlgebra
  have hW : Module.FaithfullyFlat BaseRing W := toWitt_faithfullyFlat
  have : IsLocalHom toWitt := Module.FaithfullyFlat.isLocalHom BaseRing W
  let : Algebra k L := (ResidueField.map toWitt).toAlgebra
  let : Algebra BaseRing L := ((residue W).comp toWitt).toAlgebra
  have : IsScalarTower BaseRing W L := .of_algebraMap_eq' rfl
  have : IsScalarTower BaseRing k L := .of_algebraMap_eq fun _ ↦ rfl
  have : IsAlgClosed L := witt_residue_algClosed
  have : CharZero W := witt_charZero
  have hi : Function.Injective (extendMap W j) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := W) j.toLinearMap hj
  exact reflect_scalar (W := W) (L := L) φ j h
    (tests_in_overring witt_uniformizer.maximalIdeal_eq witt_uniformizer.prime witt_unit (extendMap W j) hi)
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk.HopfScalars
