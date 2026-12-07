import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.EtaleGaloisCoordinates
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian
open Coalgebra TensorProduct WithConv
universe u
noncomputable section
variable {R A D S S' : Type*} [CommRing R] [CommRing A] [CommRing D]
  [Bialgebra R A] [Bialgebra R D] [CommRing S] [CommRing S'] [Algebra R S] [Algebra R S']
/-- Changing the coefficient algebra respects the group law on points. -/
def postCharacter (f : S →ₐ[R] S') : WithConv (A →ₐ[R] S) →* WithConv (A →ₐ[R] S') where
  toFun s := toConv (f.comp s.ofConv)
  map_one' := WithConv.ext <| AlgHom.ext fun a ↦ f.commutes (counit a)
  map_mul' x y := WithConv.ext (AlgHom.comp_convMul_distrib f x y)
theorem postCharacter_injective (f : S →ₐ[R] S') (hf : Function.Injective f) :
    Function.Injective (postCharacter (A := A) f) :=
  fun _ _ h ↦ WithConv.ext <| AlgHom.ext fun a ↦ hf (congrArg (fun z : WithConv (A →ₐ[R] S') ↦ z a) h)
section Generic
variable {R K L A D : Type u} [CommRing R] [IsDomain R] [Field K] [Field L]
  [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [IsAlgClosed L] [CommRing A] [CommRing D] [Algebra R A] [Module.Flat R A]
omit [IsDomain R] in
/-- Evaluation at all geometric generic points detects equality in a flat
integral algebra with étale generic fiber. -/
theorem generic_evaluation_ext [Algebra.Etale K (K ⊗[R] A)] {a b : A}
    (h : ∀ x : A →ₐ[R] L, x a = x b) : a = b := by
  apply Algebra.TensorProduct.includeRight_injective (A := K) (IsFractionRing.injective R K)
  apply Kummer.EtaleCoordinates.ext (K := K) (L := L)
  intro x
  exact h ((AlgHom.liftEquiv R K A L).symm x)
omit [Module.Flat R A] [IsAlgClosed L] [IsDomain R] in
/-- A geometric character with Galois-fixed values in a finite integral
algebra is an integral section over an integrally closed base. -/
theorem character_of_fixed [IsGalois K L] [IsIntegrallyClosed R] [Module.Finite R A]
    (x : A →ₐ[R] L) (hx : ∀ (g : Gal(L/K)) a, g (x a) = x a) :
    ∃ s : A →ₐ[R] R, (Algebra.ofId R L).comp s = x := by
  let j := Algebra.ofId R L
  have hj : Function.Injective j := by
    rw [show (j : R → L) = (algebraMap K L) ∘ (algebraMap R K) from funext (IsScalarTower.algebraMap_apply R K L)]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  have h (a : A) : x a ∈ j.range := by
    obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (x a)).mpr (fun g ↦ hx g a)
    have hi : IsIntegral R (algebraMap K L b) := hb ▸ IsIntegral.map x (Algebra.IsIntegral.isIntegral a)
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp hi)
    exact ⟨r, (IsScalarTower.algebraMap_apply R K L r).trans ((congrArg (algebraMap K L) hr).trans hb)⟩
  let e := AlgEquiv.ofInjective j hj
  let s := e.symm.toAlgHom.comp (x.codRestrict j.range h)
  exact ⟨s, AlgHom.ext (fun a ↦ congrArg Subtype.val (e.apply_symm_apply (⟨x a, h a⟩ : j.range)))⟩
end Generic
section Product
variable {R K A D : Type*} [CommRing R] [CommRing K] [CommRing A] [CommRing D]
  [Algebra R K] [Algebra R A] [Algebra R D]
end Product
section Cosets
variable {R K L A D : Type u} [CommRing R] [IsDomain R] [Field K] [Field L]
  [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [IsAlgClosed L] [CommRing A] [CommRing D] [Bialgebra R A] [Bialgebra R D]
  [Module.Flat R A] [Module.Flat R D]
variable [IsGalois K L] [Module.Finite R A] [Algebra.Etale K (K ⊗[R] A)]
    [Algebra.Etale K (K ⊗[R] D)] {P : Type*} [CommMonoid P]
variable [IsPrincipalIdealRing R] [Coalgebra.IsCocomm R A]
end Cosets
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian
