import Submission.Lib.HS304CoefficientSheaf.Basic
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_product_open_direct_image_cohomology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304CoefficientSheaf

noncomputable section

/-- Arbitrary module coefficients in the constant presheaf give constant functions. -/
def constantCoefficientsMap (R : Type) [Ring R] (A : ModuleCat.{0} R) (X : TopCat.{0}) :
    (Functor.const (Opens X)ᵒᵖ).obj A ⟶ locallyConstantModulePresheaf R A X where
  app _ := ModuleCat.ofHom (LocallyConstant.constₗ R)
  naturality := by intros; rfl

/-- The constant-function map identifies sections locally, even on empty opens. -/
theorem constantCoefficientsMap_locallyInjective (R : Type) [Ring R]
    (A : ModuleCat.{0} R) (X : TopCat.{0}) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
      (constantCoefficientsMap R A X) where
  equalizerSieve_mem {U} a b hab := by
    intro x hx
    have heq : a = b := congrArg (fun f : LocallyConstant U.unop A => f ⟨x, hx⟩) hab
    exact ⟨U.unop, 𝟙 _, heq, hx⟩

/-- Local constancy gives local lifts from the constant presheaf. -/
theorem constantCoefficientsMap_locallySurjective (R : Type) [Ring R]
    (A : ModuleCat.{0} R) (X : TopCat.{0}) :
    TopCat.Presheaf.IsLocallySurjective (constantCoefficientsMap R A X) := by
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U f x hx
  change LocallyConstant U A at f
  obtain ⟨V, hV, hxV, hconst⟩ :=
    (show LocallyConstant U A from f).isLocallyConstant.exists_open ⟨x, hx⟩
  let W : Opens X := ⟨Subtype.val '' V, U.isOpen.isOpenMap_subtype_val _ hV⟩
  have hWU : W ≤ U := by rintro _ ⟨z, hz, rfl⟩; exact z.2
  refine ⟨W, hWU, ⟨f ⟨x, hx⟩, ?_⟩, ⟨⟨x, hx⟩, hxV, rfl⟩⟩
  apply LocallyConstant.ext
  rintro ⟨y, z, hz, he⟩
  change f ⟨x, hx⟩ = f ⟨y, hWU ⟨z, hz, he⟩⟩
  have hez : z = (⟨y, hWU ⟨z, hz, he⟩⟩ : U) := Subtype.ext he
  rw [← hez]
  exact (hconst z hz).symm

/-- The actual constant sheaf with any module as coefficient is its locally
constant function sheaf. -/
def constantCoefficientsIso (R : Type) [Ring R] (A : ModuleCat.{0} R) (X : TopCat.{0}) :
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} R)).obj A ≅
      locallyConstantModuleSheaf R A X := by
  letI := constantCoefficientsMap_locallyInjective R A X
  letI : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      (constantCoefficientsMap R A X) := constantCoefficientsMap_locallySurjective R A X
  have h := (Opens.grothendieckTopology X).W_of_isLocallyBijective
    (constantCoefficientsMap R A X)
  haveI : IsIso ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} R)).map
      (constantCoefficientsMap R A X)) := ((Opens.grothendieckTopology X).W_iff _).mp h
  exact asIso ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} R)).map
      (constantCoefficientsMap R A X)) ≪≫
    asIso ((sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{0} R)).counit.app
      (locallyConstantModuleSheaf R A X))

end

end Submission.Obl.hs304_product_open_direct_image_cohomology
