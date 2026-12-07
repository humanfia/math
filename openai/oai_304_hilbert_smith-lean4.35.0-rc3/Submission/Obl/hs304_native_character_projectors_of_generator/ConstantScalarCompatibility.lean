-- Adapted from this LOT tree, obligation o215, session x0775, commit 9ea454d.
-- Original source: Submission/Obl/hs304_canonical_orbit_spectral_forms/ConstantScalarCompatibility.lean.
-- Earlier source attributions are retained below.
-- Adapted from this LOT tree, o004/x0111, commit 23dc94aa2ee1,
-- Submission/Obl/hs304_local_exclusion/ConstantScalarCompatibility.lean.
import Submission.Lib.HS304SheafCharacters.SheafCharacters
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! Canonical constant/locally-constant coefficient comparisons intertwine
actual scalar multiplication. -/

namespace Submission.Obl.hs304_native_character_projectors_of_generator.Character

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

variable (K : Type) [Field K] (X : TopCat.{0})

/-- The constant-presheaf comparison intertwines the actual coefficient scalar. -/
theorem constantToLocallyConstant_scalar (a : K) :
    (Functor.const (Opens X)ᵒᵖ).map (a • 𝟙 (ModuleCat.of K K)) ≫
        constantToLocallyConstant K X =
      constantToLocallyConstant K X ≫ (a • 𝟙 (locallyConstantModulePresheaf K X)) := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  apply LocallyConstant.ext
  intro x
  rfl

/-- The sheafification comparison respects scalar coefficients canonically. -/
theorem canonicalConstantToLocallyConstant_scalar (a : K) :
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).map
        (a • 𝟙 (ModuleCat.of K K)) ≫ canonicalConstantToLocallyConstant K X =
      canonicalConstantToLocallyConstant K X ≫ (a • 𝟙 (locallyConstantModuleSheaf K X)) := by
  apply ObjectProperty.hom_ext
  change sheafifyMap (Opens.grothendieckTopology X)
      ((Functor.const (Opens X)ᵒᵖ).map (a • 𝟙 (ModuleCat.of K K))) ≫
        sheafifyLift (Opens.grothendieckTopology X) (constantToLocallyConstant K X)
          (locallyConstantModuleSheaf K X).property =
    sheafifyLift (Opens.grothendieckTopology X) (constantToLocallyConstant K X)
      (locallyConstantModuleSheaf K X).property ≫ (a • 𝟙 (locallyConstantModulePresheaf K X))
  apply sheafify_hom_ext (Opens.grothendieckTopology X) _ _
    (locallyConstantModuleSheaf K X).property
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc,
    toSheafify_sheafifyLift, ← Category.assoc, toSheafify_sheafifyLift]
  exact constantToLocallyConstant_scalar K X a

/-- The actual comparison isomorphism has the same scalar intertwining square. -/
theorem constantSheafLocallyConstantIso_scalar (a : K) :
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).map
        (a • 𝟙 (ModuleCat.of K K)) ≫ (constantSheafLocallyConstantIso K X).hom =
      (constantSheafLocallyConstantIso K X).hom ≫ (a • 𝟙 (locallyConstantModuleSheaf K X)) :=
  canonicalConstantToLocallyConstant_scalar K X a

variable {R : Type} [Field R]

/-- Restriction of coefficients retains this exact scalar square. The scalar
on the real coefficient object is the restriction of the original complex map. -/
theorem restrictedConstantSheafLocallyConstantIso_scalar (f : R →+* K) (a : K) :
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} R)).map
        ((ModuleCat.restrictScalars f).map (a • 𝟙 (ModuleCat.of K K))) ≫
          (restrictedConstantSheafLocallyConstantIso K X f).hom =
      (restrictedConstantSheafLocallyConstantIso K X f).hom ≫
        (moduleSheafRestrictScalars f X).map (a • 𝟙 (locallyConstantModuleSheaf K X)) := by
  let S := moduleSheafRestrictScalars f X
  let m := (constantCommuteCompose (Opens.grothendieckTopology X)
    (ModuleCat.restrictScalars f)).app (ModuleCat.of K K)
  have hn := (constantCommuteCompose (Opens.grothendieckTopology X)
    (ModuleCat.restrictScalars f)).inv.naturality (a • 𝟙 (ModuleCat.of K K))
  change (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} R)).map
    ((ModuleCat.restrictScalars f).map (a • 𝟙 (ModuleCat.of K K))) ≫ m.inv =
      m.inv ≫ S.map ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).map
        (a • 𝟙 (ModuleCat.of K K))) at hn
  change _ ≫ (m.inv ≫ S.map (constantSheafLocallyConstantIso K X).hom) =
    (m.inv ≫ S.map (constantSheafLocallyConstantIso K X).hom) ≫ _
  rw [← Category.assoc, hn, Category.assoc, ← S.map_comp,
    constantSheafLocallyConstantIso_scalar, S.map_comp, Category.assoc]

end
end Submission.Obl.hs304_native_character_projectors_of_generator.Character
