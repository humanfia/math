-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.ModuleSheafColimits
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.Topology.Sheaves.Functors

/-!
# Restriction of coefficients for module-valued sheaves

Restriction of scalars is both a left and a right adjoint on sheaves.
It therefore preserves kernels and algebraic sheaf coproducts. The left
adjunction is obtained directly from restriction/coextension of modules,
since both functors preserve the sheaf condition.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R S : Type} [Field R] [Field S]

/-- Regard an `S`-module sheaf as an `R`-module sheaf. -/
def moduleSheafRestrictScalars (f : R →+* S) (X : TopCat.{0}) :
    TopCat.Sheaf (ModuleCat.{0} S) X ⥤ TopCat.Sheaf (ModuleCat.{0} R) X :=
  sheafCompose (Opens.grothendieckTopology X) (ModuleCat.restrictScalars f)

/-- Coextension of coefficients, performed sectionwise. -/
def moduleSheafCoextendScalars (f : R →+* S) (X : TopCat.{0}) :
    TopCat.Sheaf (ModuleCat.{0} R) X ⥤ TopCat.Sheaf (ModuleCat.{0} S) X :=
  sheafCompose (Opens.grothendieckTopology X) (ModuleCat.coextendScalars f)

/-- The module restriction/coextension adjunction restricts to the full
subcategories of sheaves, without applying sheafification. -/
def moduleSheafRestrictCoextendAdj (f : R →+* S) (X : TopCat.{0}) :
    moduleSheafRestrictScalars f X ⊣ moduleSheafCoextendScalars f X :=
  Adjunction.restrictFullyFaithful
    ((ModuleCat.restrictCoextendScalarsAdj f).whiskerRight (Opens X)ᵒᵖ)
    (fullyFaithfulSheafToPresheaf _ _) (fullyFaithfulSheafToPresheaf _ _)
    (Iso.refl _) (Iso.refl _)

scoped instance moduleSheafRestrictScalars_isLeftAdjoint (f : R →+* S) (X : TopCat.{0}) :
    (moduleSheafRestrictScalars f X).IsLeftAdjoint :=
  (moduleSheafRestrictCoextendAdj f X).isLeftAdjoint

scoped instance moduleSheafRestrictScalars_isRightAdjoint (f : R →+* S) (X : TopCat.{0}) :
    (moduleSheafRestrictScalars f X).IsRightAdjoint := by
  change (sheafCompose (Opens.grothendieckTopology X)
    (ModuleCat.restrictScalars f)).IsRightAdjoint
  infer_instance

scoped instance moduleSheafRestrictScalars_preservesColimits (f : R →+* S) (X : TopCat.{0}) :
    PreservesColimits (moduleSheafRestrictScalars f X) := by infer_instance

scoped instance moduleSheafRestrictScalars_preservesLimits (f : R →+* S) (X : TopCat.{0}) :
    PreservesLimits (moduleSheafRestrictScalars f X) := by infer_instance

/-- Sectionwise restriction of coefficients commutes with direct image. -/
def moduleSheafRestrictScalarsPushforwardIso (f : R →+* S)
    {X Y : TopCat.{0}} (g : X ⟶ Y) :
    TopCat.Sheaf.pushforward (ModuleCat.{0} S) g ⋙ moduleSheafRestrictScalars f Y ≅
      moduleSheafRestrictScalars f X ⋙ TopCat.Sheaf.pushforward (ModuleCat.{0} R) g :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

end

end Submission.Lib.HS304SheafCharacters
