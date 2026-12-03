-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/SingularCochainRestriction.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainSupport
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.OpenSheafification

/-! Restriction of the actual singular-cochain presheaf and sheaf to an open subset. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Simplicial

namespace SingularCochainSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (R : Type) [CommRing R] (X : TopCat.{0}) (U : Opens X)

/-- The section domains of naive restriction and of the subspace agree
by the canonical image homeomorphism. -/
def openSectionHomeomorph (V : Opens (TopCat.of U)) :
    V ≃ₜ U.isOpenEmbedding.functor.obj V :=
  U.isOpenEmbedding.isEmbedding.homeomorphImage (V : Set U)

/-- Open restriction of all singular cochains is the singular-cochain
presheaf of the open subspace, with its actual restriction maps. -/
def cochainRestrictionIso (n : ℕ) :
    (openPresheafRestriction R U.inclusion' U.isOpenEmbedding).obj (presheaf R X n) ≅
      presheaf R (TopCat.of U) n :=
  NatIso.ofComponents
    (fun V => (HomologicalComplex.eval (ModuleCat.{0} R) (.up ℕ) n).mapIso
      ((SingularSheaf.cochainFunctor R).mapIso
        ((TopCat.toSSet.mapIso (TopCat.isoOfHomeo (openSectionHomeomorph X U V.unop))).op)))
    (by
      intro V W i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      funext σ
      apply congrArg c
      apply ULift.ext
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro z
      apply Subtype.ext
      rfl)

/-- The actual sheafification over the subspace agrees with the naive
restriction of the ambient singular-cochain sheaf. -/
def cochainSheafRestrictionIso (n : ℕ) :
    (moduleSheafification R (TopCat.of U)).obj (presheaf R (TopCat.of U) n) ≅
      (U.isOpenEmbedding.sheafPullback (ModuleCat.{0} R)).obj
        ((moduleSheafification R X).obj (presheaf R X n)) :=
  (moduleSheafification R (TopCat.of U)).mapIso (cochainRestrictionIso R X U n).symm ≪≫
    (openSheafificationIso R U.inclusion' U.isOpenEmbedding).app (presheaf R X n)

/-- The open-subspace comparison respects the specified sheafification
unit, so it transports actual cochains rather than an arbitrary scalar. -/
theorem cochainSheafRestrictionIso_unit (n : ℕ) :
    CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of U))
        (presheaf R (TopCat.of U) n) ≫ (cochainSheafRestrictionIso R X U n).hom.hom =
      (cochainRestrictionIso R X U n).inv ≫
        Functor.whiskerLeft U.isOpenEmbedding.functor.op
          (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (presheaf R X n)) := by
  change CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of U))
        (presheaf R (TopCat.of U) n) ≫
      CategoryTheory.sheafifyMap (Opens.grothendieckTopology (TopCat.of U))
        (cochainRestrictionIso R X U n).inv ≫
      ((openSheafificationIso R U.inclusion' U.isOpenEmbedding).hom.app
        (presheaf R X n)).hom = _
  rw [← Category.assoc, ← CategoryTheory.toSheafify_naturality, Category.assoc,
    openSheafificationIso_unit]

end

end SingularCochainSheaf

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
