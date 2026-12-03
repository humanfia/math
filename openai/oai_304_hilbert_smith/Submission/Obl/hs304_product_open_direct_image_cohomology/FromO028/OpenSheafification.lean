-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/OpenSheafification.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.PresheafLocalExactness
import Submission.Lib.HS304TestTopology.OpenExtension
import Mathlib.CategoryTheory.Sites.CoverLifting

/-! Actual open restriction commutes with sheafification, including its unit. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

/-- The image-open functor of an open map lifts covers. -/
theorem openImage_isCocontinuous {X Y : TopCat.{0}} (f : X ⟶ Y) (hf : IsOpenMap f) :
    hf.functor.IsCocontinuous (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology Y) := by
  apply (hf.adjunction.isCocontinuous_iff_coverPreserving
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).mpr
  exact coverPreserving_opens_map f

def openPresheafRestriction (R : Type) [Ring R] {X Y : TopCat.{0}}
    (f : X ⟶ Y) (hf : IsOpenEmbedding f) :
    TopCat.Presheaf (ModuleCat.{0} R) Y ⥤ TopCat.Presheaf (ModuleCat.{0} R) X :=
  (Functor.whiskeringLeft (Opens X)ᵒᵖ (Opens Y)ᵒᵖ (ModuleCat.{0} R)).obj hf.functor.op

/-- This is the comparison for the actual naive restriction and the chosen
sheafification functor, rather than an unrelated sheaf isomorphism. -/
def openSheafificationIso (R : Type) [Ring R] {X Y : TopCat.{0}}
    (f : X ⟶ Y) (hf : IsOpenEmbedding f) :
    openPresheafRestriction R f hf ⋙ moduleSheafification R X ≅
      moduleSheafification R Y ⋙ hf.sheafPullback (ModuleCat.{0} R) := by
  letI := hf.functor_isContinuous
  letI := openImage_isCocontinuous f hf.isOpenMap
  exact hf.functor.pushforwardContinuousSheafificationCompatibility (ModuleCat.{0} R)
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)

theorem openSheafificationIso_unit (R : Type) [Ring R] {X Y : TopCat.{0}}
    (f : X ⟶ Y) (hf : IsOpenEmbedding f)
    (P : TopCat.Presheaf (ModuleCat.{0} R) Y) :
    CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        ((openPresheafRestriction R f hf).obj P) ≫
        ((openSheafificationIso R f hf).hom.app P).hom =
      Functor.whiskerLeft hf.functor.op
        (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) P) := by
  letI := hf.functor_isContinuous
  letI := openImage_isCocontinuous f hf.isOpenMap
  exact hf.functor.toSheafify_pullbackSheafificationCompatibility (ModuleCat.{0} R)
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) P

end

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
