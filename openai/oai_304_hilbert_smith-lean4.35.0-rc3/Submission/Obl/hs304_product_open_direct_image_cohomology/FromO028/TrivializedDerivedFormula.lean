-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/TrivializedDerivedFormula.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.ProductFiniteCohomology
import Submission.Lib.HS304DerivedSheaves.SheafComposition

/-! Transport of the actual product formula through a specified trivialization. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Submission.Lib.HS304DerivedSheaves

namespace SingularProduct

open Submission.Lib.HS304TestTopology Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304Transgression.CupProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (K : Type) [Field K] {X : TopCat.{0}} (F B : TopCat.{0})
    [hDX : HasDerivedCategory.{1} (TopCat.Sheaf (ModuleCat.{0} K) X)]
    [hDP : HasDerivedCategory.{1} (TopCat.Sheaf (ModuleCat.{0} K) (TopCat.of (F × B)))]
    [HasDerivedCategory.{1} (TopCat.Sheaf (ModuleCat.{0} K) B)]

abbrev constantDirectImage (q : X ⟶ B) :=
  (TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).rightDerivedFunctorPlus.obj
    ((DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) 0).obj
      (constantModuleSheaf K (ModuleCat.of K K) X))

/-- A homeomorphism over the base identifies the chosen direct images using
the accepted composition comparison and the canonical coefficient-one map. -/
def trivializedConstantDirectImageIso (q : X ⟶ B) (e : X ≃ₜ F × B)
    (he : ∀ x, (e x).2 = q x) :
    constantDirectImage K B q ≅ productDerivedConstant K F B := by
  let e' : X ≅ TopCat.of (F × B) := TopCat.isoOfHomeo e
  have hcomp : e'.hom ≫ compactProductProjection F B = q := by
    ext x
    exact he x
  have : IsIso (canonicalConstantDerivedPush K (ModuleCat.of K K) e'.hom) :=
    canonicalConstantDerivedPush_isIso_of_iso K (ModuleCat.of K K) e'
  exact eqToIso (congrArg (fun a : X ⟶ B => constantDirectImage K B a) hcomp.symm) ≪≫
    (derivedPushforwardCompIso K e'.hom (compactProductProjection F B)).app
      ((DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) 0).obj
        (constantModuleSheaf K (ModuleCat.of K K) X)) ≪≫
    (TopCat.Sheaf.pushforward (ModuleCat.{0} K) (compactProductProjection F B)).rightDerivedFunctorPlus.mapIso
      (asIso (canonicalConstantDerivedPush K (ModuleCat.of K K) e'.hom)).symm

variable [TopologicalSpace.MetrizableSpace F] [TopologicalSpace.MetrizableSpace B]
    [DivisibleBy K ℤ] (hF : HasContractibleOpenBasis F) (hB : HasContractibleOpenBasis B)

include hF hB hDX hDP

def derivedTrivializedCohomologyIso (q : X ⟶ B) (e : X ≃ₜ F × B)
    (he : ∀ x, (e x).2 = q x) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor (TopCat.Sheaf (ModuleCat.{0} K) B) (n : ℤ)).obj
        (constantDirectImage K B q) ≅
      constantModuleSheaf K ((cochainComplex K (TopCat.toSSet.obj F)).homology n) B :=
  (DerivedCategory.Plus.homologyFunctor (TopCat.Sheaf (ModuleCat.{0} K) B) (n : ℤ)).mapIso
      (trivializedConstantDirectImageIso K (X := X) F B q e he) ≪≫
    derivedProductCohomologyIso K F B hF hB n

theorem derivedTrivializedCohomology_vanishing (q : X ⟶ B) (e : X ≃ₜ F × B)
    (he : ∀ x, (e x).2 = q x)
    (d : ℕ) (hbound : ∀ n : ℕ, d ≤ n →
      IsZero ((cochainComplex K (TopCat.toSSet.obj F)).homology n))
    (i : ℤ) (hi : i < 0 ∨ (d : ℤ) ≤ i) :
    IsZero ((DerivedCategory.Plus.homologyFunctor (TopCat.Sheaf (ModuleCat.{0} K) B) i).obj
      (constantDirectImage K B q)) := by
  let e' := @trivializedConstantDirectImageIso K _ X F B hDX hDP _ q e he
  exact IsZero.of_iso (derivedProductCohomology_vanishing K F B hF hB d hbound i hi)
    ((DerivedCategory.Plus.homologyFunctor (TopCat.Sheaf (ModuleCat.{0} K) B) i).mapIso e')

end

end SingularProduct

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
