-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/ProductDerivedCohomology.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.ProductDerivedFormula

/-! Actual constant cohomology sheaves of a product direct image. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
open scoped Submission.Lib.HS304DerivedSheaves

namespace SingularProduct

open SingularCochainSheaf Submission.Lib.HS304TestTopology
open Submission.Lib.HS304Transgression.CupProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (K : Type) [Field K] (F B : TopCat.{0})

scoped instance moduleConstantSheaf_preservesHomology :
    (constantSheaf (Opens.grothendieckTopology B) (ModuleCat.{0} K)).PreservesHomology := by
  change ((Functor.const (Opens B)ᵒᵖ : ModuleCat.{0} K ⥤ _) ⋙
    presheafToSheaf (Opens.grothendieckTopology B) (ModuleCat.{0} K)).PreservesHomology
  infer_instance

/-- Constant sheaves preserve the actual homology of the fibre cochain complex. -/
def constantFibreSheafHomologyIso (n : ℕ) :
    (constantFibreSheafComplex K F B).homology n ≅
      constantModuleSheaf K ((cochainComplex K (TopCat.toSSet.obj F)).homology n) B :=
  ((cochainComplex K (TopCat.toSSet.obj F)).sc n).mapHomologyIso
    (constantSheaf (Opens.grothendieckTopology B) (ModuleCat.{0} K))

variable [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) (TopCat.of (F × B)))]
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) B)]

/-- The chosen direct image of the canonical constant coefficient complex. -/
abbrev productDerivedConstant :=
  (TopCat.Sheaf.pushforward (ModuleCat.{0} K) (compactProductProjection F B)).rightDerivedFunctorPlus.obj
    ((DerivedCategory.Plus.singleFunctor
      (TopCat.Sheaf (ModuleCat.{0} K) (TopCat.of (F × B))) 0).obj
        (constantModuleSheaf K (ModuleCat.of K K) (TopCat.of (F × B))))

def sheafPlusQHomologyIso (L : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{0} K) B))
    (i : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (TopCat.Sheaf (ModuleCat.{0} K) B) i).obj
        (DerivedCategory.Plus.Q.obj L) ≅ L.obj.homology i :=
  (DerivedCategory.homologyFunctor (TopCat.Sheaf (ModuleCat.{0} K) B) i).mapIso
      ((DerivedCategory.Plus.QCompιIso (TopCat.Sheaf (ModuleCat.{0} K) B)).app L) ≪≫
    (DerivedCategory.homologyFunctorFactors (TopCat.Sheaf (ModuleCat.{0} K) B) i).app L.obj

variable [TopologicalSpace.MetrizableSpace F] [TopologicalSpace.MetrizableSpace B]
    [DivisibleBy K ℤ] (hF : HasContractibleOpenBasis F) (hB : HasContractibleOpenBasis B)

include hF hB

/-- In every nonnegative degree, the actual derived direct image has the
canonical constant sheaf of literal singular fibre cohomology. -/
def derivedProductCohomologyIso (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor (TopCat.Sheaf (ModuleCat.{0} K) B) (n : ℤ)).obj
        (productDerivedConstant K F B) ≅
      constantModuleSheaf K ((cochainComplex K (TopCat.toSSet.obj F)).homology n) B :=
  (DerivedCategory.Plus.homologyFunctor (TopCat.Sheaf (ModuleCat.{0} K) B) (n : ℤ)).mapIso
      (derivedProductComparisonIso K F B hF hB).symm ≪≫
    sheafPlusQHomologyIso K B (constantFibreSheafPlusComplex K F B) (n : ℤ) ≪≫
    (constantFibreSheafComplex K F B).extendHomologyIso
      (ComplexShape.embeddingUpIntGE 0) (by simp) ≪≫
    constantFibreSheafHomologyIso K F B n

theorem derivedProductCohomology_isConstant (n : ℕ) :
    Sheaf.IsConstant (Opens.grothendieckTopology B)
      ((DerivedCategory.Plus.homologyFunctor
        (TopCat.Sheaf (ModuleCat.{0} K) B) (n : ℤ)).obj (productDerivedConstant K F B)) :=
  Sheaf.isConstant_of_iso (Opens.grothendieckTopology B)
    (derivedProductCohomologyIso K F B hF hB n)

theorem derivedProductCohomology_negative (i : ℤ) (hi : i < 0) :
    IsZero ((DerivedCategory.Plus.homologyFunctor
      (TopCat.Sheaf (ModuleCat.{0} K) B) i).obj (productDerivedConstant K F B)) := by
  apply ((DerivedCategory.Plus.homologyFunctor
    (TopCat.Sheaf (ModuleCat.{0} K) B) i).mapIso
      (derivedProductComparisonIso K F B hF hB).symm ≪≫
    sheafPlusQHomologyIso K B (constantFibreSheafPlusComplex K F B) i).isZero_iff.mpr
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
  apply HomologicalComplex.extend_exactAt
  intro n hn
  simp only [ComplexShape.embeddingUpIntGE_f, zero_add] at hn
  omega

/-- A literal fibre cohomology bound gives a bound for the actual cohomology
sheaves of the projection, including all negative degrees. -/
theorem derivedProductCohomology_vanishing
    (d : ℕ) (hbound : ∀ n : ℕ, d ≤ n →
      IsZero ((cochainComplex K (TopCat.toSSet.obj F)).homology n))
    (i : ℤ) (hi : i < 0 ∨ (d : ℤ) ≤ i) :
    IsZero ((DerivedCategory.Plus.homologyFunctor
      (TopCat.Sheaf (ModuleCat.{0} K) B) i).obj (productDerivedConstant K F B)) := by
  rcases hi with hi | hi
  · exact derivedProductCohomology_negative K F B hF hB i hi
  · cases i with
    | ofNat n =>
      apply (derivedProductCohomologyIso K F B hF hB n).isZero_iff.mpr
      exact (constantSheaf (Opens.grothendieckTopology B) (ModuleCat.{0} K)).map_isZero
        (hbound n (Int.ofNat_le.mp hi))
    | negSucc n => omega

end

end SingularProduct

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
