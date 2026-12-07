-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/ProductDerivedFormula.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.ProductCochainLocalComparison
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularDerivedGlobalComparison

/-! The actual derived constant-coefficient direct image of a product projection. -/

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

/-- Literal fibre cochains, with the canonical constant sheaf in each degree. -/
def constantFibreSheafComplex : CochainComplex (TopCat.Sheaf (ModuleCat.{0} K) B) ℕ :=
  ((constantSheaf (Opens.grothendieckTopology B) (ModuleCat.{0} K)).mapHomologicalComplex
    (.up ℕ)).obj (cochainComplex K (TopCat.toSSet.obj F))

def productPushCochainComplex : CochainComplex (TopCat.Sheaf (ModuleCat.{0} K) B) ℕ :=
  ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) (compactProductProjection F B)).mapHomologicalComplex
    (.up ℕ)).obj (sheafComplex K (TopCat.of (F × B)))

/-- The actual sheafification counit, rather than a chosen isomorphism of stalks. -/
def productSheafificationCounitIso :
    ((moduleSheafification K B).mapHomologicalComplex (.up ℕ)).obj
        (productSheafCochainPresheafComplex K F B) ≅ productPushCochainComplex K F B :=
  (NatIso.mapHomologicalComplex
    (asIso (sheafificationAdjunction (Opens.grothendieckTopology B) (ModuleCat.{0} K)).counit)
    (.up ℕ)).app (productPushCochainComplex K F B)

/-- The normalized projection pullback followed by the actual sheafification counit. -/
def productComparisonMap : constantFibreSheafComplex K F B ⟶ productPushCochainComplex K F B :=
  sheafifiedComparisonMap K F B ≫ (productSheafificationCounitIso K F B).hom

theorem productComparisonMap_quasiIso
    [TopologicalSpace.MetrizableSpace F] [TopologicalSpace.MetrizableSpace B]
    [DivisibleBy K ℤ] (hB : HasContractibleOpenBasis B) :
    QuasiIso (productComparisonMap K F B) := by
  have := sheafifiedComparisonMap_quasiIso K F B hB
  dsimp only [productComparisonMap]
  infer_instance

def constantFibreSheafPlusComplex : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{0} K) B) :=
  nonnegativeComplexPlus.obj (constantFibreSheafComplex K F B)

variable [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) (TopCat.of (F × B)))]
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) B)]

theorem singularResolution_pushDerivedUnit_isIso
    [TopologicalSpace.MetrizableSpace F] [TopologicalSpace.MetrizableSpace B] :
    IsIso ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) (compactProductProjection F B)).rightDerivedFunctorPlusUnit.app (sheafPlusComplex K (TopCat.of (F × B)))) := by
  exact flasque_pushforward_rightDerivedFunctorPlusUnit_isIso (TopCat.of (F × B))
    (compactProductProjection F B) _ (sheafPlusComplex_isFlasque (TopCat.of (F × B)) K)

/-- The chosen derived pushforward of the canonical constant coefficient complex
is computed by the actual constant sheaf complex of literal fibre cochains.
The comparison uses the specified projection pullback, counit, derived unit,
and coefficient-one resolution augmentation. -/
def derivedProductComparisonIso
    [TopologicalSpace.MetrizableSpace F] [TopologicalSpace.MetrizableSpace B]
    [DivisibleBy K ℤ] (hF : HasContractibleOpenBasis F) (hB : HasContractibleOpenBasis B) :
    DerivedCategory.Plus.Q.obj (constantFibreSheafPlusComplex K F B) ≅
      (TopCat.Sheaf.pushforward (ModuleCat.{0} K) (compactProductProjection F B)).rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor
            (TopCat.Sheaf (ModuleCat.{0} K) (TopCat.of (F × B))) 0).obj
              (constantModuleSheaf K (ModuleCat.of K K) (TopCat.of (F × B)))) := by
  have : QuasiIso (productComparisonMap K F B) := productComparisonMap_quasiIso K F B hB
  have hq : CochainComplex.Plus.quasiIso _
      (nonnegativeComplexPlus.map (productComparisonMap K F B)) := by
    change QuasiIso (HomologicalComplex.extendMap (productComparisonMap K F B)
      (ComplexShape.embeddingUpIntGE 0))
    infer_instance
  have : IsIso (DerivedCategory.Plus.Q.map
      (nonnegativeComplexPlus.map (productComparisonMap K F B))) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hq
  have := singularResolution_pushDerivedUnit_isIso K F B
  exact asIso (DerivedCategory.Plus.Q.map
      (nonnegativeComplexPlus.map (productComparisonMap K F B))) ≪≫
    DerivedCategory.Plus.Q.mapIso (mapNonnegativeComplexPlusIso
      (TopCat.Sheaf.pushforward (ModuleCat.{0} K) (compactProductProjection F B))
      (sheafComplex K (TopCat.of (F × B)))).symm ≪≫
    asIso ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) (compactProductProjection F B)).rightDerivedFunctorPlusUnit.app (sheafPlusComplex K (TopCat.of (F × B)))) ≪≫
    (TopCat.Sheaf.pushforward (ModuleCat.{0} K) (compactProductProjection F B)).rightDerivedFunctorPlus.mapIso
        (derivedConstantResolutionIso K (TopCat.of (F × B)) (hF.prod hB)).symm

end

end SingularProduct

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
