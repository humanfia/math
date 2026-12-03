-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/SingularDerivedGlobalComparison.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainPlusResolution
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainGlobalComparison
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.FlasqueDerivedGlobalSections

/-! Literal singular cochains compute the chosen derived global sections
of the canonical constant sheaf on metrizable locally contractible spaces. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits
open scoped Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
open scoped Submission.Lib.HS304SheafCharacters

namespace SingularCochainSheaf

open Submission.Lib.HS304SheafCharacters
open Submission.Lib.HS304Transgression.CupProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (K : Type) [Field K] (X : TopCat.{0})

/-- The accepted literal singular cochain complex, extended by zero. -/
abbrev nativeSingularPlusComplex : CochainComplex.Plus (ModuleCat.{0} K) :=
  nonnegativeComplexPlus.obj (cochainComplex K (TopCat.toSSet.obj X))

/-- Degreewise global sections commute with the specified extension by zero. -/
def globalSheafPlusComparison :
    (moduleSheafGlobalSections X).mapCochainComplexPlus.obj (sheafPlusComplex K X) ≅
      nonnegativeComplexPlus.obj (globalSheafComplex K X) :=
  mapNonnegativeComplexPlusIso (moduleSheafGlobalSections X) (sheafComplex K X)

variable [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) X)]
    [HasDerivedCategory (ModuleCat.{0} K)]

/-- The invertible image of the specified coefficient-one augmentation. -/
def derivedConstantResolutionIso
    (hX : Submission.Lib.HS304TestTopology.HasContractibleOpenBasis X) :
    (DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) 0).obj
        (Submission.Lib.HS304TestTopology.constantModuleSheaf K (ModuleCat.of K K) X) ≅
      DerivedCategory.Plus.Q.obj (sheafPlusComplex K X) := by
  have : IsIso (DerivedCategory.Plus.Q.map (plusResolutionMap K X)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _
      (plusResolutionMap_quasiIso X K hX)
  exact (Submission.Lib.HS304TestTopology.degreeZeroComparison K X _).symm ≪≫
    asIso (DerivedCategory.Plus.Q.map (plusResolutionMap K X))

/-- This comparison uses the actual total right-derived unit on the
actual singular-cochain sheaf resolution. -/
theorem singularResolution_globalDerivedUnit_isIso
    [TopologicalSpace.MetrizableSpace X] :
    IsIso ((moduleSheafGlobalSections X).rightDerivedFunctorPlusUnit.app
      (sheafPlusComplex K X)) := by
  exact flasque_globalSections_rightDerivedFunctorPlusUnit_isIso X _
    (sheafPlusComplex_isFlasque X K)

/-- Literal singular cochains identify with the chosen derived global
sections of the canonical constant sheaf. Every factor is the specified
unit or its invertible image, including the coefficient-one augmentation. -/
def derivedSingularComparisonIso
    [TopologicalSpace.MetrizableSpace X] [DivisibleBy K ℤ]
    (hX : Submission.Lib.HS304TestTopology.HasContractibleOpenBasis X) :
    DerivedCategory.Plus.Q.obj (nativeSingularPlusComplex K X) ≅
      (moduleSheafGlobalSections X).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) 0).obj
          (Submission.Lib.HS304TestTopology.constantModuleSheaf K (ModuleCat.of K K) X)) := by
  have : QuasiIso (nativeGlobalComparisonMap X K) := nativeGlobalComparisonMap_quasiIso X K
  have hq : CochainComplex.Plus.quasiIso _
      (nonnegativeComplexPlus.map (nativeGlobalComparisonMap X K)) := by
    change QuasiIso (HomologicalComplex.extendMap (nativeGlobalComparisonMap X K)
      (ComplexShape.embeddingUpIntGE 0))
    infer_instance
  have : IsIso (DerivedCategory.Plus.Q.map
      (nonnegativeComplexPlus.map (nativeGlobalComparisonMap X K))) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hq
  have := singularResolution_globalDerivedUnit_isIso K X
  exact asIso (DerivedCategory.Plus.Q.map
      (nonnegativeComplexPlus.map (nativeGlobalComparisonMap X K))) ≪≫
    DerivedCategory.Plus.Q.mapIso (globalSheafPlusComparison K X).symm ≪≫
    asIso ((moduleSheafGlobalSections X).rightDerivedFunctorPlusUnit.app
      (sheafPlusComplex K X)) ≪≫
    (moduleSheafGlobalSections X).rightDerivedFunctorPlus.mapIso
      (derivedConstantResolutionIso K X hX).symm

/-- Cohomology of the actual bounded-below localization agrees with that
of its specified integer-indexed cochain complex. -/
def plusQHomologyIso (L : CochainComplex.Plus (ModuleCat.{0} K)) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} K) n).obj
        (DerivedCategory.Plus.Q.obj L) ≅ L.obj.homology n :=
  (DerivedCategory.homologyFunctor (ModuleCat.{0} K) n).mapIso
      ((DerivedCategory.Plus.QCompιIso (ModuleCat.{0} K)).app L) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} K) n).app L.obj

/-- The cohomology comparison has the accepted literal singular-cochain
homology module as its endpoint. -/
def derivedSingularCohomologyIso
    [TopologicalSpace.MetrizableSpace X] [DivisibleBy K ℤ]
    (hX : Submission.Lib.HS304TestTopology.HasContractibleOpenBasis X) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} K) (n : ℤ)).obj
        ((moduleSheafGlobalSections X).rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) 0).obj
            (Submission.Lib.HS304TestTopology.constantModuleSheaf K (ModuleCat.of K K) X))) ≅
      (cochainComplex K (TopCat.toSSet.obj X)).homology n :=
  (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} K) (n : ℤ)).mapIso
      (derivedSingularComparisonIso K X hX).symm ≪≫
    plusQHomologyIso K (nativeSingularPlusComplex K X) (n : ℤ) ≪≫
    (cochainComplex K (TopCat.toSSet.obj X)).extendHomologyIso
      (ComplexShape.embeddingUpIntGE 0) (by simp)

end

end SingularCochainSheaf

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
