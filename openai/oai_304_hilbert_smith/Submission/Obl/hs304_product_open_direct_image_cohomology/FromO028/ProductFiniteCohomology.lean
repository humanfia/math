-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/ProductFiniteCohomology.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.ProductDerivedCohomology
import Submission.Lib.HS304MiddleDuality.CoefficientStalks

/-! Finite stalks in every degree of the actual product direct image. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace SingularProduct

open Submission.Lib.HS304TestTopology
open Submission.Lib.HS304Transgression.CupProduct
open Submission.Lib.HS304MiddleDuality

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (F B : TopCat.{0})
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} ℝ) (TopCat.of (F × B)))]
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} ℝ) B)]
    [TopologicalSpace.MetrizableSpace F] [TopologicalSpace.MetrizableSpace B]
    (hF : HasContractibleOpenBasis F) (hB : HasContractibleOpenBasis B)

include hF hB

/-- The specified constant-sheaf comparison identifies every actual stalk
with the literal singular fibre cohomology module. -/
def derivedProductStalkCohomologyIso (n : ℕ) (x : B) :
    (realStalkFunctor B x).obj
        ((DerivedCategory.Plus.homologyFunctor
          (TopCat.Sheaf (ModuleCat.{0} ℝ) B) (n : ℤ)).obj
            (productDerivedConstant ℝ F B)) ≅
      (cochainComplex ℝ (TopCat.toSSet.obj F)).homology n :=
  (realStalkFunctor B x).mapIso (derivedProductCohomologyIso ℝ F B hF hB n) ≪≫
    (constantCoefficientSheafStalkIso B x).app _

/-- Finite fibre cohomology gives finite stalks of every actual cohomology
sheaf of the chosen product direct image. -/
theorem derivedProductCohomology_finite_stalk
    (hfinite : ∀ n : ℕ, Module.Finite ℝ
      ((cochainComplex ℝ (TopCat.toSSet.obj F)).homology n)) (i : ℤ) (x : B) :
    Module.Finite ℝ ((realStalkFunctor B x).obj
      ((DerivedCategory.Plus.homologyFunctor
        (TopCat.Sheaf (ModuleCat.{0} ℝ) B) i).obj (productDerivedConstant ℝ F B))) := by
  cases i with
  | ofNat n =>
    have := hfinite n
    exact Module.Finite.equiv (derivedProductStalkCohomologyIso F B hF hB n x).symm.toLinearEquiv
  | negSucc n =>
    have : (realStalkFunctor B x).PreservesZeroMorphisms := by
      change (TopCat.Sheaf.forget (ModuleCat.{0} ℝ) B ⋙
        TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).PreservesZeroMorphisms
      infer_instance
    have hz := (realStalkFunctor B x).map_isZero
      (derivedProductCohomology_negative ℝ F B hF hB (Int.negSucc n) (by omega))
    have : Subsingleton ((realStalkFunctor B x).obj
      ((DerivedCategory.Plus.homologyFunctor (TopCat.Sheaf (ModuleCat.{0} ℝ) B)
        (Int.negSucc n)).obj (productDerivedConstant ℝ F B))) :=
      ModuleCat.isZero_iff_subsingleton.mp hz
    infer_instance

end

end SingularProduct

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
