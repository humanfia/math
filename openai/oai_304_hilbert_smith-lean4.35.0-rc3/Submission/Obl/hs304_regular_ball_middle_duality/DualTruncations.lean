import Submission.Obl.hs304_regular_ball_middle_duality.DualBounds
import Submission.Lib.HS304MiddleDuality.CoefficientStalks

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_regular_ball_middle_duality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Pretriangulated.Opposite Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304MiddleDuality

noncomputable section

local instance dualTruncationDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance dualTruncationLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated
local instance dualTruncationLocalRetracts {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsStableUnderRetracts :=
  L.retracts

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
  (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))

/-- Dual upper truncation preserves cohomology above the opposite cut. -/
theorem homology_dual_localTruncLTι_isIso
    (A : (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).FullSubcategory)
    (n r : ℤ) (hr : -n < r) :
    IsIso ((DerivedCategory.Plus.homologyFunctor _ r).map
      ((localInclusion _).map
        ((M.duality _).map ((localTruncLTι M U n).app A)))) := by
  let D := M.duality (TestSpace.euclideanOpen (2 * j + 3) U)
  let Z := (localTruncGE M U n).obj A
  have : Z.obj.IsGE n := by
    change DerivedCategory.Plus.TStructure.t.IsGE
      ((DerivedCategory.Plus.TStructure.t.truncGE n).obj A.obj.obj) n
    infer_instance
  have hDZ : (D.obj Z).obj.IsLE (-n) :=
    dual_isLE_of_isGE M U Z (regular_truncGE A.property n) n
  let T := localTruncTriangle M U n A
  let E := (localInclusion _).mapTriangle.obj (D.dualTriangle T)
  have hE : E ∈ distTriang _ := (localInclusion _).map_distinguished _
    ((M.exact _).1 T (localTruncTriangle_distinguished M U n A))
  exact homology_mor₂_isIso E hE r
    (DerivedCategory.Plus.isZero_homology_of_isLE (D.obj Z).obj (-n) r hr)
    (DerivedCategory.Plus.isZero_homology_of_isLE (D.obj Z).obj (-n) (r + 1) (by omega))

/-- Dual lower truncation preserves cohomology at and below the opposite cut. -/
theorem homology_dual_localTruncGEπ_isIso
    (A : (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).FullSubcategory)
    (n r : ℤ) (hr : r ≤ -n) :
    IsIso ((DerivedCategory.Plus.homologyFunctor _ r).map
      ((localInclusion _).map
        ((M.duality _).map ((localTruncGEπ M U n).app A)))) := by
  let D := M.duality (TestSpace.euclideanOpen (2 * j + 3) U)
  let Y := (localTruncLT M U n).obj A
  have : Y.obj.IsLE (n - 1) := by
    change DerivedCategory.Plus.TStructure.t.IsLE
      ((DerivedCategory.Plus.TStructure.t.truncLT n).obj A.obj.obj) (n - 1)
    infer_instance
  have hDY : (D.obj Y).obj.IsGE (-(n - 1)) :=
    dual_isGE_of_isLE M U Y (regular_truncLT A.property n) (n - 1)
  let T := localTruncTriangle M U n A
  let E := (localInclusion _).mapTriangle.obj (D.dualTriangle T)
  have hE : E ∈ distTriang _ := (localInclusion _).map_distinguished _
    ((M.exact _).1 T (localTruncTriangle_distinguished M U n A))
  exact homology_mor₁_isIso E hE r
    (DerivedCategory.Plus.isZero_homology_of_isGE (D.obj Y).obj (-(n - 1)) (r - 1) (by omega))
    (DerivedCategory.Plus.isZero_homology_of_isGE (D.obj Y).obj (-(n - 1)) r (by omega))

variable (x : (TestSpace.euclideanOpen (2 * j + 3) U).top)

theorem middleStalk_localTruncLTι_isIso
    (A : (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).FullSubcategory) :
    IsIso ((localMiddleStalkFunctor _ x).map ((localTruncLTι M U 1).app A)) := by
  have hf := homology_truncLTι_isIso A.obj.obj 1 0 (by omega)
  change IsIso ((realStalkFunctor _ x).map
    ((DerivedCategory.Plus.homologyFunctor _ 0).map
      ((DerivedCategory.Plus.TStructure.t.truncLTι 1).app A.obj.obj)))
  infer_instance

theorem middleStalk_localTruncGEπ_isIso
    (A : (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).FullSubcategory) :
    IsIso ((localMiddleStalkFunctor _ x).map ((localTruncGEπ M U 0).app A)) := by
  have hf := homology_truncGEπ_isIso A.obj.obj 0 0 le_rfl
  change IsIso ((realStalkFunctor _ x).map
    ((DerivedCategory.Plus.homologyFunctor _ 0).map
      ((DerivedCategory.Plus.TStructure.t.truncGEπ 0).app A.obj.obj)))
  infer_instance

theorem middleStalk_dual_localTruncLTι_isIso
    (A : (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).FullSubcategory) :
    IsIso ((localMiddleStalkFunctor _ x).map
      ((M.duality _).map ((localTruncLTι M U 1).app A))) := by
  have hf := homology_dual_localTruncLTι_isIso M U A 1 0 (by omega)
  change IsIso ((realStalkFunctor _ x).map
    ((DerivedCategory.Plus.homologyFunctor _ 0).map
      ((localInclusion _).map ((M.duality _).map ((localTruncLTι M U 1).app A)))))
  infer_instance

theorem middleStalk_dual_localTruncGEπ_isIso
    (A : (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).FullSubcategory) :
    IsIso ((localMiddleStalkFunctor _ x).map
      ((M.duality _).map ((localTruncGEπ M U 0).app A))) := by
  have hf := homology_dual_localTruncGEπ_isIso M U A 0 0 le_rfl
  change IsIso ((realStalkFunctor _ x).map
    ((DerivedCategory.Plus.homologyFunctor _ 0).map
      ((localInclusion _).map ((M.duality _).map ((localTruncGEπ M U 0).app A)))))
  infer_instance

end
end Submission.Obl.hs304_regular_ball_middle_duality
