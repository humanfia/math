import Submission.Obl.hs304_regular_ball_global_form_normalization.LocalGradedParts
import Submission.Obl.hs304_regular_ball_global_form_normalization.BallVanishing

/-! Off-complementary blocks of an actual finite formal local object vanish nearby. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_semialgebraic_regular_thick_closure

noncomputable section

local instance gradedVanishDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance gradedVanishLocalTri {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
  (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))

/-- An actual shifted finite constant is pure in its cohomological degree. -/
def shiftedCoefficientPureIso (V : FGModuleCat.{0} ℝ) (r : ℤ) :
    (((M.finiteConstants U).obj V)⟦-r⟧).obj ≅
      (DerivedCategory.Plus.singleFunctor
        (RealSheaf (TestSpace.euclideanOpen (2 * j + 3) U).top) r).obj (constSheaf V.obj) := by
  have e : (((M.finiteConstants U).obj V)⟦-r⟧).obj ≅
      (DerivedCategory.Plus.singleFunctor
        (RealSheaf (TestSpace.euclideanOpen (2 * j + 3) U).top) (- -r)).obj
          (constSheaf V.obj) :=
    Submission.Obl.hs304_regular_ball_middle_duality.finiteConstantShiftIso M U V (-r)
  simpa only [neg_neg] using e

/-- The actual dual is pure in the opposite degree with its specified finite
vector-dual coefficients. -/
def dualShiftedCoefficientPureIso (V : FGModuleCat.{0} ℝ) (r : ℤ) :
    ((M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).obj
      (((M.finiteConstants U).obj V)⟦-r⟧)).obj ≅
      (DerivedCategory.Plus.singleFunctor
        (RealSheaf (TestSpace.euclideanOpen (2 * j + 3) U).top) (-r)).obj
          (constSheaf (finiteVectorDual.obj (op V)).obj) := by
  let X := TestSpace.euclideanOpen (2 * j + 3) U
  let D := M.duality X
  let a : D.obj (((M.finiteConstants U).obj V)⟦-r⟧) ≅
      (D.obj ((M.finiteConstants U).obj V))⟦r⟧ := by
    simpa only [neg_neg] using
      Submission.Obl.hs304_regular_ball_middle_duality.dualShiftIso D
        ((M.finiteConstants U).obj V) (-r)
  let b := a ≪≫ (shiftFunctor _ r).mapIso ((M.finiteDualComparison U).app (op V)).symm
  exact (localInclusion (L X)).mapIso b ≪≫
    Submission.Obl.hs304_regular_ball_middle_duality.finiteConstantShiftIso M U
      (finiteVectorDual.obj (op V)) r

/-- A formal finite local object needs no additional purity data: every
noncomplementary pairing block vanishes on every chart in one neighbourhood. -/
theorem localGraded_pairing_blocks_vanish_on_charts
    (I : ℤ → Type) [∀ r, Fintype (I r)] (S : Finset ℤ)
    (A : (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).Form)
    (e : localGradedObject M U I S ≅ A.obj)
    (x : (TestSpace.euclideanOpen (2 * j + 3) U).top) :
    ∃ (N : Opens (TestSpace.euclideanOpen (2 * j + 3) U).top), x ∈ N ∧
      ∀ (Y : TestSpace) (i : C(Y.top, (TestSpace.euclideanOpen (2 * j + 3) U).top))
        (hi : Topology.IsOpenEmbedding i), Set.range i ⊆ N →
        ∀ a b : S, (a : ℤ) + (b : ℤ) ≠ 0 →
          let R := M.restrict (TestSpace.euclideanOpen (2 * j + 3) U) Y i hi
          let f (r : S) := ((M.finiteConstants U).obj (gradedCoefficient I r))⟦-(r : ℤ)⟧
          R.functor.map (biproduct.ι f a ≫ e.hom) ≫
            (R.toDualityFunctor.mapForm A).pairing.hom ≫
            (M.duality Y).map (R.functor.map (biproduct.ι f b ≫ e.hom)) = 0 := by
  let X := TestSpace.euclideanOpen (2 * j + 3) U
  let f (r : S) := ((M.finiteConstants U).obj (gradedCoefficient I r))⟦-(r : ℤ)⟧
  exact finite_pure_pairing_blocks_vanish_on_charts M X A f
    (fun r => gradedCoefficient I r) (fun r => finiteVectorDual.obj (op (gradedCoefficient I r)))
    (fun r => (r : ℤ)) (fun r => shiftedCoefficientPureIso M U (gradedCoefficient I r) r)
    (fun r => dualShiftedCoefficientPureIso M U (gradedCoefficient I r) r)
    (fun r => biproduct.ι f r ≫ e.hom) x

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
