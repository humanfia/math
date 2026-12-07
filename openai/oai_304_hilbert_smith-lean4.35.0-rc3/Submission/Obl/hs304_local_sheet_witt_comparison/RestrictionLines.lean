import Submission.Obl.hs304_local_sheet_witt_comparison.LineRestriction
import Submission.Obl.hs304_local_sphere_pairing_symmetry.ConstantRestriction
import Submission.Obl.hs304_local_orientation_underlying_normalization.ConstantScalars

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_sheet_witt_comparison

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance restrictionLinesDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance restrictionLinesAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) :=
  ambientLinear X
local instance restrictionLinesTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)

/-- The supplied actual local restriction preserves a constant underlying line. -/
def localRestrictionConstantIso (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (A : LocalCategory (L X)) (eA : A.obj ≅ realConstantComplex X.top) :
    ((M.restrict X U i hi).functor.obj A).obj ≅ realConstantComplex U.top :=
  (M.restrictionUnderlying X U i hi).app A ≪≫
    (M.ambientRestriction X U i hi).functor.mapIso eA ≪≫
    Submission.Obl.hs304_local_sphere_pairing_symmetry.restrictionConstantIso i hi
      (M.ambientRestriction X U i hi)

/-- On connected nonempty charts, an isometry of restricted constant lines
extends to an isometry on the whole connected source chart. -/
def localRestriction_reflects_line_isometry (X U : TestSpace)
    [ConnectedSpace X.top] [ConnectedSpace U.top]
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (A B : (M.duality X).Form)
    (hA : A.obj.obj ≅ realConstantComplex X.top)
    (hB : B.obj.obj ≅ realConstantComplex X.top)
    (e : ((M.restrict X U i hi).toDualityFunctor.mapForm A).Isometry
      ((M.restrict X U i hi).toDualityFunctor.mapForm B)) : A.Isometry B := by
  let a := (localInclusion (L X)).preimageIso (hA ≪≫ hB.symm)
  let hFA := localRestrictionConstantIso M X U i hi A.obj hA
  exact reflect_line_isometry (M.restrict X U i hi).toDualityFunctor
    (M.restrictionLinear X U i hi) A B a
    (Submission.Obl.hs304_local_orientation_underlying_normalization.localConstant_end_scalar
      (L X) A.obj hA)
    (Submission.Obl.hs304_local_orientation_underlying_normalization.localConstant_end_scalar
      (L U) ((M.restrict X U i hi).functor.obj A.obj) hFA)
    (Submission.Obl.hs304_local_orientation_underlying_normalization.localConstant_id_ne_zero
      (L U) ((M.restrict X U i hi).functor.obj A.obj) hFA) e

/-- The sign of two actual line pairings is equally detected after shrinking. -/
theorem localRestriction_reflects_line_opposite (X U : TestSpace)
    [ConnectedSpace X.top] [ConnectedSpace U.top]
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (A B : (M.duality X).Form)
    (hA : A.obj.obj ≅ realConstantComplex X.top)
    (hB : B.obj.obj ≅ realConstantComplex X.top)
    (e : ((M.restrict X U i hi).toDualityFunctor.mapForm A).IsOpposite
      ((M.restrict X U i hi).toDualityFunctor.mapForm B)) : A.IsOpposite B := by
  let a := (localInclusion (L X)).preimageIso (hA ≪≫ hB.symm)
  let hFA := localRestrictionConstantIso M X U i hi A.obj hA
  let := (M.restrict X U i hi).additive
  exact reflect_line_opposite (M.restrict X U i hi).toDualityFunctor
    (M.restrictionLinear X U i hi) A B a
    (Submission.Obl.hs304_local_orientation_underlying_normalization.localConstant_end_scalar
      (L X) A.obj hA)
    (Submission.Obl.hs304_local_orientation_underlying_normalization.localConstant_end_scalar
      (L U) ((M.restrict X U i hi).functor.obj A.obj) hFA)
    (Submission.Obl.hs304_local_orientation_underlying_normalization.localConstant_id_ne_zero
      (L U) ((M.restrict X U i hi).functor.obj A.obj) hFA) e

end

end Submission.Obl.hs304_local_sheet_witt_comparison
