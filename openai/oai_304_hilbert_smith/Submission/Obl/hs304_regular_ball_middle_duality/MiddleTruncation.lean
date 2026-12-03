import Submission.Obl.hs304_regular_ball_middle_duality.DualTruncations

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_regular_ball_middle_duality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Pretriangulated.Opposite Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304MiddleDuality

noncomputable section

local instance middleTruncationDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance middleTruncationLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated
local instance middleTruncationLocalRetracts {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsStableUnderRetracts :=
  L.retracts

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
  (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))

/-- The finite constant heart objects in the specified local category. -/
def finiteConstantLocal :
    ObjectProperty (LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U))) :=
  fun A => ∃ V : FGModuleCat.{0} ℝ, Nonempty (A ≅ (M.finiteConstants U).obj V)

theorem finiteConstantLocal_pure
    (A : LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U)))
    (hA : finiteConstantLocal M U A) :
    A.obj.IsGE 0 ∧ A.obj.IsLE 0 ∧ Regular _ A.obj := by
  obtain ⟨V, ⟨e⟩⟩ := hA
  let F := (constantSheaf (Opens.grothendieckTopology
    (TestSpace.euclideanOpen (2 * j + 3) U).top) (ModuleCat.{0} ℝ)).obj
      ((forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).obj V)
  let eAmb : A.obj ≅ (DerivedCategory.Plus.singleFunctor _ 0).obj F :=
    (localInclusion _).mapIso e ≪≫ (M.finiteConstantsUnderlying U).app V
  exact ⟨DerivedCategory.Plus.TStructure.t.isGE_of_iso eAmb.symm 0,
    DerivedCategory.Plus.TStructure.t.isLE_of_iso eAmb.symm 0,
    regular_of_iso eAmb.symm (regular_single _ 0 ⟨V, ⟨Iso.refl _⟩⟩)⟩

/-- The canonical degree-zero truncation of a regular local object. -/
def localMiddleCore :
    (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).FullSubcategory ⥤
      LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U)) :=
  regularLocalTruncLT M U 1 ⋙ localTruncGE M U 0

/-- The second leg of the canonical span from an object to its heart part. -/
def localMiddleToCore : localTruncLT M U 1 ⟶ localMiddleCore M U :=
  Functor.whiskerLeft (regularLocalTruncLT M U 1) (localTruncGEπ M U 0)

theorem localMiddleCore_pure
    (A : (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).FullSubcategory) :
    ((localMiddleCore M U).obj A).obj.IsGE 0 ∧
      ((localMiddleCore M U).obj A).obj.IsLE 0 ∧
        Regular _ ((localMiddleCore M U).obj A).obj := by
  let t := DerivedCategory.Plus.TStructure.t (C := RealSheaf (TestSpace.euclideanOpen (2 * j + 3) U).top)
  have : ((t.truncLT 1).obj A.obj.obj).IsLE 0 := t.isLE_truncLT_obj _ 1 0 (by omega)
  refine ⟨?_, ?_, regular_truncGE (regular_truncLT A.property 1) 0⟩
  · change t.IsGE ((t.truncGE 0).obj ((t.truncLT 1).obj A.obj.obj)) 0
    infer_instance
  · change t.IsLE ((t.truncGE 0).obj ((t.truncLT 1).obj A.obj.obj)) 0
    infer_instance

theorem localMiddleCore_mem
    (A : (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).FullSubcategory) :
    finiteConstantLocal M U ((localMiddleCore M U).obj A) := by
  obtain ⟨hGE, hLE, hR⟩ := localMiddleCore_pure M U A
  obtain ⟨V, ⟨e⟩⟩ := local_pure_iso M U ((localMiddleCore M U).obj A) 0 hR
  exact ⟨V, ⟨e ≪≫ (shiftFunctorZero _ ℤ).app _⟩⟩

/-- On a heart object the first leg is already an actual isomorphism. -/
theorem localTruncLTι_core_isIso
    (A : (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).FullSubcategory)
    (hA : finiteConstantLocal M U A.obj) : IsIso ((localTruncLTι M U 1).app A) := by
  have hLE := (finiteConstantLocal_pure M U A.obj hA).2.1
  have hf : IsIso ((DerivedCategory.Plus.TStructure.t.truncLTι 1).app A.obj.obj) :=
    (DerivedCategory.Plus.TStructure.t.isLE_iff_isIso_truncLTι_app 0 1 rfl A.obj.obj).1 hLE
  have hmap : IsIso ((localInclusion _).map ((localTruncLTι M U 1).app A)) := hf
  exact isIso_of_fully_faithful (localInclusion _) ((localTruncLTι M U 1).app A)

theorem localTruncLT_core_mem
    (A : (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).FullSubcategory)
    (hA : finiteConstantLocal M U A.obj) :
    finiteConstantLocal M U ((localTruncLT M U 1).obj A) := by
  obtain ⟨V, ⟨e⟩⟩ := hA
  have := localTruncLTι_core_isIso M U A ⟨V, ⟨e⟩⟩
  exact ⟨V, ⟨asIso ((localTruncLTι M U 1).app A) ≪≫ e⟩⟩

end
end Submission.Obl.hs304_regular_ball_middle_duality
