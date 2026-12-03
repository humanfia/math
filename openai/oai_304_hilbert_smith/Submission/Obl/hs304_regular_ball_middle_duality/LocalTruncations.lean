import Submission.Obl.hs304_regular_ball_middle_duality.Regular

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_regular_ball_middle_duality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt
open TopologicalSpace

noncomputable section

local instance truncationDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance truncationLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated
local instance truncationLocalRetracts {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsStableUnderRetracts :=
  L.retracts

/-- The bounds supplied by the local category, expressed in the canonical
t-structure of the actual ambient derived category. -/
theorem local_bounds {X : TestSpace} (L : LocalCategoryData X) (A : LocalCategory L) :
    ∃ a b : ℤ, A.obj.IsGE a ∧ A.obj.IsLE b := by
  obtain ⟨a, b, h⟩ := L.bounded A
  exact ⟨a, b,
    (DerivedCategory.Plus.isGE_ι_obj_iff A.obj a).1
      ((DerivedCategory.isGE_iff _ a).2 (fun r hr => h r (Or.inl hr))),
    (DerivedCategory.Plus.isLE_ι_obj_iff A.obj b).1
      ((DerivedCategory.isLE_iff _ b).2 (fun r hr => h r (Or.inr hr)))⟩

def regularLocal {X : TestSpace} (L : LocalCategoryData X) :
    ObjectProperty (LocalCategory L) := fun A => Regular X.top A.obj

def regularInclusion {X : TestSpace} (L : LocalCategoryData X) :
    (regularLocal L).FullSubcategory ⥤ Ambient X.top :=
  (regularLocal L).ι ⋙ localInclusion L

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
  (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))

include M

theorem local_truncLT_mem (n : ℤ)
    (A : (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).FullSubcategory) :
    (L (TestSpace.euclideanOpen (2 * j + 3) U)).objects
      (((regularInclusion (L (TestSpace.euclideanOpen (2 * j + 3) U))) ⋙
        DerivedCategory.Plus.TStructure.t.truncLT n).obj A) := by
  obtain ⟨a, b, ha, hb⟩ := local_bounds _ A.obj
  letI := ha
  letI := hb
  exact local_of_bounded_regular M U
    ((DerivedCategory.Plus.TStructure.t.truncLT n).obj A.obj.obj) a b
    (by
      intro r hr
      rcases hr with hr | hr
      · exact DerivedCategory.Plus.isZero_homology_of_isGE _ a r hr
      · exact DerivedCategory.Plus.isZero_homology_of_isLE _ b r hr)
    (regular_truncLT A.property n)

theorem local_truncGE_mem (n : ℤ)
    (A : (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).FullSubcategory) :
    (L (TestSpace.euclideanOpen (2 * j + 3) U)).objects
      (((regularInclusion (L (TestSpace.euclideanOpen (2 * j + 3) U))) ⋙
        DerivedCategory.Plus.TStructure.t.truncGE n).obj A) := by
  obtain ⟨a, b, ha, hb⟩ := local_bounds _ A.obj
  letI := ha
  letI := hb
  exact local_of_bounded_regular M U
    ((DerivedCategory.Plus.TStructure.t.truncGE n).obj A.obj.obj) a b
    (by
      intro r hr
      rcases hr with hr | hr
      · exact DerivedCategory.Plus.isZero_homology_of_isGE _ a r hr
      · exact DerivedCategory.Plus.isZero_homology_of_isLE _ b r hr)
    (regular_truncGE A.property n)

/-- Canonical upper truncation, represented in the given full local category. -/
def localTruncLT (n : ℤ) :
    (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).FullSubcategory ⥤
      LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U)) :=
  (L (TestSpace.euclideanOpen (2 * j + 3) U)).objects.lift
    (regularInclusion (L (TestSpace.euclideanOpen (2 * j + 3) U)) ⋙
      DerivedCategory.Plus.TStructure.t.truncLT n)
    (local_truncLT_mem M U n)

def localTruncLTUnderlying (n : ℤ) :
    localTruncLT M U n ⋙ localInclusion (L (TestSpace.euclideanOpen (2 * j + 3) U)) ≅
      regularInclusion (L (TestSpace.euclideanOpen (2 * j + 3) U)) ⋙
        DerivedCategory.Plus.TStructure.t.truncLT n :=
  ObjectProperty.liftCompιIso _ _ (local_truncLT_mem M U n)

/-- Canonical lower truncation, represented in the given full local category. -/
def localTruncGE (n : ℤ) :
    (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).FullSubcategory ⥤
      LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U)) :=
  (L (TestSpace.euclideanOpen (2 * j + 3) U)).objects.lift
    (regularInclusion (L (TestSpace.euclideanOpen (2 * j + 3) U)) ⋙
      DerivedCategory.Plus.TStructure.t.truncGE n)
    (local_truncGE_mem M U n)

def localTruncGEUnderlying (n : ℤ) :
    localTruncGE M U n ⋙ localInclusion (L (TestSpace.euclideanOpen (2 * j + 3) U)) ≅
      regularInclusion (L (TestSpace.euclideanOpen (2 * j + 3) U)) ⋙
        DerivedCategory.Plus.TStructure.t.truncGE n :=
  ObjectProperty.liftCompιIso _ _ (local_truncGE_mem M U n)

/-- The canonical map from upper truncation to the original local object. -/
def localTruncLTι (n : ℤ) :
    localTruncLT M U n ⟶ (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).ι where
  app A := ObjectProperty.homMk
    ((DerivedCategory.Plus.TStructure.t.truncLTι n).app A.obj.obj)
  naturality A B f := by
    apply ObjectProperty.hom_ext
    exact (DerivedCategory.Plus.TStructure.t.truncLTι n).naturality f.hom.hom

/-- The canonical map from a local object to lower truncation. -/
def localTruncGEπ (n : ℤ) :
    (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).ι ⟶ localTruncGE M U n where
  app A := ObjectProperty.homMk
    ((DerivedCategory.Plus.TStructure.t.truncGEπ n).app A.obj.obj)
  naturality A B f := by
    apply ObjectProperty.hom_ext
    exact (DerivedCategory.Plus.TStructure.t.truncGEπ n).naturality f.hom.hom

/-- Upper truncation remains regular. -/
def regularLocalTruncLT (n : ℤ) :
    (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).FullSubcategory ⥤
      (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).FullSubcategory :=
  (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).lift
    (localTruncLT M U n) (fun A => regular_truncLT A.property n)

/-- Lower truncation remains regular. -/
def regularLocalTruncGE (n : ℤ) :
    (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).FullSubcategory ⥤
      (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).FullSubcategory :=
  (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).lift
    (localTruncGE M U n) (fun A => regular_truncGE A.property n)

/-- The canonical truncation triangle, inside the supplied local category. -/
def localTruncTriangle (n : ℤ)
    (A : (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).FullSubcategory) :
    Triangle (LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U))) :=
  Triangle.mk ((localTruncLTι M U n).app A) ((localTruncGEπ M U n).app A)
    (ObjectProperty.homMk ((DerivedCategory.Plus.TStructure.t.truncGEδLT n).app A.obj.obj ≫
      ((localInclusion _).commShiftIso (1 : ℤ)).inv.app ((localTruncLT M U n).obj A)))

theorem localTruncTriangle_distinguished (n : ℤ)
    (A : (regularLocal (L (TestSpace.euclideanOpen (2 * j + 3) U))).FullSubcategory) :
    localTruncTriangle M U n A ∈ distTriang _ := by
  change (localInclusion _).mapTriangle.obj (localTruncTriangle M U n A) ∈ distTriang _
  apply isomorphic_distinguished _
    (DerivedCategory.Plus.TStructure.t.triangleLTGE_distinguished n A.obj.obj)
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · simp [localTruncTriangle, localTruncLTι]
  · simp [localTruncTriangle, localTruncGEπ]
  · simp [localTruncTriangle]
    exact Category.comp_id _

end
end Submission.Obl.hs304_regular_ball_middle_duality
