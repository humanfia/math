-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/SupportSubcategory.lean. Earlier source credits are retained below.
import Submission.Obl.hs304_open_core_image_duality.OpenSupport

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_open_core_image_duality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CompactSourceFunctors
open scoped Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves
open scoped ZeroObject

noncomputable section

local instance supportCategoryChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance supportCategoryModules : HasDerivedCategory (ModuleCat.{0} ℝ) :=
  HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

-- The shift/triangle/retract proofs below adapt x0100's same-tree o004
-- HS304ProperSheaves/CompactDerivedSupport.lean at a4ecfb7, keeping the extra
-- condition that the compact bound is contained in the given subset.
/-- Compact support inside a specified subset, measured by actual derived stalks. -/
def compactSupportIn (X : TopCat.{0}) (V : Set X) : ObjectProperty (Ambient X) := fun A =>
  ∃ S : Set X, IsCompact S ∧ S ⊆ V ∧ ∀ x : X, x ∉ S →
    IsZero ((Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x).rightDerivedFunctorPlus.obj A)

theorem compactSupportIn_iff_cohomology (X : TopCat.{0}) (V : Set X) (A : Ambient X) :
    compactSupportIn X V A ↔ ∃ S : Set X, IsCompact S ∧ S ⊆ V ∧
      ∀ x : X, x ∉ S → ∀ n : ℤ,
        IsZero (sheafStalk X (cohomologySheaf X A n) x) := by
  constructor
  · rintro ⟨S, hS, hSV, hA⟩
    exact ⟨S, hS, hSV, fun x hx n =>
      AmbientSupport.exact_image_homology_isZero_of_derived_isZero
        (Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x) A (hA x hx) n⟩
  · rintro ⟨S, hS, hSV, hA⟩
    exact ⟨S, hS, hSV, fun x hx =>
      (AmbientSupport.exactDerived_isZero_iff_image_homology
        (Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x) A).mpr (hA x hx)⟩

scoped instance compactSupportIn_retracts (X : TopCat.{0}) (V : Set X) :
    (compactSupportIn X V).IsStableUnderRetracts where
  of_retract r hB := by
    obtain ⟨S, hS, hSV, hB⟩ := hB
    refine ⟨S, hS, hSV, fun x hx => ?_⟩
    let F := (Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x).rightDerivedFunctorPlus
    have h : F.map r.i ≫ F.map r.r = 𝟙 _ := by rw [← F.map_comp, r.retract, F.map_id]
    rw [IsZero.iff_id_eq_zero, ← h, (hB x hx).eq_of_src (F.map r.r) 0, comp_zero]

scoped instance compactSupportIn_triangulated (X : TopCat.{0}) (V : Set X) :
    (compactSupportIn X V).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, ∅, isCompact_empty, Set.empty_subset _,
    fun x _ => ((Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x).rightDerivedFunctorPlus).map_isZero (isZero_zero _)⟩
  isStableUnderShiftBy n := ⟨fun A hA => by
    obtain ⟨S, hS, hSV, hA⟩ := hA
    refine ⟨S, hS, hSV, fun x hx => ?_⟩
    let F := (Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x).rightDerivedFunctorPlus
    exact IsZero.of_iso ((shiftFunctor _ n).map_isZero (hA x hx))
      ((F.commShiftIso n).app A)⟩
  ext₂' T hT h₁ h₃ := by
    obtain ⟨S₁, hS₁, hSV₁, h₁⟩ := h₁
    obtain ⟨S₃, hS₃, hSV₃, h₃⟩ := h₃
    refine ⟨T.obj₂, ⟨S₁ ∪ S₃, hS₁.union hS₃, Set.union_subset hSV₁ hSV₃,
      fun x hx => ?_⟩, ⟨Iso.refl _⟩⟩
    let F := (Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x).rightDerivedFunctorPlus
    exact Triangle.isZero₂_of_isZero₁₃ (F.mapTriangle.obj T) (F.map_distinguished T hT)
      (h₁ x (fun hx₁ => hx (Or.inl hx₁))) (h₃ x (fun hx₃ => hx (Or.inr hx₃)))

/-- The supported full subcategory of the fixed compact core. -/
def coreSupportIn (X : TopCat.{0}) (V : Set X) : ObjectProperty (TestCategory X) :=
  (compactSupportIn X V).inverseImage (testInclusion X)

scoped instance coreSupportIn_triangulated (X : TopCat.{0}) (V : Set X) :
    (coreSupportIn X V).IsTriangulated := by dsimp [coreSupportIn]; infer_instance

scoped instance coreSupportIn_retracts (X : TopCat.{0}) (V : Set X) :
    (coreSupportIn X V).IsStableUnderRetracts :=
  ⟨fun r hB => (compactSupportIn X V).prop_of_retract (r.map (testInclusion X)) hB⟩

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
  (D : ∀ X : TestSpace, Duality (TestCategory X.top))
  (e : ∀ X : TestSpace, ExactDualityFunctor (D X) (M.duality X))
  (ce : ∀ X : TestSpace, (e X).functor ≅ coreToLocal (L X))

include M e ce in
/-- The supported core category is stable under the original chosen duality. -/
theorem coreSupportIn_dual (X : TestSpace) (V : Set X.top) (A : TestCategory X.top)
    (hA : coreSupportIn X.top V A) : coreSupportIn X.top V ((D X).obj A) := by
  haveI : T2Space X.top := testSpace_t2 X
  obtain ⟨S, hS, hSV, hA⟩ := (compactSupportIn_iff_cohomology X.top V A.obj).mp hA
  apply (compactSupportIn_iff_cohomology X.top V ((D X).obj A).obj).mpr
  exact ⟨S, hS, hSV, dual_cohomology_supported M D e ce X A S hS.isClosed hA⟩

/-- Every actual core direct image is supported compactly inside the map's image. -/
theorem testPush_supportIn_range (X U : TestSpace) (T : LocalCategoryData U)
    (f : C(U.top, X.top)) (A : TestCategory U.top) :
    coreSupportIn X.top (Set.range f) ((testPush (TopCat.ofHom f)).obj A) := by
  haveI : T2Space X.top := testSpace_t2 X
  haveI : T2Space U.top := testSpace_t2 U
  obtain ⟨S, hS, hA⟩ := T.testCompactSupport A
  apply (compactSupportIn_iff_cohomology X.top (Set.range f) _).mpr
  exact ⟨f '' S, hS.image f.continuous, Set.image_subset_range f S,
    pushforward_cohomology_supported (K := ℝ) (TopCat.ofHom f) A.obj S hS hA⟩

end
end Submission.Obl.hs304_open_core_image_duality
