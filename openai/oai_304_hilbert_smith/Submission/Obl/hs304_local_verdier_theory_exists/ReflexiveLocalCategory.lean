import Submission.Obl.hs304_local_verdier_theory_exists.LocalCategories
import Submission.Obl.hs304_local_verdier_theory_exists.ReflexiveClosure
import Submission.Obl.hs304_semialgebraic_sphere_duality.ThickClosure

/-! Realize a reflexive subcategory of bounded sheaves as an ambient local category. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_bounded
open scoped Submission.Lib.HS304CategoricalForms.Biduality

noncomputable section

local instance reflexiveLocalDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance reflexiveLocalTriangulated {X : TestSpace} (B : LocalCategoryData X) : B.objects.IsTriangulated := B.triangulated
local instance reflexiveLocalRetracts {X : TestSpace} (B : LocalCategoryData X) : B.objects.IsStableUnderRetracts := B.retracts

variable {X : TestSpace} (B : LocalCategoryData X)
  (D : Submission.Lib.HS304CategoricalForms.Biduality (LocalCategory B))
  [D.reflexive.IsTriangulated]
  (hTest : ∀ A : TestCategory X.top, D.reflexive ((coreToLocal B).obj A))

/-- Reflexivity of literal source generators extends through the fixed thick envelope. -/
theorem testReflexive_of_generators
    (hgen : ∀ A : LocalCategory B, generators X.top A.obj → D.reflexive A)
    (A : TestCategory X.top) : D.reflexive ((coreToLocal B).obj A) := by
  exact Submission.Obl.hs304_semialgebraic_sphere_duality.envelope_lift_le
    B.objects (generators X.top)
    ((generators X.top).le_triangEnvelope.trans B.containsTest) D.reflexive
    (fun A hA => hgen _ hA) ((coreToLocal B).obj A) A.property

/-- Flatten the reflexive full subcategory without changing the actual derived objects. -/
def reflexiveLocalCategory : LocalCategoryData X := by
  letI := boundedAbove_triangulated X.top
  letI := boundedAbove_retracts X.top
  letI := Submission.Obl.hs304_semialgebraic_sphere_duality.subcategory_map_retracts
    B.objects D.reflexive
  refine localCategoryOfProperty X (D.reflexive.map (localInclusion B)) ?_ ?_
  · intro A hA
    exact ⟨(coreToLocal B).obj ⟨A, hA⟩, hTest ⟨A, hA⟩, ⟨Iso.refl _⟩⟩
  · rintro A ⟨A', hA', ⟨e⟩⟩
    apply (boundedAbove X.top).prop_of_iso e
    obtain ⟨a, b, hb⟩ := B.bounded A'
    exact (boundedAbove_iff X.top A'.obj).mpr ⟨b, fun r hr => hb r (Or.inr hr)⟩

/-- The nested reflexive category maps to its flattened ambient full subcategory. -/
def reflexiveLocalFunctor :
    D.reflexive.FullSubcategory ⥤ LocalCategory (reflexiveLocalCategory B D hTest) :=
  (reflexiveLocalCategory B D hTest).objects.lift
    (D.reflexive.ι ⋙ localInclusion B)
    (fun A => ⟨A.obj, A.property, ⟨Iso.refl _⟩⟩)

/-- This realization keeps the literal underlying ambient inclusion. -/
def reflexiveLocalUnderlying :
    reflexiveLocalFunctor B D hTest ⋙ localInclusion (reflexiveLocalCategory B D hTest) ≅
      D.reflexive.ι ⋙ localInclusion B := Iso.refl _

/-- The nested and flattened categories are equivalent by their actual objects. -/
def reflexiveLocalEquivalence :
    D.reflexive.FullSubcategory ≌ LocalCategory (reflexiveLocalCategory B D hTest) := by
  let F := reflexiveLocalFunctor B D hTest
  let hF : F.FullyFaithful :=
    { preimage f := ObjectProperty.homMk (ObjectProperty.homMk f.hom)
      map_preimage _ := rfl
      preimage_map _ := rfl }
  letI : F.Full := hF.full
  letI : F.Faithful := hF.faithful
  letI : F.EssSurj := ⟨fun A => by
    obtain ⟨A', hA', ⟨e⟩⟩ := A.property
    exact ⟨⟨A', hA'⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩
  letI : F.IsEquivalence := {}
  exact F.asEquivalence

end

end Submission.Obl.hs304_local_verdier_theory_exists
