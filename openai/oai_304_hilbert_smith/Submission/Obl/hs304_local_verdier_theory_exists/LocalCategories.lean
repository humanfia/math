import Submission.Lib.HS304CompactSourceFunctors.TestTopology
import Submission.Obl.hs304_compact_source_bounded.BoundedClosure
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.DerivedStalkDetection

/-!
Bounded ambient local categories and the compact support of the fixed test
objects. The support argument uses the accepted actual derived-stalk support
API of o177, without requiring an already constructed duality.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CompactSourceFunctors
open Submission.Obl.hs304_compact_source_bounded
open Submission.Obl.hs304_open_core_image_duality.AmbientSupport
open scoped Submission.Obl.hs304_open_core_image_duality.AmbientSupport
open scoped Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance localCategoriesDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance localCategoriesModuleDerivedChoice : HasDerivedCategory (ModuleCat.{0} ℝ) := HasDerivedCategory.standard _

/-- The fixed test objects have compact support, independently of duality. -/
theorem testCompactSupport (X : TestSpace) (A : TestCategory X.top) :
    ∃ K : Set X.top, IsCompact K ∧ ∀ x : X.top, x ∉ K → ∀ r : ℤ,
      IsZero (sheafStalk X.top (cohomologySheaf X.top A.obj r) x) := by
  haveI : T2Space X.top := testSpace_t2 X
  apply (compactDerivedSupport_iff_cohomology_stalks (K := ℝ) A.obj).mp
  have hgen : generators X.top ≤ HasCompactDerivedStalkSupport (K := ℝ) := by
    intro B hB
    rcases hB with rfl | ⟨N, K, hK, f, ⟨e⟩⟩
    · exact compactDerivedSupport_of_isZero _ (isZero_zero _)
    · haveI : CompactSpace ↥K.space :=
        isCompact_iff_compactSpace.mp (polyhedron_isCompact N K hK)
      exact compactDerivedSupport_of_iso e.symm
        (compactSource_derivedPushforward_hasCompactDerivedStalkSupport
          (TopCat.ofHom f) (realConstantComplex (TopCat.of ↥K.space)))
  exact (ObjectProperty.triangEnvelope_le_iff (generators X.top)).mpr hgen
    A.obj A.property

/-- Package any bounded thick enlargement of the compact-source objects. -/
def localCategoryOfProperty (X : TestSpace) (P : ObjectProperty (Ambient X.top))
    [P.IsTriangulated] [P.IsStableUnderRetracts]
    (hcontains : testObjects X.top ≤ P)
    (hbounded : P ≤ boundedAbove X.top) : LocalCategoryData X where
  objects := P
  triangulated := inferInstance
  retracts := inferInstance
  containsTest := hcontains
  bounded A := cohomology_bounded_of_boundedAbove X.top A.obj (hbounded A.obj A.property)
  testCompactSupport := testCompactSupport X

/-- All bounded actual derived sheaves form an available local category.
Duality will later require passing to a suitable reflexive subcategory. -/
def boundedLocalCategory (X : TestSpace)
    (h : ∀ A : TestCategory X.top, ∃ a b : ℤ, ∀ r : ℤ,
      r < a ∨ b < r → IsZero (cohomologySheaf X.top A.obj r)) : LocalCategoryData X := by
  letI := boundedAbove_triangulated X.top
  letI := boundedAbove_retracts X.top
  refine localCategoryOfProperty X (boundedAbove X.top) ?_ le_rfl
  intro A hA
  obtain ⟨a, b, hb⟩ := h ⟨A, hA⟩
  exact (boundedAbove_iff X.top A).mpr ⟨b, fun r hr => hb r (Or.inr hr)⟩

end

end Submission.Obl.hs304_local_verdier_theory_exists
