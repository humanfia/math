import Submission.Obl.hs304_concrete_character_measures.NativeEvaluatedConjugacy
import Submission.Obl.hs304_concrete_character_measures.UniformSheetNearConjugacy
import Submission.Obl.hs304_concrete_character_measures.AcceptedLocalization
import Submission.Obl.hs304_sheet_projector_conjugacy.SheetPhasePinning

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_sheet_projector_conjugacy

noncomputable section

local instance weakSheetDerived (Z : TopCat.{0}) : HasDerivedCategory (RealSheaf Z) :=
  derivedChoice Z
local instance weakSheetTests (Z : TopCat.{0}) : (testObjects Z).IsTriangulated :=
  testObjects_triangulated Z
local instance weakSheetLocal {Z : TestSpace} (M : LocalCategoryData Z) :
    M.objects.IsTriangulated := M.triangulated

local instance weakSheetKappaSphereTest {j p : ℕ} [Fact p.Prime]
    (T : Geometry j) (C : Chart j p)
    (h : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top))
    [hiso : IsIso (C.kappa T (TestSpace.sphere (2 * j + 3)) h)] :
    IsIso (C.kappa T (sphereTest (2 * j + 3)).space h) := by
  change IsIso (C.kappa T (TestSpace.sphere (2 * j + 3)) h)
  exact hiso

/-- The integral sheet multiplier law holds for the corrected native measures
under evaluated adjoint identities on the original pinned family. -/
theorem nativeEvaluatedIntegralMeasure_sheet
    {j p : ℕ} [Fact p.Prime] (T : Geometry j) (L : LocalizationSystem T)
    (C : Chart j p) (h : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top))
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit]
    [IsIso (C.kappa T (TestSpace.sphere (2 * j + 3)) h)]
    (hsa : EvaluatedNativeAdjoints T C (TestSpace.sphere (2 * j + 3)) h)
    (n : ℕ) (V : Set C.Orbit) (hs : C.HasSheets n V)
    (ht : ∀ y : C.Orbit, y ∉ V → h y = h C.infinity)
    (χ : AddChar (ZMod (p ^ n)) (CommGroup.primaryComponent Circle p))
    (a : ZMod (p ^ n)) (E : Set (CommGroup.primaryComponent Circle p)) :
    nativeEvaluatedIntegralMeasure T L C (sphereTest (2 * j + 3)) h hsa
        ((fun z => χ a * z) '' E) =
      nativeEvaluatedIntegralMeasure T L C (sphereTest (2 * j + 3)) h hsa E := by
  rcases hs with ⟨hV, hne, hinfty, β, hβ, heq⟩
  let X := sphereTest (2 * j + 3)
  let b := h C.infinity
  let u := Submission.Obl.hs304_sheet_projector_conjugacy.nativeSheetIso
    T C X.space h ht hinfty β hβ χ a
  let e := sheetComparisonOfAmbient T C h (sheetCanonicalAmbientComparison T C h)
  have hcoeff := original_sheet_coefficient_square T C h ht hinfty β hβ χ a
  have hsquare := sheetCanonicalSquare_of_original_coefficients T C h ht hinfty β hβ χ a hcoeff
  have hu := sheetSourceConjugation_of_ambient_square T C h ht hinfty β hβ χ a
    (sheetCanonicalAmbientComparison T C h) hsquare
  have hnear := Sheet.sheetAgreeNear_of_source_transport T C h ht hinfty β hβ χ a e hu
    (neighborhood X b) (mem_neighborhood X b)
  exact nativeEvaluatedIntegralMeasure_conjugate_of_agreeNear T L C X h hsa
    (geometry_localization_inputs T).1 u hnear ((fun z => χ a * z) '' E) E
    (Submission.Obl.hs304_sheet_projector_conjugacy.nativeSheetIso_projector
      T C X.space h ht hinfty β hβ heq χ a E)

end
end Submission.Obl.hs304_concrete_character_measures
