import Submission.Obl.hs304_reduced_stage_chain.GenericSupportRows
import Submission.Obl.hs304_reduced_stage_chain.NativeBoundaryTransport

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304TranslatedDuality
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

scoped instance nativeFurther_triangulated {j : ℕ} (s : Bool)
    (W U : Set (TestSpace.sphere (2 * j + 3)).top) :
    (furtherNativeSupport (j := j) s W U).IsTriangulated :=
  furtherNativeSupportTriangulated _ _ _

scoped instance nativeFurther_retracts {j : ℕ} (s : Bool)
    (W U : Set (TestSpace.sphere (2 * j + 3)).top) :
    (furtherNativeSupport (j := j) s W U).IsStableUnderRetracts := by
  letI : (CompactSupportIn U).IsStableUnderRetracts := cofinalSupportRetracts _ U
  change ((CompactSupportIn U).inverseImage
    ((nativeProp (2 * j + 3) s W).ι ⋙ testInclusion (TestSpace.sphere (2 * j + 3)).top)).IsStableUnderRetracts
  exact ⟨fun r hA => (CompactSupportIn U).prop_of_retract
    (r.map ((nativeProp (2 * j + 3) s W).ι ⋙
      testInclusion (TestSpace.sphere (2 * j + 3)).top)) hA⟩

variable {j : ℕ} (T : Geometry j) (hT : SemialgebraicDuality T)
  (W U : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ)

abbrev nativeFurtherDuality (s : Bool) :=
  SupportDuality.restrictedDuality (nativeDuality T hT s W m)
    (furtherNativeSupport (j := j) s W U) (furtherNativeSupport_dual T hT s W U m)

abbrev nativeFurtherInclusion (s : Bool) :=
  SupportDuality.restrictedExactInclusion (nativeDuality T hT s W m)
    (furtherNativeSupport (j := j) s W U) (furtherNativeSupport_dual T hT s W U m)

theorem nativeFurther_exact (s : Bool) : (nativeFurtherDuality T hT W U m s).IsExact :=
  Verdier.coverRestricted_isExact (nativeDuality T hT s W m)
    (nativeDuality_exact T hT s W m) (furtherNativeSupport (j := j) s W U)
    (furtherNativeSupport_dual T hT s W U m)

abbrev nativeBoundaryDuality (s : Bool) :=
  neighborDuality (nativeFurtherDuality T hT W U m s) (nativeFurther_exact T hT W U m s)

abbrev nativeSupportQuotientDuality (s : Bool) :=
  Verdier.nativeQuotientDuality (furtherNativeSupport (j := j) s W U)
    (nativeDuality T hT s W m) (nativeDuality_exact T hT s W m)
    (furtherNativeSupport_dual T hT s W U m)

abbrev nativeSupportProjection (s : Bool) :=
  Verdier.nativeQuotientFunctor (furtherNativeSupport (j := j) s W U)
    (nativeDuality T hT s W m) (nativeDuality_exact T hT s W m)
    (furtherNativeSupport_dual T hT s W U m)

abbrev nativeSupportQuotientComparison :=
  Verdier.nativeQuotientMap
    (furtherNativeSupport (j := j) true W U) (furtherNativeSupport (j := j) false W U)
    (nativeDuality T hT true W m) (nativeDuality_exact T hT true W m)
    (furtherNativeSupport_dual T hT true W U m)
    (nativeDuality T hT false W m) (nativeDuality_exact T hT false W m)
    (furtherNativeSupport_dual T hT false W U m)
    (supportedNativeFunctor T hT W m) (fun _ h => h)

/-- The two actual canonical rows supplied by the frozen hypothesis. -/
abbrev NativeLocalizationRows :=
  SupportLocalizationRows
    (nativeDuality T hT true W m) (nativeDuality_exact T hT true W m)
    (nativeDuality T hT false W m) (nativeDuality_exact T hT false W m)
    (furtherNativeSupport (j := j) true W U) (furtherNativeSupport (j := j) false W U)
    (furtherNativeSupport_dual T hT true W U m) (furtherNativeSupport_dual T hT false W U m)
    (supportedNativeFunctor T hT W m) (fun _ h => h)

/-- Specialize LocalizationRows to the actual supported sphere categories
and their canonical quotient maps, including both ambient embeddings. -/
theorem nativeLocalizationRows_of_rows (rows : LocalizationRows) :
    Nonempty (NativeLocalizationRows T hT W U m) := by
  let S := (TestSpace.sphere (2 * j + 3)).top
  let E₁ := (nativeProp (2 * j + 3) true W).ι ⋙ testInclusion S
  let E₂ := (nativeProp (2 * j + 3) false W).ι ⋙ testInclusion S
  exact supportLocalizationRows_of_rows
    (nativeDuality T hT true W m) (nativeDuality_exact T hT true W m)
    (nativeDuality T hT false W m) (nativeDuality_exact T hT false W m)
    (furtherNativeSupport (j := j) true W U) (furtherNativeSupport (j := j) false W U)
    (furtherNativeSupport_dual T hT true W U m) (furtherNativeSupport_dual T hT false W U m)
    (supportedNativeFunctor T hT W m) (fun _ h => h) rows S S E₁ E₂

end
end Submission.Obl.hs304_reduced_stage_chain
