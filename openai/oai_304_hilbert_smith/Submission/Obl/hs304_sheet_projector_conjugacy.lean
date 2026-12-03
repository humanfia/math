import Mathlib
import ChallengeDeps
import Submission.Lib.HS304CharacterGeometry
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_test_witt_localization
import Submission.Obl.hs304_sheet_projector_conjugacy.SheetPhasePinning
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

/-!
# `Submission.hs304_sheet_projector_conjugacy`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_sheet_projector_conjugacy`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_sheet_projector_conjugacy/`
belong to this obligation.
-/

theorem Submission.hs304_sheet_projector_conjugacy : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j), Submission.Lib.HS304CharacterGeometry.SheetConjugacy T := by
  intro j T p hp C hm k hk V h hsheets ht S χ a
  obtain ⟨hV, hVne, hinfty, β, hβ, heq⟩ := hsheets
  letI := S.planeIso
  letI := S.orbitIso
  letI := S.collapseIso
  exact Submission.Obl.hs304_sheet_projector_conjugacy.sheetConjugacy_atTest_of_original_coefficients
    T C h ht hinfty β hβ χ a S heq
      (Submission.Obl.hs304_sheet_projector_conjugacy.original_sheet_coefficient_square
        T C h ht hinfty β hβ χ a)
