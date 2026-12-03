import Submission.Obl.hs304_test_witt_localization
import Submission.Obl.hs304_sheet_projector_conjugacy
import Submission.Obl.hs304_compact_character_class_covariance
import Submission.Obl.hs304_concrete_character_measures.Assembly

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures

open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SphereWittInputs

variable {j : ℕ} (T : Geometry j)

/-- The accepted shared localization theorem applies to every geometry,
using the accepted odd point-Witt calculation. -/
theorem geometry_localization_inputs : GermLocalization T ∧ OpenWittLocalization T := by
  exact Submission.hs304_test_witt_localization j T
    ⟨fun x y => (geometry_point_wittGroup_eq_zero T x).trans
      (geometry_point_wittGroup_eq_zero T y).symm⟩

/-- The native system now requires no unproved localization input. -/
noncomputable def geometryLocalizationSystem : LocalizationSystem T :=
  nativeLocalizationSystem T (geometry_localization_inputs T).1
    (geometry_localization_inputs T).2

/-- Assemble the frozen measures with the accepted localization input. -/
theorem measures_of_remaining_inputs
    (ρ : sphereGroup T →+ ℚ) (hρ : IsSphereCoefficient T ρ)
    (hB : SpectralExistence T)
    (hC : CompactCovariance T (geometryLocalizationSystem T))
    (hD : SheetConjugacy T) :
    Submission.Lib.HS304CharacterLattice.CharacterMeasures j (sphereGroup T) ρ :=
  assemble_measures T (geometryLocalizationSystem T) ρ hρ hB hC hD

/-- Sheet conjugacy and localization are now accepted; only the spectral
construction and compact covariance remain in the measure assembly. -/
theorem measures_of_spectral_covariance
    (ρ : sphereGroup T →+ ℚ) (hρ : IsSphereCoefficient T ρ)
    (hB : SpectralExistence T)
    (hC : CompactCovariance T (geometryLocalizationSystem T)) :
    Submission.Lib.HS304CharacterLattice.CharacterMeasures j (sphereGroup T) ρ :=
  measures_of_remaining_inputs T ρ hρ hB hC
    (Submission.hs304_sheet_projector_conjugacy j T)

/-- All geometric inputs except the spectral construction are accepted. -/
theorem measures_of_spectral
    (ρ : sphereGroup T →+ ℚ) (hρ : IsSphereCoefficient T ρ)
    (hB : SpectralExistence T) :
    Submission.Lib.HS304CharacterLattice.CharacterMeasures j (sphereGroup T) ρ :=
  measures_of_spectral_covariance T ρ hρ hB
    (Submission.hs304_compact_character_class_covariance j T (geometryLocalizationSystem T))

/-- The exact frozen o166 statement follows from the exact frozen o215 input. -/
theorem glue_of_spectral
    (hB : ∀ (j : ℕ) (T : Geometry j), SpectralExistence T) :
    ∀ (j : ℕ) (T : Geometry j) (ρ : sphereGroup T →+ ℚ), IsSphereCoefficient T ρ →
      Submission.Lib.HS304CharacterLattice.CharacterMeasures j (sphereGroup T) ρ := by
  intro j T ρ hρ
  exact measures_of_spectral T ρ hρ (hB j T)

end Submission.Obl.hs304_concrete_character_measures
