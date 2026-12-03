import Mathlib
import ChallengeDeps
import Submission.Lib.HS304PoleRowInputs
import Submission.Obl.hs304_witt_localization_rows.SourceExactness
import Submission.Obl.hs304_witt_localization_rows.BoundaryOfEmbedding
import Submission.Obl.hs304_witt_localization_rows.BoundaryExactness
import Submission.Lib.HS304LocalizationBoundary
import Submission.Obl.hs304_localization_cone_pullback
import Submission.Obl.hs304_localization_cone_naturality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedVariables false

/-!
# Natural Witt localization rows

The two children isolate denominator-congruence surgery and functorial
transport of the cone relation. Source and quotient exactness, conditional
boundary descent, and the actual-neutral range are proved in the owned
helpers due to session x1216.
-/

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Lib.HS304SemialgebraicWitt Submission.Lib.HS304LocalizationBoundary

theorem Submission.hs304_witt_localization_rows : Submission.Lib.HS304PoleRowInputs.LocalizationRows := by
  intro X₁ X₂ J₁ K₁ Q₁ J₂ K₂ Q₂
  intro _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _
  intro E₁ E₂ _ _ hEA₁ hEA₂ hET₁ hET₂ hEFu₁ hEFa₁ hEFu₂ hEFa₂
  intro DJ₁ DK₁ DQ₁ DJ₂ DK₂ DQ₂ hJ₁ hK₁ hQ₁ hJ₂ hK₂ hQ₂
  intro ι₁ π₁ ι₂ π₂ gJ gK gQ
  intro hIFu₁ hIFa₁ hIFu₂ hIFa₂ hRetr₁ hRetr₂ hLoc₁ hLoc₂ hSqI hSqP
  letI := hEA₁
  letI := hEA₂
  letI := hET₁
  letI := hET₂
  letI := hEFu₁
  letI := hEFa₁
  letI := hEFu₂
  letI := hEFa₂
  letI := hIFu₁
  letI := hIFa₁
  letI := hIFu₂
  letI := hIFa₂
  letI := hLoc₁
  letI := hLoc₂
  have hInv₁ := Submission.hs304_localization_cone_pullback
    X₁ J₁ K₁ Q₁ E₁ hEA₁ hET₁ hEFu₁ hEFa₁
    DJ₁ DK₁ DQ₁ hJ₁ hK₁ hQ₁ ι₁ π₁ hIFu₁ hIFa₁ hRetr₁ hLoc₁
  have hInv₂ := Submission.hs304_localization_cone_pullback
    X₂ J₂ K₂ Q₂ E₂ hEA₂ hET₂ hEFu₂ hEFa₂
    DJ₂ DK₂ DQ₂ hJ₂ hK₂ hQ₂ ι₂ π₂ hIFu₂ hIFa₂ hRetr₂ hLoc₂
  obtain ⟨δ₁, hδ₁⟩ :=
    Submission.Obl.hs304_witt_localization_rows.BoundaryDescent.exists_boundary_of_embedding
      X₁ E₁ hJ₁ hK₁ ι₁ π₁ hRetr₁ hInv₁
  obtain ⟨δ₂, hδ₂⟩ :=
    Submission.Obl.hs304_witt_localization_rows.BoundaryDescent.exists_boundary_of_embedding
      X₂ E₂ hJ₂ hK₂ ι₂ π₂ hRetr₂ hInv₂
  obtain ⟨hexQ₁, hrange₁⟩ :=
    Submission.Obl.hs304_witt_localization_rows.BoundaryExactnessProof.boundary_properties_of_embedding
      X₁ E₁ hJ₁ hK₁ ι₁ π₁ hRetr₁ δ₁ hδ₁
  obtain ⟨hexQ₂, hrange₂⟩ :=
    Submission.Obl.hs304_witt_localization_rows.BoundaryExactnessProof.boundary_properties_of_embedding
      X₂ E₂ hJ₂ hK₂ ι₂ π₂ hRetr₂ δ₂ hδ₂
  have hexK₁ := Submission.Obl.hs304_witt_localization_rows.source_exactness_of_embedding
    X₁ E₁ hK₁ ι₁ π₁ hRetr₁
  have hexK₂ := Submission.Obl.hs304_witt_localization_rows.source_exactness_of_embedding
    X₂ E₂ hK₂ ι₂ π₂ hRetr₂
  refine ⟨δ₁, δ₂, hexK₁, hexQ₁, hrange₁, hexK₂, hexQ₂, hrange₂, ?_⟩
  intro x
  have hR₁ : BoundaryRelation hJ₁ hK₁ ι₁ π₁ x (δ₁ x) :=
    (hδ₁ x (δ₁ x)).mpr rfl
  have hR₂ := Submission.hs304_localization_cone_naturality
    J₁ K₁ Q₁ J₂ K₂ Q₂ DJ₁ DK₁ DQ₁ DJ₂ DK₂ DQ₂ hJ₁ hK₁ hQ₁ hJ₂ hK₂ hQ₂
    ι₁ π₁ ι₂ π₂ gJ gK gQ hSqI hSqP x (δ₁ x) hR₁
  exact ((hδ₂ _ _).mp hR₂).symm
