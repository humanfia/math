import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_compact_source_duality.Assembly
import Submission.Obl.hs304_compact_source_duality.Raw
import Submission.Obl.hs304_compact_source_bounded
import Submission.Obl.hs304_normalized_reflexive_verdier
import Submission.Obl.hs304_compact_support_image_duality
import Submission.Obl.hs304_compact_witt_homotopy

set_option autoImplicit false

/-!
Choose one normalized local/core duality system, extend its actual compact
images, and apply the neutral-cylinder Witt theorem to those same choices.
-/

theorem Submission.hs304_compact_source_duality :
    ∀ j : ℕ, Nonempty (Submission.Lib.HS304SheafWitt.Geometry j) := by
  intro j
  obtain ⟨S, ⟨N⟩⟩ := Submission.hs304_normalized_reflexive_verdier j
    Submission.hs304_compact_source_bounded
  obtain ⟨P⟩ := Submission.hs304_compact_support_image_duality j S N
  obtain ⟨H⟩ := Submission.hs304_compact_witt_homotopy j S N P
  exact ⟨Submission.Obl.hs304_compact_source_duality.assemble
    (Submission.Obl.hs304_compact_source_duality.Raw.system S)
    (Submission.Obl.hs304_compact_source_duality.Raw.models S N)
    (Submission.Obl.hs304_compact_source_duality.Raw.compactImages S P)
    (Submission.Obl.hs304_compact_source_duality.Raw.wittHomotopy S P H)⟩
