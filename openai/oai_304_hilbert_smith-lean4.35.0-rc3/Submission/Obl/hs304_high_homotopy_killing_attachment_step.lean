import Mathlib
import ChallengeDeps
import Submission.Lib.HS304HomotopyMaps
import Submission.Obl.hs304_high_class_disk_attachment
import Submission.Obl.hs304_attached_high_disks_relative_compression
import Submission.Obl.hs304_relative_cube_compression_homotopy_groups
set_option linter.unusedVariables false

/-!
# `Submission.hs304_high_homotopy_killing_attachment_step`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_high_homotopy_killing_attachment_step`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_high_homotopy_killing_attachment_step/`
belong to this obligation.
-/

theorem Submission.hs304_high_homotopy_killing_attachment_step : ∀ (X : TopCat.{0}), T1Space X → SimplyConnectedSpace X → ∀ r : ℕ, ∃ (Y : TopCat.{0}) (f : C(X, Y)), T1Space Y ∧ Topology.IsClosedEmbedding f ∧ SimplyConnectedSpace Y ∧ (∀ (x : X) (i : ℕ), i ≤ r → Function.Bijective (Submission.Lib.HS304HomotopyMaps.inducedMapHom (i + 1) x f)) ∧ (∀ (x : X) (i : ℕ), r < i → ∀ a : HomotopyGroup.Pi (i + 2) X x, Submission.Lib.HS304HomotopyMaps.inducedMapHom (i + 1) x f a = 1) := by
  intro X hT1X hX r
  obtain ⟨Y, f, hT1Y, hclosed, hcells, hkill⟩ :=
    Submission.hs304_high_class_disk_attachment X hT1X r
  have hcompress :=
    Submission.hs304_attached_high_disks_relative_compression
      X Y f (r + 4) hT1X hT1Y hclosed hcells
  obtain ⟨hY, hlow⟩ :=
    Submission.hs304_relative_cube_compression_homotopy_groups
      X Y f r hX hclosed.injective hcompress
  exact ⟨Y, f, hT1Y, hclosed, hY, hlow, hkill⟩
