import Mathlib
import ChallengeDeps
import Submission.Lib.HS304HomotopyMaps
import Submission.Obl.hs304_high_class_disk_attachment.Family
import Submission.Obl.hs304_high_class_disk_attachment.CategoricalAttach
set_option linter.unusedVariables false

/-!
# Simultaneously attach disks killing all high source homotopy classes

The small cell family indexes based cubical loops. Its attaching spheres
extend over the characteristic disks, so the actual induced homomorphisms
annihilate all source classes in the specified degrees.
-/

namespace Submission.Obl.hs304_high_class_disk_attachment

theorem _root_.Submission.hs304_high_class_disk_attachment : ∀ (X : TopCat.{0}), T1Space X → ∀ r : ℕ, ∃ (Y : TopCat.{0}) (f : C(X, Y)), T1Space Y ∧ Topology.IsClosedEmbedding f ∧ Nonempty (HomotopicalAlgebra.AttachCells.{0} (fun d : {d : ℕ // r + 4 ≤ d} => TopCat.diskBoundaryInclusion.{0} d.val) (TopCat.ofHom f)) ∧ (∀ (x : X) (i : ℕ), r < i → ∀ a : HomotopyGroup.Pi (i + 2) X x, Submission.Lib.HS304HomotopyMaps.inducedMapHom (i + 1) x f a = 1) := by
  intro X hX r
  let := hX
  obtain ⟨Y, f, c, hY, hf, hattach, hc⟩ :=
    exists_attachDisks_categorical X (r + 4) (killingDimension X r) (killingAttachingMap X r)
  exact ⟨Y, f, hY, hf, hattach, killsHigh_of_characteristic_maps X Y r f c hc⟩

end Submission.Obl.hs304_high_class_disk_attachment
