import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_attached_high_disks_relative_compression.FromAttachCells
import Submission.Obl.hs304_attached_high_disks_relative_compression.Compression
set_option linter.unusedVariables false

/-!
# `Submission.hs304_attached_high_disks_relative_compression`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_attached_high_disks_relative_compression`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_attached_high_disks_relative_compression/`
belong to this obligation.
-/

theorem Submission.hs304_attached_high_disks_relative_compression : ∀ (X Y : TopCat.{0}) (f : C(X, Y)) (m : ℕ), T1Space X → T1Space Y → Topology.IsClosedEmbedding f → Nonempty (HomotopicalAlgebra.AttachCells.{0} (fun d : {d : ℕ // m ≤ d} => TopCat.diskBoundaryInclusion.{0} d.val) (TopCat.ofHom f)) → (∀ (k : ℕ), k < m → ∀ g : C((Fin k → ↥unitInterval), Y), ∃ h : C((Fin k → ↥unitInterval), X), ContinuousMap.HomotopicRel g (f.comp h) (g ⁻¹' Set.range f)) := by
  intro X Y f m _ _ hf hc k hkm g
  obtain ⟨c⟩ := hc
  exact Submission.Obl.hs304_attached_high_disks_relative_compression.DiskAttachment.compress_cube
    (Submission.Obl.hs304_attached_high_disks_relative_compression.diskAttachmentOfAttachCells c)
    (fun i => hkm.trans_le (c.π i).property) hf.isEmbedding g
