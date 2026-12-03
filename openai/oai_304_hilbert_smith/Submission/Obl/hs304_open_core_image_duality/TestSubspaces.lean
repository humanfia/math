-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/TestSubspaces.lean. Earlier source credits are retained below.
import Submission.Lib.HS304CompactSourceFunctors.TestTopology

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_open_core_image_duality

open Topology Set TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

/-- A locally closed subspace remains an actual Euclidean test space. -/
def testSubspace (X : TestSpace) (s : Set X.top) (hs : IsLocallyClosed s) : TestSpace where
  top := TopCat.of s
  euclidean := by
    obtain ⟨n, t, ht, ⟨e⟩⟩ := X.euclidean
    let f : X.top → EuclideanSpace ℝ (Fin n) := fun x => (e x).val
    have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
    have hr : Set.range f = t := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact (e x).property
      · intro hy
        refine ⟨e.symm ⟨y, hy⟩, ?_⟩
        exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
    refine ⟨n, f '' s, hs.image hf.isInducing ?_, ⟨hf.homeomorphImage s⟩⟩
    rwa [hr]

/-- In particular, any open part has its literal subtype topology. -/
abbrev testOpenSubspace (X : TestSpace) (V : Opens X.top) : TestSpace :=
  testSubspace X V V.isOpen.isLocallyClosed

end
end Submission.Obl.hs304_open_core_image_duality
