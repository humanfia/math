-- Adapted from this LOT tree, obligation o170, session x0623, commit 6b2fe45,
-- Submission/Obl/hs304_compact_witt_homotopy/CompactSubspace.lean.
import Submission.Lib.HS304CompactSourceFunctors.TestTopology

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_form_lift

open Submission.Lib.HS304SheafWitt TopologicalSpace

noncomputable section

/-- Every compact subset of a test space has a closed Euclidean model,
with the literal subtype as its underlying topological space. -/
def compactSubspace (X : TestSpace) (K : Compacts X.top) : TestSpace where
  top := TopCat.of K
  euclidean := by
    obtain ⟨n, s, hs, ⟨e⟩⟩ := X.euclidean
    let f : K → EuclideanSpace ℝ (Fin n) := fun x => (e x.val).val
    have hf : Topology.IsEmbedding f :=
      Topology.IsEmbedding.comp Topology.IsEmbedding.subtypeVal
        (e.isEmbedding.comp Topology.IsEmbedding.subtypeVal)
    exact ⟨n, Set.range f, (isCompact_range hf.continuous).isClosed.isLocallyClosed,
      ⟨hf.toHomeomorph⟩⟩

/-- The actual inclusion of a compact subspace. -/
def compactInclusion (X : TestSpace) (K : Compacts X.top) :
    C((compactSubspace X K).top, X.top) := ⟨Subtype.val, continuous_subtype_val⟩

theorem compactSubspace_compact (X : TestSpace) (K : Compacts X.top) :
    CompactSpace (compactSubspace X K).top := inferInstanceAs (CompactSpace K)

theorem compactInclusion_isClosedEmbedding (X : TestSpace) (K : Compacts X.top) :
    Topology.IsClosedEmbedding (compactInclusion X K) := by
  let : T2Space X.top := Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 X
  exact K.isCompact.isClosed.isClosedEmbedding_subtypeVal

theorem compactInclusion_isProper (X : TestSpace) (K : Compacts X.top) :
    IsProperMap (compactInclusion X K) := (compactInclusion_isClosedEmbedding X K).isProperMap

end
end Submission.Obl.hs304_compact_form_lift
