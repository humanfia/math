import Mathlib
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304CompactSourceFunctors.TestTopology

namespace Submission.Obl.hs304_test_map_compactifications

open Set Topology Submission.Lib.HS304SheafWitt

/-- Products of test spaces retain their concrete Euclidean models. -/
def testProd (X Y : TestSpace) : TestSpace where
  top := TopCat.of (X.top × Y.top)
  euclidean := by
    obtain ⟨n, s, hs, ⟨e⟩⟩ := X.euclidean
    obtain ⟨m, t, ht, ⟨f⟩⟩ := Y.euclidean
    let h := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)).toHomeomorph.symm
    refine ⟨n + m, h '' (s ×ˢ t), ?_,
      ⟨(e.prodCongr f).trans ((Homeomorph.Set.prod s t).symm.trans (h.image _))⟩⟩
    rw [h.image_eq_preimage_symm]
    exact ((hs.preimage continuous_fst).inter (ht.preimage continuous_snd)).preimage
      h.symm.continuous

/-- A locally closed subspace of a test space is again a test space. -/
def testSubspace (X : TestSpace) (u : Set X.top) (hu : IsLocallyClosed u) : TestSpace where
  top := TopCat.of u
  euclidean := by
    obtain ⟨n, s, hs, ⟨e⟩⟩ := X.euclidean
    let f : X.top → EuclideanSpace ℝ (Fin n) := fun x => (e x).val
    have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
    have hr : range f = s := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact (e x).property
      · intro hy
        obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
        exact ⟨x, congrArg Subtype.val hx⟩
    refine ⟨n, f '' u, hu.image hf.isInducing ?_, ⟨hf.homeomorphImage u⟩⟩
    rwa [hr]

end Submission.Obl.hs304_test_map_compactifications
