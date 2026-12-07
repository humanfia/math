import Submission.Obl.hs304_test_map_compactifications.Bounded

namespace Submission.Obl.hs304_test_map_compactifications

open Set Topology Submission.Lib.HS304SheafWitt

/-- A continuous map on a test space extends properly across a dense open embedding. -/
theorem exists_factorization (X Y : TestSpace) (f : C(X.top, Y.top)) :
    ∃ (W : TestSpace) (a : C(X.top, W.top)) (p : C(W.top, Y.top)),
      IsOpenEmbedding a ∧ IsProperMap p ∧ p.comp a = f ∧ DenseRange a := by
  obtain ⟨K, j, hK, hj, hd⟩ := exists_compact_embedding X
  letI : CompactSpace K.top := hK
  letI : T2Space Y.top := Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 Y
  let g : X.top → K.top × Y.top := fun x => (j x, f x)
  have hg : IsEmbedding g :=
    (hj.isEmbedding.prodMap IsEmbedding.id).comp (isEmbedding_graph f.continuous)
  have hl : IsLocallyClosed (range g) := isLocallyClosed_range_pair hj f.continuous
  let W := testSubspace (testProd K Y) (closure (range g)) isClosed_closure.isLocallyClosed
  let a : C(X.top, W.top) := ⟨closureLift g, hg.continuous.codRestrict _⟩
  let p : C(W.top, Y.top) := ⟨fun w => w.val.2, continuous_snd.comp continuous_subtype_val⟩
  refine ⟨W, a, p, closureLift_isOpenEmbedding hg hl, ?_, rfl, closureLift_denseRange g⟩
  exact isProperMap_snd_of_compactSpace.comp isClosed_closure.isProperMap_subtypeVal

end Submission.Obl.hs304_test_map_compactifications
