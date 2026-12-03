import Submission.Obl.hs304_test_map_compactifications.Models
import Submission.Obl.hs304_test_map_compactifications.Closure

namespace Submission.Obl.hs304_test_map_compactifications

open Set Topology Submission.Lib.HS304SheafWitt

/-- Every test space is an open dense subspace of a compact test space. -/
theorem exists_compact_embedding (X : TestSpace) :
    ∃ (K : TestSpace) (a : C(X.top, K.top)),
      CompactSpace K.top ∧ IsOpenEmbedding a ∧ DenseRange a := by
  obtain ⟨n, s, hs, ⟨e⟩⟩ := X.euclidean
  let E := EuclideanSpace ℝ (Fin n)
  let b : E → E := fun z => (Homeomorph.unitBall z).val
  have hb : IsOpenEmbedding b :=
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding
  let j : X.top → E := fun x => b (e x).val
  have hj : IsEmbedding j := hb.isEmbedding.comp (IsEmbedding.subtypeVal.comp e.isEmbedding)
  have her : range (fun x : X.top => (e x).val) = s := by
    change range (Subtype.val ∘ e) = s
    rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_val]
  have hr : range j = b '' s := by
    change range (b ∘ (fun x : X.top => (e x).val)) = b '' s
    rw [range_comp, her]
  have hl : IsLocallyClosed (range j) := by
    rw [hr]
    exact hs.image hb.isEmbedding.isInducing hb.isOpen_range.isLocallyClosed
  have hc : IsCompact (closure (range j)) := by
    apply (isCompact_closedBall (0 : E) 1).closure_of_subset
    rintro _ ⟨x, rfl⟩
    exact Metric.ball_subset_closedBall (Homeomorph.unitBall (e x).val).property
  let K : TestSpace :=
    ⟨TopCat.of (closure (range j)), n, closure (range j),
      isClosed_closure.isLocallyClosed, ⟨Homeomorph.refl _⟩⟩
  let a : C(X.top, K.top) :=
    ⟨closureLift j, hj.continuous.codRestrict _⟩
  exact ⟨K, a, isCompact_iff_compactSpace.mp hc,
    closureLift_isOpenEmbedding hj hl, closureLift_denseRange j⟩

end Submission.Obl.hs304_test_map_compactifications
