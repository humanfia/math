-- From this LOT tree, o157/x0400 at aaf2016, Submission/Obl/Piccirillo__extendProperDiskAcrossCutBall/CutBallCells.lean.
-- Adapted from o150, session x0355, commit 4210663, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/CutBallCells.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.CutBallGluing

open Set Function Topology LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

/-- Once the two sides of a cut are individually three-cells, their unmarked
charts realize the prescribed values simultaneously on the cut and the outer surface. -/
theorem fill_cut_from_cells {A B S T : Set R3} (hA : IsCompact A) (hB : IsCompact B)
    (cvA : Convex ℝ A) (cvB : Convex ℝ B)
    (inA : (interior A).Nonempty) (inB : (interior B).Nonempty)
    (source : A ∩ B ⊆ frontier A ∩ frontier B) (target : S ∩ T ⊆ frontier S ∩ frontier T)
    (a : Nonempty (A ≃ₜ S)) (b : Nonempty (B ≃ₜ T))
    (F : R3 → R3) (cont : ContinuousOn F (frontier A ∪ frontier B))
    (inj : InjOn F (frontier A ∪ frontier B))
    (biA : BijOn F (frontier A) (frontier S)) (biB : BijOn F (frontier B) (frontier T)) :
    ∃ e : (A ∪ B : Set R3) ≃ₜ (S ∪ T : Set R3),
      ∀ x : (A ∪ B : Set R3), x.val ∈ frontier A ∪ frontier B → (e x).val = F x.val := by
  have fill {K V : Set R3} (cmp : IsCompact K) (cv : Convex ℝ K) (inside : (interior K).Nonempty)
      (u : Nonempty (K ≃ₜ V)) (sub : frontier K ⊆ frontier A ∪ frontier B)
      (bi : BijOn F (frontier K) (frontier V)) :
      ∃ k : K ≃ₜ V, ∀ x : K, x.val ∈ frontier K → (k x).val = F x.val := by
    let : CompactSpace (frontier K) := isCompact_iff_compactSpace.mp
      (cmp.of_isClosed_subset isClosed_frontier cmp.isClosed.frontier_subset)
    let d := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bi.bijective)
      ((cont.mono sub).mapsToRestrict bi.mapsTo)
    exact fill_convex_boundary_chart cmp cv inside u.some d
  obtain ⟨u,hu⟩ := fill hA cvA inA a subset_union_left biA
  obtain ⟨v,hv⟩ := fill hB cvB inB b subset_union_right biB
  have back {K V : Set R3} (k : K ≃ₜ V) (x : K) (hx : (k x).val ∈ frontier V) :
      x.val ∈ frontier K := ⟨subset_closure x.2,fun h => hx.2 ((interior_iff_interior_image k x).mp h)⟩
  have compat (x : A) (y : B) : (u x).val = (v y).val ↔ x.val = y.val := by
    constructor
    · intro he
      have hz := target (show (u x).val ∈ S ∩ T from ⟨(u x).2,he ▸ (v y).2⟩)
      have hx := back u x hz.1
      have hy := back v y (he ▸ hz.2)
      exact inj (Or.inl hx) (Or.inr hy) ((hu x hx).symm.trans (he.trans (hv y hy)))
    · intro he
      have hz := source (show x.val ∈ A ∩ B from ⟨x.2,he ▸ y.2⟩)
      exact (hu x hz.1).trans ((congrArg F he).trans (hv y (he ▸ hz.2)).symm)
  obtain ⟨e,ea,eb⟩ := glue_compact_charts hA hB u v compat
  refine ⟨e,?_⟩
  rintro x (hx | hx)
  · exact (ea x (hA.isClosed.frontier_subset hx)).trans (hu _ hx)
  · exact (eb x (hB.isClosed.frontier_subset hx)).trans (hv _ hx)

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall
