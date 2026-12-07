import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ArcSubdivisions
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Geometry.ArcGraphs

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.BraidingEdge

open Set Function AffineMap LeanEval.KnotTheory PolygonalArcs

noncomputable section

/-- Retain the exact cuts of a polygonal chain in the directed graph. -/
def affineSubdivision {f : ℝ → R3} {a b : ℝ} (C : Chain a b f) : SegmentSubdivision f a b where
  cells := range (fun i : Fin C.size => (C.lo i,C.hi i))
  finite := finite_range _
  bounds := by
    rintro _ ⟨i,rfl⟩
    exact ⟨(C.bounds i).1,C.ordered i,(C.bounds i).2⟩
  ordered := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    have ij : i ≠ j := fun e => ne (e ▸ rfl)
    rcases lt_or_gt_of_ne ij with lt|lt
    · exact Or.inl (C.cut.monotone (show i.succ ≤ j.castSucc from lt))
    · exact Or.inr (C.cut.monotone (show j.succ ≤ i.castSucc from lt))
  straight := by
    rintro _ ⟨i,rfl⟩
    exact C.image_cell i
  follows := by
    have pieces (i : Fin C.size) :
        ArcChain (cellRelation f (range (fun k : Fin C.size => (C.lo k,C.hi k))))
          (f (C.cut i.castSucc)) (f (C.cut i.succ)) (f '' Icc (C.cut i.castSucc) (C.cut i.succ)) :=
      .step ⟨⟨_,mem_range_self i,rfl,rfl⟩,C.image_cell i⟩
    simpa only [C.first,C.last] using ArcChain.of_cuts f C.cut pieces

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.BraidingEdge
