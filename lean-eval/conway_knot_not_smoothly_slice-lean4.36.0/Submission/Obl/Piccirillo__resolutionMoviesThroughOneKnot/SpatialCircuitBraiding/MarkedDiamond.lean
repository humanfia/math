-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/MarkedDiamond.lean.
-- Adapted from o004/x0003 7c25b66, Submission/Obl/Piccirillo__rankOneOfSliceBraid/MarkedDiamond.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.DiamondGraph

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open Set Function AffineMap LeanEval.KnotTheory
open Lib.RelativeGraphBraiding GraphPerturbation Lib.BandedUnlink
open SaddleReading.SaddleGerm

noncomputable section

variable {ι : Type*} (a b : ι → R3)

def centralCell (k : Spoke) : DiamondCell a b :=
  if k.1 then spokeLastCell a b k else spokeFirstCell a b k
def outerCell (k : Spoke) : DiamondCell a b :=
  if k.1 then spokeFirstCell a b k else spokeLastCell a b k

def spokeTag (k : Spoke) : Fin 4 := if k.1 then if k.2 then 0 else 1 else if k.2 then 2 else 3

theorem central_endpoints (k : Spoke) :
    diamondFirst a b (centralCell a b k) = SaddleReading.SaddleGerm.first (spokeTag k) ∧
    diamondLast a b (centralCell a b k) = SaddleReading.SaddleGerm.last (spokeTag k) := by
  have cut (k : Spoke) : transformedSpoke k (spokeCut k) = placedSpoke k.1 k.2 (tipLength k.1 k.2) :=
    congrArg (placedSpoke k.1 k.2) (spoke_at_cut k)
  have zero (i : Bool) : transformedSpoke (false,i) 0 = SaddleReading.SaddleGerm.center := by
    change saddlePosition.H 1 ((0:ℝ) • output i) = _; rw [zero_smul,positioned_zero]
  have one (i : Bool) : transformedSpoke (true,i) 1 = SaddleReading.SaddleGerm.center := by
    change saddlePosition.H 1 (((1:ℝ)-1) • input i) = _; rw [sub_self,zero_smul,positioned_zero]
  rcases k with ⟨_|_,i⟩
  · change transformedSpoke (false,i) 0 = _ ∧ transformedSpoke (false,i) (spokeCut (false,i)) = _
    have tag : SaddleReading.SaddleGerm.first (spokeTag (false,i)) = SaddleReading.SaddleGerm.center ∧
        SaddleReading.SaddleGerm.last (spokeTag (false,i)) = outTip i := by
      cases i <;> exact ⟨rfl,rfl⟩
    have ec : placedSpoke false i (tipLength false i) = outTip i := rfl
    exact ⟨(zero i).trans tag.1.symm,((cut (false,i)).trans ec).trans tag.2.symm⟩
  · change transformedSpoke (true,i) (spokeCut (true,i)) = _ ∧ transformedSpoke (true,i) 1 = _
    have tag : SaddleReading.SaddleGerm.first (spokeTag (true,i)) = inTip i ∧
        SaddleReading.SaddleGerm.last (spokeTag (true,i)) = SaddleReading.SaddleGerm.center := by
      cases i <;> exact ⟨rfl,rfl⟩
    have ec : placedSpoke true i (tipLength true i) = inTip i := rfl
    exact ⟨((cut (true,i)).trans ec).trans tag.1.symm,(one i).trans tag.2.symm⟩

theorem central_only {rev : Bool} (E : DiamondExterior a b rev) (e : DiamondCell a b)
    (hit : SaddleReading.SaddleGerm.center ∈ segment ℝ (diamondFirst a b e) (diamondLast a b e)) :
    ∃ k : Spoke, e = centralCell a b k := by
  rcases e with ⟨i,c,mem⟩
  obtain ⟨t,ht,eq⟩ := ((diamondSubdivision a b i).straight c mem).symm ▸ hit
  have raw : diamondArc a b i t = 0 := (LeftInverse.injective (saddlePosition.inv_left 1)) (eq.trans positioned_zero.symm)
  have bounds := (diamondSubdivision a b i).bounds _ mem
  have tin : t ∈ Icc (0:ℝ) 1 := ⟨bounds.1.trans ht.1,ht.2.trans bounds.2.2⟩
  cases i with
  | inl i =>
    have zero : (0:R3) ∈ flatStrip rev '' strip := by
      have h := flatSpoke_in_strip rev (false,false) (s := 0) (by norm_num)
      simpa [flatSpoke,spokeRadius,spokePoint] using h
    have onEdge : 0 ∈ segment ℝ (a i) (b i) := raw ▸ lineMap_mem_segment ℝ (a i) (b i) tin
    exact (zero_not_corner (E.clear ⟨mem_iUnion_of_mem i onEdge,zero⟩)).elim
  | inr k =>
    change flatSpoke k t = 0 at raw
    have eqr : spokeRadius k t = 0 := spokePoint_injective k.1 k.2
      (show flatSpoke k t = spokePoint k.1 k.2 0 by simpa [spokePoint] using raw)
    have cell : c = (0,spokeCut k) ∨ c = (spokeCut k,1) := by
      rw [spoke_cells] at mem
      exact mem
    rcases k with ⟨_|_,i⟩
    · change t=0 at eqr
      rcases cell with rfl|rfl
      · exact ⟨(false,i),rfl⟩
      · exact ((spokeCut_mem (false,i)).1.not_ge (ht.1.trans_eq eqr)).elim
    · change 1-t=0 at eqr
      have et : t=1 := by linarith
      rcases cell with rfl|rfl
      · exact ((spokeCut_mem (true,i)).2.not_ge (et ▸ ht.2)).elim
      · exact ⟨(true,i),rfl⟩

/-- Four ordered straight spokes and an embedded exterior meeting the
diamond only at its corner vertices give the marked graph needed by the
relative Alexander theorem. Its protected set is the actual saddle center. -/
theorem marked_diamond {rev : Bool} (E : DiamondExterior a b rev) :
    MarkedGraph (diamondFirst a b) (diamondLast a b) (range tip) {SaddleReading.SaddleGerm.center} := by
  have tagged (j : Fin 4) : ∃ k : Spoke, spokeTag k = j := by
    fin_cases j
    · exact ⟨(true,true),rfl⟩
    · exact ⟨(true,false),rfl⟩
    · exact ⟨(false,true),rfl⟩
    · exact ⟨(false,false),rfl⟩
  refine ⟨diamond_embedded a b E,?_,shadow_injective,shadow_off_axis,shadow_regular,isCompact_singleton,?_,?_⟩
  · intro x hx
    obtain ⟨j,h|h⟩ := marked_end x hx
    · obtain ⟨k,rfl⟩ := tagged j
      exact Or.inl ⟨_,(central_endpoints a b k).1.trans h⟩
    · obtain ⟨k,rfl⟩ := tagged j
      exact Or.inr ⟨_,(central_endpoints a b k).2.trans h⟩
  · rintro x (rfl : x = _)
    apply mem_iUnion_of_mem (centralCell a b (false,true))
    rw [(central_endpoints a b _).1]
    exact left_mem_segment ..
  · rintro e x (rfl : x = _) onEdge
    obtain ⟨k,rfl⟩ := central_only a b E e onEdge
    rw [(central_endpoints a b k).1,(central_endpoints a b k).2]
    exact ⟨first_mem _,last_mem _,oriented_tip _⟩

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
