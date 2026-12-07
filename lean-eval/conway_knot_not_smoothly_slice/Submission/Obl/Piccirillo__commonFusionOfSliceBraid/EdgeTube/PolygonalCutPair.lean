-- Adapted from this LOT tree, o154/x0408 at 61b884a, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PolygonalCutPair.lean.
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.FaceCyclesLand
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.GeneralCrosscut

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube.JordanPieces

open Set
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies
open _root_.Schoenflies (IsPolygonal)

/-- Cutting a polygonal Jordan rim at two specified points splits it
into two polygonal arcs, for either choice of the first side. -/
theorem polygonal_cut_pair {J A B : Set Plane} {p q : Plane}
    (j : IsJordanCurve J) (poly : IsPolygonal J) (pair : IsCutPair J p q A B) :
    IsPolygonal A ∧ IsPolygonal B := by
  have both := pair.inter_eq.symm.subset (mem_insert p {q})
  have both' := pair.inter_eq.symm.subset (show q ∈ ({p,q} : Set Plane) from Or.inr rfl)
  obtain ⟨m,P,a,k,carrier,left,right,lo,hi⟩ := exists_prePolygon_split j poly
    (pair.union_eq.subset (Or.inl both.1)) (pair.union_eq.subset (Or.inl both'.1))
    (_root_.Schoenflies.IsArcBetween.ne pair.fst)
  let b := a+(k : ZMod (m+3))
  let n := m+3-k
  have upper : k ≤ m+3 := by omega
  have good : 1 ≤ n := by dsimp [n]; omega
  have other : n ≤ m+2 := by dsimp [n]; omega
  have united : P.arc a k ∪ P.arc b n = J := (P.arc_union a upper).trans carrier
  have ends : P.arc a k ∩ P.arc b n = {p,q} := by
    dsimp only [b,n]
    rw [P.arc_inter a lo hi,left,right]
  have nonsingle : ¬ P.arc a k ⊆ ({p,q} : Set Plane) := by
    rw [← left,← right]
    exact P.arc_not_subset_endpoints a lo hi
  have bEnd : P.vertex b = q := right
  have back : b+(n : ZMod (m+3)) = a := zmod_add_sub_cancel upper a
  have nonsingle' : ¬ P.arc b n ⊆ ({p,q} : Set Plane) := by
    have h := P.arc_not_subset_endpoints b good other
    rwa [bEnd,back,left,pair_comm q p] at h
  have sides := two_arcs_unique_of_isClosed pair.union_eq pair.inter_eq united ends
    pair.fst pair.snd (P.isCompact_arc _ _).isClosed (P.isCompact_arc _ _).isClosed nonsingle nonsingle'
  rcases sides with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨P.isPolygonal_arc a lo,P.isPolygonal_arc b good⟩
  · exact ⟨P.isPolygonal_arc b good,P.isPolygonal_arc a lo⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube.JordanPieces
