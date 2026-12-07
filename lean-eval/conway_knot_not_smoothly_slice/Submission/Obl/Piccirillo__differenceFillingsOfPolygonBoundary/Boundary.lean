import Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary.Polygon
import Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary.EdgeClasses
import Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary.Descent

namespace Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary

open Set Function LeanEval.KnotTheory Submission.Lib.KirbyPants
open Submission.Obl.Piccirillo__matchSplitRims
open scoped unitInterval

noncomputable section

attribute [local instance] valuesAddCommGroup

variable {Y : Type*} [TopologicalSpace Y] [PathConnectedSpace Y]
variable (base : Y) [hm : IsMulCommutative (FundamentalGroup Y base)]
variable (Q : PLKnot) (B : Set R3) (f : C(↥(Bᶜ),Y))

private theorem sides_sum_zero (hb : BoundsInComplement Q.vertices B) :
    ∑ i : Fin Q.vertices.length, edgeValue base f (polygonEdge Q i).1 (polygonEdge Q i).2 = 0 := by
  obtain ⟨ts, he, hd⟩ := hb
  obtain ⟨L, hL⟩ := exists_edge_evaluation base f
  have hz : L (ts.map faceBoundary).sum = 0 := by
    rw [map_list_sum, List.map_map]
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    simpa only [comp_apply, faceBoundary, map_add, hL] using
      edgeValue_triangle base f t (disjoint_left.mp (hd t ht))
  simpa only [he, polygon_chain_sum, map_sum, hL] using hz

private def breakTime (k : Fin (Q.vertices.length+1)) : I :=
  ⟨k.val / (Q.vertices.length : ℝ), by positivity,
    (div_le_one (by exact_mod_cast length_pos Q)).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)⟩

private theorem breakTime_affine (i : Fin Q.vertices.length) (t : I) :
    ((Icc.convexComb (breakTime Q i.castSucc) (breakTime Q i.succ) t : I) : ℝ) * Q.vertices.length
      = i.val + t := by
  have hn : (Q.vertices.length : ℝ) ≠ 0 := by exact_mod_cast (length_pos Q).ne'
  rw [Icc.coe_convexComb]
  simp only [breakTime, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

include hm in
/-- The inclusion of this boundary followed by any map to a space with
abelian fundamental group is nullhomotopic. -/
theorem polygon_null (hQ : Q.IsSimple) (hb : BoundsInComplement Q.vertices B) :
    (f.comp ⟨inclusion (polygon_avoids Q B hQ hb), continuous_inclusion _⟩).Nullhomotopic := by
  let F : C(Q.image,Y) := f.comp ⟨inclusion (polygon_avoids Q B hQ hb), continuous_inclusion _⟩
  let h := polygon_simpleLoop Q hQ
  let c := traversal h (polygon_loop_range Q)
  let p : Path (F (c 0)) (F (c 0)) :=
    ⟨F.comp c, rfl, congrArg F (traversal_ends h (polygon_loop_range Q)).symm⟩
  have hs (i : Fin Q.vertices.length) :
      pathValue base (p.subpath (breakTime Q i.castSucc) (breakTime Q i.succ)) =
        edgeValue base f (polygonEdge Q i).1 (polygonEdge Q i).2 := by
    rw [edgeValue_of_mem base f (polygon_side_avoids Q B hQ hb i)]
    apply pathValue_congr
    intro s
    apply congrArg f
    apply Subtype.ext
    change plCurve Q.vertices
      (((Icc.convexComb (breakTime Q i.castSucc) (breakTime Q i.succ) s : I) : ℝ) * Q.vertices.length) = _
    rw [breakTime_affine, pl_on_side]
    rfl
  have hsum := pathValue_subdivision base p (breakTime Q)
  have ht0 : breakTime Q 0 = 0 := Subtype.ext (by simp [breakTime])
  have ht1 : breakTime Q (Fin.last _) = 1 := Subtype.ext (by
    simp [breakTime, (length_pos Q).ne'])
  simp only [hs, sides_sum_zero base Q B f hb] at hsum
  have hp : pathValue base p = 0 := by
    refine (pathValue_congr base (p := p) ?_).trans hsum
    intro s
    change p s = p (Icc.convexComb _ _ s)
    rw [ht0, ht1]
    congr 1
    apply Subtype.ext
    simp
  obtain ⟨H⟩ := null_of_pathValue base hp
  obtain ⟨G,hG⟩ := descend_traversal h (polygon_loop_range Q) H.toHomotopy.toContinuousMap
    (fun u => (H.source u).trans (H.target u).symm)
  refine ⟨F (c 0), ⟨⟨G, ?_, ?_⟩⟩⟩
  · intro v
    obtain ⟨s,rfl⟩ := traversal_surjective h (polygon_loop_range Q) v
    exact (hG 0 s).trans (H.apply_zero s)
  · intro v
    obtain ⟨s,rfl⟩ := traversal_surjective h (polygon_loop_range Q) v
    exact (hG 1 s).trans (H.apply_one s)

end
end Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary
