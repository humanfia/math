-- Adapted from this LOT tree, o154/efd26ca at efd26ca, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PlanarTrace.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Geometry.PolygonalPieces
import LeanPool.Schoenflies.Subarc
import LeanPool.Schoenflies.Polygonal

open Set Schoenflies
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Formulas)
open Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

/-- The image of a compact interval under a continuous finite affine selection
is a polygonal plane set, in the sense used by the Jordan crosscut theorem. -/
theorem polygonal_interval {f : ℝ → Plane} (con : Continuous f) (pl : Formulas f) {a b : ℝ} (ab : a < b) :
    IsPolygonal (f '' Icc a b) := by
  classical
  obtain ⟨F,hF⟩ := pl
  let coeff (L : ℝ →ᵃ[ℝ] Plane) := (L 0,L.linear 1)
  have affine (L : ℝ →ᵃ[ℝ] Plane) (t : ℝ) : L t = PolygonalArcs.formula (coeff L) t := by
    have lm : t • L.linear 1 = L.linear t := by rw [← L.linear.map_smul]; simp
    simpa [coeff,PolygonalArcs.formula,vadd_eq_add,lm,add_comm] using L.map_vadd (0:ℝ) t
  have pieces : PolygonalArcs.Pieces a b f := by
    refine ⟨F.image coeff,fun t _ => ?_⟩
    obtain ⟨L,hL,eq⟩ := hF t
    exact ⟨_,Finset.mem_image_of_mem _ hL,eq.trans (affine L t)⟩
  obtain ⟨n,_,t,first,last,linear⟩ := PolygonalArcs.subdivision ab f con pieces
  have whole (i : Fin (n+1)) : IsPolygonal (f '' Icc a (t i)) := by
    induction i using Fin.induction with
    | zero =>
      simpa only [first,Icc_self,image_singleton,segment_same] using isPolygonal_segment (f a) (f a)
    | succ i ih =>
      have lo : a ≤ t i.castSucc := first.ge.trans (t.monotone (Fin.zero_le _))
      have hi := (t.strictMono i.castSucc_lt_succ).le
      obtain ⟨p,hp⟩ := linear i
      let A := AffineMap.lineMap (k := ℝ) p.1 (p.1+p.2)
      have eval (x : ℝ) : A x = PolygonalArcs.formula p x := by
        simp [A,AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,PolygonalArcs.formula,add_comm]
      have eq : EqOn f A (Icc (t i.castSucc) (t i.succ)) := fun x hx => (hp hx).trans (eval x).symm
      have next : IsPolygonal (f '' Icc (t i.castSucc) (t i.succ)) := by
        rw [eq.image_eq,← segment_eq_Icc hi,image_segment]
        exact isPolygonal_segment _ _
      rw [← Icc_union_Icc_eq_Icc lo hi,image_union]
      exact ih.union next ⟨_,mem_image_of_mem _ (right_mem_Icc.mpr lo),mem_image_of_mem _ (left_mem_Icc.mpr hi)⟩
  simpa only [last] using whole (Fin.last n)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
