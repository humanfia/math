-- Adapted from this LOT tree, o154/x0408 at 61b884a, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PlanarPolygonChart.lean.
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Realization
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Polygon.PolygonalSchoenflies

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube.TileExchange

open Set
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies
open Submission.Obl.Piccirillo__collarTriangulatedRegion

private def polygonOfPrePolygon {m : ℕ} (P : PrePolygon m) : Moise.PolygonalCircle where
  n := m+3
  three_le := by omega
  vertex := P.vertex
  adjacent_ne := P.vertex_ne_succ
  consecutive_inter i := by
    have idx : i ≠ i+1 := fun h => P.vertex_ne_succ i (congrArg P.vertex h)
    have next : i+1+1 = i+2 := by ring
    rw [← next]
    apply Subset.antisymm
    · intro z hz
      rcases P.edges_meet i (i+1) idx hz with eq | eq
      · rw [eq] at hz ⊢
        rcases P.edges_meet (i+1) i idx.symm ⟨hz.2,hz.1⟩ with h | h
        · exact h
        · have fail := P.vertex_inj (mem_singleton_iff.mp h)
          exact (PrePolygon.two_ne_zero' (m := m) (by linear_combination -fail)).elim
      · exact eq
    · rintro z rfl
      exact ⟨right_mem_segment ..,left_mem_segment ..⟩
  nonadjacent_disjoint i j ne inext jnext := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := P.edges_meet i j ne hx
    have k := P.edges_meet j i ne.symm ⟨hx.2,hx.1⟩
    simp only [mem_insert_iff,mem_singleton_iff] at h k
    rcases h with rfl | rfl <;> rcases k with eq | eq
    · exact ne (P.vertex_inj eq)
    · exact inext (P.vertex_inj eq)
    · exact jnext (P.vertex_inj eq).symm
    · exact ne (add_right_cancel (P.vertex_inj eq))

/-- A polygonal Jordan curve has a cyclic presentation suitable for
the relative polygonal Schoenflies theorem. -/
theorem polygonal_circle_presentation {C : Set Plane}
    (j : IsJordanCurve C) (p : _root_.Schoenflies.IsPolygonal C) : ∃ J : Moise.PolygonalCircle, J.carrier = C := by
  obtain ⟨m,P,h⟩ := exists_prePolygon_of_isJordanCurve j p
  exact ⟨polygonOfPrePolygon P,h⟩

/-- Any two polygonal Jordan curves in the Euclidean plane are carried to
one another by a homeomorphism with finitely many affine formulas in both
directions. -/
theorem polygonal_jordan_chart {C D : Set Plane} (jc : IsJordanCurve C) (pc : _root_.Schoenflies.IsPolygonal C)
    (jd : IsJordanCurve D) (pd : _root_.Schoenflies.IsPolygonal D) :
    ∃ h : Plane ≃ₜ Plane, AffineCharts h ∧ h '' C = D := by
  obtain ⟨J,rfl⟩ := polygonal_circle_presentation jc pc
  obtain ⟨K,rfl⟩ := polygonal_circle_presentation jd pd
  obtain ⟨f,cf,⟨_,⟨p,ip,rfl⟩,ifront,_⟩,_⟩ := J.polygonal_schoenflies_rel univ isOpen_univ (subset_univ _)
  obtain ⟨g,cg,⟨_,⟨q,iq,rfl⟩,jfront,_⟩,_⟩ := K.polygonal_schoenflies_rel univ isOpen_univ (subset_univ _)
  let A := LeanEval.Topology.ClassificationOfSurfaces.Moise.triangleAffineEquiv p q ip iq
  let e := A.toContinuousAffineEquiv.toHomeomorph
  have ce : AffineCharts e := ⟨Formulas.affine A.toAffineMap,Formulas.affine A.symm.toAffineMap⟩
  have trap : e '' convexHull ℝ (range p) = convexHull ℝ (range q) :=
    LeanEval.Topology.ClassificationOfSurfaces.Moise.triangleAffineEquiv_image_convexHull p q ip iq
  refine ⟨(f.trans e).trans g.symm,(cf.trans ce).trans cg.symm,?_⟩
  change (g.symm ∘ e ∘ f) '' _ = _
  rw [image_comp,image_comp,ifront,e.image_frontier,trap,← jfront]
  exact (show Function.LeftInverse g.symm g from g.symm_apply_apply).image_image _

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube.TileExchange
