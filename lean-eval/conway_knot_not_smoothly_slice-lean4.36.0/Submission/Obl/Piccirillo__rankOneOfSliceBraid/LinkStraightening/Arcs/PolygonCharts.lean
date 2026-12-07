import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Realization
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Polygon.PolygonalSchoenflies

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.ArcDissection

open Set Function
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open LeanEval.Topology.ClassificationOfSurfaces.Moise (triangleAffineEquiv triangleAffineEquiv_image_convexHull)

/-- A cyclic planar realization has exactly the incidence fields needed by
the finite piecewise-linear Schoenflies theorem. -/
def moisePolygon {m : ℕ} (P : ClosedPolygon m) : Moise.PolygonalCircle where
  n := m+3
  three_le := by omega
  vertex := P.vertex
  adjacent_ne := P.vertex_ne
  consecutive_inter i := by
    have ne : i ≠ i+1 := (ClosedPolygon.succ_ne_self i).symm
    have two : (2 : ZMod (m+3)) ≠ 0 := by
      intro zero
      have dvd : m+3 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (m+3)).mp (by simpa using zero)
      have := Nat.le_of_dvd (by decide : 0 < 2) dvd
      omega
    have diff : i ≠ i+2 := fun eq => two (by linear_combination -eq)
    have nxt : i+1+1 = i+2 := by ring
    apply Subset.antisymm
    · intro x hx
      have h' : x ∈ P.edge i ∩ P.edge (i+1) := by simpa only [ClosedPolygon.edge,nxt] using hx
      have left := P.edges_meet _ _ ne h'
      have right := P.edges_meet _ _ ne.symm ⟨h'.2,h'.1⟩
      rcases (show x = P.vertex i ∨ x = P.vertex (i+1) from by simpa using left) with rfl|eq
      · rcases (show P.vertex i = P.vertex (i+1) ∨ P.vertex i = P.vertex (i+2) from by simpa only
            [mem_insert_iff,mem_singleton_iff,nxt] using right) with eq|eq
        · exact (ne (P.vertex_inj eq)).elim
        · exact (diff (P.vertex_inj eq)).elim
      · exact eq
    · exact singleton_subset_iff.mpr ⟨right_mem_segment ℝ _ _,left_mem_segment ℝ _ _⟩
  nonadjacent_disjoint i j ij left right := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have p := P.edges_meet _ _ ij hx
    have q := P.edges_meet _ _ ij.symm ⟨hx.2,hx.1⟩
    simp only [mem_insert_iff,mem_singleton_iff] at p q
    rcases p with p|p <;> rcases q with q|q
    · exact ij (P.vertex_inj (p.symm.trans q))
    · exact left (P.vertex_inj (p.symm.trans q))
    · exact right (P.vertex_inj (q.symm.trans p))
    · exact ij (add_right_cancel (P.vertex_inj (p.symm.trans q)))

theorem moisePolygon_carrier {m : ℕ} (P : ClosedPolygon m) : (moisePolygon P).carrier = P.carrier := rfl

/-- A polygonal Jordan curve can be carried to any other by a plane
homeomorphism with finitely many affine formulas in both directions. -/
theorem polygonal_jordan_charts {J K : Set Plane} (j : IsJordanCurve J) (pj : _root_.Schoenflies.IsPolygonal J)
    (k : IsJordanCurve K) (pk : _root_.Schoenflies.IsPolygonal K) :
    ∃ g : Plane ≃ₜ Plane, AffineCharts g ∧ g '' J = K := by
  obtain ⟨_,P,eP⟩ := exists_closedPolygon j pj
  obtain ⟨_,Q,eQ⟩ := exists_closedPolygon k pk
  obtain ⟨f,cf,⟨A,⟨a,ia,ea⟩,fA,_⟩,_⟩ := (moisePolygon P).polygonal_schoenflies_rel _ isOpen_univ (subset_univ _)
  obtain ⟨g,cg,⟨B,⟨b,ib,eb⟩,gB,_⟩,_⟩ := (moisePolygon Q).polygonal_schoenflies_rel _ isOpen_univ (subset_univ _)
  rw [moisePolygon_carrier,eP] at fA
  rw [moisePolygon_carrier,eQ] at gB
  let e := triangleAffineEquiv a b ia ib
  let E := Moise.affineEquivHomeomorph e
  have charts : AffineCharts E := ⟨Formulas.affine e.toAffineMap,Formulas.affine e.symm.toAffineMap⟩
  have eq : E '' A = B := ea ▸ eb ▸ triangleAffineEquiv_image_convexHull a b ia ib
  refine ⟨(f.trans E).trans g.symm,(cf.trans charts).trans cg.symm,?_⟩
  change (g.symm ∘ (E ∘ f)) '' J = K
  rw [image_comp,image_comp,fA,E.image_frontier,eq,←gB,image_image]
  simp

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.ArcDissection
