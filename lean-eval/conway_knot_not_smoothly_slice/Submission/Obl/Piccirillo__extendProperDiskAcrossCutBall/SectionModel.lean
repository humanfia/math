-- From this LOT tree, o157/x0400 at aaf2016, Submission/Obl/Piccirillo__extendProperDiskAcrossCutBall/SectionModel.lean.
-- Adapted from o150, session x0355, commit 4210663, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/SectionModel.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.TriangleCoordinates

open Set Filter Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Plane Coordinates)

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

def sectionVertices : Fin 4 → Coordinates := ![(0,1),(0,-1),((1,0),0),((0,1),0)]

def sectionSolid : Set Coordinates := convexHull ℝ (range sectionVertices)

theorem sectionIndependent : AffineIndependent ℝ sectionVertices := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hz i
  rw [Finset.univ.weightedVSub_eq_linear_combination hw] at hz
  rw [Fin.sum_univ_four] at hw hz
  simp [sectionVertices,Prod.ext_iff] at hz
  obtain ⟨⟨h2,h3⟩,h01⟩ := hz
  fin_cases i <;> dsimp <;> linarith

theorem section_bounds {p : Coordinates} (hp : p ∈ sectionSolid) :
    p.1 ∈ unitTriangle ∧ |p.2| ≤ 1 := by
  have bds : sectionSolid ⊆ unitTriangle ×ˢ Icc (-1:ℝ) 1 := by
    apply convexHull_min _ ((unitTriangle_hull ▸ convex_convexHull ℝ _).prod (convex_Icc _ _))
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> norm_num [sectionVertices,unitTriangle]
  exact ⟨(bds hp).1,abs_le.mpr (bds hp).2⟩

theorem horizontal_section :
    (fun w : Plane => (w,(0:ℝ))) '' unitTriangle =
      convexHull ℝ ({midpoint ℝ (sectionVertices 0) (sectionVertices 1),sectionVertices 2,sectionVertices 3} : Set Coordinates) := by
  let inc : Plane →ᵃ[ℝ] Coordinates := (AffineMap.id ℝ Plane).prod (AffineMap.const ℝ Plane (0:ℝ))
  change inc '' unitTriangle = _
  rw [unitTriangle_hull,inc.image_convexHull]
  congr 1
  have mid : midpoint ℝ (sectionVertices 0) (sectionVertices 1) = 0 := by
    simp [sectionVertices,midpoint_eq_smul_add,Prod.mk_add_mk]
  rw [mid]
  ext p
  simp [triangleVertex,sectionVertices,Matrix.range_cons,inc,or_comm,or_left_comm,Prod.ext_iff]

private theorem point_in_section {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : x+y+z ≤ 1) (hz' : x+y-z ≤ 1) : ((x,y),z) ∈ sectionSolid := by
  let w : Fin 4 → ℝ := ![(1-x-y+z)/2,(1-x-y-z)/2,x,y]
  apply mem_convexHull_of_exists_fintype w sectionVertices
  · intro i
    fin_cases i <;> simp [w] <;> linarith
  · simp [Fin.sum_univ_four,w]
    ring
  · exact mem_range_self
  · simp [Fin.sum_univ_four,w,sectionVertices,Prod.ext_iff]
    ring

theorem horizontal_mem {w : Plane} (hw : w ∈ unitTriangle) : (w,(0:ℝ)) ∈ sectionSolid :=
  point_in_section hw.1 hw.2.1 (by simpa using hw.2.2) (by simpa using hw.2.2)

theorem horizontal_interior {w : Plane} (hw : 0 < depth w) :
    (w,(0:ℝ)) ∈ interior sectionSolid := by
  let V := {p : Coordinates | 0 < p.1.1 ∧ 0 < p.1.2 ∧ p.1.1+p.1.2+p.2 < 1 ∧ p.1.1+p.1.2-p.2 < 1}
  have ox := (continuous_fst : Continuous (Prod.fst : Plane → ℝ)).comp
    (continuous_fst : Continuous (Prod.fst : Coordinates → Plane))
  have oy := (continuous_snd : Continuous (Prod.snd : Plane → ℝ)).comp
    (continuous_fst : Continuous (Prod.fst : Coordinates → Plane))
  have ov : IsOpen V := (isOpen_lt (continuous_const (y := (0:ℝ))) ox).inter ((isOpen_lt (continuous_const (y := (0:ℝ))) oy).inter
    ((isOpen_lt ((ox.add oy).add continuous_snd) (continuous_const (y := (1:ℝ)))).inter
      (isOpen_lt ((ox.add oy).sub continuous_snd) (continuous_const (y := (1:ℝ))))))
  have sub : V ⊆ sectionSolid := fun p h => point_in_section h.1.le h.2.1.le h.2.2.1.le h.2.2.2.le
  apply interior_maximal sub ov
  obtain ⟨hx,hy,hz⟩ := (show 0 < w.1 ∧ 0 < w.2 ∧ 0 < 1-w.1-w.2 by simpa [depth,lt_min_iff] using hw)
  exact ⟨hx,hy,by dsimp; linarith,by dsimp; linarith⟩

noncomputable def shrinkTriangle (t : ℝ) (ht : 0 < 1-3*t) : Plane ≃ᵃ[ℝ] Plane :=
  (LinearEquiv.smulOfNeZero ℝ Plane (1-3*t) ht.ne').toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ Plane (t,t))

theorem depth_shrink (t : ℝ) (ht : 0 < 1-3*t) (w : Plane) :
    depth (shrinkTriangle t ht w) = t+(1-3*t)*depth w := by
  change min (t+(1-3*t)*w.1) (min (t+(1-3*t)*w.2) (1-(t+(1-3*t)*w.1)-(t+(1-3*t)*w.2))) = _
  rw [show 1-(t+(1-3*t)*w.1)-(t+(1-3*t)*w.2) = t+(1-3*t)*(1-w.1-w.2) by ring]
  simp only [min_add_add_left,← mul_min_of_nonneg _ _ ht.le,depth]

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall
