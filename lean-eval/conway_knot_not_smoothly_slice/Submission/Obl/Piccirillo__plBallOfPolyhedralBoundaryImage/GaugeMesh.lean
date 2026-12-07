-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/GaugeMesh.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SphereMesh
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.RadialInterpolation

open Set Filter Geometry LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralPairs
open Submission.Lib.CubicalNeighborhood Submission.Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open scoped Topology
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Radial

/-- A triangulated polyhedral link adapted simultaneously to a given
homogeneous PL function and a cutting plane through the origin. -/
theorem adapted_link (b : AffineBasis (Fin 4) ℝ R3) (hb : (0:R3) ∈ interior (solid b))
    (l : R3 →ₗ[ℝ] ℝ) {f : R3 → ℝ} (hc : Continuous f) (hf : Formulas f)
    (hm : ∀ t : ℝ, 0 ≤ t → ∀ x, f (t • x) = t * f x) :
    ∃ K : SimplicialComplex ℝ R3, K.faces.Finite ∧ K.space = frontier (solid b) ∧
      ∀ s ∈ K.faces, ∃ w A : R3 →ₗ[ℝ] ℝ, (∀ x ∈ s, w x = 1) ∧
        EqOn (gauge (solid b)) w (cell s) ∧ EqOn f A (cell s) ∧
        ((∀ x ∈ cell s, 0 ≤ l x) ∨ ∀ x ∈ cell s, l x ≤ 0) := by
  classical
  let D := solid b
  have Dv : Convex ℝ D := convex_convexHull ℝ _
  have Dcpt : IsCompact D := (finite_range b).isCompact_convexHull ℝ
  have Dreg : closure (interior D) = D := (Dv.closure_interior_eq_closure_of_nonempty_interior
    ⟨_,hb⟩).trans Dcpt.isClosed.closure_eq
  let coords := Finset.univ.image b.coord
  have hcoords i : b.coord i ∈ coords := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hcuts : HasCutPlanes (frontier D) :=
    ⟨coords,fun A hA => tetrahedron_frontier_cells b A (fun i => hA (hcoords i))⟩
  let e : R3 := WithLp.toLp 2 ![1,0,0]
  let inc := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight e
  let pr : R3 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 3)).toLinearMap
  have pi (t : ℝ) : pr (inc t) = t := by change t*1=t; exact mul_one _
  obtain ⟨F,hF⟩ := (Formulas.affine inc.toAffineMap).comp hf
  have hcover := affineCover_of_selection Dcpt Dreg hcuts
    ((inc.continuous_of_finiteDimensional.comp hc).continuousOn) F (fun x _ => hF x)
  obtain ⟨M,hM⟩ := cover_cuts hcover
  let T := ofForms (insert l.toAffineMap (M ∪ coords))
  have coord i : b.coord i ∈ T.forms := mem_ofForms (Finset.mem_insert_of_mem (Finset.mem_union_right _ (hcoords i)))
  have memL : l.toAffineMap ∈ T.forms := mem_ofForms (Finset.mem_insert_self ..)
  have memM (u) (hu : u ∈ M) : u ∈ T.forms := mem_ofForms (Finset.mem_insert_of_mem (Finset.mem_union_left _ hu))
  obtain ⟨_,hK,_⟩ := triangulate_closed_region Dcpt (tetrahedron_frontier_cells b T coord)
  let K := complex T (frontier D)
  refine ⟨K,faces_finite _ _,hK,fun s hs => ?_⟩
  obtain ⟨z,hz,hcell⟩ := hull_subset_cell_of_face hs
  obtain ⟨hpos,i,hi⟩ := (tetrahedron_frontier b z).mp hz
  have hzi (y) (hy : y ∈ convexHull ℝ (s : Set R3)) : b.coord i y = 0 :=
    le_antisymm (neg_apply_nonneg.mp ((hcell hy) _ (T.neg_mem (coord i)) (neg_apply_nonneg.mpr hi.le)))
      ((hcell hy) _ (coord i) (hpos i))
  have hp : 0 < b.coord i 0 := (b.interior_convexHull ▸ hb : (0:R3) ∈ {x | ∀ j, 0 < b.coord j x}) i
  let w := (-(b.coord i 0)⁻¹) • (b.coord i).linear
  have hw (y) (hy : y ∈ convexHull ℝ (s : Set R3)) : w y = 1 := by
    have he : (b.coord i).linear y = b.coord i y-b.coord i 0 := by simpa using (b.coord i).linear_apply_vsub y 0
    change -(b.coord i 0)⁻¹ * (b.coord i).linear y = 1
    rw [he,hzi y hy,zero_sub,neg_mul_neg,inv_mul_cancel₀ hp.ne']
  obtain ⟨A,hA⟩ := hM z (Dcpt.isClosed.frontier_subset hz)
  let a := pr.toAffineMap.comp A
  have form (y) (hy : y ∈ convexHull ℝ (s : Set R3)) : f y = a y := by
    have he := hA y (fun u hu => (hcell hy) u (memM u hu))
    exact (pi (f y)).symm.trans (congrArg pr he)
  let L := a.linear + (a 0) • w
  have lin (y) (hy : y ∈ convexHull ℝ (s : Set R3)) : f y = L y := by
    change f y = a.linear y + (a 0)*w y
    rw [hw y hy,mul_one,form y hy]
    simpa using a.map_vadd (0:R3) y
  have zs : convexHull ℝ (s : Set R3) ⊆ frontier D := hK ▸ K.convexHull_subset_space hs
  refine ⟨w,L,fun v hv => hw v (subset_convexHull ℝ _ hv),?_,?_,?_⟩
  · rintro _ ⟨t,ht,y,hy,rfl⟩
    rw [gauge_smul_of_nonneg ht,map_smul,(gauge_eq_one_iff_mem_frontier Dv (mem_interior_iff_mem_nhds.mp hb)).mpr (zs hy),hw y hy]
  · rintro _ ⟨t,ht,y,hy,rfl⟩
    rw [hm t ht,map_smul,lin y hy,smul_eq_mul]
  · rcases le_or_gt 0 (l z) with h | h
    · left
      rintro _ ⟨t,ht,y,hy,rfl⟩
      exact (map_smul l t y).symm ▸ mul_nonneg ht ((hcell hy) _ memL h)
    · right
      rintro _ ⟨t,ht,y,hy,rfl⟩
      exact (map_smul l t y).symm ▸ mul_nonpos_of_nonneg_of_nonpos ht (neg_apply_nonneg.mp
        ((hcell hy) _ (T.neg_mem memL) (neg_apply_nonneg.mpr h.le)))

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Radial
