-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/PolygonMesh.lean.
import Submission.Lib.PolyhedralRegions.Polytopes
import Submission.Lib.PolyhedralPairs
import Submission.Lib.PolygonPresentations
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.OpenPL

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open LeanEval.KnotTheory Set Metric
open Submission.Lib.PolygonMotion Submission.Lib.PolygonPresentations
open Submission.Lib.PolyhedralRegions Submission.Lib.PolyhedralPairs
open Submission.Lib.AffineArrangement
open scoped Pointwise Topology

private noncomputable def edgeCorners (P : PLKnot) (i : Fin P.vertices.length) : Finset R3 := by
  classical exact {vertex P i.val, vertex P ((i.val:ℤ)+1)}

private theorem polygon_image_edges (P : PLKnot) :
    P.image = ⋃ i : Fin P.vertices.length, convexHull ℝ (edgeCorners P i : Set R3) := by
  classical
  have seg (i : Fin P.vertices.length) : convexHull ℝ (edgeCorners P i : Set R3) =
      (fun u : ℝ => vertex P i.val + u • edgeVelocity P i.val) '' Icc 0 1 := by
    simp [edgeCorners, convexHull_pair, segment_eq_image_lineMap, AffineMap.lineMap_apply_module',
      edgeVelocity, add_comm]
    exact image_congr fun u _ => by rw [AffineMap.lineMap_apply_module', add_comm]
  ext x
  constructor
  · rintro ⟨s,hs,rfl⟩
    let i : Fin P.vertices.length := ⟨⌊s⌋₊, (Nat.floor_lt hs.1).mpr hs.2⟩
    have hi : (i.val:ℝ) ≤ s := Nat.floor_le hs.1
    have hj : s < (i.val:ℝ)+1 := Nat.lt_floor_add_one _
    refine mem_iUnion.mpr ⟨i,?_⟩
    rw [seg]
    exact ⟨s-i.val, ⟨by linarith, by linarith⟩, by
      simpa using (pl_edge P (i.val:ℤ) s (by push_cast; exact ⟨hi,hj.le⟩)).symm⟩
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [seg] at hi
    obtain ⟨u,hu,rfl⟩ := hi
    rw [image_eq_range_curve]
    refine ⟨(i.val:ℝ)+u, ?_⟩
    simpa using pl_edge P (i.val:ℤ) ((i.val:ℝ)+u) (by push_cast; constructor <;> linarith [hu.1,hu.2])

theorem polygon_image_compact (P : PLKnot) : IsCompact P.image := by
  rw [polygon_image_edges]
  exact isCompact_iUnion fun i => (edgeCorners P i).finite_toSet.isCompact_convexHull ℝ

/-- A polygon and an additional compact polyhedral set can be made
subcomplexes of the same enclosing tetrahedron. -/
theorem edgeTriangulation_with_region (b : AffineBasis (Fin 4) ℝ R3) (P : PLKnot)
    (hP : P.image ⊆ solid b) {S : Set R3} (compact : IsCompact S) (inside : S ⊆ solid b)
    (cuts : HasCutPlanes S) :
    ∃ T E M : Geometry.SimplicialComplex ℝ R3, T.faces.Finite ∧ T.space = solid b ∧
      E ≤ T ∧ (∀ s ∈ E.faces, s.card ≤ 2) ∧ E.space = P.image ∧ M ≤ T ∧ M.space = S := by
  classical
  let E (i : Fin P.vertices.length) := convexHull ℝ (edgeCorners P i : Set R3)
  obtain ⟨F,hF⟩ := HasCutPlanes.finite_family E fun i => cuts_convexHull (edgeCorners P i)
  obtain ⟨W,hW⟩ := cuts
  let G := Finset.univ.image b.coord ∪ W
  let T := ofForms (F ∪ G)
  have hf := hF T (fun L hL => mem_ofForms (Finset.mem_union_left G hL))
  have hd : IsUnionOfCells T (solid b) := by
    intro x hx y hy
    change _ ∈ convexHull ℝ (range b) at hx ⊢
    rw [b.convexHull_eq_nonneg_coord] at hx ⊢
    intro i
    exact hy _ (mem_ofForms (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,by simp,rfl⟩)))) (hx i)
  have he : P.image = ⋃ i, E i := polygon_image_edges P
  have hc : IsUnionOfCells T P.image := by
    rw [he]
    intro x hx y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,hf i x hi hy⟩
  have hbd : IsCompact (solid b) := (finite_range b).isCompact_convexHull ℝ
  have hw := hW T (fun L hl => mem_ofForms (Finset.mem_union_right _ (Finset.mem_union_right _ hl)))
  refine ⟨complex T (solid b), complex T P.image, complex T S, faces_finite ..,
    space_eq_of_cells hbd.isBounded hd, ?_, ?_, space_eq_of_cells (polygon_image_compact P).isBounded hc, ?_,space_eq_of_cells compact.isBounded hw⟩
  · intro s hs
    obtain ⟨x,hx,hsub⟩ := hs.2.2
    exact ⟨hs.1,hs.2.1,x,hP hx,hsub⟩
  · intro s hs
    obtain ⟨x,hx,hsub⟩ := hs.2.2
    obtain ⟨i,hi⟩ := mem_iUnion.mp (he ▸ hx)
    have hspan : (s : Set R3) ⊆ affineSpan ℝ (edgeCorners P i : Set R3) :=
      (hsub.trans (hf i x hi)).trans (convexHull_subset_affineSpan _)
    exact ((complex T P.image).indep hs).card_le_card_of_subset_affineSpan hspan |>.trans
      (by dsimp [edgeCorners]; exact Finset.card_insert_le .. |>.trans (by simp))
  · intro s hs
    obtain ⟨x,hx,hsub⟩ := hs.2.2
    exact ⟨hs.1,hs.2.1,x,inside hx,hsub⟩

/-- Cutting a tetrahedron simultaneously by the hyperplanes defining all the
closed edges makes any polygon it contains the carrier of an edge subcomplex. -/
theorem edgeTriangulation_of_polygon (b : AffineBasis (Fin 4) ℝ R3) (P : PLKnot)
    (hP : P.image ⊆ solid b) : HasEdgeTriangulation (solid b) P.image := by
  obtain ⟨T,E,_,fin,space,sub,card,mark,_,_⟩ := edgeTriangulation_with_region b P hP
    (S := ∅) isCompact_empty (empty_subset _) ⟨∅,fun _ _ _ hx => hx.elim⟩
  exact ⟨T,E,fin,space,sub,card,mark⟩

/-- Enclose a compact mark and the support of an ambient map strictly inside
a common tetrahedron. -/
theorem exists_enclosing_tetrahedron {K : Set R3} (hK : IsCompact K) :
    ∃ b : AffineBasis (Fin 4) ℝ R3, K ⊆ interior (solid b) := by
  obtain ⟨b,hb,_⟩ := simplex_in_nhds (x := (0 : R3)) Filter.univ_mem
  obtain ⟨r,hr,hinc⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hb)
  obtain ⟨B,hB,hKB⟩ := hK.isBounded.subset_ball_lt 0 (0 : R3)
  let a := B / r
  have ha : 0 < a := div_pos hB hr
  let c : AffineBasis (Fin 4) ℝ R3 := Units.mk0 a ha.ne' • b
  have him : interior (solid c) = a • interior (solid b) := by
    simp [solid, c, Pi.smul_def, range_smul, convexHull_smul, interior_smul₀, ha.ne']
  refine ⟨c, fun x hx => him ▸ ?_⟩
  refine ⟨a⁻¹ • x, hinc ?_, smul_inv_smul₀ ha.ne' x⟩
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha),
    inv_mul_lt_iff₀ ha]
  simpa [a,hr.ne'] using mem_ball_zero_iff.mp (hKB hx)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
