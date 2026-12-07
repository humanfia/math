-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/LevelDisks.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CutRealization
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CyclePolygons
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.InnermostPolygon

/-! A regular affine level cuts a triangulated surface frontier in polygonal circles.
A nonempty such cut contains a polygon bounding a planar disk on one side of the surface. -/

open Set LeanEval.KnotTheory Function
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

abbrev Frame := R3 ≃ᵃ[ℝ] SlicePlane × ℝ

noncomputable def height (q : Frame) : R3 →ᵃ[ℝ] ℝ := AffineMap.snd.comp q.toAffineMap
noncomputable def flatten (q : Frame) : R3 →ᵃ[ℝ] SlicePlane := AffineMap.fst.comp q.toAffineMap
noncomputable def level (q : Frame) (c : ℝ) : SlicePlane →ᵃ[ℝ] R3 :=
  q.symm.toAffineMap.comp ((AffineMap.id ℝ SlicePlane).prod (AffineMap.const ℝ SlicePlane c))

theorem height_level (q : Frame) (c : ℝ) (z : SlicePlane) : height q (level q c z) = c :=
  congrArg Prod.snd (q.apply_symm_apply (z,c))

theorem flatten_level (q : Frame) (c : ℝ) (z : SlicePlane) : flatten q (level q c z) = z :=
  congrArg Prod.fst (q.apply_symm_apply (z,c))

theorem level_flatten (q : Frame) {c : ℝ} {x : R3} (h : height q x = c) :
    level q c (flatten q x) = x := by
  change q.symm ((q x).1,c) = x
  rw [← show (q x).2 = c from h,Prod.mk.eta,q.symm_apply_apply]

private theorem segment_level (q : Frame) {c : ℝ} {x y : R3} (hx : height q x = c)
    (hy : height q y = c) {z : SlicePlane} :
    z ∈ segment ℝ (flatten q x) (flatten q y) ↔ level q c z ∈ segment ℝ x y := by
  constructor
  · intro h
    have hh := mem_image_of_mem (level q c) h
    rwa [image_segment,level_flatten q hx,level_flatten q hy] at hh
  · intro h
    have hh := mem_image_of_mem (flatten q) h
    rwa [image_segment,flatten_level] at hh

/-- At every level different from the finitely many vertex heights, the complete planar
section of the frontier is a finite disjoint union of polygonal circles. -/
theorem graph_section_polygons (B : Mesh) (hb : B.faces.Finite) (hT : SurfaceTriangles B)
    [ChartedSpace SlicePlane B.space] (q : Frame) (c : ℝ) (hreg : Regular B (height q) c) :
    ∃ C : (cutGraph B (height q) c).ConnectedComponent → PolygonalCircle,
      Pairwise (fun i j => Disjoint (C i).carrier (C j).carrier) ∧
      (level q c) ⁻¹' B.space = ⋃ i, (C i).carrier := by
  classical
  let V := CutEdge B (height q) c
  let G := cutGraph B (height q) c
  let p (v : V) := flatten q (position v)
  have hp (v : V) : level q c (p v) = position v := level_flatten q (position_height v)
  have hpi : Injective p := fun a b he =>
    position_injective hreg ((hp a).symm.trans ((congrArg (level q c) he).trans (hp b)))
  have hc : MeetsAtEndpoints G p := by
    intro a b u v hab huv hd z hx hy
    obtain ⟨w,h₁,h₂,he⟩ := segment_intersection hreg hab huv hd
      ((segment_level q (position_height a) (position_height b)).mp hx)
      ((segment_level q (position_height u) (position_height v)).mp hy)
    exact ⟨w,h₁,h₂,(flatten_level q c z).symm.trans (congrArg (flatten q) he)⟩
  have : Finite V := finite_crossings hb
  obtain ⟨C, hdis, hcarrier⟩ := cycle_polygons (G := G)
    (mesh_two_neighbors hT hreg) hpi hc
  refine ⟨C,hdis,?_⟩
  ext z
  rw [← hcarrier,mem_preimage]
  constructor
  · intro hz
    obtain ⟨a,b,hab,hm⟩ := (mesh_slice_iff hT hreg _).mp ⟨hz,height_level q c z⟩
    exact ⟨a,b,hab,(segment_level q (position_height a) (position_height b)).mpr hm⟩
  · rintro ⟨a,b,hab,hm⟩
    exact ((mesh_slice_iff hT hreg _).mpr
      ⟨a,b,hab,(segment_level q (position_height a) (position_height b)).mp hm⟩).1

theorem regular_mesh_polygons (B : Mesh) (hb : B.faces.Finite) (hT : SurfaceTriangles B)
    [ChartedSpace SlicePlane B.space] (q : Frame) (c : ℝ) (hreg : Regular B (height q) c) :
    ∃ (ι : Type) (_ : Finite ι) (C : ι → PolygonalCircle),
      Pairwise (fun i j => Disjoint (C i).carrier (C j).carrier) ∧
      (level q c) ⁻¹' B.space = ⋃ i, (C i).carrier := by
  let _ := finite_crossings (l := height q) (c := c) hb
  exact ⟨_,inferInstance,graph_section_polygons B hb hT q c hreg⟩

theorem regular_section_polygons {D : Set R3} (hr : closure (interior D) = D)
    (B : Mesh) (hb : B.faces.Finite) (hS : B.space = frontier D)
    [ChartedSpace SlicePlane B.space] (q : Frame) (c : ℝ) (hreg : Regular B (height q) c) :
    ∃ (ι : Type) (_ : Finite ι) (C : ι → PolygonalCircle),
      Pairwise (fun i j => Disjoint (C i).carrier (C j).carrier) ∧
      (level q c) ⁻¹' frontier D = ⋃ i, (C i).carrier := by
  simpa only [← hS] using regular_mesh_polygons B hb (surfaceTriangles_of_frontier hr B hb hS) q c hreg

/-- A nonempty regular section always supplies a polygonal disk meeting the frontier
precisely along its entire boundary circle. Its interior lies on one specified side. -/
theorem regular_section_disk {D : Set R3} (hr : closure (interior D) = D)
    (B : Mesh) (hb : B.faces.Finite) (hS : B.space = frontier D)
    [ChartedSpace SlicePlane B.space] (q : Frame) (c : ℝ) (hreg : Regular B (height q) c)
    (hne : ((level q c) ⁻¹' frontier D).Nonempty) :
    ∃ J : PolygonalCircle,
      J.closedRegion ∩ (level q c) ⁻¹' frontier D = J.carrier ∧
      (MapsTo (level q c) J.interiorRegion (interior D) ∨ MapsTo (level q c) J.interiorRegion (interior Dᶜ)) := by
  obtain ⟨ι,hfin,C,hdis,hcut⟩ := regular_section_polygons hr B hb hS q c hreg
  let _ := hfin
  have : Nonempty ι := by
    obtain ⟨z,hz⟩ := hne
    obtain ⟨i,_⟩ := mem_iUnion.mp (hcut ▸ hz)
    exact ⟨i⟩
  obtain ⟨i,hi,hs⟩ := innermost_slice_disk C hdis (level q c) (level q c).continuous_of_finiteDimensional D hcut
  refine ⟨C i,Subset.antisymm ?_ ?_,hs⟩
  · rintro z ⟨hz,hf⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hcut ▸ hf)
    by_cases he : j = i
    · exact he ▸ hj
    · exact (disjoint_left.mp (hi j he) hz hj).elim
  · intro z hz
    exact ⟨(C i).closedRegion_eq_union ▸ Or.inr hz,hcut.symm ▸ mem_iUnion.mpr ⟨i,hz⟩⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
