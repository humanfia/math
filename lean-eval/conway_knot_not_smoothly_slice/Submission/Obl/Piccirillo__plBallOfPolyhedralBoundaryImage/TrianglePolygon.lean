-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/TrianglePolygon.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SphereDisks

noncomputable section
open Set Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open LeanEval.Topology.ClassificationOfSurfaces.Moise (segment_inter_segment_of_affineIndependent IsTriangle)
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

/-- The polygon with cyclic vertices the three given points of an affine basis. -/
def trianglePolygon (b : AffineBasis (Fin 3) ℝ DiskPlane) : Moise.PolygonalCircle where
  n := 3
  three_le := le_rfl
  vertex := b
  adjacent_ne i := b.ind.injective.ne ((by decide : ∀ j : ZMod 3, j ≠ j+1) i)
  consecutive_inter i := by
    let r : Fin 3 → Fin 3 := ![i,(i+1 : ZMod 3),(i+2 : ZMod 3)]
    have hr : Function.Injective r := (by decide : ∀ k : ZMod 3, Function.Injective (![k,(k+1 : ZMod 3),(k+2 : ZMod 3)] : Fin 3 → Fin 3)) i
    apply segment_inter_segment_of_affineIndependent
    have he : ![b i,b (i+1 : ZMod 3),b (i+2 : ZMod 3)] = b ∘ r := by funext k; fin_cases k <;> rfl
    exact he ▸ b.ind.comp_embedding ⟨r,hr⟩
  nonadjacent_disjoint i j h₀ h₁ h₂ :=
    (h₂ ((by decide : ∀ i j : ZMod 3, i ≠ j → i ≠ j+1 → j = i+1) i j h₀ h₁)).elim

private theorem triangle_edge (b : AffineBasis (Fin 3) ℝ DiskPlane) (i : ZMod 3) (x : DiskPlane) :
    x ∈ (trianglePolygon b).edgeSegment i ↔ x ∈ convexHull ℝ (range b) ∧ b.coord (i+2 : ZMod 3) x = 0 := by
  let n : ZMod 3 := i+1
  let k : ZMod 3 := i+2
  have hn : i ≠ n := (by decide : ∀ j : ZMod 3, j ≠ j+1) i
  have hk : k ≠ i := (by decide : ∀ j : ZMod 3, j+2 ≠ j) i
  have hkn : k ≠ n := (by decide : ∀ j : ZMod 3, j+2 ≠ j+1) i
  change x ∈ segment ℝ (b i) (b n) ↔ _ ∧ b.coord k x = 0
  constructor
  · intro hx
    refine ⟨(convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_range_self i))
      (subset_convexHull ℝ _ (mem_range_self n)) hx,?_⟩
    obtain ⟨t,_,rfl⟩ := (segment_eq_image_lineMap ℝ (b i) (b n)) ▸ hx
    rw [AffineMap.apply_lineMap,b.coord_apply_ne hk,b.coord_apply_ne hkn,AffineMap.lineMap_same,
      AffineMap.const_apply]
  · rintro ⟨hx,hk0⟩
    have hpos : ∀ j, 0 ≤ b.coord j x := (congrArg (x ∈ ·) b.convexHull_eq_nonneg_coord).mp hx
    have hsum : b.coord i x + b.coord n x + b.coord k x = 1 := by
      have he := Equiv.sum_comp (Equiv.addLeft i) (fun j : ZMod 3 => b.coord j x)
      calc
        _ = ∑ j : Fin 3, b.coord ((Equiv.addLeft i) j) x := by
          rw [Fin.sum_univ_three]
          change _ = b.coord (i+0 : ZMod 3) x + b.coord n x + b.coord k x
          rw [add_zero]
        _ = 1 := he.trans (b.sum_coord_apply_eq_one x)
    have ht : b.coord n x ∈ Icc (0:ℝ) 1 := ⟨hpos n,by linarith [hpos i]⟩
    have he : AffineMap.lineMap (b i) (b n) (b.coord n x) = x := by
      apply b.ext_elem
      intro j
      rw [AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring]
      rcases (by decide : ∀ i j : ZMod 3, j = i ∨ j = i+1 ∨ j = i+2) i j with e|e|e
      · subst j
        rw [b.coord_apply_eq i,b.coord_apply_ne hn]; linarith
      · change j = n at e
        subst j
        rw [b.coord_apply_ne hn.symm,b.coord_apply_eq n]; ring
      · change j = k at e
        subst j
        rw [b.coord_apply_ne hk,b.coord_apply_ne hkn,hk0]; ring
    exact he ▸ lineMap_mem_segment ℝ (b i) (b n) ht

theorem trianglePolygon_region (b : AffineBasis (Fin 3) ℝ DiskPlane) :
    (trianglePolygon b).closedRegion = convexHull ℝ (range b) := by
  have hc := (finite_range b).isCompact_convexHull ℝ
  have him : frontier (convexHull ℝ (range b)) = (trianglePolygon b).carrier := by
    ext x
    rw [hc.isClosed.frontier_eq]
    change (x ∈ convexHull ℝ (range b) ∧ x ∉ interior (convexHull ℝ (range b))) ↔
      x ∈ ⋃ i, (trianglePolygon b).edgeSegment i
    rw [b.interior_convexHull,mem_iUnion]
    change _ ↔ ∃ i : ZMod 3, x ∈ (trianglePolygon b).edgeSegment i
    constructor
    · rintro ⟨hx,hn⟩
      have hpos : ∀ j, 0 ≤ b.coord j x := (congrArg (x ∈ ·) b.convexHull_eq_nonneg_coord).mp hx
      obtain ⟨j,hj⟩ := not_forall.mp hn
      obtain ⟨i,hi⟩ := (Equiv.addRight (2 : ZMod 3)).surjective j
      exact ⟨i,(triangle_edge b i x).mpr ⟨hx,(congrArg (fun l : ZMod 3 => b.coord l x) hi).trans
        (le_antisymm (not_lt.mp hj) (hpos j))⟩⟩
    · rintro ⟨i,hi⟩
      obtain ⟨hx,hz⟩ := (triangle_edge b i x).mp hi
      exact ⟨hx,fun h => (h (i+2 : ZMod 3)).ne' hz⟩
  exact ((trianglePolygon b).eq_closedRegion_of_isCompact_frontier_eq hc him ⟨_,b.centroid_mem_interior_convexHull⟩).symm

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
