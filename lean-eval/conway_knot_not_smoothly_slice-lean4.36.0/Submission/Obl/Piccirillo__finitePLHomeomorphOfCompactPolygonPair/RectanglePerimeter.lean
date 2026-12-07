import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MarkedUnknot
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RimReflection

open Set Metric Filter Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Rectangle
noncomputable section

def xy (u v : ℝ) : LinkPlane := !₂[u,v]

theorem xy_ext {x y : LinkPlane} (h : x 0 = y 0) (k : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  exacts [h,k]

@[simp] theorem xy_fst (u v : ℝ) : xy u v 0 = u := rfl
@[simp] theorem xy_snd (u v : ℝ) : xy u v 1 = v := rfl

private def hor (y : ℝ) : ℝ →ᵃ[ℝ] LinkPlane := AffineMap.lineMap (xy 0 y) (xy 1 y)
def vert (x : ℝ) : ℝ →ᵃ[ℝ] LinkPlane := AffineMap.lineMap (xy x 0) (xy x 1)

private theorem hor_apply (y t : ℝ) : hor y t = xy t y := by
  rw [hor,AffineMap.lineMap_apply_module']
  apply xy_ext
  · change t*(1-0)+0 = t; ring
  · change t*(y-y)+y = y; ring

theorem vert_apply (x t : ℝ) : vert x t = xy x t := by
  rw [vert,AffineMap.lineMap_apply_module']
  apply xy_ext
  · change t*(x-x)+x = x; ring
  · change t*(1-0)+0 = t; ring

theorem horizontal_segment {l r : ℝ} (lr : l ≤ r) (y : ℝ) (p : LinkPlane) :
    p ∈ segment ℝ (xy l y) (xy r y) ↔ p 1 = y ∧ p 0 ∈ Icc l r := by
  rw [← hor_apply y l,← hor_apply y r,← image_segment,segment_eq_Icc lr]
  constructor
  · rintro ⟨t,ht,rfl⟩; simpa [hor_apply]
  · rintro ⟨h,k⟩; exact ⟨p 0,k,(hor_apply ..).trans (xy_ext rfl h.symm)⟩

theorem vertical_segment {l r : ℝ} (lr : l ≤ r) (x : ℝ) (p : LinkPlane) :
    p ∈ segment ℝ (xy x l) (xy x r) ↔ p 0 = x ∧ p 1 ∈ Icc l r := by
  rw [← vert_apply x l,← vert_apply x r,← image_segment,segment_eq_Icc lr]
  constructor
  · rintro ⟨t,ht,rfl⟩; simpa [vert_apply]
  · rintro ⟨h,k⟩; exact ⟨p 1,k,(vert_apply ..).trans (xy_ext h.symm rfl)⟩

def corners : ZMod 4 → LinkPlane := ![xy 0 (-5),xy 4 (-5),xy 4 3,xy 0 3]

private def edge (i : ZMod 4) : Set LinkPlane := segment ℝ (corners i) (corners (i+1))

private theorem edge₀ (p : LinkPlane) : p ∈ edge 0 ↔ p 1 = -5 ∧ p 0 ∈ Icc 0 4 :=
  horizontal_segment (by norm_num) _ _
private theorem edge₁ (p : LinkPlane) : p ∈ edge 1 ↔ p 0 = 4 ∧ p 1 ∈ Icc (-5) 3 :=
  vertical_segment (by norm_num) _ _
private theorem edge₂ (p : LinkPlane) : p ∈ edge 2 ↔ p 1 = 3 ∧ p 0 ∈ Icc 0 4 := by
  change p ∈ segment ℝ (xy 4 3) (xy 0 3) ↔ _
  rw [segment_symm]; exact horizontal_segment (by norm_num) _ _
private theorem edge₃ (p : LinkPlane) : p ∈ edge 3 ↔ p 0 = 0 ∧ p 1 ∈ Icc (-5) 3 := by
  change p ∈ segment ℝ (xy 0 3) (xy 0 (-5)) ↔ _
  rw [segment_symm]; exact vertical_segment (by norm_num) _ _

private theorem four (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : ZMod 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3) i

private theorem vertex_coords {p : LinkPlane} (x y : ℝ) :
    p = xy x y ↔ p 0 = x ∧ p 1 = y :=
  ⟨fun h => ⟨congrArg (· 0) h,congrArg (· 1) h⟩,fun h => xy_ext h.1 h.2⟩

private theorem disjoint_edges (i j : ZMod 4) (h : i ≠ j) (k : i ≠ j+1) (l : j ≠ i+1) :
    edge i ∩ edge j = ∅ := by
  have possibilities : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) :=
    (by decide : ∀ i j : ZMod 4, i ≠ j → i ≠ j+1 → j ≠ i+1 →
      (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) i j h k l
  rcases possibilities with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    ext p <;> simp only [mem_inter_iff,edge₀,edge₁,edge₂,edge₃,notMem_empty,iff_false] <;> grind

/-- The planar rectangle with vertical axis side from height -5 to 3. -/
def perimeter : Moise.PolygonalCircle where
  n := 4
  three_le := by decide
  vertex := corners
  adjacent_ne i := by
    rcases four i with rfl | rfl | rfl | rfl <;>
      first | exact fun e => (by norm_num : (0:ℝ) ≠ 4) (congrArg (· 0) e)
            | exact fun e => (by norm_num : (-5:ℝ) ≠ 3) (congrArg (· 1) e)
            | exact fun e => (by norm_num : (4:ℝ) ≠ 0) (congrArg (· 0) e)
            | exact fun e => (by norm_num : (3:ℝ) ≠ -5) (congrArg (· 1) e)
  consecutive_inter i := by
    rw [show i+2 = (i+1)+1 by ring]
    change edge i ∩ edge (i+1) = {corners (i+1)}
    rcases four i with rfl | rfl | rfl | rfl <;> ext p
    · change (p ∈ edge 0 ∧ p ∈ edge 1) ↔ p = xy 4 (-5)
      simp only [edge₀,edge₁,vertex_coords,mem_Icc]; grind
    · change (p ∈ edge 1 ∧ p ∈ edge 2) ↔ p = xy 4 3
      simp only [edge₁,edge₂,vertex_coords,mem_Icc]; grind
    · change (p ∈ edge 2 ∧ p ∈ edge 3) ↔ p = xy 0 3
      simp only [edge₂,edge₃,vertex_coords,mem_Icc]; grind
    · change (p ∈ edge 3 ∧ p ∈ edge 0) ↔ p = xy 0 (-5)
      simp only [edge₃,edge₀,vertex_coords,mem_Icc]; grind
  nonadjacent_disjoint := disjoint_edges

theorem mem_perimeter (p : LinkPlane) : p ∈ perimeter.carrier ↔
    (p 0 = 0 ∨ p 0 = 4) ∧ p 1 ∈ Icc (-5) 3 ∨ (p 1 = -5 ∨ p 1 = 3) ∧ p 0 ∈ Icc 0 4 := by
  change p ∈ ⋃ i, edge i ↔ _
  rw [mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    rcases four i with rfl | rfl | rfl | rfl <;> simp only [edge₀,edge₁,edge₂,edge₃] at hi <;> tauto
  · rintro (⟨hl | hr,hy⟩ | ⟨hb | ht,hx⟩)
    exacts [⟨3,(edge₃ _).mpr ⟨hl,hy⟩⟩,⟨1,(edge₁ _).mpr ⟨hr,hy⟩⟩,
      ⟨0,(edge₀ _).mpr ⟨hb,hx⟩⟩,⟨2,(edge₂ _).mpr ⟨ht,hx⟩⟩]

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Rectangle
