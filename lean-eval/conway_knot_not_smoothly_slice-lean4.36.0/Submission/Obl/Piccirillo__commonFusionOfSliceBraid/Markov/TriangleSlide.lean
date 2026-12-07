import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.PolygonalStarMotion
import Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL.Geometry

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function AffineMap LeanEval.KnotTheory
open Lib.PolygonalMoves Lib.PolyhedralRegions
open Piccirillo__mapTriangleMoveThroughFinitePL
open scoped unitInterval

/-- Moving along one level plane keeps both legs separated throughout the bend.
The cut point can be anywhere in the open base edge. -/
theorem finitePL_triangle_bend_at {a b c m : R3} (hm : m ∈ openSegment ℝ a b)
    (L : R3 →ᵃ[ℝ] ℝ) (ha : L a < 0) (hb : 0 < L b) (hLm : L m = 0) (hLc : L c = 0)
    {C : Set R3} (compact : IsCompact C) (poly : HasCutPlanes C) (away : C ∩ disk a b c ⊆ {a,b}) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ EqOn g id C ∧ ∀ p ∈ ({a,b} : Set R3), ∀ u ∈ Icc (0:ℝ) 1,
      g (lineMap p m u) = lineMap p c u := by
  let z (t : I) := lineMap m c (t:ℝ)
  let p (i : Bool) := if i then b else a
  have Lz (t : I) : L (z t) = 0 := by
    change L (lineMap m c (t:ℝ)) = 0
    rw [L.apply_lineMap,hLm,hLc]
    simp
  have zD (t : I) : z t ∈ disk a b c := (convex_convexHull ℝ _).lineMap_mem
    ((disk_sides a b c).1 (openSegment_subset_segment ℝ _ _ hm)) (disk_vertices a b c).2.2 t.2
  have legD (i : Bool) (t : I) : side (p i) (z t) ⊆ disk a b c := by
    apply (convex_convexHull ℝ _).segment_subset _ (zD t)
    cases i
    · exact (disk_vertices a b c).1
    · exact (disk_vertices a b c).2.1
  have left (t : I) : side a (z t) ⊆ L ⁻¹' Iic 0 :=
    ((convex_Iic (𝕜 := ℝ) (0:ℝ)).affine_preimage L).segment_subset ha.le (Lz t).le
  have right (t : I) : side b (z t) ⊆ L ⁻¹' Ici 0 :=
    ((convex_Ici (𝕜 := ℝ) (0:ℝ)).affine_preimage L).segment_subset hb.le (Lz t).ge
  have unique (t : I) {x : R3} (xa : x ∈ side a (z t)) (xb : x ∈ side b (z t)) : x = z t :=
    endpoint_of_nonneg (Lz t) ha (by simpa only [side,segment_symm ℝ (z t) a] using xa) (right t xb)
  have ne (t : I) (i : Bool) : p i ≠ z t := by
    cases i
    · exact fun e => ha.ne ((congrArg L e).trans (Lz t))
    · exact fun e => hb.ne' ((congrArg L e).trans (Lz t))
  have sep (t : I) (i j : Bool) (hn : i ≠ j) : side (p i) (z t) ∩ side (p j) (z t) ⊆ {z t} := by
    intro x hx
    cases i <;> cases j
    · exact (hn rfl).elim
    · exact unique t hx.1 hx.2
    · exact unique t hx.2 hx.1
    · exact (hn rfl).elim
  have clear (t : I) (i : Bool) : side (p i) (z t) ∩ C ⊆ {p i} := by
    rintro x ⟨hx,hC⟩
    rcases away ⟨hC,legD i t hx⟩ with rfl | rfl
    · cases i
      · rfl
      · exact (ha.not_ge (right t hx)).elim
    · cases i
      · exact (hb.not_ge (left t hx)).elim
      · rfl
  obtain ⟨g,pl,fix,eq⟩ := move_polygonal_star p z (by dsimp [z]; fun_prop) C compact poly ne sep clear 0 1
  refine ⟨g,pl,fix,fun y hy u hu => ?_⟩
  rcases hy with rfl | rfl
  · simpa [p,z] using eq false u hu
  · simpa [p,z] using eq true u hu

/-- Realize the expansion of one straight edge by a finite PL homeomorphism,
with the midpoint sent to the new vertex and each half parametrized affinely. -/
theorem finitePL_triangle_bend {a b c : R3} (hi : Independent a b c) {C : Set R3} (compact : IsCompact C)
    (poly : HasCutPlanes C) (away : C ∩ disk a b c ⊆ {a,b}) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ EqOn g id C ∧ ∀ p ∈ ({a,b} : Set R3), ∀ u ∈ Icc (0:ℝ) 1,
      g (lineMap p (lineMap a b (1/2:ℝ)) u) = lineMap p c u := by
  have hm := lineMap_mem_openSegment ℝ a b (by norm_num : (1/2:ℝ) ∈ Ioo 0 1)
  obtain ⟨L,ha,hb,hLm,hLc,_,_⟩ := hi.split_separator hm
  exact finitePL_triangle_bend_at hm L ha hb hLm hLc compact poly away

theorem finitePL_triangle_image {a b c : R3} (hi : Independent a b c) {C : Set R3} (compact : IsCompact C)
    (poly : HasCutPlanes C) (away : C ∩ disk a b c ⊆ {a,b}) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ EqOn g id C ∧ g a = a ∧ g b = b ∧ g '' side a b = side a c ∪ side c b := by
  obtain ⟨g,pl,fix,eq⟩ := finitePL_triangle_bend hi compact poly away
  let m := lineMap a b (1/2:ℝ)
  have leg (p : R3) (hp : p ∈ ({a,b} : Set R3)) : g '' side p m = side p c := by
    simp only [side,segment_eq_image_lineMap,image_image]
    exact EqOn.image_eq (fun u hu => eq p hp u hu)
  refine ⟨g,pl,fix,by simpa using eq a (by simp) 0 (by simp),by simpa using eq b (by simp) 0 (by simp),?_⟩
  have hm : m ∈ side a b := lineMap_mem_segment ℝ a b (by norm_num : (1/2:ℝ) ∈ Icc 0 1)
  rw [← split_side hm,image_union,leg a (by simp)]
  congr 1
  simpa only [segment_symm ℝ m b,segment_symm ℝ c b] using leg b (by simp)

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
