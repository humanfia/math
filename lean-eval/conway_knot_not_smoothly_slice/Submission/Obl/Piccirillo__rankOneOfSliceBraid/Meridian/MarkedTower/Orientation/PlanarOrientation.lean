-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/PlanarOrientation.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/PlanarOrientation.lean.
-- Adapted from LOT o011, branch x0328, 712cc4e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/PlanarOrientation.lean.
import Mathlib

/-! Consistent cyclic vertex orders on the triangles of a planar disk. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Filter Topology Function

noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Twice the oriented area of a triangle. -/
def area (a b c : Plane) : ℝ :=
  (b 0-a 0)*(c 1-a 1) - (b 1-a 1)*(c 0-a 0)

theorem area_cyclic (a b c : Plane) : area b c a = area a b c := by
  unfold area
  ring

theorem area_swap (a b c : Plane) : area b a c = - area a b c := by
  unfold area
  ring

theorem cyclic_area (p : Fin 3 → Plane) (i : Fin 3) :
    area (p (i+1)) (p (i+2)) (p i) = area (p 0) (p 1) (p 2) := by
  fin_cases i
  · exact area_cyclic _ _ _
  · exact (area_cyclic _ _ _).trans (area_cyclic _ _ _)
  · rfl

def trianglePoint {E : Type*} [AddCommGroup E] [Module ℝ E] (a b c : E) (s t : ℝ) := a + s • (b-a) + t • (c-a)

private theorem combo_in_hull {E : Type*} [AddCommGroup E] [Module ℝ E] (a b c : E) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (sum : s+t ≤ 1) : trianglePoint a b c s t ∈ convexHull ℝ ({a,b,c} : Set E) := by
  let w : Fin 3 → ℝ := ![1-s-t,s,t]
  let p : Fin 3 → E := ![a,b,c]
  have weight (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) : 0 ≤ w i := by
    fin_cases i <;> simp [w,hs,ht]
    linarith
  have mass : ∑ i, w i = 1 := by
    simp [w,Fin.sum_univ_three]
    ring
  have mem (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) :
      p i ∈ convexHull ℝ ({a,b,c} : Set E) := by
    apply subset_convexHull
    fin_cases i <;> simp [p]
  have h := (convex_convexHull ℝ _).sum_mem weight mass mem
  have eq : ∑ i, w i • p i = trianglePoint a b c s t := by
    simp [w,p,Fin.sum_univ_three,trianglePoint]
    module
  exact eq ▸ h

private theorem area_combo (a b c : Plane) (s t : ℝ) :
    area a b (trianglePoint a b c s t) = t * area a b c := by
  simp [area,trianglePoint]
  ring

private theorem area_zero_on_base (a b : Plane) {z : Plane} (h : z ∈ segment ℝ a b) :
    area a b z = 0 := by
  obtain ⟨s,t,_,_,sum,rfl⟩ := h
  have eq : s = 1-t := by linarith
  simp [area,eq]
  ring

/-- From an edge midpoint, a short segment toward a second apex enters both
triangles whenever the second apex has positive first-apex coefficient. -/
theorem same_side_overlap {E : Type*} [AddCommGroup E] [Module ℝ E] (a b c d : E) {s t : ℝ}
    (positive : 0 < t) (expansion : d = trianglePoint a b c s t) :
    ∃ k : ℝ, 0 < k ∧ trianglePoint a b d ((1-k)/2) k ∈
      convexHull ℝ ({a,b,c} : Set E) ∩ convexHull ℝ ({a,b,d} : Set E) := by
  let u (k : ℝ) := (1-k)/2
  have at0 : ∀ᶠ k : ℝ in 𝓝 0, 0 < u k+k*s ∧ u k+k*s+k*t < 1 ∧ k < 1 := by
    have L : Continuous (fun k => u k+k*s) := by dsimp [u]; fun_prop
    have R : Continuous (fun k => u k+k*s+k*t) := by dsimp [u]; fun_prop
    have hl : ∀ᶠ k : ℝ in 𝓝 0, 0 < u k+k*s := (isOpen_lt continuous_const L).mem_nhds (by norm_num [u])
    have hr : ∀ᶠ k : ℝ in 𝓝 0, u k+k*s+k*t < 1 := (isOpen_lt R continuous_const).mem_nhds (by norm_num [u])
    exact hl.and (hr.and (Iio_mem_nhds (by norm_num)))
  have positiveK : ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k := self_mem_nhdsWithin
  obtain ⟨k,hk,lo,hi,small⟩ := (positiveK.and (at0.filter_mono nhdsWithin_le_nhds)).exists
  have hk' : 0 < k := hk
  have hd' : trianglePoint a b d (u k) k ∈ convexHull ℝ ({a,b,d} : Set E) :=
    combo_in_hull _ _ _ (by dsimp [u]; linarith) hk'.le (by dsimp [u]; linarith)
  have change_basis : trianglePoint a b d (u k) k = trianglePoint a b c (u k+k*s) (k*t) := by
    rw [expansion]
    unfold trianglePoint
    module
  have hc' : trianglePoint a b d (u k) k ∈ convexHull ℝ ({a,b,c} : Set E) :=
    change_basis ▸ combo_in_hull _ _ _ lo.le (mul_pos hk' positive).le hi.le
  exact ⟨k,hk',hc',hd'⟩

/-- If the only overlap of two triangles is their common base, their apices
have opposite signs of oriented area with respect to that base. -/
theorem opposite_apex_sides {a b c d : Plane} (hc : area a b c ≠ 0) (hd : area a b d ≠ 0)
    (overlap : convexHull ℝ ({a,b,c} : Set Plane) ∩ convexHull ℝ ({a,b,d} : Set Plane) ⊆
      segment ℝ a b) : area a b d / area a b c < 0 := by
  let s := area a d c / area a b c
  let t := area a b d / area a b c
  have expansion : d = trianglePoint a b c s t := by
    ext j
    fin_cases j <;> simp [trianglePoint,s,t] <;> field_simp [hc] <;> unfold area <;> ring
  apply lt_of_le_of_ne _ (div_ne_zero hd hc)
  by_contra! positive
  change 0 < t at positive
  obtain ⟨k,hk',hc',hd'⟩ := same_side_overlap a b c d positive expansion
  have zero := area_zero_on_base _ _ (overlap ⟨hc',hd'⟩)
  rw [area_combo] at zero
  exact mul_ne_zero hk'.ne' hd zero

/-- Two positively ordered adjacent planar faces induce opposite orders on
their common edge. -/
theorem consistent_edge_order {p q : Fin 3 → Plane} (hp : 0 < area (p 0) (p 1) (p 2))
    (hq : 0 < area (q 0) (q 1) (q 2)) (i j : Fin 3)
    (shared : ({p (i+1),p (i+2)} : Set Plane) = {q (j+1),q (j+2)})
    (overlap : convexHull ℝ ({p (i+1),p (i+2),p i} : Set Plane) ∩
      convexHull ℝ ({q (j+1),q (j+2),q j} : Set Plane) ⊆ segment ℝ (p (i+1)) (p (i+2))) :
    q (j+1) = p (i+2) ∧ q (j+2) = p (i+1) := by
  rcases Set.pair_eq_pair_iff.mp shared with same | flip
  · have h1 : 0 < area (p (i+1)) (p (i+2)) (p i) := cyclic_area p i ▸ hp
    have h2 : 0 < area (q (j+1)) (q (j+2)) (q j) := cyclic_area q j ▸ hq
    rw [← same.1,← same.2] at overlap h2
    exact False.elim ((div_pos h2 h1).not_gt (opposite_apex_sides h1.ne' h2.ne' overlap))
  · exact ⟨flip.2.symm,flip.1.symm⟩

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets
