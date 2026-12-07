-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/StripParameters.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Pyramid

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab

open Set LeanEval.KnotTheory

abbrev Parameters := ℝ × ℝ

/-- The two triangles of the unit parameter square, with their common diagonal. -/
noncomputable def corners (upper : Bool) : Finset Parameters :=
  {0, if upper then (0,1) else (1,0), (1,1)}

def orderedParameters (upper : Bool) (w : Parameters) : Prop :=
  w.1 ∈ Icc (0:ℝ) 1 ∧ w.2 ∈ Icc (0:ℝ) 1 ∧ if upper then w.1 ≤ w.2 else w.2 ≤ w.1

private theorem upper_parameters (w : Parameters) :
    w ∈ convexHull ℝ (corners true : Set Parameters) ↔
      (0 ≤ w.1 ∧ w.1 ≤ w.2 ∧ w.2 ≤ 1) := by
  let T := convexHull ℝ (corners true : Set Parameters)
  let W := {z : Parameters | 0 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 1}
  have hsubset : (corners true : Set Parameters) ⊆ W := by
    intro z hz
    simp only [corners,ite_true,Finset.coe_insert,Finset.coe_singleton,mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> norm_num [W]
  have hcv : Convex ℝ W := by
    intro x hx y hy a b ha hb hab
    change _ ∧ _ ∧ _ at hx hy
    change 0 ≤ a*x.1+b*y.1 ∧ a*x.1+b*y.1 ≤ a*x.2+b*y.2 ∧ a*x.2+b*y.2 ≤ 1
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb),
      by linarith only [hab,mul_le_mul_of_nonneg_left hx.2.2 ha,mul_le_mul_of_nonneg_left hy.2.2 hb]⟩
  refine ⟨fun hw => convexHull_min hsubset hcv hw,fun hw => ?_⟩
  have hzero : (0:Parameters) ∈ T := subset_convexHull ℝ _ (by simp [corners])
  rcases eq_or_ne w.2 0 with ht | ht
  · have h1 := le_antisymm (hw.2.1.trans_eq ht) hw.1
    exact (Prod.ext h1 ht : w = (0:Parameters)) ▸ hzero
  · have ht' := lt_of_le_of_ne (hw.1.trans hw.2.1) ht.symm
    have h1 : w.1 / w.2 ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg hw.1 ht'.le,(div_le_one ht').mpr hw.2.1⟩
    have ha : ((0,1):Parameters) ∈ T := subset_convexHull ℝ _ (by simp [corners])
    have hb : ((1,1):Parameters) ∈ T := subset_convexHull ℝ _ (by simp [corners])
    have hc := (convex_convexHull ℝ _).segment_subset ha hb (lineMap_mem_segment ℝ _ _ h1)
    have hline : AffineMap.lineMap ((0,1):Parameters) (1,1) (w.1/w.2) = (w.1/w.2,1) := by
      rw [AffineMap.lineMap_apply_module]
      apply Prod.ext
      · change (1-w.1/w.2)*0+(w.1/w.2)*1 = w.1/w.2
        ring
      · change (1-w.1/w.2)*1+(w.1/w.2)*1 = 1
        ring
    have hscaled := ((convex_convexHull ℝ _).starConvex hzero).smul_mem (hline ▸ hc) ht'.le hw.2.2
    have he : w.2 • (w.1/w.2,(1:ℝ)) = w := Prod.ext (by change w.2*(w.1/w.2) = w.1; field_simp)
      (by change w.2*1 = w.2; ring)
    exact he ▸ hscaled

theorem parameter_triangle (upper : Bool) (w : Parameters) :
    w ∈ convexHull ℝ (corners upper : Set Parameters) ↔ orderedParameters upper w := by
  cases upper
  · let e := (LinearEquiv.prodComm ℝ ℝ ℝ).toAffineEquiv
    have he : e '' (corners true : Set Parameters) = (corners false : Set Parameters) := by
      simp only [corners,Finset.coe_insert,Finset.coe_singleton,image_insert_eq,image_singleton]
      rfl
    have him : w ∈ convexHull ℝ (corners false : Set Parameters) ↔ e.symm w ∈ convexHull ℝ (corners true : Set Parameters) := by
      rw [← he]
      change w ∈ convexHull ℝ (e.toAffineMap '' _) ↔ _
      rw [← e.toAffineMap.image_convexHull]
      exact e.toEquiv.image_eq_preimage_symm _ ▸ Iff.rfl
    rw [him,upper_parameters]
    change (0 ≤ w.2 ∧ w.2 ≤ w.1 ∧ w.1 ≤ 1) ↔ (0 ≤ w.1 ∧ w.1 ≤ 1) ∧ (0 ≤ w.2 ∧ w.2 ≤ 1) ∧ w.2 ≤ w.1
    exact ⟨fun h => ⟨⟨h.1.trans h.2.1,h.2.2⟩,⟨h.1,h.2.1.trans h.2.2⟩,h.2.1⟩,fun h => ⟨h.2.1.1,h.2.2,h.1.2⟩⟩
  · rw [upper_parameters]
    change (0 ≤ w.1 ∧ w.1 ≤ w.2 ∧ w.2 ≤ 1) ↔ (0 ≤ w.1 ∧ w.1 ≤ 1) ∧ (0 ≤ w.2 ∧ w.2 ≤ 1) ∧ w.1 ≤ w.2
    exact ⟨fun h => ⟨⟨h.1,h.2.1.trans h.2.2⟩,⟨h.1.trans h.2.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2.2,h.2.1.2⟩⟩

theorem square_covered (w : Parameters) (hu : w.1 ∈ Icc (0:ℝ) 1) (ht : w.2 ∈ Icc (0:ℝ) 1) :
    ∃ upper : Bool, w ∈ convexHull ℝ (corners upper : Set Parameters) := by
  rcases le_total w.1 w.2 with h | h
  · exact ⟨true,(parameter_triangle _ _).mpr ⟨hu,ht,h⟩⟩
  · exact ⟨false,(parameter_triangle _ _).mpr ⟨hu,ht,h⟩⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab
