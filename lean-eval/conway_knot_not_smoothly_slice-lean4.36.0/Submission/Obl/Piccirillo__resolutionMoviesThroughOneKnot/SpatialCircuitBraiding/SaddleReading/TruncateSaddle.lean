-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/TruncateSaddle.lean.
-- Adapted from o004/x0003 7c25b66, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleReading/TruncateSaddle.lean.
-- From this LOT tree, o011/x0019, TruncateSaddle.lean at e0207a2 (x0085).
import Submission.Lib.BraidSaddleMoves.SaddleBox
import Submission.Lib.KirbyIsotopy.Triangle

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleBox

open Set Function LeanEval.KnotTheory
open Submission.Lib.PolygonRounding (composeIsotopies)
noncomputable section

private theorem triangle_motion (a b c : R3) {C : Set R3} (hC : IsClosed C)
    (free : C ∩ convexHull ℝ {a,b,c} ⊆ {a,b})
    (K H : R3 →L[ℝ] ℝ) (hk : K (b-a) = 1) (hb : H (b-a) = 0) (hc : H (c-a) = 1) :
    ∃ Φ : TopAmbientIsotopy, Φ.H 1 '' segment ℝ a b = segment ℝ a c ∪ segment ℝ c b ∧
      ∀ t, EqOn (Φ.H t) id (C ∪ {a,b}) := by
  apply Submission.Lib.KirbyIsotopy.triangle_isotopy a b c K H hk hb hc
    (hC.union (by simp))
  rintro x ⟨hx,ht⟩
  exact hx.elim (fun h => free ⟨h,ht⟩) id

/-- Truncate one sector of a flat saddle disk along its two spokes. Positive
cut lengths on the spokes may be chosen independently. The ambient isotopy
fixes the rest of the link and both ends throughout. -/
theorem truncate_side (a b : R3) (U V : R3 →L[ℝ] ℝ) (ua : U a = 1) (ub : U b = 0)
    (va : V a = 0) (vb : V b = 1) {r s : ℝ} (hr : r ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1)
    {C : Set R3} (hC : IsClosed C) (clear : C ∩ convexHull ℝ {0,a,b} ⊆ {a,b}) :
    ∃ Φ : TopAmbientIsotopy, Φ.H 1 '' segment ℝ a b =
      (segment ℝ a (r • a) ∪ segment ℝ (r • a) (s • b)) ∪ segment ℝ (s • b) b ∧
      ∀ t, EqOn (Φ.H t) id (C ∪ {a,b}) := by
  let a' := r • a
  let b' := s • b
  let T := convexHull ℝ ({0,a,b} : Set R3)
  have ha : a ∈ T := subset_convexHull _ _ (by simp)
  have hb : b ∈ T := subset_convexHull _ _ (by simp)
  have h0 : 0 ∈ T := subset_convexHull _ _ (by simp)
  have inn {w : R3} (hw : w ∈ T) {k : ℝ} (hk : k ∈ Ioo 0 1) : k • w ∈ T := by
    simpa only [AffineMap.lineMap_apply_module,smul_zero,zero_add] using
      (convex_convexHull ℝ ({0,a,b} : Set R3)).segment_subset h0 hw
        (lineMap_mem_segment ℝ 0 w (show k ∈ Icc 0 1 from ⟨hk.1.le,hk.2.le⟩))
  have inside {v w y : R3} (hv : v ∈ T) (hw : w ∈ T) (hy : y ∈ T) :
      convexHull ℝ {v,w,y} ⊆ T :=
    convexHull_min (by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hv ⟨hw,hy⟩)
      (convex_convexHull ..)
  let H₁ := (r-1)⁻¹ • (U+V)
  have hr' : r-1 ≠ 0 := sub_ne_zero.mpr hr.2.ne
  obtain ⟨F,imgF,fixF⟩ := triangle_motion a b a' hC
    (fun x hx => clear ⟨hx.1,inside ha hb (inn ha hr) hx.2⟩)
    V H₁ (by simp [va,vb]) (by simp [H₁,ua,ub,va,vb]) (by simp [H₁,a',ua,va,hr'])
  have bound : convexHull ℝ {a',b,b'} ⊆ U ⁻¹' Iic r := by
    apply convexHull_min _ ((convex_Iic r).affine_preimage U.toLinearMap.toAffineMap)
    simp only [insert_subset_iff,singleton_subset_iff,mem_preimage,mem_Iic]
    simp [a',b',ua,ub,hr.1.le]
  have contact {x : R3} (hx : x ∈ segment ℝ a a') (h : U x ≤ r) : x = a' := by
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t,ht,rfl⟩ := hx
    rw [AffineMap.lineMap_apply_module] at h
    simp [a',ua] at h
    have eq : t = 1 := by
      by_contra ne
      have pos := mul_pos (sub_pos.mpr (ht.2.lt_of_ne ne)) (sub_pos.mpr hr.2)
      linarith
    rw [eq,AffineMap.lineMap_apply_one]
  let C₂ := C ∪ segment ℝ a a'
  have closed : IsClosed C₂ := hC.union (by
    rw [segment_eq_image_lineMap]
    apply IsCompact.isClosed
    apply isCompact_Icc.image
    rw [show (⇑(AffineMap.lineMap a a') : ℝ → R3) = _ from funext (fun t => AffineMap.lineMap_apply_module a a' t)]
    fun_prop)
  have free : C₂ ∩ convexHull ℝ {a',b,b'} ⊆ {a',b} := by
    rintro x ⟨(h|h),ht⟩
    · rcases clear ⟨h,inside (inn ha hr) hb (inn hb hs) ht⟩ with ea|eb
      · have hinge := bound ht
        change U x ≤ r at hinge
        exact (hr.2.not_ge ((ea ▸ ua) ▸ hinge)).elim
      · exact Or.inr eb
    · exact Or.inl (contact h (bound ht))
  let H₂ := (s-1)⁻¹ • (r⁻¹ • U + V)
  have hs' : s-1 ≠ 0 := sub_ne_zero.mpr hs.2.ne
  obtain ⟨G,imgG,fixG⟩ := triangle_motion a' b b' closed free V H₂
    (by simp [a',va,vb]) (by simp [H₂,a',ua,ub,va,vb,hr.1.ne'])
    (by simp [H₂,a',b',ua,ub,va,vb,hr.1.ne']; field_simp [hs']; ring)
  refine ⟨composeIsotopies F G,?_,?_⟩
  · change (G.H 1 ∘ F.H 1) '' _ = _
    have fix : EqOn (G.H 1) id (segment ℝ a a') := fun x hx => fixG 1 (Or.inl (Or.inr hx))
    rw [image_comp,imgF,image_union,fix.image_eq,image_id,imgG,union_assoc]
  · intro t x hx
    change G.H t (F.H t x) = x
    rw [fixF t hx]
    apply fixG t
    rcases hx with h|e|e
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (e ▸ left_mem_segment ℝ a a'))
    · exact Or.inr (Or.inr e)

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleBox
