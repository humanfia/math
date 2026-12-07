-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/TruncatePair.lean.
-- Adapted from o004/x0003 7c25b66, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleReading/TruncatePair.lean.
-- From this LOT tree, o011/x0019, TruncatePair.lean at e0207a2 (x0085).
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.TruncateSaddle

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleBox

open Set Function LeanEval.KnotTheory
open Submission.Lib.PolygonRounding (composeIsotopies)
noncomputable section

/-- A resolution near a vertex obtained by cutting both spokes at positive radii. -/
def cutSide (a b : R3) (r s : ℝ) : Set R3 :=
  (segment ℝ a (r • a) ∪ segment ℝ (r • a) (s • b)) ∪ segment ℝ (s • b) b

private theorem segment_closed (a b : R3) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  apply IsCompact.isClosed
  apply isCompact_Icc.image
  rw [show (⇑(AffineMap.lineMap a b) : ℝ → R3) = _ from
    funext (fun t => AffineMap.lineMap_apply_module a b t)]
  fun_prop

private theorem segment_above (W : R3 →L[ℝ] ℝ) {a b : R3} (ha : 0 < W a) (hb : 0 < W b) :
    segment ℝ a b ⊆ W ⁻¹' Ioi 0 :=
  ((convex_Ioi (0:ℝ)).affine_preimage W.toLinearMap.toAffineMap).segment_subset ha hb

private theorem sector_below (W : R3 →L[ℝ] ℝ) {a b : R3} (ha : W a ≤ 0) (hb : W b ≤ 0) :
    convexHull ℝ ({0,a,b} : Set R3) ⊆ W ⁻¹' Iic 0 := by
  apply convexHull_min _ ((convex_Iic (0:ℝ)).affine_preimage W.toLinearMap.toAffineMap)
  simp [insert_subset_iff,ha,hb]

/-- Opposite sides of a resolution can be truncated simultaneously. The four
cut radii are independent, so the endpoints can be placed on specified pages. -/
theorem truncate_opposites (a b : R3) (U V : R3 →L[ℝ] ℝ) (ua : U a = 1) (ub : U b = 0)
    (va : V a = 0) (vb : V b = 1) {r s r' s' : ℝ}
    (hr : r ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1) (hr' : r' ∈ Ioo 0 1) (hs' : s' ∈ Ioo 0 1)
    {C : Set R3} (hC : IsClosed C)
    (clear₁ : C ∩ convexHull ℝ {0,a,b} ⊆ {a,b})
    (clear₂ : C ∩ convexHull ℝ {0,-a,-b} ⊆ {-a,-b}) :
    ∃ Φ : TopAmbientIsotopy, Φ.H 1 '' segment ℝ a b = cutSide a b r s ∧
      Φ.H 1 '' segment ℝ (-a) (-b) = cutSide (-a) (-b) r' s' ∧
      ∀ t, EqOn (Φ.H t) id (C ∪ {a,b,-a,-b}) := by
  let W := U + V
  have wa : W a = 1 := by simp [W,ua,va]
  have wb : W b = 1 := by simp [W,ub,vb]
  let L := segment ℝ (-a) (-b)
  have negOld : L ⊆ (-W) ⁻¹' Ioi 0 :=
    segment_above (-W) (by simp [wa]) (by simp [wb])
  have negSector := sector_below (-W) (a := a) (b := b) (by simp [wa]) (by simp [wb])
  have free₁ : (C ∪ L) ∩ convexHull ℝ {0,a,b} ⊆ {a,b} := by
    rintro x ⟨h|h,ht⟩
    · exact clear₁ ⟨h,ht⟩
    · exact (not_lt_of_ge (show (-W) x ≤ 0 from negSector ht) (show 0 < (-W) x from negOld h)).elim
  obtain ⟨F,imF,fixF⟩ := truncate_side a b U V ua ub va vb hr hs
    (hC.union (segment_closed ..)) free₁
  let K := cutSide a b r s
  have kclosed : IsClosed K :=
    ((segment_closed ..).union (segment_closed ..)).union (segment_closed ..)
  have wr : 0 < W (r • a) := by simpa [wa] using hr.1
  have ws : 0 < W (s • b) := by simpa [wb] using hs.1
  have posNew : K ⊆ W ⁻¹' Ioi 0 :=
    union_subset (union_subset (segment_above W (by simp [wa]) wr) (segment_above W wr ws))
      (segment_above W ws (by simp [wb]))
  have posSector := sector_below W (a := -a) (b := -b) (by simp [wa]) (by simp [wb])
  have free₂ : (C ∪ K) ∩ convexHull ℝ {0,-a,-b} ⊆ {-a,-b} := by
    rintro x ⟨h|h,ht⟩
    · exact clear₂ ⟨h,ht⟩
    · exact (not_lt_of_ge (show W x ≤ 0 from posSector ht) (show 0 < W x from posNew h)).elim
  obtain ⟨G,imG,fixG⟩ := truncate_side (-a) (-b) (-U) (-V) (by simp [ua]) (by simp [ub])
    (by simp [va]) (by simp [vb]) hr' hs' (hC.union kclosed) free₂
  have fxL (t : ℝ) : EqOn (F.H t) id L := fun _ hx => fixF t (Or.inl (Or.inr hx))
  have fxK (t : ℝ) : EqOn (G.H t) id K := fun _ hx => fixG t (Or.inl (Or.inr hx))
  refine ⟨composeIsotopies F G,?_,?_,?_⟩
  · change (G.H 1 ∘ F.H 1) '' _ = K
    rw [image_comp,imF]
    exact (fxK 1).image_eq.trans (image_id K)
  · change (G.H 1 ∘ F.H 1) '' L = _
    rw [image_comp,(fxL 1).image_eq,image_id]
    exact imG
  · intro t x hx
    have f : F.H t x = x := by
      rcases hx with h|e|e|e|e
      · exact fixF t (Or.inl (Or.inl h))
      · exact fixF t (Or.inr (Or.inl e))
      · exact fixF t (Or.inr (Or.inr e))
      · exact fxL t (e ▸ left_mem_segment ℝ (-a) (-b))
      · exact fxL t (e ▸ right_mem_segment ℝ (-a) (-b))
    change G.H t (F.H t x) = x
    rw [f]
    rcases hx with h|e|e|e|e
    · exact fixG t (Or.inl (Or.inl h))
    · exact fxK t (Or.inl (Or.inl (e ▸ left_mem_segment ℝ a (r • a))))
    · exact fxK t (Or.inr (e ▸ right_mem_segment ℝ (s • b) b))
    · exact fixG t (Or.inr (Or.inl e))
    · exact fixG t (Or.inr (Or.inr e))

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleBox
