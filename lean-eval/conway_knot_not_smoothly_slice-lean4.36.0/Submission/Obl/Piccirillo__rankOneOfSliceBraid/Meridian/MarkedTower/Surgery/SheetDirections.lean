-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/SheetDirections.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/SheetDirections.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/SheetDirections.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.IntersectionOrientation

/-! Compatible transverse directions on the two sheets at a double curve. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Matrix Module
open scoped Matrix

noncomputable section

abbrev Triple := Fin 3 → ℝ

/-- Each axis belongs to its labelled sheet and points to the positive
side of the other sheet. -/
structure SheetDirections (n m a b : Triple) : Prop where
  inA : a ⬝ᵥ n = 0
  crossesB : 0 < a ⬝ᵥ m
  inB : b ⬝ᵥ m = 0
  crossesA : 0 < b ⬝ᵥ n

namespace SheetDirections

theorem swap {n m a b : Triple} (h : SheetDirections n m a b) : SheetDirections m n b a :=
  ⟨h.inB,h.crossesA,h.inA,h.crossesB⟩

theorem cut_positive {n m a b d : Triple} (h : SheetDirections n m a b)
    {r : ℝ} (pos : 0 < r) (dir : d = r • (n ⨯₃ m)) : 0 < -(d ⬝ᵥ (a ⨯₃ b)) := by
  rw [dir,smul_dotProduct,dotProduct_comm (n ⨯₃ m),cross_dot_cross,h.inA,h.inB]
  simpa [smul_eq_mul] using mul_pos pos (mul_pos h.crossesB h.crossesA)

theorem independent {n m a b d : Triple} (h : SheetDirections n m a b)
    {r : ℝ} (pos : 0 < r) (dir : d = r • (n ⨯₃ m)) : LinearIndependent ℝ ![a,b,d] := by
  have neg : a ⬝ᵥ (b ⨯₃ d) < 0 := by
    rw [triple_product_permutation a b d, triple_product_permutation b d a]
    exact neg_pos.mp (h.cut_positive pos dir)
  exact Matrix.linearIndependent_rows_of_det_ne_zero (A := ![a,b,d])
    ((triple_product_eq_det a b d) ▸ neg.ne)

/-- At a fold the common first axis can be chosen on the actual crease.
The second axis simultaneously crosses the two incident faces in their
positive direction. In a flat fold the consistently oriented normals
are positive multiples of one another. -/
theorem at_fold (e w v m : Triple) (transverse : e ⬝ᵥ m ≠ 0) (regular : e ⨯₃ w ≠ 0)
    (flat : v ⬝ᵥ (e ⨯₃ w) = 0 → ∃ c : ℝ, 0 < c ∧ v ⨯₃ e = c • (e ⨯₃ w)) :
    ∃ (s : ℝ) (b : Triple), s ≠ 0 ∧ SheetDirections (e ⨯₃ w) m (s • e) b ∧
      SheetDirections (v ⨯₃ e) m (s • e) b := by
  let n := e ⨯₃ w
  let n' := v ⨯₃ e
  have en : e ⬝ᵥ n = 0 := dot_self_cross _ _
  have en' : e ⬝ᵥ n' = 0 := dot_cross_self _ _
  have axes : ∃ x : Triple, 0 < x ⬝ᵥ n ∧ 0 < x ⬝ᵥ n' := by
    by_cases h : v ⬝ᵥ n = 0
    · obtain ⟨c,hc,eq⟩ := flat h
      have pos : 0 < n ⬝ᵥ n := lt_of_le_of_ne
        (Finset.sum_nonneg (fun i _ => mul_self_nonneg (n i)))
        (Ne.symm (show n ⬝ᵥ n ≠ 0 from mt dotProduct_self_eq_zero.mp regular))
      refine ⟨n,pos,?_⟩
      change 0 < n ⬝ᵥ (v ⨯₃ e)
      rw [eq,dotProduct_smul]
      exact mul_pos hc pos
    · have hn : (w+v) ⬝ᵥ n = v ⬝ᵥ n := by simp [n,add_dotProduct]
      have hn' : (w+v) ⬝ᵥ n' = v ⬝ᵥ n := by
        rw [add_dotProduct,show v ⬝ᵥ n' = 0 from dot_self_cross _ _,add_zero]
        exact triple_product_permutation w v e
      rcases lt_or_gt_of_ne h with neg | pos
      · exact ⟨-(w+v),by rw [neg_dotProduct,hn]; exact neg_pos.mpr neg,
          by rw [neg_dotProduct,hn']; exact neg_pos.mpr neg⟩
      · exact ⟨w+v,hn.symm ▸ pos,hn'.symm ▸ pos⟩
  obtain ⟨x,xn,xn'⟩ := axes
  let s := (e ⬝ᵥ m)⁻¹
  let k := (x ⬝ᵥ m)/(e ⬝ᵥ m)
  let b := x-k • e
  have aM : 0 < (s • e) ⬝ᵥ m := by
    rw [smul_dotProduct]
    change 0 < (e ⬝ᵥ m)⁻¹ * (e ⬝ᵥ m)
    simp [transverse]
  have bM : b ⬝ᵥ m = 0 := by
    change (x-k • e) ⬝ᵥ m = 0
    rw [sub_dotProduct,smul_dotProduct]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ transverse).symm
  refine ⟨s,b,inv_ne_zero transverse,⟨?_,aM,bM,?_⟩,⟨?_,aM,bM,?_⟩⟩
  · simp [smul_dotProduct]
  · change 0 < (x-k • e) ⬝ᵥ n
    simpa only [sub_dotProduct,smul_dotProduct,en,smul_zero,sub_zero] using xn
  · simp [smul_dotProduct]
  · change 0 < (x-k • e) ⬝ᵥ n'
    simpa only [sub_dotProduct,smul_dotProduct,en',smul_zero,sub_zero] using xn'

end SheetDirections
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
