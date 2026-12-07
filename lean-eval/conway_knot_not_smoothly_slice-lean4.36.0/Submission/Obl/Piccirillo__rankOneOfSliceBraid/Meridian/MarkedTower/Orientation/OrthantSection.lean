-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/OrthantSection.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/OrthantSection.lean.
-- Adapted from LOT o011, branch x0328, 712cc4e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/OrthantSection.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.ClipLine

/-! A bounded affine section of the nonnegative orthant with at most
one zero coordinate at each point is a segment as soon as it can move. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Function

variable {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]

def feasible (L : (I → ℝ) →ₗ[ℝ] E) (b : E) : Set (I → ℝ) :=
  {x | L x = b ∧ ∀ i, 0 ≤ x i}

/-- At an end of a feasible interval its vanishing coordinate determines
every direction in the kernel. Otherwise moving with this coordinate held at
zero reaches another boundary coordinate, contrary to regularity. -/
private theorem kernel_zero_at_end {L : (I → ℝ) →ₗ[ℝ] E} {b : E}
    (mass : ∀ v, L v = 0 → ∑ i, v i = 0)
    (regular : ∀ x ∈ feasible L b, ∀ i j, x i = 0 → x j = 0 → i = j)
    {x : I → ℝ} (hx : x ∈ feasible L b) {i : I} (xi : x i = 0)
    {v : I → ℝ} (ker : L v = 0) (vi : v i = 0) : v = 0 := by
  by_contra ne
  obtain ⟨up,down⟩ := both_signs (mass v ker) ne
  obtain ⟨l,r,lo,hi,interval,_,j,neg,hit⟩ := clip_line x v hx.2 up down
  let y := x + r • v
  have hy : y ∈ feasible L b := ⟨by simp [y,hx.1,ker],(interval r).mpr ⟨lo.trans hi,le_rfl⟩⟩
  have yi : y i = 0 := by simp [y,xi,vi]
  have same := regular y hy i j yi hit
  exact neg.ne (same ▸ vi)

/-- Record the two endpoint faces and show every other point has all of its
coordinates strictly positive. -/
theorem regular_section_segment (L : (I → ℝ) →ₗ[ℝ] E) (b : E)
    (base : (feasible L b).Nonempty)
    (mass : ∀ v, L v = 0 → ∑ i, v i = 0)
    (motion : ∃ d : I → ℝ, L d = 0 ∧ d ≠ 0)
    (regular : ∀ x ∈ feasible L b, ∀ i j, x i = 0 → x j = 0 → i = j) :
    ∃ (x y : I → ℝ) (i j : I), x ≠ y ∧ i ≠ j ∧ feasible L b = segment ℝ x y ∧
      (∀ k, x k = 0 ↔ k = i) ∧ (∀ k, y k = 0 ↔ k = j) ∧
      ∀ w ∈ openSegment ℝ x y, ∀ k, 0 < w k := by
  obtain ⟨a,ha⟩ := base
  obtain ⟨d,ker,ne⟩ := motion
  obtain ⟨up,down⟩ := both_signs (mass d ker) ne
  obtain ⟨l,r,lo,hi,interval,⟨i,inc,zi⟩,j,dec,zj⟩ := clip_line a d ha.2 up down
  let f : ℝ →ᵃ[ℝ] (I → ℝ) := AffineMap.const ℝ _ a + (LinearMap.toSpanSingleton ℝ _ d).toAffineMap
  have eval (t : ℝ) : f t = a + t • d := rfl
  have eqL (t : ℝ) : L (f t) = b := by rw [eval,map_add,map_smul,ker,smul_zero,add_zero,ha.1]
  have inside (t : ℝ) : f t ∈ feasible L b ↔ t ∈ Icc l r := by
    change L (f t) = b ∧ (∀ k, 0 ≤ a k + t * d k) ↔ _
    simp only [eqL,true_and,interval]
  have lr := lo.trans hi
  have fl := (inside l).mpr ⟨le_rfl,lr⟩
  have fr := (inside r).mpr ⟨lr,le_rfl⟩
  have ij : i ≠ j := fun h => (inc.trans (h ▸ dec)).false
  have ends : f l ≠ f r := by
    intro eq
    exact ij (regular (f l) fl i j zi (eq ▸ zj))
  have locus : feasible L b = f '' Icc l r := by
    apply Subset.antisymm _ (by rintro _ ⟨t,ht,rfl⟩; exact (inside _).mpr ht)
    intro w hw
    let t := (w i - a i) / d i
    let v := w - f t
    have zero : v = 0 := kernel_zero_at_end mass regular fl zi
      (by rw [show v = w - f t from rfl,map_sub,eqL,hw.1,sub_self])
      (by change w i - (a i + (w i - a i) / d i * d i) = 0; rw [div_mul_cancel₀ _ inc.ne']; ring)
    have same : w = f t := sub_eq_zero.mp zero
    exact ⟨t,(inside t).mp (same ▸ hw),same.symm⟩
  have endL (k) : f l k = 0 ↔ k = i := ⟨fun h => regular _ fl _ _ h zi,fun h => h ▸ zi⟩
  have endR (k) : f r k = 0 ↔ k = j := ⟨fun h => regular _ fr _ _ h zj,fun h => h ▸ zj⟩
  refine ⟨f l,f r,i,j,ends,ij,locus.trans ?_,endL,endR,?_⟩
  · rw [← segment_eq_Icc lr,image_segment]
  · rintro w ⟨u,v,hu,hv,_,rfl⟩ k
    change 0 < u * f l k + v * f r k
    by_cases hx : f l k = 0
    · have ny : f r k ≠ 0 := fun hy => ij (((endL k).mp hx).symm.trans ((endR k).mp hy))
      rw [hx,mul_zero,zero_add]
      exact mul_pos hv (lt_of_le_of_ne (fr.2 k) ny.symm)
    · exact add_pos_of_pos_of_nonneg (mul_pos hu (lt_of_le_of_ne (fl.2 k) (Ne.symm hx)))
        (mul_nonneg hv.le (fr.2 k))

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets
