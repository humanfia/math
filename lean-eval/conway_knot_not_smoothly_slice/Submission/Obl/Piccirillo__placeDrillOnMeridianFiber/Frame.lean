import Submission.Obl.Piccirillo__placeDrillOnMeridianFiber.Motion

namespace Submission.Obl.Piccirillo__placeDrillOnMeridianFiber

open Set Function Lib.KnotTrace
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open scoped ContDiff

noncomputable section

private theorem blend_pos {s a b : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1-s)*a+s*b := by
  rcases lt_or_eq_of_le hs.2 with h|h
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) ha) (mul_nonneg hs.1 hb.le)
  · simpa [h] using hb

/-- Choose the first orthonormal vector along the first column, and the
sign of the second vector on the side of the second column. Along the
straight interpolation the two diagonal entries in this frame stay positive. -/
theorem orthogonal_start (A : Plane →L[ℝ] Plane) (hi : Injective A) :
    ∃ Q : Plane →L[ℝ] Plane, (∀ v, radius (Q v) = radius v) ∧
      ∀ s ∈ Icc (0:ℝ) 1, Injective ((1-s) • Q + s • A : Plane →L[ℝ] Plane) := by
  let a := A (1,0)
  let b := A (0,1)
  let a' : Plane := (-a.2,a.1)
  let ell : Plane →L[ℝ] ℝ := a.1 • ContinuousLinearMap.snd ℝ ℝ ℝ -
    a.2 • ContinuousLinearMap.fst ℝ ℝ ℝ
  have ea : ell a = 0 := sub_eq_zero.mpr (mul_comm _ _)
  have ep : ell a' = radius a ^ 2 := by
    change a.1*a.1-a.2*(-a.2) = _
    rw [radius_sq]
    ring
  have ha : a ≠ 0 := fun h => by
    have eq := hi (h.trans (map_zero A).symm)
    exact one_ne_zero (congrArg Prod.fst eq)
  have rpos : 0 < radius a := lt_of_le_of_ne (radius_nonneg a) (Ne.symm (mt radius_eq_zero.mp ha))
  have split (v : Plane) : A v = v.1 • a + v.2 • b := by
    have eq : v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) = v := by ext <;> simp
    calc
      A v = A (v.1 • (1,0) + v.2 • (0,1)) := congrArg A eq.symm
      _ = _ := by simp only [map_add,map_smul]; rfl
  have eb : ell b ≠ 0 := by
    obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective (f := A.toLinearMap) hi a'
    intro h
    have e : ell (A v) = ell a' := congrArg ell hv
    rw [split,map_add,map_smul,map_smul,ea,h,ep] at e
    exact (sq_pos_of_pos rpos).ne (by simpa using e)
  let sign : ℝ := if 0 < ell b then 1 else -1
  have signsq : sign ^ 2 = 1 := by dsimp [sign]; split <;> norm_num
  have sg : 0 < sign * ell b := by
    dsimp [sign]
    split_ifs with h
    · simpa using h
    · simpa using lt_of_le_of_ne (le_of_not_gt h) eb
  let n := (radius a)⁻¹
  have hn : 0 < n := inv_pos.mpr rpos
  let Q : Plane →L[ℝ] Plane := n • ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
    sign • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight a')
  have qform (v : Plane) : Q v = n • (v.1 • a + sign • (v.2 • a')) := rfl
  refine ⟨Q,fun v => ?_, fun s hs => ?_⟩
  · have eq : (Q v).1^2 + (Q v).2^2 = v.1^2 + v.2^2 := by
      rw [qform]
      change (n*(v.1*a.1+sign*(v.2*(-a.2))))^2 + (n*(v.1*a.2+sign*(v.2*a.1)))^2 = _
      calc
        _ = n^2 * (a.1^2+a.2^2) * (v.1^2+sign^2*v.2^2) := by ring
        _ = _ := by rw [← radius_sq,signsq,← mul_pow]; simp [n,rpos.ne']
    exact congrArg Real.sqrt eq
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change (1-s) • Q v + s • A v = 0 at hv
    have de := congrArg ell hv
    simp only [map_add,map_smul,map_zero,qform,split,ea,ep,smul_eq_mul,mul_zero,zero_add] at de
    have p : 0 < (1-s)*(n*radius a^2) + s*(sign*ell b) :=
      blend_pos hs (mul_pos hn (sq_pos_of_pos rpos)) sg
    have ze : ((1-s)*(n*radius a^2)+s*(sign*ell b))*v.2 = 0 := by
      calc
        _ = sign*((1-s)*(n*(sign*(v.2*radius a^2))) + s*(v.2*ell b)) := by
          linear_combination -(1-s)*n*radius a^2*v.2* (signsq)
        _ = 0 := by rw [de,mul_zero]
    have v2 : v.2 = 0 := (mul_eq_zero.mp ze).resolve_left p.ne'
    simp only [qform,split,v2,zero_smul,smul_zero,add_zero,smul_smul] at hv
    rw [← add_smul,← mul_assoc,← add_mul] at hv
    have p' := blend_pos hs hn (by norm_num : (0:ℝ)<1)
    simp only [mul_one] at p'
    exact Prod.ext ((mul_eq_zero.mp ((smul_eq_zero.mp hv).resolve_right ha)).resolve_left p'.ne') v2

end
end Submission.Obl.Piccirillo__placeDrillOnMeridianFiber
