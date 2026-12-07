import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Lift

namespace Submission.Obl.Piccirillo__existsCollaredSliceDisk

open Submission.Lib.KnotTrace LeanEval.KnotTheory Set Function Filter
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open scoped Topology ContDiff Real

noncomputable section

/-- Interpolate a lifted angular coordinate with the linear map of the same
orientation. The interpolation is linear near the center, and has the prescribed
angle on every ray beyond radius two thirds. -/
theorem extend_angle {f : ℝ → ℝ} {e : ℝ} (fs : ContDiff ℝ ∞ f) (ee : e = 1 ∨ e = -1)
    (fd : ∀ s, 0 < e * deriv f s) (fp : ∀ s, f (s+2*π) = f s+e*(2*π)) :
    ∃ H : Plane → Plane, (∀ p, RegularAt H p) ∧ Injective H ∧
      (∀ p, radius (H p) = radius p) ∧
      ∀ p, 2/3 ≤ radius p → H p = polar (radius p, f (angleOf p)) := by
  let P := 2*π
  let w := step (1/3) (2/3)
  have ws : ContDiff ℝ ∞ w := step_smooth _ _
  let ψ (r s : ℝ) := e*s + w r*(f s-e*s)
  have ps : ContDiff ℝ ∞ (fun z : Plane => ψ z.1 z.2) := by dsimp [ψ]; fun_prop
  have esq : e*e = 1 := by rcases ee with rfl | rfl <;> norm_num
  have sign (r s : ℝ) : 0 < e * deriv (ψ r) s := by
    have df := (fs.differentiable (by simp) s).hasDerivAt
    have de := (hasDerivAt_id s).const_mul e
    have d : HasDerivAt (ψ r) (e*1 + w r*(deriv f s-e*1)) s := de.add ((df.sub de).const_mul _)
    rw [d.deriv, mul_one, show e*(e+w r*(deriv f s-e)) = (1-w r)*(e*e) + w r*(e*deriv f s) by ring,
      esq,mul_one]
    have hw : w r ∈ Icc 0 1 := step_range _ _ _
    rcases hw.1.eq_or_lt with hz | hz
    · simp [← hz]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hw.2) (mul_pos hz (fd s))
  have pinj (r : ℝ) : Injective (ψ r) := by
    rcases ee with rfl | rfl
    · exact (strictMono_of_deriv_pos (fun s => by simpa using sign r s)).injective
    · exact (strictAnti_of_deriv_neg (fun s => by simpa using sign r s)).injective
  have per : Periodic (fun s => f s-e*s) P := by
    intro s
    dsimp only [P]
    rw [fp]
    ring
  have shift (r s : ℝ) (n : ℤ) : ψ r (s+n*P) = ψ r s + e*(n*P) := by
    dsimp only [ψ]
    rw [show f (s+n*P)-e*(s+n*P) = f s-e*s from per.int_mul n s]
    ring
  have ang (r s t : ℝ) : unitVec (ψ r s) = unitVec (ψ r t) ↔ unitVec s = unitVec t := by
    rw [unit_eq_iff,unit_eq_iff]
    constructor
    · rintro ⟨n,hn⟩
      rcases ee with rfl | rfl
      · exact ⟨n,pinj r (hn.trans (by simpa only [one_mul] using (shift r t n).symm))⟩
      · exact ⟨-n,pinj r (hn.trans (by simpa only [Int.cast_neg, neg_mul, one_mul, neg_neg] using
            (shift r t (-n)).symm))⟩
    · rintro ⟨n,rfl⟩
      rcases ee with rfl | rfl
      · exact ⟨n,by simpa only [one_mul] using shift r t n⟩
      · exact ⟨-n,by simpa only [Int.cast_neg, neg_mul, one_mul] using shift r t n⟩
  let H (p : Plane) := polar (radius p,ψ (radius p) (angleOf p))
  have Hrad (p : Plane) : radius (H p) = radius p := radius_polar (radius_nonneg _) _
  have Hp {r : ℝ} (hr : 0 < r) (s : ℝ) : H (polar (r,s)) = polar (r,ψ r s) := by
    have hh := polar_angle (polar (r,s))
    rw [radius_polar hr.le] at hh
    have he := (smul_right_injective Plane hr.ne') (show r • unitVec (angleOf (polar (r,s))) = r • unitVec s from hh)
    dsimp only [H]
    rw [radius_polar hr.le]
    exact congrArg (fun u : Plane => r • u) ((ang r _ _).mpr he)
  have Hj : Injective H := by
    intro p q he
    have hr := congrArg radius he
    rw [Hrad,Hrad] at hr
    by_cases hz : radius q = 0
    · exact (radius_eq_zero.mp (hr.trans hz)).trans (radius_eq_zero.mp hz).symm
    change radius p • unitVec (ψ (radius p) (angleOf p)) = radius q • unitVec (ψ (radius q) (angleOf q)) at he
    rw [hr] at he
    have hangle := (ang _ _ _).mp (smul_right_injective Plane hz he)
    calc p = polar (radius p,angleOf p) := (polar_angle p).symm
         _ = polar (radius q,angleOf q) := by rw [hr]; exact congrArg (fun u => radius q • u) hangle
         _ = q := polar_angle q
  let lin (p : Plane) : Plane := (p.1,e*p.2)
  have ls : ContDiff ℝ ∞ lin := by dsimp [lin]; fun_prop
  have linreg (p : Plane) : RegularAt lin p := by
    apply regularAt_of_leftInverse (g := lin) ls.contDiffAt (ls.differentiable (by simp) _)
    exact Eventually.of_forall fun x => Prod.ext rfl (show e*(e*x.2) = x.2 by rw [← mul_assoc,esq,one_mul])
  have linpolar (r s : ℝ) : polar (r,e*s) = lin (polar (r,s)) := by
    rcases ee with rfl | rfl <;> simp [polar,unitVec,lin]
  have hcenter (p : Plane) (hr : radius p ≤ 1/3) : H p = lin p := by
    dsimp only [H,ψ]
    rw [show w (radius p) = 0 from step_zero (by norm_num) hr,zero_mul,add_zero,linpolar,polar_angle]
  refine ⟨H, fun p => ?_, Hj,Hrad, fun p hp => ?_⟩
  · by_cases hp : p = 0
    · subst p
      apply (linreg 0).congr
      exact (radius_cont.continuousAt.eventually_lt continuousAt_const
        (show radius 0 < 1/3 by rw [radius_zero]; norm_num)).mono fun x hx => hcenter x hx.le
    have hr : 0 < radius p := lt_of_le_of_ne (radius_nonneg p) (Ne.symm (mt radius_eq_zero.mp hp))
    let z : Plane := (radius p,angleOf p)
    have hn : deriv (ψ z.1) z.2 ≠ 0 := fun h => by simpa [h] using sign z.1 z.2
    have tri := triangular_snd (p := z) ps.contDiffAt hn
    have rr : RegularAt (polar ∘ fun v : Plane => (v.1,ψ v.1 v.2)) z := (polar_reg hr.ne').comp tri
    have eq : H ∘ polar =ᶠ[𝓝 z] polar ∘ (fun v : Plane => (v.1,ψ v.1 v.2)) :=
      (continuousAt_const.eventually_lt continuous_fst.continuousAt hr).mono fun v hv => Hp hv v.2
    have := regular_of_coords (polar_reg (z := z) hr.ne') (rr.congr eq)
    exact polar_angle p ▸ this
  · change polar (_,_) = polar (_,_)
    congr 2
    dsimp only [ψ]
    rw [show w (radius p) = 1 from step_one (by norm_num) hp]
    ring

end
end Submission.Obl.Piccirillo__existsCollaredSliceDisk
