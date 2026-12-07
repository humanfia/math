-- Adapted from o012/x0027, Surgery__nonzeroClutchedTetrahedronIntegral/TypeIIPush.lean, in this LOT tree.
-- Adapted from o005/x0068, commit 3f67366, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIIPush.lean.
import Submission.Obl.Surgery__movingMeridianMoment.TypeIISurface

/-! # Smooth circle of regluing maps for a type-II vertex -/

namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIPush

open Set Metric TypeIISurface
open scoped unitInterval ContDiff Manifold

noncomputable section

/-- Coordinates putting both parameter disks in the interior of the square. -/
def coordinate (p : ℝ × ℝ) : ℂ :=
  ((16*p.1-8 : ℝ) : ℂ) + ((16*p.2-8 : ℝ) : ℂ)*Complex.I

theorem smooth_coordinate : ContDiff ℝ ∞ coordinate  :=
  (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).add
    ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)).mul contDiff_const)

def track (p : ℝ × ℝ) : V := surface (coordinate p)
theorem smooth_track : ContDiff ℝ ∞ track := smooth_surface.comp smooth_coordinate

theorem track_on_collar {s t : ℝ} (h : s ≤ 1/8 ∨ 7/8 ≤ s ∨ t ≤ 1/8 ∨ 7/8 ≤ t) :
    track (s,t) = mark := by
  apply surface_exterior
  have h₁ := Complex.abs_re_le_norm (coordinate (s,t))
  have h₂ := Complex.abs_im_le_norm (coordinate (s,t))
  simp [coordinate] at h₁ h₂ ⊢
  rcases h with h | h | h | h
  · linarith [neg_le_abs (16*s-8)]
  · linarith [le_abs_self (16*s-8)]
  · linarith [neg_le_abs (16*t-8)]
  · linarith [le_abs_self (16*t-8)]

/-- The end maps give a smooth circle family in the relative diffeomorphisms
of a three-ball drilled along one axis and two marked balls. -/
structure Model where
  r : ℝ
  R : ℝ
  positive : 0 < r
  small : r ≤ 1/8
  room : 2 + r < R
  move : ℝ × ℝ → Equiv.Perm V
  smooth : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ move z.1 z.2)
  smooth_inv : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × V ↦ (move z.1).symm z.2)
  start : ∀ s, move (s,0) = Equiv.refl V
  parameter_collar : ∀ s t, s ≤ 1/8 ∨ 7/8 ≤ s → move (s,t) = Equiv.refl V
  translate : ∀ (s t : I) v, ‖v‖ ≤ r → move (s,t) (mark+v) = track (s,t) + v
  exterior : ∀ (s t : I) x, R-r ≤ ‖x‖ → move (s,t) x = x
  tunnel : ∀ (s t : I) x, ‖x.fst‖ ≤ 2*r → move (s,t) x = x
  stationaryBall : ∀ (s t : I) x, ‖x-peg‖ ≤ 2*r → move (s,t) x = x

namespace Model

variable (M : Model)

/-- The moving mark has returned along the top side of the parameter square. -/
theorem return_mark (s : I) (x : V) (hx : ‖x-mark‖ ≤ M.r) : M.move (s,1) x = x := by
  have h := M.translate s 1 (x-mark) hx
  have htop : track ((s:ℝ),1) = mark := track_on_collar (Or.inr (Or.inr (Or.inr (by norm_num))))
  change M.move ((s:ℝ),1) (mark + (x-mark)) = track ((s:ℝ),1) + (x-mark) at h
  simpa only [htop,add_sub_cancel] using h

end Model
end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIPush
