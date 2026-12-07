import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.TorusPages
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.BoxCoordinates

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
open Set Function Real LeanEval.KnotTheory BraidClosure
open scoped Real
noncomputable section

/-- The angular clock of the line segment from (2,0) to (0,2), in turns. -/
def cornerClock (s : ℝ) : ℝ := (π/4 + arctan (2*s-1))/(2*π)

/-- Distance of the same point from the axis. -/
def cornerRadius (s : ℝ) : ℝ := √2 * √(1+(2*s-1)^2)

theorem cornerClock_continuous : Continuous cornerClock := by unfold cornerClock; fun_prop
theorem cornerRadius_continuous : Continuous cornerRadius := by unfold cornerRadius; fun_prop

theorem cornerClock_strictMono : StrictMono cornerClock := by
  intro a b h
  unfold cornerClock
  apply div_lt_div_of_pos_right _ two_pi_pos
  linarith [arctan_strictMono (show 2*a-1 < 2*b-1 by linarith)]

theorem cornerClock_zero : cornerClock 0 = 0 := by simp [cornerClock,arctan_one]
theorem cornerClock_one : cornerClock 1 = 1/4 := by
  norm_num [cornerClock,arctan_one]
  field_simp; ring

theorem cornerRadius_bounds {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    7/5 ≤ cornerRadius s ∧ cornerRadius s ≤ 2 := by
  have h₁ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h₂ := Real.sq_sqrt (show 0 ≤ 1+(2*s-1)^2 by positivity)
  have h : (cornerRadius s)^2 = 2*(1+(2*s-1)^2) := by
    rw [cornerRadius,mul_pow,h₁,h₂]
  have pos : 0 ≤ cornerRadius s := by unfold cornerRadius; positivity
  constructor
  · nlinarith [sq_nonneg (2*s-1)]
  · nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]

theorem phase_add_real (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp only [phase_exp, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_quarter : phase (1/4) = Complex.I := by
  rw [phase_exp,show 2*π*(1/4)=π/2 by ring]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

theorem corner_polar (s : ℝ) :
    ((cornerRadius s : ℝ) : ℂ) * phase (cornerClock s) = ⟨2*(1-s),2*s⟩ := by
  have ht : 2*π*cornerClock s = π/4 + arctan (2*s-1) := by
    unfold cornerClock
    field_simp
  have nz : √(1+(2*s-1)^2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : √2*√2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]
    change cornerRadius s * cos (2*π*cornerClock s) = _
    rw [ht,cos_add,cos_pi_div_four,sin_pi_div_four,cos_arctan,sin_arctan]
    dsimp [cornerRadius]
    field_simp [nz]
    nlinarith only [hsq,congrArg (fun a : ℝ => a*s) hsq]
  · rw [Complex.im_ofReal_mul]
    change cornerRadius s * sin (2*π*cornerClock s) = _
    rw [ht,sin_add,cos_pi_div_four,sin_pi_div_four,cos_arctan,sin_arctan]
    dsimp [cornerRadius]
    field_simp [nz]
    nlinarith only [hsq,congrArg (fun a : ℝ => a*s) hsq]

/-- Coordinates in the disk page. A front height goes towards the axis.
The strand index increases in the vertical direction. -/
def diamondFiber (c s x y : ℝ) : ℂ := ⟨cornerRadius s*(1-y/50)-2,c*x⟩

theorem radial_disk_bound {c r x y : ℝ} (hr₁ : 7/5 ≤ r) (hr₂ : r ≤ 2)
    (hy : y ∈ Icc (0:ℝ) 1) (hx : |c*x| ≤ 1/4) :
    ‖(⟨r*(1-y/50)-2,c*x⟩ : ℂ)‖ < 1 := by
  have h₁ := mul_le_mul_of_nonneg_right hr₁ (show 0 ≤ 1-y/50 by linarith [hy.2])
  have h₂ := mul_le_mul_of_nonneg_right hr₂ (show 0 ≤ 1-y/50 by linarith [hy.2])
  have hv : |(⟨r*(1-y/50)-2,c*x⟩ : ℂ).re| ≤ 2/3 := abs_le.mpr ⟨by
    change -(2/3:ℝ) ≤ r*(1-y/50)-2
    linarith only [h₁,hy.2],by
    change r*(1-y/50)-2 ≤ 2/3
    linarith only [h₂,hy.1]⟩
  have h := Complex.norm_le_abs_re_add_abs_im (⟨r*(1-y/50)-2,c*x⟩ : ℂ)
  change _ ≤ _ + |c*x| at h
  linarith

theorem diamondFiber_bound {c s x y : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (hx : |c*x| ≤ 1/4) : ‖diamondFiber c s x y‖ < 1 :=
  radial_disk_bound (cornerRadius_bounds hs).1 (cornerRadius_bounds hs).2 hy hx

private theorem phase_corner (s : ℝ) :
    cornerRadius s * (phase (cornerClock s)).re = 2*(1-s) ∧
    cornerRadius s * (phase (cornerClock s)).im = 2*s := by
  exact ⟨(Complex.re_ofReal_mul ..).symm.trans (congrArg Complex.re (corner_polar s)),
    (Complex.im_ofReal_mul ..).symm.trans (congrArg Complex.im (corner_polar s))⟩

/-- The four page formulas, including the signs of the increasing longitude. -/
theorem diamond_front (c s x y : ℝ) :
    diamondPoint c x (-(1-y/50)) ((1-y/50)*(1-2*s)) =
    tubePoint (phase (cornerClock s)) (diamondFiber c s x y) := by
  obtain ⟨hre,him⟩ := phase_corner s
  ext i
  fin_cases i
  · change _ - _ = (2+(cornerRadius s*(1-y/50)-2))*(phase (cornerClock s)).re
    linear_combination -(1-y/50)*hre
  · change -(_+_) = (2+(cornerRadius s*(1-y/50)-2))*(phase (cornerClock s)).im
    linear_combination -(1-y/50)*him
  · rfl

theorem diamond_bottom (c s x : ℝ) :
    diamondPoint c x (2*s-1) (-1) =
    tubePoint (phase (1/4+cornerClock s)) (diamondFiber c s x 0) := by
  rw [phase_add_real,phase_quarter]
  obtain ⟨hre,him⟩ := phase_corner s
  ext i
  fin_cases i
  · change -1-(2*s-1) = (2+(cornerRadius s*(1-0/50)-2))*(Complex.I*_).re
    simp only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub]
    linarith
  · change -((2*s-1)+ -1) = (2+(cornerRadius s*(1-0/50)-2))*(Complex.I*_).im
    simp only [Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add]
    linarith
  · rfl

theorem diamond_back (c s x : ℝ) :
    diamondPoint c x 1 (2*s-1) =
    tubePoint (phase (2/4+cornerClock s)) (diamondFiber c s x 0) := by
  rw [show (2/4:ℝ)=1/4+1/4 by norm_num,phase_add_real,phase_add_real,phase_quarter,Complex.I_mul_I,neg_one_mul]
  obtain ⟨hre,him⟩ := phase_corner s
  ext i
  fin_cases i
  · change 2*s-1-1 = (2+(cornerRadius s*(1-0/50)-2))*(-phase (cornerClock s)).re
    rw [Complex.neg_re]; linarith
  · change -(1+(2*s-1)) = (2+(cornerRadius s*(1-0/50)-2))*(-phase (cornerClock s)).im
    rw [Complex.neg_im]; linarith
  · rfl

theorem diamond_top (c s x : ℝ) :
    diamondPoint c x (1-2*s) 1 =
    tubePoint (phase (3/4+cornerClock s)) (diamondFiber c s x 0) := by
  rw [show (3/4:ℝ)=(1/4+1/4)+1/4 by norm_num,phase_add_real,phase_add_real,phase_add_real,
    phase_quarter,Complex.I_mul_I,neg_one_mul,neg_mul]
  obtain ⟨hre,him⟩ := phase_corner s
  ext i
  fin_cases i
  · change 1-(1-2*s) = (2+(cornerRadius s*(1-0/50)-2))*(-(Complex.I*_)).re
    simp only [Complex.neg_re,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,neg_neg]
    linarith
  · change -((1-2*s)+1) = (2+(cornerRadius s*(1-0/50)-2))*(-(Complex.I*_)).im
    simp only [Complex.neg_im,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add]
    linarith
  · rfl

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
