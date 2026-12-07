import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.Diamond

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
open Set Function Real
open scoped Real
noncomputable section

private def axisSum (z : ℂ) : ℝ := |z.re| + |z.im|

private theorem phase_sum_pos (t : ℝ) : 0 < axisSum (phase t) := by
  have h := Complex.norm_le_abs_re_add_abs_im (phase t)
  rw [phase_norm] at h
  exact zero_lt_one.trans_le h

private theorem phase_cont : Continuous phase := by
  simp_rw [show phase = fun t => Complex.exp ((2*π*t:ℝ)*Complex.I) from funext phase_exp]
  fun_prop

/-- Radius at which a ray of a given angle intersects the four-sided base. -/
def pageRadius (t : ℝ) : ℝ := 2 / axisSum (phase t)

/-- Read the word on the first side, then hold the word clock at its endpoint. -/
def frontParameter (t : ℝ) : ℝ :=
  if t ≤ 1/4 then (phase t).im / axisSum (phase t) else 1

private theorem sum_cont : Continuous (fun t => axisSum (phase t)) :=
  ((Complex.continuous_re.comp phase_cont).abs).add ((Complex.continuous_im.comp phase_cont).abs)

theorem pageRadius_continuous : Continuous pageRadius :=
  continuous_const.div sum_cont fun t => (phase_sum_pos t).ne'

theorem frontParameter_continuous : Continuous frontParameter := by
  apply Continuous.if_le ((Complex.continuous_im.comp phase_cont).div sum_cont (fun t => (phase_sum_pos t).ne'))
    continuous_const continuous_id continuous_const
  rintro t (rfl : t = 1/4)
  change (phase (1/4)).im / axisSum (phase (1/4)) = 1
  rw [phase_quarter]; simp [axisSum]

theorem pageRadius_bounds (t : ℝ) : 7/5 ≤ pageRadius t ∧ pageRadius t ≤ 2 := by
  have h₁ := Complex.norm_le_abs_re_add_abs_im (phase t)
  rw [phase_norm] at h₁
  have h₂ := Complex.sq_norm_sub_sq_re (phase t)
  rw [phase_norm] at h₂
  have h₃ : (axisSum (phase t))^2 ≤ 2 := by
    unfold axisSum
    nlinarith only [h₂, sq_nonneg (|(phase t).re|-|(phase t).im|),
      sq_abs (phase t).re, sq_abs (phase t).im]
  obtain ⟨hlo,hhi⟩ : axisSum (phase t) ≤ 10/7 ∧ 1 ≤ axisSum (phase t) := ⟨by nlinarith,h₁⟩
  exact ⟨(le_div_iff₀ (phase_sum_pos t)).mpr (by linarith),
    (div_le_iff₀ (phase_sum_pos t)).mpr (by linarith)⟩

theorem pageRadius_quarter (t : ℝ) : pageRadius (1/4+t) = pageRadius t := by
  rw [pageRadius,phase_add_real,phase_quarter,pageRadius]
  simp [axisSum,Complex.mul_re,Complex.mul_im,add_comm]

theorem pageRadius_corner {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    pageRadius (cornerClock s) = cornerRadius s := by
  have h := corner_polar s
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  rw [Complex.re_ofReal_mul] at hr
  rw [Complex.im_ofReal_mul] at hi
  dsimp only at hr hi
  have rp : 0 < cornerRadius s := lt_of_lt_of_le (by norm_num : 0 < (7:ℝ)/5) (cornerRadius_bounds hs).1
  have re : 0 ≤ (phase (cornerClock s)).re := nonneg_of_mul_nonneg_right (hr ▸ by linarith [hs.2]) rp
  have im : 0 ≤ (phase (cornerClock s)).im := nonneg_of_mul_nonneg_right (hi ▸ by linarith [hs.1]) rp
  apply (div_eq_iff (phase_sum_pos _).ne').mpr
  rw [axisSum,abs_of_nonneg re,abs_of_nonneg im,mul_add,hr,hi]
  ring

theorem pageRadius_side (j : Fin 4) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    pageRadius (j.val/4+cornerClock s) = cornerRadius s := by
  have h := pageRadius_quarter
  fin_cases j <;> norm_num
  · exact pageRadius_corner hs
  · rw [h,pageRadius_corner hs]
  · rw [show (1:ℝ)/2+cornerClock s = 1/4+(1/4+cornerClock s) by ring,h,h,pageRadius_corner hs]
  · rw [show (3:ℝ)/4+cornerClock s = 1/4+(1/4+(1/4+cornerClock s)) by ring,h,h,h,pageRadius_corner hs]

theorem frontParameter_corner {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    frontParameter (cornerClock s) = s := by
  have cc : cornerClock s ≤ 1/4 := cornerClock_one ▸ cornerClock_strictMono.monotone hs.2
  rw [frontParameter,ite_eq_left cc]
  have h := congrArg Complex.im (corner_polar s)
  rw [Complex.im_ofReal_mul] at h
  have hr := pageRadius_corner hs
  apply (div_eq_iff (phase_sum_pos _).ne').mpr
  have hR := (div_eq_iff (phase_sum_pos _).ne').mp hr
  have hp := (cornerRadius_bounds hs).1
  apply mul_left_cancel₀ (show cornerRadius s ≠ 0 by linarith)
  change cornerRadius s * (phase (cornerClock s)).im = cornerRadius s * (s * axisSum (phase (cornerClock s)))
  rw [mul_left_comm,← hR]
  dsimp only at h
  linarith

theorem frontParameter_return {t : ℝ} (ht : 1/4 ≤ t) : frontParameter t = 1 := by
  rcases ht.eq_or_lt with h|h
  · rw [← h,← cornerClock_one,frontParameter_corner ⟨zero_le_one,le_rfl⟩]
  · rw [frontParameter,ite_eq_right (not_le.mpr h)]

theorem pageRadius_zero : pageRadius 0 = 2 := by simp [pageRadius,axisSum,phase_exp]
theorem pageRadius_one : pageRadius 1 = 2 := by
  unfold pageRadius
  rw [show phase 1 = phase 0 from (phase_eq_iff ..).mpr ⟨1,by norm_num⟩]
  exact pageRadius_zero

theorem frontParameter_zero : frontParameter 0 = 0 := by
  simpa only [cornerClock_zero] using frontParameter_corner (s := 0) ⟨le_rfl,zero_le_one⟩
theorem frontParameter_one : frontParameter 1 = 1 := frontParameter_return (by norm_num)

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
