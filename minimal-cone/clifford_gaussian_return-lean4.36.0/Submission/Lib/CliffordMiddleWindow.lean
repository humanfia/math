import Submission.Lib.CliffordMiddleWindow.Modes
import Submission.Lib.CliffordStripContact

/-! # Physical first derivatives from the strip window

At fixed slope z, the radial derivative controls the combination
r(Aᵣ+zA_q). The two extremal directions then cost (±1−z)rA_q.
Keeping the sign of the angular derivative reduces that cost.
-/

open Set
open Submission.Lib.CliffordJetWindow
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordStripDrive (Amplitude)
open Submission.Lib.CliffordTriangle.Triangle (shape)
open Submission.Lib.CliffordWindow (center Window)
open Submission.Lib.CliffordWindowBounds (coord coord_mem)
open Submission.Lib.CliffordStripContact (norm_diag)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordMiddleWindow

variable {A : Function2} {r z : ℝ}

theorem ray (ha : Amplitude A) (hr : 0 < r) (z : ℝ) :
    2*r*dr (shape A) (r,z) = √r * (A (r,r*z) + 2*r*fderiv ℝ A (r,r*z) (1,z)) ∧
    dt (shape A) (r,z) = √r * (r * dt A (r,r*z)) := by
  have h₁ := (ha.1.differentiable (by simp) (r,r*z)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).prodMk ((hasDerivAt_id' r).mul_const z))
  have h₂ := (derivZ (ha.1.differentiable (by simp) (r,r*z))).comp z
    ((hasDerivAt_id' z).const_mul r)
  have h₃ := shape_diff ha hr z
  constructor
  · rw [(derivR h₃).unique (((hasDerivAt_id' r).sqrt hr.ne').fun_mul h₁)]
    simp only [one_mul]
    have hp := Real.sqrt_pos.mpr hr
    field_simp
    rw [Real.sq_sqrt hr.le]
  · rw [(derivZ h₃).unique (h₂.const_mul (√r)),mul_one,mul_comm _ r]

theorem center_ray (hr : 0 < r) (z : ℝ) :
    center (r,z) = √r * (h (coord r) * poly reference (coord r) (z^2)) ∧
    2*r*(1-r) * dr center (r,z) =
      (1-r) * √r * (h (coord r)*poly reference (coord r) (z^2) + 2*G (coord r) (z^2)) ∧
    dt center (r,z) = √r * (Z (coord r) (z^2)*z) := by
  have he : √(coord r) = √r * h (coord r) := by
    rw [h, ← Real.sqrt_mul hr.le]
    congr 1
    delta coord
    field_simp
    ring
  have h₁ : 1-coord r = (1-r)*(1-coord r*(7/8)) := by
    delta coord
    field_simp
    ring
  rw [center_poly, center_r hr, center_z hr, he, h₁]
  delta G Z
  refine ⟨?_,?_,?_⟩ <;> ring

theorem close (ha : Amplitude A) (hw : Window A) (hl : 1/57 ≤ r) (hr : r ≤ 24/25)
    (hz : |z| ≤ 1) :
    |A (r,r*z) - h (coord r)*poly reference (coord r) (z^2)| ≤ 0.00008 ∧
    |r*fderiv ℝ A (r,r*z) (1,z) - G (coord r) (z^2)| ≤ 0.011 ∧
    |r*dt A (r,r*z) - Z (coord r) (z^2)*z| ≤ 0.0008 := by
  have hp : 0 < r := by linarith
  have hs : 1/8 ≤ √r := by rw [Real.le_sqrt (by norm_num) hp.le]; linarith
  have hm : 1/200 ≤ (1-r)*√r := by
    nlinarith only [mul_le_mul (show 1/25 ≤ 1-r by linarith) hs (by norm_num) (by linarith)]
  obtain ⟨a,b,c⟩ := hw r z hp (by linarith) hz
  obtain ⟨ha',hb',hc'⟩ := center_ray hp z
  obtain ⟨h₁,h₂⟩ := ray ha hp z
  rw [ha',show shape A (r,z) = √r*A (r,r*z) from rfl,← mul_sub,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)] at a
  rw [hc',h₂,← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at c
  rw [mul_sub,hb',mul_right_comm _ (1-r),h₁] at b
  have hv : |A (r,r*z) - h (coord r)*poly reference (coord r) (z^2)| ≤ 0.00008 :=
    by linarith only [a,mul_le_mul_of_nonneg_right hs (abs_nonneg
      (A (r,r*z) - h (coord r)*poly reference (coord r) (z^2)))]
  refine ⟨hv,?_,?_⟩
  · rw [mul_comm _ (1-r),← mul_assoc,← mul_sub,abs_mul,abs_of_pos (by linarith)] at b
    have he := (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans b
    have he' := le_of_mul_le_mul_left (he.trans (by norm_num :
      (1:ℝ)/10000 ≤ 1/200*0.02)) (by norm_num : (0:ℝ) < 1/200)
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hv,abs_le.mp he']
  · linarith only [c,mul_le_mul_of_nonneg_right hs
      (abs_nonneg (r*dt A (r,r*z) - Z (coord r) (z^2)*z))]

theorem diagonal {a b c e : ℝ} (hz : |z| ≤ 1) (he : e = 1 ∨ e = -1)
    (ha : |a + 1| ≤ 0.511) (hb : |b - c*z| ≤ 0.0008) (hc : |c + 1/4| ≤ 0.3) :
    |a + (e-z)*b| ≤ 1.66 := by
  have he' : |e| ≤ 1 := by rcases he with rfl|rfl <;> norm_num
  have hd : |e-z| ≤ 2 := by linarith [abs_sub e z]
  have ht : |(e-z)*(b-c*z)| ≤ 0.0016 := by
    rw [abs_mul]
    exact (mul_le_mul hd hb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hr : -2 ≤ (e-z)*z := by
    apply (abs_le.mp (show |(e-z)*z| ≤ 2 from ?_)).1
    rw [abs_mul]
    exact (mul_le_mul hd hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hu : (e-z)*z ≤ 1/4 := by
    rcases he with rfl | rfl <;> nlinarith [sq_nonneg (z-1/2),sq_nonneg (z+1/2)]
  obtain ⟨hl,hg⟩ := abs_le.mp hc
  have hm : -0.14 ≤ (e-z)*z*c ∧ (e-z)*z*c ≤ 1.1 := by
    rcases le_total ((e-z)*z) 0 with h|h
    · have h₁ := mul_le_mul_of_nonpos_left hg h
      have h₂ := mul_le_mul_of_nonpos_left hl h
      constructor <;> linarith only [h₁,h₂,hr,h]
    · have h₁ := mul_le_mul_of_nonneg_left hg h
      have h₂ := mul_le_mul_of_nonneg_left hl h
      constructor <;> linarith only [h₁,h₂,hu,h]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ht,abs_le.mp ha,hm]

/-- Uniform bounds, including both sloping sides. -/
theorem first (ha : Amplitude A) (hw : Window A) {p : ℝ × ℝ}
    (hl : 1/57 ≤ p.1) (hr : p.1 ≤ 24/25) (hq : |p.2| ≤ p.1) :
    |A p| ≤ 6 ∧ ‖iteratedFDeriv ℝ 1 A p‖ ≤ 1.66/p.1 := by
  obtain ⟨r,q⟩ := p
  change 1/57 ≤ r at hl
  change r ≤ 24/25 at hr
  change |q| ≤ r at hq
  have hp : 0 < r := by linarith
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℝ, |z| ≤ 1 ∧ q = r*z := by
    exact ⟨q/r,by rw [abs_div,abs_of_pos hp]; exact (div_le_one hp).mpr hq,
      (mul_div_cancel₀ _ hp.ne').symm⟩
  have hs : coord r ∈ Icc (1/8:ℝ) 1 := by
    refine ⟨?_,(coord_mem ⟨hp.le,by linarith⟩).2⟩
    rw [coord,le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨hv,hg,hw'⟩ := bounds hs (square hz)
  obtain ⟨hv',hg',hw''⟩ := close ha hw hl hr hz
  have H : |r*fderiv ℝ A (r,r*z) (1,z) + 1| ≤ 0.511 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hg,abs_le.mp hg']
  constructor
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp hv,abs_le.mp hv']
  have test (e : ℝ) (he : e = 1 ∨ e = -1) :
      ‖fderiv ℝ A (r,r*z) (1,e)‖ ≤ 1.66 / r := by
    have hd := diagonal hz he H hw'' (hw'.trans (by norm_num))
    rw [le_div_iff₀ hp,Real.norm_eq_abs,mul_comm,← show ∀ w : ℝ, |r*w| = r*|w| by intro w; rw [abs_mul,abs_of_pos hp]]
    have eq : ((1,e):ℝ × ℝ) = (1,z) + (e-z) • ((0,1) : ℝ × ℝ) := by
      ext <;> simp
    rw [eq,map_add,map_smul,smul_eq_mul,mul_add,mul_left_comm r (e-z)]
    exact hd
  rw [norm_iteratedFDeriv_one,norm_diag]
  exact max_le (test _ (.inl rfl)) (test _ (.inr rfl))

end Submission.Lib.CliffordMiddleWindow
