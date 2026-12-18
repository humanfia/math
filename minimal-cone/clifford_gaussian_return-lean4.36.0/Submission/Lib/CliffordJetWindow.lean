import Submission.Lib.CliffordJetWindow.Chart

/-! # First-jet certificate for the Gaussian window

The square coordinates of the trial are s and x = z². The sixteen
angular rows of the short table suffice both for the window estimates
and for the independent upper bound in the physical triangle. -/

open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordTriangle.Triangle (shape)
open Submission.Lib.CliffordWindowBounds (coord coord_mem center_ang)
open Submission.Lib.CliffordWindow (center)
open Submission.Lib.CliffordJetTable (Fits)
open Submission.Lib.CliffordStripDrive (Amplitude)
open Submission.Lib.CliffordStripTrials (domain)
open Set
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordJetWindow

def Close (a : Function2) : Prop :=
  ∀ r z : ℝ, 0 < r → r ≤ 1 → |z| ≤ 1 →
    |shape a (r,z) - center (r,z)| ≤ 9/10^6 ∧
    |2*r*(1-r)*(dr (shape a) (r,z) - dr center (r,z))| ≤ 95/10^6 ∧
    |dt (shape a) (r,z) - dt center (r,z)| ≤ 95/10^6

variable {a F : Function2}

theorem scale {s x b : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hx : |x| ≤ b) : |√s*x| ≤ b := by
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sqrt_unit hs)).trans hx

theorem window (ha : Amplitude a) (hd : Differentiable ℝ F) (hf : Fits F)
    (he : Matches a F) : Close a := by
  intro r z hr hr' hz
  obtain ⟨s,hs,rfl⟩ := radius_onto hr hr'
  have h : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  obtain ⟨hv,hr₁,hz₁⟩ := fit_table hf h hz
  have e : √(w s) = √s * √(gain s) := Real.sqrt_mul h.1 _
  rw [he s hs z hz,center_poly,mul_sub,shape_r ha hd he hs hz,center_r hr z,
    shape_z ha hd he hs hz,center_z hr z,coord_radius hs,e]
  refine ⟨?_,?_,?_⟩
  · simpa only [mul_sub,mul_assoc] using scale h hv
  · have hr₂ := scale h hr₁
    rw [mul_sub] at hr₂
    simpa only [mul_assoc] using hr₂
  · simpa only [mul_sub,sub_mul,mul_assoc] using scale h hz₁

theorem shape_lipschitz (ha : Amplitude a) (hc : Close a) {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (z : ℝ) (hz : |z| ≤ 1) :
    |shape a (r,z) - shape a (r,1)| ≤ 461/1000 * (1-|z|) := by
  have h (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
      ‖deriv (fun t => shape a (r,t)) x‖ ≤ 461/1000 := by
    rw [(derivZ (shape_diff ha hr x)).deriv,Real.norm_eq_abs]
    have ht := center_ang hr hr' (abs_le.mpr hx)
    have hb := sqrt_unit (coord_mem ⟨hr.le,hr'⟩)
    have he := (hc r x hr hr' (abs_le.mpr hx)).2.2
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp he,abs_le.mp ht,hb]
  have hl := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t => shape a (r,t))
    (fun x _ => (derivZ (shape_diff ha hr x)).differentiableAt) h (convex_Icc _ _)
    (show (1:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num)
    (show |z| ∈ Icc (-1:ℝ) 1 from ⟨by linarith [abs_nonneg z],hz⟩)
  have he : shape a (r,|z|) = shape a (r,z) := by
    rcases le_total 0 z with hp|hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn]
      change √r * a (r,r*(-z)) = √r * a (r,r*z)
      rw [mul_neg,ha.2]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,he,abs_of_nonpos (sub_nonpos.mpr hz),
    neg_sub] at hl
  exact hl

theorem upper (ha : Amplitude a) (hf : Fits F) (he : Matches a F) (hc : Close a) :
    ∀ p ∈ domain, |p.2| * a p ^ 2 ≤ 989/1000 := by
  rintro ⟨r,y⟩ ⟨hy,hr⟩
  change |y| ≤ r at hy
  change r ≤ 1 at hr
  change |y| * a (r,y)^2 ≤ _
  rcases ((abs_nonneg y).trans hy).eq_or_lt with heq|hp
  · rw [abs_nonpos_iff.mp (hy.trans heq.ge)]
    norm_num
  have hz : |y/r| ≤ 1 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
    exact hy
  have hedge : |shape a (r,1)| ≤ 994/1000 := by
    obtain ⟨s,hs,rfl⟩ := radius_onto hp hr
    rw [he s hs 1 (by simp),one_pow]
    exact fit_edge hf ⟨hs.1.le,hs.2⟩
  have h := shape_lipschitz ha hc hp hr _ hz
  have hb : |shape a (r,y/r)| ≤ 994/1000 + 461/1000 * (1-|y/r|) := by
    linarith only [hedge,h,abs_sub_abs_le_abs_sub (shape a (r,y/r)) (shape a (r,1))]
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb 2) (abs_nonneg (y/r))
  rw [sq_abs] at ht
  have hb' : |y/r| * shape a (r,y/r)^2 ≤ 989/1000 := by
    have hn := sub_nonneg.mpr hz
    nlinarith only [ht,hn,pow_nonneg hn 2,pow_nonneg hn 3]
  change |y/r| * (√r * a (r,r*(y/r)))^2 ≤ 989/1000 at hb'
  rw [mul_div_cancel₀ _ hp.ne',mul_pow,Real.sq_sqrt hp.le,abs_div,abs_of_pos hp,
    ← mul_assoc,div_mul_cancel₀ _ hp.ne'] at hb'
  exact hb'

theorem estimates (ha : Amplitude a) (hd : Differentiable ℝ F) (hf : Fits F)
    (he : Matches a F) : Close a ∧ ∀ p ∈ domain, |p.2| * a p ^ 2 ≤ 989/1000 :=
  let h := window ha hd hf he
  ⟨h,upper ha hf he h⟩

end Submission.Lib.CliffordJetWindow
