import Submission.Lib.CliffordTipGradient.Physical

/-!
# First derivatives on the closed triangle near the tip

The scaled first-jet window suffices down to r = 0.0001. Below
that point, extrapolate horizontally from two interior radii.
-/

open Set
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordTriangle.Triangle (shape)
open Submission.Lib.CliffordWindow (Window)
open Submission.Lib.CliffordWindowBounds (coord coord_mem)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordJetWindow
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordTipGradient

open Submission.Lib.CliffordSideJets (diag norm_diag diag_norm dir_le smooth_dir)
open Submission.Lib.CliffordJacobi (dir)

variable {r q z : ℝ} {A : Function2}

theorem angular_small (hr : 0.0001 ≤ r) (z : ℝ) :
    B r z ≤ 89*|z| := by
  have hp : 0 < r := by linarith
  refine (min_le_right ..).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have h₁ : 0.000006/r ≤ 0.06 := (div_le_iff₀ hp).mpr (by linarith)
  have h₂ : 31.04/(1+7*r) ≤ 31.04 := div_le_self (by norm_num) (by linarith)
  linarith

theorem near_estimate (ha : Amplitude A) (hw : Window A)
    (hr : 0.0001 ≤ r) (hu : r ≤ 0.001) (hz : |z| ≤ 1) :
    ‖fderiv ℝ A (r,r*z)‖ ≤ 169 + (1+|z|)*(89*|z|) +
      (0.000156+0.0001*|z|)/(r*√r) := by
  have hp : 0 < r := by linarith
  refine (gradient_estimate ha hw hp (by linarith) hz).trans
    (add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left (angular_small hr _) (by positivity)))
      (div_le_div_of_nonneg_right ?_ (by positivity)))
  · have hd : 1 ≤ 1+7*r := by linarith
    delta R
    linarith only [div_le_self (by norm_num : (0:ℝ) ≤ 144) (one_le_pow₀ hd (n := 2)),
      div_le_self (by norm_num : (0:ℝ) ≤ 25) hd]
  · have h : 0.00005/(1-r) ≤ 0.000051 :=
      (div_le_iff₀ (by linarith : 0 < 1-r)).mpr (by linarith)
    linarith

theorem away_estimate (ha : Amplitude A) (hw : Window A)
    (hr : 0.001 ≤ r) (hu : r ≤ 0.3) (hz : |z| ≤ 1) :
    ‖fderiv ℝ A (r,r*z)‖ * (1+32*r) ≤ 580 := by
  have hp : 0 < r := by linarith
  have hR : R r * (1+32*r) ≤ 304 := by
    have h₁ : 144/(1+7*r)^2 * (1+32*r) ≤ 216 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (r-0.075)]
    have h₂ : 25/(1+7*r) * (1+32*r) ≤ 87.5 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith
    delta R
    linarith
  have hB : B r z * (1+32*r) ≤ 131 := by
    have h₁ : B r z ≤ 89 := (angular_small (by linarith) z).trans (by linarith)
    have h₂ : B r z * r ≤ 1.302 := (le_div_iff₀ hp).mp (min_le_left ..)
    linarith
  have hE : (0.00005/(1-r)+0.000105+0.0001*|z|)/(r*√r)*(1+32*r) ≤ 10 := by
    have h₁ : 0.00005/(1-r) ≤ 0.000072 :=
      (div_le_iff₀ (by linarith : 0 < 1-r)).mpr (by linarith)
    have h₂ : 0.03 ≤ √r := by nlinarith [Real.sqrt_nonneg r,Real.sq_sqrt hp.le]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right
      (by linarith : 0.00005/(1-r)+0.000105+0.0001*|z| ≤ 0.000277)
      (by positivity : 0 ≤ 1+32*r),mul_le_mul_of_nonneg_left h₂ hp.le,hr]
  have h := mul_le_mul_of_nonneg_right (gradient_estimate ha hw hp hu hz)
    (by positivity : 0 ≤ 1+32*r)
  linarith only [h,hR,hE,hz,mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 1+|z|)]

theorem positive (ha : Amplitude A) (hw : Window A)
    (hr : 0.0001 ≤ r) (hu : r ≤ 0.3) (hq : |q| ≤ r) :
    ‖fderiv ℝ A (r,q)‖ * (1+32*r) ≤ 625 := by
  have hp : 0 < r := by linarith
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℝ, |z| ≤ 1 ∧ q = r*z := by
    refine ⟨q/r,?_,(mul_div_cancel₀ _ hp.ne').symm⟩
    rwa [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  rcases le_total 0.001 r with h|h
  · exact (away_estimate ha hw h hu hz).trans (by norm_num)
  have h₁ := near_estimate ha hw hr h hz
  have h₂ : 0.01 ≤ √r := by nlinarith [Real.sqrt_nonneg r,Real.sq_sqrt hp.le]
  calc
    _ ≤ ((169:ℝ) + (1+1)*(89*1) + (0.000156+0.0001*1)/(0.0001*0.01)) * (1+32*0.001) := by
      refine (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 1+32*r)).trans ?_
      gcongr
    _ ≤ _ := by norm_num

theorem samples (ha : Amplitude A) (hw : Window A) (hr : r ≤ 0.0001) (hq : |q| ≤ r) :
    ‖fderiv ℝ A (r+0.00025,q)‖ ≤ 255 ∧ ‖fderiv ℝ A (r+0.00075,q)‖ ≤ 190 := by
  have hp := (abs_nonneg q).trans hq
  have key (t c : ℝ) (ht : 0.0001 ≤ t) (hu : t ≤ 0.001)
      (hc : |q| ≤ c*t) (hc' : c ≤ 1) :
      ‖fderiv ℝ A (t,q)‖ ≤
        169+(1+c)*(89*c)+(0.000156+0.0001*c)/(t*√t) := by
    have ht' : 0 < t := by linarith
    have hz : |q/t| ≤ c := by rwa [abs_div,abs_of_pos ht',div_le_iff₀ ht']
    have he := near_estimate ha hw ht hu (hz.trans hc')
    rw [mul_div_cancel₀ _ ht'.ne'] at he
    refine he.trans ?_
    have hc₀ := (abs_nonneg _).trans hz
    gcongr
  constructor
  · have h : 0.015 ≤ √(r+0.00025) := by
      nlinarith [Real.sq_sqrt (show 0 ≤ r+0.00025 by linarith), Real.sqrt_nonneg (r+0.00025)]
    refine (key (r+0.00025) 0.3 (by linarith) (by linarith) (by linarith) (by norm_num)).trans ?_
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ r+0.00025)]
  · have h : 0.027 ≤ √(r+0.00075) := by
      nlinarith [Real.sq_sqrt (show 0 ≤ r+0.00075 by linarith), Real.sqrt_nonneg (r+0.00075)]
    refine (key (r+0.00075) 0.12 (by linarith) (by linarith) (by linarith) (by norm_num)).trans ?_
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ r+0.00075)]

theorem extrapolate {g g' g'' : ℝ → ℝ}
    (dg : ∀ x, HasDerivAt g (g' x) x) (dg' : ∀ x, HasDerivAt g' (g'' x) x)
    (hb : ∀ x ∈ Ioo (0:ℝ) 0.00075, |g'' x| ≤ 10^9)
    (h₁ : |g 0.00025| ≤ 255) (h₂ : |g 0.00075| ≤ 190) :
    |g 0| ≤ 572 := by
  have one (e : ℝ) (he : |e| = 1) : e*g 0 ≤ 572 := by
    let G (x : ℝ) := (-e)*g x + 500000000*x^2
    let D (x : ℝ) := (-e)*g' x + 1000000000*x
    have H (x : ℝ) : HasDerivAt G (D x) x := by
      convert ((dg x).const_mul (-e)).fun_add (((hasDerivAt_id' x).pow 2).const_mul 500000000)
        using 1
      simp [D]
      ring
    have J (x : ℝ) : HasDerivAt D ((-e)*g'' x + 1000000000) x := by
      simpa [D] using ((dg' x).const_mul (-e)).fun_add
        ((hasDerivAt_id' x).const_mul 1000000000)
    have hC : ConvexOn ℝ (Icc 0 0.00075) G := by
      refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
        (fun x _ => (H x).continuousAt.continuousWithinAt)
        (fun x _ => (H x).hasDerivWithinAt) (fun x _ => (J x).hasDerivWithinAt) ?_
      rw [interior_Icc]
      intro x hx
      have hh := abs_le.mp (show |e*g'' x| ≤ 10^9 by rw [abs_mul,he,one_mul]; exact hb x hx)
      linarith
    have h := hC.2 (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
      (show (0:ℝ) ≤ 2/3 by norm_num) (show (0:ℝ) ≤ 1/3 by norm_num) (by norm_num)
    simp only [G,smul_eq_mul,show (2:ℝ)/3*0+1/3*0.00075 = 0.00025 by norm_num] at h
    have h₃ : |e*g 0.00025| ≤ 255 := by rw [abs_mul,he,one_mul]; exact h₁
    have h₄ : |e*g 0.00075| ≤ 190 := by rw [abs_mul,he,one_mul]; exact h₂
    linarith only [h,abs_le.mp h₃,abs_le.mp h₄]
  exact abs_le.mpr ⟨by linarith [one (-1) (by simp)], by linarith [one 1 (by simp)]⟩

theorem vertex (ha : Amplitude A) (hw : Window A) (hb : Bound A (10^9))
    (hr : r ≤ 0.0001) (hq : |q| ≤ r) : ‖fderiv ℝ A (r,q)‖ ≤ 572 := by
  obtain ⟨h₁,h₂⟩ := samples ha hw hr hq
  have one (s : ℝ) (hs : s = 1 ∨ s = -1) : ‖fderiv ℝ A (r,q) (diag s)‖ ≤ 572 := by
    let F := dir (diag s) A
    have hF := smooth_dir ha.1 (diag s)
    have H (f : Function2) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
        HasDerivAt (fun t => f (r+t,q)) (dr f (r+x,q)) x := by
      simpa only [mul_one,Function.comp_def] using! (derivR (hf.differentiable (by simp) (r+x,q))).comp x
        ((hasDerivAt_id' x).const_add r)
    have hf : ContDiff ℝ ∞ (dr F) := smooth_dir hF (1,0)
    have hb' (x) (hx : x ∈ Ioo (0:ℝ) 0.00075) : |dr (dr F) (r+x,q)| ≤ 10^9 := by
      have hd : (r+x,q) ∈ domain := ⟨by dsimp; linarith [hx.1], by dsimp; linarith [hx.2]⟩
      have H₂ := norm_iteratedFDeriv_clm_apply_const (c := ((1,0) : ℝ × ℝ))
        (n := 1) (N := ∞) ((hF.fderiv_right (by simp)).contDiffAt (x := (r+x,q))) (by simp)
      rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at H₂
      have H₃ := (fderiv ℝ (dr F) (r+x,q)).le_opNorm ((1,0) : ℝ × ℝ)
      simp only [Prod.norm_def,norm_one,norm_zero,max_eq_left zero_le_one,
        one_mul,mul_one] at H₂ H₃
      rw [← Real.norm_eq_abs]
      exact H₃.trans (H₂.trans ((dir_le ha.1 hs 2 _).trans (hb 3 le_rfl _ hd)))
    have hd (t : ℝ) : |F (r+t,q)| ≤ ‖fderiv ℝ A (r+t,q)‖ := by
      simpa only [F,dir,diag_norm hs,mul_one,Real.norm_eq_abs] using
        (fderiv ℝ A (r+t,q)).le_opNorm (diag s)
    simpa only [F,dir,add_zero,Real.norm_eq_abs] using
      extrapolate (H F hF) (H (dr F) hf) hb' ((hd _).trans h₁) ((hd _).trans h₂)
  exact (norm_diag (Or.inl rfl : (1:ℝ) = 1 ∨ (1:ℝ) = -1) _).trans
    (max_le (one 1 (Or.inl rfl)) (one (-1) (Or.inr rfl)))

/-- In particular the first derivative cannot witness failure of the tip bound. -/
theorem gradient (ha : Amplitude A) (hw : Window A) (hb : Bound A (10^9))
    {p : ℝ × ℝ} (hp : p ∈ domain) (hr : p.1 ≤ 0.3) :
    ‖iteratedFDeriv ℝ 1 A p‖ ≤ 625/(1+32*p.1) := by
  rcases p with ⟨r,q⟩
  have hq : |q| ≤ r := hp.1
  have hn := (abs_nonneg q).trans hq
  rw [norm_iteratedFDeriv_one, le_div_iff₀ (by dsimp; positivity)]
  rcases le_total 0.0001 r with h|h
  · exact positive ha hw h hr hq
  · change ‖fderiv ℝ A (r,q)‖ * (1+32*r) ≤ 625
    exact (mul_le_mul (vertex ha hw hb h hq)
      (show 1+32*r ≤ 1+32*0.0001 by linarith) (by positivity) (by norm_num)).trans (by norm_num)

end Submission.Lib.CliffordTipGradient
