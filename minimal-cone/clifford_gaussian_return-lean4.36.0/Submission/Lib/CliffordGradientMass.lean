import Submission.Lib.CliffordGradientMass.Slices

/-! # A density test for first-order peaks

No differential equation or control above the third derivative is required.
The test works until the Gaussian density is too small to sample. See
`sharp` and `density_test` for the general bounds with a variable density.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordSupport.Quadratic (Shape Pair)
open Submission.Lib.CliffordEnergy (weight weight_eq weight_cont)
open Submission.Lib.CliffordStripMass (density Peak)
open Submission.Lib.CliffordStripContact
open Submission.Lib.CliffordJacobi (dir)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordGradientMass

variable {r q u v K d : ℝ} {U : Shape}

private theorem interp (hu : 0 < u) (hv : u < v) (hK : 0 < K)
    (ha : K*Real.exp u ≤ u^3) (hb : K*Real.exp v ≤ v^3)
    (hr : r < 1) (hl : u ≤ (2*(1-r))⁻¹) (hh : (2*(1-r))⁻¹ ≤ v) :
    K ≤ weight r := by
  let t := (2*(1-r))⁻¹
  have ht : 0 < t := hu.trans_le hl
  let a := (v-t)/(v-u)
  let b := (t-u)/(v-u)
  have ha' : 0 ≤ a := div_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hv.le)
  have hb' : 0 ≤ b := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hv.le)
  have he : a+b = 1 := by
    unfold a b
    rw [← add_div]
    exact (div_eq_iff (sub_pos.mpr hv).ne').mpr (by ring)
  have hw : a*u+b*v = t := by
    unfold a b
    field_simp [(sub_pos.mpr hv).ne']
    ring
  have H (x : ℝ) (hx : 0 < x) (h : K*Real.exp x ≤ x^3) :
      Real.exp ((Real.log K + x)/3) ≤ x := by
    refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log hx)
    have hl' := Real.log_le_log (by positivity) h
    rw [Real.log_mul hK.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_pow] at hl'
    norm_num at hl'
    linarith
  have hI := convexOn_exp.2 (mem_univ ((Real.log K+u)/3)) (mem_univ ((Real.log K+v)/3))
    ha' hb' he
  simp only [smul_eq_mul] at hI
  have hid : a*((Real.log K+u)/3) + b*((Real.log K+v)/3) = (Real.log K+t)/3 := by
    linear_combination (Real.log K/3)*he + (1/3)*hw
  rw [hid] at hI
  have hc := hI.trans ((add_le_add (mul_le_mul_of_nonneg_left (H _ hu ha) ha')
    (mul_le_mul_of_nonneg_left (H _ (hu.trans hv) hb) hb')).trans_eq hw)
  have hc' := pow_le_pow_left₀ (Real.exp_pos _).le hc 3
  rw [← Real.exp_nat_mul, show ((3:ℕ):ℝ)*((Real.log K+t)/3) = Real.log K+t by
    push_cast; ring,Real.exp_add,Real.exp_log hK] at hc'
  rw [weight_eq hr]
  delta Submission.Lib.CliffordWindow.rho
  rw [Real.exp_neg,div_eq_mul_inv,← inv_pow,mul_comm]
  exact (le_div_iff₀ (Real.exp_pos t)).mpr hc' |>.trans_eq (div_eq_mul_inv _ _)

private theorem endpoint (n : ℕ) (h : K*2.719^n ≤ (n:ℝ)^3) (hk : 0 < K) :
    K * Real.exp n ≤ (n:ℝ)^3 := by
  rw [← mul_one (n:ℝ),Real.exp_nat_mul,mul_one]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le
    (show Real.exp 1 ≤ 2.719 by linarith [Real.exp_one_lt_d9]) n) hk.le).trans h

theorem weight_test {i j : ℕ} (hi : 0 < i) (hj : i < j) (hk : 0 < K)
    (h₁ : K*2.719^i ≤ (i:ℝ)^3) (h₂ : K*2.719^j ≤ (j:ℝ)^3)
    (hl : 1 - 1/(2*i:ℝ) ≤ r) (hh : r ≤ 1 - 1/(2*j:ℝ)) :
    K ≤ weight r := by
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have hj' : (0:ℝ) < j := by exact_mod_cast hi.trans hj
  have hr : r < 1 := by linarith [show (0:ℝ) < 1/(2*j:ℝ) by positivity]
  have H : 0 < 2*(1-r) := by linarith
  apply interp hi' (by exact_mod_cast hj) hk (endpoint i h₁ hk) (endpoint j h₂ hk) hr
  · rw [le_inv_comm₀ hi' H]
    field_simp at hl ⊢
    linarith
  · rw [inv_le_comm₀ H hj']
    field_simp at hh ⊢
    linarith

theorem region_test {a b m : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    (hw : ∀ x ∈ Icc a b, K ≤ weight x) (hk : 0 < K)
    (hm : 0 < m) (hc : 0.0115*b < K*m^2)
    (hu : Amplitude U) (hs : Slow U) (hN : mass U ≤ d^2/10^30) (hd : 0 < d)
    (hr : r ∈ Icc (a+0.0002) (b-0.0002)) (hq : 0.0002 + m*d ≤ |q|)
    (he : |q|+0.0004 ≤ r) : ¬Peak U 1 (r,q) := by
  have hb' : 0 < b := by linarith [hr.1,hr.2]
  have H : 0 < m*d := mul_pos hm hd
  apply density_test (B := K*(m*d)^2/b) _ hu hs hN
  · rw [lt_div_iff₀ hb']
    linarith only [mul_lt_mul_of_pos_right hc (sq_pos_of_pos hd)]
  refine ⟨by norm_num,by linarith,by linarith,by linarith [hr.2],by positivity,?_⟩
  intro x hx y hy
  have h : x ∈ Icc a b := ⟨by linarith [hr.1,hx.1],by linarith [hr.2,hx.2]⟩
  calc
    _ ≤ K*(m*d)^2/b*b := mul_le_mul_of_nonneg_left h.2 (by positivity)
    _ = K*(m*d)^2 := div_mul_cancel₀ _ hb'.ne'
    _ ≤ _ := mul_le_mul (hw x h) (pow_le_pow_left₀ H.le (by linarith [hy.1]) 2)
      (sq_nonneg _) (hk.le.trans (hw x h))

/-- The required distance from the axis depends on the velocity d and
the distance from the outer rim. -/
def Range (r q d : ℝ) : Prop :=
  (r ∈ Icc 0.7502 0.8998 ∧ 0.0002 + 0.112*d ≤ |q|) ∨
  (r ∈ Icc 0.7502 0.9164 ∧ 0.0002 + 0.142*d ≤ |q|) ∨
  (r ∈ Icc 0.5002 0.9283 ∧ 0.0002 + 0.187*d ≤ |q|) ∨
  (r ∈ Icc 0.5002 0.9442 ∧ 0.0002 + 0.353*d ≤ |q|)

theorem no_first (hu : Amplitude U) (hs : Slow U) (hN : mass U ≤ d^2/10^30) (hd : 0 < d)
    (hr : Range r q d) (he : |q|+0.0004 ≤ r) : ¬Peak U 1 (r,q) := by
  rcases hr with ⟨hr,hq⟩|⟨hr,hq⟩|⟨hr,hq⟩|⟨hr,hq⟩
  · apply region_test (a := 1-1/(2*2)) (b := 1-1/(2*5)) (K := 0.84)
      (by norm_num) (by norm_num) _ (by norm_num) _ _ hu hs hN hd _ hq he
    · intro x hx
      exact weight_test (i := 2) (j := 5) (by decide) (by decide) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num at hx ⊢; exact hx.1) (by norm_num at hx ⊢; exact hx.2)
    · norm_num
    · norm_num
    · constructor <;> linarith [hr.1,hr.2]
  · apply region_test (a := 1-1/(2*2)) (b := 1-1/(2*6)) (K := 0.53)
      (by norm_num) (by norm_num) _ (by norm_num) _ _ hu hs hN hd _ hq he
    · intro x hx
      exact weight_test (i := 2) (j := 6) (by decide) (by decide) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num at hx ⊢; exact hx.1) (by norm_num at hx ⊢; exact hx.2)
    · norm_num
    · norm_num
    · constructor <;> linarith [hr.1,hr.2]
  · apply region_test (a := 1-1/(2*1)) (b := 1-1/(2*7)) (K := 0.31)
      (by norm_num) (by norm_num) _ (by norm_num) _ _ hu hs hN hd _ hq he
    · intro x hx
      exact weight_test (i := 1) (j := 7) (by decide) (by decide) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num at hx ⊢; exact hx.1) (by norm_num at hx ⊢; exact hx.2)
    · norm_num
    · norm_num
    · constructor <;> linarith [hr.1,hr.2]
  · apply region_test (a := 1-1/(2*1)) (b := 1-1/(2*9)) (K := 0.089)
      (by norm_num) (by norm_num) _ (by norm_num) _ _ hu hs hN hd _ hq he
    · intro x hx
      exact weight_test (i := 1) (j := 9) (by decide) (by decide) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num at hx ⊢; exact hx.1) (by norm_num at hx ⊢; exact hx.2)
    · norm_num
    · norm_num
    · constructor <;> linarith [hr.1,hr.2]
end Submission.Lib.CliffordGradientMass
