import Submission.Obl.Clifford__trialComplexBound.Physical
import Submission.Lib.CliffordJetWindow.Chart

/-! ## Uniform control of the coordinate change up to the last radius -/
open Set Filter
open Submission.Lib.CliffordTrialChart (K w)
open Submission.Lib
open Submission.Obl.Clifford__trialComplexBound.RadialChart (radius radius_deriv)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Rim

def q (s : ℝ) := 1+3*s/2
def den (s : ℝ) := 5*s*(q s)^2+32*(1-s)

variable {s r : ℝ}

theorem den_eq (s : ℝ) : den s = 32*(1-s+5/32*s*(1+3/2*s)^2) := by
  unfold den q
  ring

theorem k_eq (hq : 0 < q s) : K s = den s / (5*(q s)^2) := by
  change s + 32*(1-s)/(5*(q s)^2) = _
  unfold den
  field_simp

theorem covers {ρ : ℝ} (hρ : 0 < ρ) (hr : r ∈ Ioc ρ 1) :
    ∃ s ∈ Icc ρ 1, radius s = r := by
  obtain ⟨s,hs,rfl⟩ := CliffordJetWindow.radius_onto (by linarith [hr.1] : 0 < r) hr.2
  have hq : 0 < q s := by unfold q; linarith [hs.1]
  have hk : 1 ≤ K s := by
    rw [k_eq hq,le_div_iff₀ (by positivity),den]
    have ht : q s ≤ 2.5 := by unfold q; linarith [hs.2]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (show 0 ≤ 32 - 5*(q s)^2 by nlinarith)]
  have he : radius s = CliffordJetWindow.radius s := by
    rw [radius,k_eq hq,div_div_eq_mul_div,den_eq,CliffordJetWindow.radius]
    unfold q
    rw [show 1+3*s/2 = 1+3/2*s by ring,← div_div]
    ring
  refine ⟨s,⟨?_,hs.2⟩,he⟩
  have hm : radius s ≤ s := div_le_self hs.1.le hk
  rw [he] at hm
  linarith [hr.1]

theorem formula (hq : 0 < q s) (hd : 0 < den s) :
    deriv radius s = 160*w s*q s/(den s)^2 := by
  have hk : 0 < K s := by rw [k_eq hq]; positivity
  rw [radius_deriv hq hk,k_eq hq]
  change 32*w s / (5*(q s)^3*(den s/(5*(q s)^2))^2) = _
  field_simp
  ring

theorem formula2 (hq : 0 < q s) (hd : 0 < den s) :
    deriv (deriv radius) s = 160*((9/2-6*s)*q s + 3/2*w s)/(den s)^2 -
      2 * deriv radius s * (5*(q s)^2 + 15*s*q s - 32)/den s := by
  have h := hasDerivAt_id' s
  have h1 : HasDerivAt q (3/2) s := by
    convert! (((h.const_mul 3).div_const 2).const_add 1) using 1
    ring
  have h2 : HasDerivAt w (9/2-6*s) s := by
    convert! ((((h.const_mul 9).div_const 2).const_add 1).fun_sub
      ((h.fun_pow 2).const_mul 3)) using 1
    norm_num
    ring
  have h3 : HasDerivAt den (5*(q s)^2 + 15*s*q s - 32) s := by
    convert! (((h.const_mul 5).fun_mul (h1.fun_pow 2)).fun_add
      ((h.const_sub 1).const_mul 32)) using 1
    norm_num
    ring
  have hh : deriv radius =ᶠ[𝓝 s] (fun t => 160*w t*q t/(den t)^2) := by
    filter_upwards [h1.continuousAt (Ioi_mem_nhds hq),h3.continuousAt (Ioi_mem_nhds hd)]
      with t ht hu using formula ht hu
  rw [hh.deriv_eq,formula hq hd,(((h2.const_mul 160).fun_mul h1).fun_div (h3.fun_pow 2)
    (pow_ne_zero _ hd.ne')).deriv]
  norm_num
  field_simp

theorem sizes (hs : s ∈ Icc (0.93:ℝ) 1) :
    q s ∈ Icc (2.39:ℝ) 2.5 ∧ w s ∈ Icc (2.5:ℝ) 3 ∧ den s ∈ Icc (25:ℝ) 31.5 := by
  obtain ⟨hl,hu⟩ := hs
  have h0 : 0 ≤ s := by linarith
  have h1 : 2.39 ≤ q s := by unfold q; linarith
  have h2 : q s ≤ 2.5 := by unfold q; linarith
  have h3 : 0 ≤ q s := by linarith
  refine ⟨⟨h1,h2⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · unfold w
    nlinarith
  · unfold w
    nlinarith
  · have hb : 5*0.93*2.39^2 ≤ 5*s*(q s)^2 := by gcongr
    unfold den
    linarith
  · have hb : 5*s*(q s)^2 ≤ 5*s*2.5^2 := by gcongr
    unfold den
    linarith

theorem coefficients (hs : s ∈ Icc (0.93:ℝ) 1) :
    0.95 ≤ deriv radius s ∧ |deriv (deriv radius) s| ≤ 60 := by
  obtain ⟨⟨hq1,hq2⟩,⟨hw1,hw2⟩,⟨hd1,hd2⟩⟩ := sizes hs
  have hq : 0 < q s := by linarith
  have hw : 0 < w s := by linarith
  have hd : 0 < den s := by linarith
  have hr : 0.95 ≤ deriv radius s := by
    rw [formula hq hd]
    calc
      _ ≤ (160:ℝ)*2.5*2.39/31.5^2 := by norm_num
      _ ≤ _ := by gcongr
  have hr' : deriv radius s ≤ 2 := by
    rw [formula hq hd]
    calc
      _ ≤ (160:ℝ)*3*2.5/25^2 := by gcongr
      _ ≤ _ := by norm_num
  refine ⟨hr,?_⟩
  have hs0 : 0 ≤ s := by linarith [hs.1]
  have ha : |9/2-6*s| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hs.1,hs.2]
  have hb : |5*(q s)^2+15*s*q s-32| ≤ 50 := by
    have h : 15*s*q s ≤ 15*1*2.5 := by have := hs.2; gcongr
    rw [abs_le]
    constructor
    · linarith only [sq_nonneg (q s),show 0 ≤ 15*s*q s by positivity]
    · nlinarith
  have hc : |(9/2-6*s)*q s + 3/2*w s| ≤ 10 := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos hq,abs_of_pos (show 0 < 3/2*w s by positivity)]
    calc
      _ ≤ 2*2.5+3/2*(3:ℝ) := by gcongr
      _ ≤ _ := by norm_num
  rw [formula2 hq hd]
  apply (abs_sub ..).trans
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<160),
    abs_of_pos (sq_pos_of_pos hd),abs_div,abs_mul,abs_of_pos
      (show 0 < 2*deriv radius s by linarith),abs_of_pos hd]
  have hr0 : 0 < deriv radius s := by linarith
  calc
    _ ≤ 160*10/25^2 + 2*2*(50:ℝ)/25 := by gcongr
    _ ≤ _ := by norm_num

end Submission.Obl.Clifford__gaussianFirstBarrier.Rim
