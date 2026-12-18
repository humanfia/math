-- Adapted from o074 x0200 f902264, Outer.lean
import Submission.Obl.Clifford__trialWeight.Polynomial

/-! # An outer bound for the area polynomial -/
open Metric
open Submission.Lib.CliffordEllipse.Ellipse
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialWeight.Root

variable {P : Space → ℂ} {z : Space}

theorem outer_inclusion (hz : z ∈ tube (17/50)) :
    closedBall z (1/1000) ⊆ tube (7/20) := by
  intro y hy
  let v := y - z
  have h : ‖v‖ ≤ 1/1000 := by simpa [mem_closedBall,dist_eq_norm] using hy
  have h₁ := (norm_fst_le v).trans h
  have h₂ := (norm_snd_le v).trans h
  have hs : Real.sqrt (‖v.1‖^2 + ‖v.2‖^2) ≤ 2/1000 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num,?_⟩
    linarith [pow_le_pow_left₀ (norm_nonneg _) h₁ 2, pow_le_pow_left₀ (norm_nonneg _) h₂ 2]
  have h₃ := gauge_change z v
  rw [show z + v = y from add_sub_cancel ..] at h₃
  change gauge z ≤ Real.cosh (17/50) at hz
  change gauge y ≤ Real.cosh (7/20)
  rw [show (7:ℝ)/20 = 17/50+1/100 by norm_num,Real.cosh_add]
  have ha := le_mul_of_one_le_right (Real.cosh_pos (17/50)).le (Real.one_le_cosh (1/100))
  have hb := mul_le_mul (Real.self_le_sinh_iff.mpr (show (0:ℝ) ≤ 17/50 by norm_num))
    (Real.self_le_sinh_iff.mpr (show (0:ℝ) ≤ 1/100 by norm_num))
    (by norm_num) (Real.sinh_nonneg_iff.mpr (by norm_num))
  linarith

theorem Extension.first_cap (he : Extension P) (hz : z ∈ tube (17/50)) :
    ‖fderiv ℂ P z‖ ≤ 10000 := by
  refine (first_bound (show (0:ℝ) < 1/1000 by norm_num)
    (fun p _ => he.smooth.differentiable (by simp) p)
    (fun p hp => he.small p (outer_inclusion hz hp))).trans ?_
  norm_num

theorem Qpoly_cap {s y g gx gy : ℂ} (hs : ‖s‖ ≤ 2) (hy : ‖y‖ ≤ 2)
    (hg : ‖g‖ ≤ 10) (hx : ‖gx‖ ≤ 10000) (ht : ‖gy‖ ≤ 10000) :
    ‖Qpoly s y g gx gy‖ ≤ 10^22 := by
  let a := 1 + 3*s/2
  let w := 1 + 9*s/2 - 3*s^2
  let l := a + 3*(1-s)
  let b := a*(1-s)
  let h := 1 + s*g^2
  let t := g + 2*y*gy
  have hu : ‖1-s‖ ≤ 3 := by linarith [norm_sub_le (1:ℂ) s,norm_one (α := ℂ)]
  have ha : ‖a‖ ≤ 4 := by
    unfold a
    apply (norm_add_le _ _).trans
    rw [norm_div,norm_mul,norm_one,Complex.norm_ofNat,Complex.norm_ofNat]
    linarith
  have hw : ‖w‖ ≤ 22 := by
    unfold w
    apply (norm_sub_le _ _).trans
    apply (add_le_add_left (norm_add_le _ _) _).trans
    simp only [norm_div,norm_mul,norm_one,Complex.norm_ofNat,norm_pow]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hs 2]
  have hl : ‖l‖ ≤ 13 := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_ofNat]
    linarith
  have hb : ‖b‖ ≤ 12 := (norm_mul_le_of_le ha hu).trans (by norm_num)
  have hh : ‖h‖ ≤ 201 := by
    apply (norm_add_le _ _).trans
    rw [norm_one,norm_mul,norm_pow]
    exact le_trans (by gcongr : 1+‖s‖*‖g‖^2 ≤ 1+2*(10:ℝ)^2) (by norm_num)
  have hv : ‖t‖ ≤ 40010 := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_ofNat]
    exact le_trans (by gcongr : ‖g‖+2*‖y‖*‖gy‖ ≤ 10+2*2*(10000:ℝ)) (by norm_num)
  have pw {x : ℂ} {r : ℝ} (hx : ‖x‖ ≤ r) (n : ℕ) : ‖x^n‖ ≤ r^n :=
    (norm_pow _ _).le.trans (pow_le_pow_left₀ (norm_nonneg _) hx _)
  have h₁ := norm_mul_le_of_le (pw hw 2) (norm_add_le_of_le
    (norm_sub_le_of_le (norm_one (α := ℂ)).le (norm_mul_le_of_le (pw hy 2) (pw hg 4)))
    (norm_mul_le_of_le hs (pw hv 2)))
  have h₂ := norm_mul_le_of_le (norm_sub_le_of_le (norm_mul_le_of_le (pw hb 2) (pw hg 2))
    (norm_mul_le_of_le (norm_add_le_of_le hb hw) hl)) (pw hv 2)
  have h₃ := norm_mul_le_of_le (norm_mul_le_of_le
    (norm_mul_le_of_le (norm_mul_le_of_le (Complex.norm_ofNat 4).le (pw hb 2)) hh) hx)
      (norm_add_le_of_le hv (norm_mul_le_of_le hs hx))
  exact (norm_mul_le_of_le hh (norm_add_le_of_le h₁
    (norm_mul_le_of_le (pw hy 2) (norm_add_le_of_le h₂ h₃)))).trans (by norm_num)

theorem Extension.area_cap (he : Extension P) (hz : z ∈ tube (17/50)) :
    ‖areaC P z‖ ≤ 10^22 := by
  have h : ‖z‖ ≤ 2 := (space_le (by norm_num) hz).trans
    ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
  have hb (x : Space) (hx : ‖x‖ ≤ 1) : ‖fderiv ℂ P z x‖ ≤ 10000 :=
    ((fderiv ℂ P z).le_opNorm x).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hx).trans (he.first_cap hz))
  exact Qpoly_cap ((norm_fst_le _).trans h) ((norm_snd_le _).trans h)
    (he.small _ (outer_inclusion hz (mem_closedBall_self (by norm_num))))
    (hb _ (by simp [Prod.norm_def])) (hb _ (by simp [Prod.norm_def]))

end Submission.Obl.Clifford__trialWeight.Root
