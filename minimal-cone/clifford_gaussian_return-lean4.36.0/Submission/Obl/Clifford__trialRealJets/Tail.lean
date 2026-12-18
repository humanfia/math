import Submission.Obl.Clifford__trialGrowth
import Submission.Lib.CliffordBernsteinFit

/-! # Bounds for the error of the degree 116 projection

Compare successive approximations on the complex tube, skipping levels
where a larger degree is affordable. A bound of 32 suffices for interpolation.
-/
open Set Metric
open scoped ContDiff
open Submission.Lib.CliffordEllipse.Ellipse (Plane Space emb restrict jet_restrict OnTriangle
  interpolate cauchy tube cosh_lower)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordBernsteinFit (gauge_cap)
open Submission.Obl.Clifford__trialGrowth
open Submission.Obl.Clifford__trialGrowth.Repair (Continues Deg pull build_degree)
open Submission.Obl.Clifford__trialGrowth.Repair.High
set_option autoImplicit false
set_option exponentiation.threshold 1024
noncomputable section
namespace Submission.Obl.Clifford__trialRealJets.Full

def approx (p : Plane) : ℝ := trial Level116.data (p.1,p.2^2)

theorem deg_project : Deg 116 (trial Level116.data) :=
  (build_degree Level116.tested.2.1).div _

theorem project_smooth : ContDiff ℝ ∞ approx :=
  deg_project.smooth.comp (contDiff_fst.prodMk (contDiff_snd.pow 2))

theorem project_growth : ∃ P, ContDiff ℂ ∞ P ∧ Continues P (trial Level116.data) ∧
    ∀ p ∈ tube (7/20), ‖P p‖ ≤ 32 := by
  have h0 := start (L := Rounded.input) Level0.tested
  have a := nextLevel (N := 17) h0 Level7.estimate (by decide) (by norm_num) (by norm_num)
  have b := nextLevel (N := 19) a Level13.estimate (by decide) (by norm_num) (by norm_num)
  have c := nextLevel (N := 25) b Level28.estimate (by decide) (by norm_num) (by norm_num)
  have d := nextLevel (N := 28) c Level48.estimate (by decide) (by norm_num) (by norm_num)
  have e := nextLevel (N := 29) d Level64.estimate (by decide) (by norm_num) (by norm_num)
  have f := nextLevel (N := 30) e Level88.estimate (by decide) (by norm_num) (by norm_num)
  have hs := step (N := 32) f deg_project (testNear Level116.tested (by decide))
    (by decide) (by norm_num) (by norm_num)
  obtain ⟨P,hP,hc,hb⟩ := hs
  exact ⟨P,hP.smooth,hc,hb⟩

open Submission.Lib.CliffordFixed (F)

theorem little {s x : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    |F (s,x) - pull (trial Level116.data) (s,x)| ≤ 3/10^24 := by
  have h₁ := change_bound 0 0 s x hs hx
  rw [Nat.add_zero,pow_zero,one_mul,corrected_eq] at h₁
  have h₂ := testNear Level116.tested (by decide) s hs x hx
  apply (abs_sub_le _ (base (s,x)) _).trans
  rw [abs_sub_comm (base (s,x))]
  exact (add_le_add h₁ h₂).trans (by norm_num)

theorem inner {P Q : Space → ℂ}
    (he : ∀ s y : ℝ, P (s,y) = (Submission.Lib.CliffordFixed.G (s,y):ℂ))
    (hc : Continues Q (trial Level116.data)) :
    OnTriangle (P-Q) (3/10^24) := by
  intro s y hy hs
  have hs₀ := (abs_nonneg _).trans hy
  obtain ⟨x,hx,h⟩ : ∃ x ∈ Icc (0:ℝ) 1, y^2 = s^2*x := by
    rcases hs₀.eq_or_lt with h|h
    · subst s
      exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [abs_nonpos_iff.mp hy]⟩
    · refine ⟨y^2/s^2,⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩,
        (mul_div_cancel₀ _ (by positivity : s^2 ≠ 0)).symm⟩
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [Pi.sub_apply,he,hc,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  change |Submission.Lib.CliffordFixed.U (s,y^2) - trial Level116.data (s,y^2)| ≤ _
  rw [h]
  exact little ⟨hs₀,hs⟩ hx

theorem outer_rate : 42 ≤ 3/10^24 * Real.exp (166*(7/20)) := by
  have h : Real.exp ((58:ℕ)*(1:ℝ)) ≤ Real.exp (166*(7/20)) :=
    Real.exp_le_exp.mpr (by norm_num)
  rw [Real.exp_nat_mul] at h
  linarith only [h,pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 58]

theorem inner_rate : 3/10^24 * Real.exp (166*0.115) ≤ 7/10^16 := by
  have ha : Real.exp (166*0.115) ≤ Real.exp ((19:ℕ)*(1:ℝ) + 1/10) :=
    Real.exp_le_exp.mpr (by norm_num)
  rw [Real.exp_add,Real.exp_nat_mul] at ha
  have hb := Real.exp_bound_div_one_sub_of_interval (x := 1/10) (by norm_num) (by norm_num)
  linarith only [ha,mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 19)
    hb (Real.exp_pos _).le (by positivity)]

theorem remainder {p : Plane} (hp : p ∈ band) {n : ℕ} (hn : n ≤ 9) :
    ‖iteratedFDeriv ℝ n (Submission.Lib.CliffordFixed.G - approx) p‖ ≤
      7/10^16 / (0.00029:ℝ)^n := by
  obtain ⟨P,hd,he,hb⟩ := Submission.Clifford.trialGrowth.2
  obtain ⟨Q,hq,hc,hf⟩ := project_growth
  have h : ContDiff ℂ ∞ (P-Q) := hd.sub hq
  have h₀ : Submission.Lib.CliffordFixed.G - approx = restrict (P-Q) := by
    funext u
    obtain ⟨s,y⟩ := u
    change _ = (P ((s:ℂ),y) - Q ((s:ℂ),y)).re
    rw [he,hc,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]
    rfl
  rw [h₀]
  apply (jet_restrict h.contDiffAt n).trans
  refine cauchy n (by norm_num) (fun _ _ => h.contDiffAt) ?_
  intro z hz
  have hT : ∀ u ∈ tube (7/20), ‖(P-Q) u‖ ≤ 3/10^24 * Real.exp (166*(7/20)) := by
    intro u hu
    exact (norm_sub_le ..).trans ((add_le_add (hb u hu) (hf u hu)).trans
      (le_trans (by norm_num) outer_rate))
  refine le_trans (interpolate (t := 0.115) (by norm_num) (by norm_num) (by norm_num)
    (h.differentiable (by simp)).differentiableOn (inner he hc) hT
    (by norm_num) (by norm_num) ?_) inner_rate
  have h' : (n:ℝ) ≤ 9 := by exact_mod_cast hn
  exact (gauge_cap hp hz).trans (le_trans (by linarith only [h']) (cosh_lower (by norm_num)))

end Submission.Obl.Clifford__trialRealJets.Full
