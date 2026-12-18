-- Adapted from o046, x0120 c95f367, Clifford__stripDescent/Complex/Tube.lean.
import Submission.Lib.CliffordEllipse

/-! ## Cauchy estimates on the complex triangle
The slack between the two tubes allows a Cauchy disk and a separate
disk on which we remove the radial factor by the maximum principle.
-/
open Set Real Metric Filter Submission.Lib.CliffordEllipse.Ellipse
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialComplexBound.ExtensionBound

def core := {p : Space | gauge p ≤ cosh (17/50) + 1/1250}

theorem budget : cosh (17/50) + 17/5000 ≤ cosh (7/20) := by
  have h := mul_le_mul (self_le_sinh_iff.mpr (by norm_num : (0:ℝ) ≤ 17/50))
    (self_le_sinh_iff.mpr (by norm_num : (0:ℝ) ≤ 1/100))
    (by norm_num) (sinh_nonneg_iff.mpr (by norm_num))
  have g := mul_le_mul_of_nonneg_left (one_le_cosh (1/100)) (cosh_pos (17/50)).le
  rw [show (7/20:ℝ) = 17/50+1/100 by norm_num,cosh_add]
  linarith only [h,g]

theorem width : cosh (7/20) ≤ 11/10 := by
  have h : Real.exp (7/80) ≤ 80/73 := by
    have h := Real.add_one_le_exp (-(7/80))
    rw [Real.exp_neg] at h
    have k := mul_le_mul_of_nonneg_left h (Real.exp_pos (7/80)).le
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at k
    linarith
  have hu : Real.exp (7/20) ≤ (80/73:ℝ)^4 := by
    rw [show (7/20:ℝ) = (4:ℕ)*(7/80:ℝ) by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h _
  have hl : (Real.exp (7/20))⁻¹ ≤ 20/27 := by
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    linarith [Real.add_one_le_exp (7/20)]
  rw [cosh_eq,Real.exp_neg]
  linarith only [hu,hl]

variable {p : Space} {P : Space → ℂ}

theorem core_ball (hp : p ∈ core) : closedBall p (1/1000) ⊆ tube (7/20) := by
  intro q hq
  have h := gauge_change p (q-p)
  rw [add_sub_cancel] at h
  rw [mem_closedBall,dist_eq_norm] at hq
  have h₁ := (norm_fst_le _).trans hq
  have h₂ := (norm_snd_le _).trans hq
  have he : √(‖(q-p).1‖^2 + ‖(q-p).2‖^2) ≤ 3/2000 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h₁ 2,pow_le_pow_left₀ (norm_nonneg _) h₂ 2]
  change gauge q ≤ _
  change gauge p ≤ _ at hp
  linarith only [h,h₁,he,hp,budget]

theorem positions (hp : p ∈ core) :
    ‖p.1‖ ≤ 11/10 ∧ ‖p.2‖ ≤ 11/10 ∧ ‖1-p.1‖ ≤ 11/10 := by
  have h : gauge p ≤ 11/10 := by
    change gauge p ≤ _ at hp
    linarith only [hp,width,budget]
  unfold Submission.Lib.CliffordEllipse.Ellipse.gauge at h
  have h0 := norm_nonneg (bottom p)
  have h1 := norm_nonneg (left p)
  have h2 := norm_nonneg (right p)
  have ha := norm_add_le (left p) (right p)
  have hb := norm_sub_le (left p) (right p)
  rw [show left p + right p = p.1 by unfold left right; ring] at ha
  rw [show left p - right p = p.2 by unfold left right; ring] at hb
  change _ ∧ _ ∧ ‖bottom p‖ ≤ _
  exact ⟨by linarith,by linarith,by linarith⟩

theorem cauchy_bounds (hp : p ∈ core) (hf : ContDiff ℂ ∞ P)
    (hb : ∀ z ∈ tube (7/20), ‖P z‖ ≤ 32) :
    ‖P p‖ ≤ 32 ∧ ‖fderiv ℂ P p‖ ≤ 32000 ∧
    ‖fderiv ℂ (fderiv ℂ P) p‖ ≤ 128000000 := by
  have h2 := cauchy (f := P) (x := p) (M := 32) 2 (by norm_num : (0:ℝ) < 1/2000)
    (fun _ _ => hf.contDiffAt)
    (fun x hx => hb x (core_ball hp (closedBall_subset_closedBall (by norm_num) hx)))
  rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h2
  have h1 := first_bound (f := P) (x := p) (M := 32) (by norm_num : (0:ℝ) < 1/1000)
    (fun y _ => hf.differentiable (by simp) y) (fun x hx => hb x (core_ball hp hx))
  exact ⟨hb p (core_ball hp (mem_closedBall_self (by norm_num))),h1.trans (by norm_num),
    h2.trans (by norm_num)⟩

theorem circle (hp : p ∈ tube (17/50)) (hs : ‖p.1‖ ≤ 1/5000) {z : ℂ}
    (hz : ‖z‖ = 1/5000) : (z,p.2) ∈ core := by
  have hv := gauge_change p (z-p.1,0)
  rw [show p + (z-p.1,0) = (z,p.2) by ext <;> simp] at hv
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    add_zero,sqrt_sq (norm_nonneg _)] at hv
  change gauge p ≤ _ at hp
  change gauge _ ≤ _
  linarith only [hv,hp,hs,hz,norm_sub_le z p.1]

theorem cancel_radial (hf : ContDiff ℂ ∞ P)
    (hb : ∀ z ∈ core, ‖z.1^2 * P z‖ ≤ 10^29) (hp : p ∈ tube (17/50)) :
    ‖P p‖ ≤ 10^37 := by
  have direct (z : Space) (hz : z ∈ core) (h : 1/5000 ≤ ‖z.1‖) : ‖P z‖ ≤ 10^37 := by
    have hh := hb z hz
    rw [norm_mul,norm_pow] at hh
    have hk := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h 2)
      (norm_nonneg _)).trans hh
    linarith only [hk]
  rcases le_or_gt (1/5000) ‖p.1‖ with hs|hs
  · apply direct p _ hs
    exact le_trans (show gauge p ≤ cosh (17/50) from hp) (le_add_of_nonneg_right (by norm_num))
  · let f : ℂ → ℂ := fun z => P (z,p.2)
    have h : Differentiable ℂ f :=
      (hf.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const _))
    apply Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball (x := (0:ℂ)) (r := 1/5000)) h.diffContOnCl _ (z := p.1)
    · apply subset_closure
      simpa using hs
    · intro z hz
      have he : ‖z‖ = 1/5000 := by
        simpa [mem_sphere] using frontier_ball_subset_sphere hz
      exact direct (z,p.2) (circle hp hs.le he) he.ge

theorem exponential_room :
    (10:ℝ)^37 ≤ 2/10^46 * Real.exp ((1700/3)*(17/50)) := by
  have h1 : (27:ℝ)/10 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 := pow_le_pow_left₀ (by positivity) h1 192
  rw [← Real.exp_nat_mul] at h2
  have h3 := h2.trans (Real.exp_le_exp.mpr (by norm_num :
    ((192:ℕ):ℝ)*1 ≤ (1700/3)*(17/50)))
  linarith only [h3]

end Submission.Obl.Clifford__trialComplexBound.ExtensionBound
