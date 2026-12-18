-- Adapted from: here:o046
import Submission.Lib.CliffordEllipse.Ellipse

/-! # Bernstein-Walsh and Markov estimates on the triangle

The polynomial degree may be inferred just from growth at infinity.
This avoids choosing a representation or a basis for intermediate
polynomials when applying the inequality.
-/

open Set Real Filter Metric
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordEllipse.Ellipse

structure Growth (n : ℕ) (P : Space → ℂ) : Prop where
  smooth : ContDiff ℂ ∞ P
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 ≤ T → ∀ p ∈ tube T, ‖P p‖ ≤ C * exp (n*T)

variable {n m : ℕ} {P Q : Space → ℂ} {t ε : ℝ}

theorem Growth.const (z : ℂ) : Growth 0 (fun _ => z) :=
  ⟨contDiff_const, ‖z‖, norm_nonneg _, by simp⟩

theorem space_le {p : Space} (ht : 0 ≤ t) (hp : p ∈ tube t) : ‖p‖ ≤ exp t := by
  have ha : ‖left p‖ + ‖right p‖ ≤ exp t := by
    have h := exp_le_exp.mpr (show -t ≤ t by linarith)
    change gauge p ≤ cosh t at hp
    rw [gauge,cosh_eq] at hp
    linarith [norm_nonneg (bottom p)]
  rw [Prod.norm_def]
  apply max_le
  · rw [show p.1 = left p + right p by unfold left right;ring]
    exact (norm_add_le _ _).trans ha
  rw [show p.2 = left p - right p by unfold left right;ring]
  exact (norm_sub_le _ _).trans ha

theorem Growth.fst : Growth 1 Prod.fst := by
  refine ⟨contDiff_fst,1,zero_le_one,fun T hT p hp => ?_⟩
  simpa using (norm_fst_le p).trans (space_le hT hp)

theorem Growth.snd : Growth 1 Prod.snd := by
  refine ⟨contDiff_snd,1,zero_le_one,fun T hT p hp => ?_⟩
  simpa using (norm_snd_le p).trans (space_le hT hp)

theorem Growth.mono (h : Growth n P) (hl : n ≤ m) : Growth m P := by
  obtain ⟨C,hC,hc⟩ := h.bound
  exact ⟨h.smooth,C,hC, fun T hT p hp => (hc T hT p hp).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hl) hT)) hC)⟩

theorem Growth.add (h : Growth n P) (g : Growth m Q) :
    Growth (max n m) (fun p => P p + Q p) := by
  obtain ⟨C,hC,hc⟩ := (h.mono (le_max_left n m)).bound
  obtain ⟨D,hD,hd⟩ := (g.mono (le_max_right n m)).bound
  refine ⟨h.smooth.add g.smooth,C+D,add_nonneg hC hD,fun T hT p hp => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hc T hT p hp) (hd T hT p hp))

theorem Growth.mul (h : Growth n P) (g : Growth m Q) :
    Growth (n+m) (fun p => P p * Q p) := by
  obtain ⟨C,hC,hc⟩ := h.bound
  obtain ⟨D,hD,hd⟩ := g.bound
  refine ⟨h.smooth.mul g.smooth,C*D,mul_nonneg hC hD,fun T hT p hp => ?_⟩
  rw [norm_mul,Nat.cast_add,add_mul,exp_add,mul_mul_mul_comm C D]
  exact mul_le_mul (hc T hT p hp) (hd T hT p hp) (norm_nonneg _) (by positivity)

theorem Growth.neg (h : Growth n P) : Growth n (fun p => -P p) := by
  obtain ⟨C,hC,hc⟩ := h.bound
  exact ⟨h.smooth.neg,C,hC,fun T hT p hp => by rw [norm_neg]; exact hc T hT p hp⟩

theorem Growth.walsh (h : Growth n P) (he : 0 < ε) (hs : OnTriangle P ε)
    (ht : 0 ≤ t) {p : Space} (hp : p ∈ tube t) :
    ‖P p‖ ≤ ε * exp (n*t) := by
  obtain ⟨C,hC,hc⟩ := h.bound
  have hlim : Tendsto (fun u : ℝ => ε * exp (u*t)) (𝓝[>] (n:ℝ)) (𝓝 (ε * exp (n*t))) :=
    (show Continuous (fun u : ℝ => ε * exp (u*t)) by fun_prop).continuousWithinAt
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hd : 0 < u - n := sub_pos.mpr hu
  let T := t + 1 + (C/ε)/(u-n)
  have hT : 0 < T := by unfold T; positivity
  apply interpolate hT he (by linarith : 0 ≤ u)
    (h.smooth.differentiable (by simp)).differentiableOn hs _ ht (by unfold T; linarith [div_nonneg (div_nonneg hC he.le) hd.le]) hp
  intro q hq
  apply (hc T hT.le q hq).trans
  have hh : C/ε ≤ exp ((u-n)*T) := by
    apply le_trans _ (add_one_le_exp _)
    unfold T
    rw [mul_add,mul_div_cancel₀ _ hd.ne']
    nlinarith
  have hhd := (div_le_iff₀' he).mp hh
  rw [show u*T = (u-n)*T+n*T by ring,exp_add,←mul_assoc]
  exact mul_le_mul_of_nonneg_right hhd (exp_pos _).le


theorem Growth.sub (h : Growth n P) (g : Growth m Q) :
    Growth (max n m) (fun p => P p - Q p) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem Growth.pow (h : Growth n P) (k : ℕ) :
    Growth (k*n) (fun p => P p ^ k) := by
  induction k with
  | zero => simpa using Growth.const 1
  | succ k ih => simpa only [pow_succ,Nat.succ_mul] using ih.mul h

theorem Growth.markov (h : Growth n P) (he : 0 < ε) (hs : OnTriangle P ε)
    (ht : 0 < t) {s y : ℝ} (hy : |y| ≤ s) (hr : s ≤ 1)
    {p : Plane} {b d : ℝ} (hp : dist p (s,y) ≤ b)
    (k : ℕ) (hd : 0 < d) (hw : 5*(b+k*d) ≤ t^2) :
    ‖iteratedFDeriv ℝ k (restrict P) p‖ ≤ ε * exp (n*t) / d^k :=
  derivative ht he (Nat.cast_nonneg n) (fun _ _ => h.smooth.contDiffAt) hs
    (fun _ hq => h.walsh he hs ht.le hq) ht.le le_rfl hy hr hp k hd hw

/-- Combining two approximations without imposing any relation between
their complex continuations other than smoothness and growth. -/
theorem Growth.compare (h : Growth n P) (g : Growth m Q)
    (he : 0 < ε) (hs : OnTriangle (fun p => P p - Q p) ε)
    (ht : 0 ≤ t) {M : ℝ} (ha : ∀ p ∈ tube t, ‖Q p‖ ≤ M) :
    ∀ p ∈ tube t, ‖P p‖ ≤ M + ε * exp (max n m * t) := by
  intro p hp
  rw [add_comm]
  apply (norm_le_norm_sub_add _ (Q p)).trans
  exact add_le_add ((h.sub g).walsh he hs ht hp) (ha _ hp)

end Submission.Lib.CliffordEllipse.Ellipse

