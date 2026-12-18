import Submission.Lib.CliffordBernsteinFit.SimplexDeriv

/-! # Bernstein approximation and derivative bounds for the fixed trial

Given the small table comparison and the entire extension bounded by 10,
`Data.in_real` bounds the extension and its first two real derivatives on
the band by 3.2, 5.5, and 90. The corresponding complex bounds on balls of
radius 3/2000 are 6, 14, and 500 by `Data.in_complex`.

Expand the small table in radial Bernstein degree 160. Drop those angular
modes on row i whose degree exceeds i, so that the remaining terms define
a polynomial on the triangle even where the radial coordinate vanishes.
The discarded mass costs at most 1.3e-9, as certified in `real_comparison`.
Exact bounds on the new control net and its first two differences give
bounds on that polynomial in terms of the complex gauge. Interpolate
the error on tubes and apply Cauchy estimates on the enclosed balls.
-/

open Set Metric Finset
open scoped ContDiff
open Submission.Lib.CliffordEllipse.Ellipse (Space Plane emb left right bottom gauge gauge_change
  gauge_one tube cosh_lower interpolate cauchy)
open Submission.Lib.CliffordJetTransport (band gauge_band)
open Submission.Lib.CliffordJetTable (Fits)
open Submission.Lib.CliffordFixed (G U)
open Submission.Lib.CliffordTrialChart (pull)
set_option autoImplicit false
set_option maxRecDepth 4000
noncomputable section
namespace Submission.Lib.CliffordBernsteinFit

structure Data (P : Space → ℂ) : Prop where
  smooth : ContDiff ℂ ∞ P
  agree : ∀ s y : ℝ, P (s,y) = (G (s,y):ℂ)
  outer : ∀ p ∈ tube (7/20), ‖P p‖ ≤ 10
  fits : Fits (pull U)

theorem cosh_cap : Real.cosh (7/20) ≤ 1.062 := by
  have hp := (abs_le.mp (Real.exp_bound (x := 7/20) (by norm_num) (n := 6) (by decide))).2
  have hm := (abs_le.mp (Real.exp_bound (x := -(7/20)) (by norm_num) (n := 6) (by decide))).2
  norm_num [sum_range_succ,Nat.factorial] at hp hm
  rw [Real.cosh_eq]
  linarith

theorem exp_low : 50000 ≤ 15/10^10 * Real.exp (90*(7/20)) := by
  have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 31
  rw [show (90:ℝ)*(7/20) = (↑(31:ℕ):ℝ)*1 + 1/2 by norm_num,
    Real.exp_add,Real.exp_nat_mul]
  linarith only [mul_le_mul h (Real.add_one_le_exp (1/2)) (by norm_num)
    (by positivity)]

theorem exp_small : 15/10^10 * Real.exp (90*(55/1000)) ≤ 25/10^8 := by
  have h : Real.exp (90*(55/1000)) ≤ Real.exp ((↑(5:ℕ):ℝ)*1) :=
    Real.exp_le_exp.mpr (by norm_num)
  rw [Real.exp_nat_mul] at h
  linarith only [h,pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 5]

theorem exp_large : 15/10^10 * Real.exp (90*(113/1000)) ≤ 45/10^6 := by
  have h : Real.exp (90*(113/1000)) ≤ Real.exp ((↑(10:ℕ):ℝ)*1 + 1/4) :=
    Real.exp_le_exp.mpr (by norm_num)
  rw [Real.exp_add,Real.exp_nat_mul] at h
  have h' := Real.exp_bound_div_one_sub_of_interval (x := 1/4) (by norm_num) (by norm_num)
  linarith only [h,mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 10)
    h' (Real.exp_pos _).le (by positivity)]

variable {P : Space → ℂ} {p : Plane} {z : Space}

theorem Data.close (h : Data P) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 7/20)
    (hz : z ∈ tube t) : ‖(P-proxy) z‖ ≤ 15/10^10 * Real.exp (90*t) := by
  have hd : ContDiff ℂ ∞ (P-proxy) := h.smooth.sub (model_smooth _ _)
  refine interpolate (by norm_num) (by norm_num) (by norm_num)
    (hd.differentiable (by simp)).differentiableOn (error h.agree h.fits) ?_ ht ht' hz
  intro y hy
  rw [Pi.sub_apply]
  have hg : gauge y ≤ 1.062 := le_trans hy cosh_cap
  have hv : ‖proxy y‖ ≤ 3*1.062^N := by
    have he := bounded.1.size y
    rw [Nat.cast_ofNat] at he
    exact he.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (gauge_one y)) hg _) (by norm_num))
  exact (norm_sub_le _ _).trans ((add_le_add (h.outer _ hy) hv).trans
    (le_trans (by norm_num [N]) exp_low))

theorem gauge_cap {d : ℝ} (hp : p ∈ band) (hz : z ∈ closedBall (emb p) d) :
    gauge z ≤ 1.00026 + 2.415*d := by
  let w := z - emb p
  have hw : ‖w‖ ≤ d := by rwa [← dist_eq_norm,← mem_closedBall]
  have hw₁ := (norm_fst_le w).trans hw
  have hw₂ := (norm_snd_le w).trans hw
  have ht : Real.sqrt (‖w.1‖^2+‖w.2‖^2) ≤ 1.415*d := by
    rw [Real.sqrt_le_iff]
    refine ⟨mul_nonneg (by norm_num) ((norm_nonneg _).trans hw),?_⟩
    linarith only [sq_nonneg d,pow_le_pow_left₀ (norm_nonneg _) hw₁ 2,
      pow_le_pow_left₀ (norm_nonneg _) hw₂ 2]
  have hh := gauge_change (emb p) w
  rw [show emb p + w = z from add_sub_cancel ..] at hh
  linarith only [hh, gauge_band hp,hw₁,ht]

theorem nearby {M r d t : ℝ} (h : Data P) (hp : p ∈ band)
    (hz : z ∈ closedBall (emb p) r) (hd : 0 < d) (ht : 0 ≤ t) (ht' : t ≤ 7/20)
    (hg : 1.00026 + 2.415*(r+2*d) ≤ 1+t^2/2)
    (he : 15/10^10 * Real.exp (90*t) ≤ M) :
    ‖P z - proxy z‖ ≤ M ∧
    ‖fderiv ℂ P z - fderiv ℂ proxy z‖ ≤ M/d ∧
    ‖fderiv ℂ (fderiv ℂ P) z - fderiv ℂ (fderiv ℂ proxy) z‖ ≤ M/d^2 := by
  have hb (w : Space) (hw : w ∈ closedBall z (2*d)) : ‖(P-proxy) w‖ ≤ M := by
    have hw' : w ∈ closedBall (emb p) (r+2*d) := by
      rw [mem_closedBall] at hw hz ⊢
      linarith [dist_triangle w z (emb p)]
    exact (h.close ht ht' ((gauge_cap hp hw').trans (hg.trans (cosh_lower ht)))).trans he
  have ha : ContDiff ℂ ∞ proxy := model_smooth _ _
  have hs : ContDiff ℂ ∞ (P-proxy) := h.smooth.sub ha
  have hb' : ∀ w ∈ closedBall z ((1:ℕ)*d), ‖(P-proxy) w‖ ≤ M := fun w hw =>
    hb w (closedBall_subset_closedBall (by norm_num; linarith) hw)
  have h₁ := cauchy 1 hd (fun _ _ => hs.contDiffAt) hb'
  have h₂ := cauchy 2 hd (fun _ _ => hs.contDiffAt)
    (show ∀ w ∈ closedBall z ((2:ℕ)*d), ‖(P-proxy) w‖ ≤ M by simpa using hb)
  have eq : fderiv ℂ (P-proxy) = fderiv ℂ P - fderiv ℂ proxy :=
    funext fun x => fderiv_sub (h.smooth.differentiable (by simp) x) (ha.differentiable (by simp) x)
  rw [norm_iteratedFDeriv_one,eq,pow_one] at h₁
  rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one,eq,
    fderiv_sub ((h.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z)
      ((ha.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z)] at h₂
  exact ⟨hb z (mem_closedBall_self (by positivity)),h₁,h₂⟩

theorem Data.in_complex (h : Data P) (hp : p ∈ band)
    (hz : z ∈ closedBall (emb p) (3/2000)) :
    ‖P z‖ ≤ 6 ∧ ‖fderiv ℂ P z‖ ≤ 14 ∧ ‖fderiv ℂ (fderiv ℂ P) z‖ ≤ 500 := by
  obtain ⟨h₀,h₁,h₂⟩ := nearby (t := 113/1000) (d := 1/2000)
    h hp hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_large
  have hg : gauge z ^ N ≤ 1.87 :=
    (pow_le_pow_left₀ (zero_le_one.trans (gauge_one z)) (gauge_cap hp hz) N).trans (by norm_num [N])
  have hv : ‖proxy z‖ ≤ 3 * gauge z ^ N := by
    simpa only [Nat.cast_ofNat,proxy] using bounded.1.size z
  refine ⟨(norm_le_insert' _ _).trans ((add_le_add hv h₀).trans ?_),
    (norm_le_insert' _ _).trans ((add_le_add (complex_first z) h₁).trans ?_),
    (norm_le_insert' (fderiv ℂ (fderiv ℂ P) z) (fderiv ℂ (fderiv ℂ proxy) z)).trans ((add_le_add (complex_second z) h₂).trans ?_)⟩
  · linarith only [hg]
  · have ht : Real.sqrt 2 ≤ 1.415 := by rw [Real.sqrt_le_iff]; norm_num
    linarith only [mul_le_mul hg ht (Real.sqrt_nonneg _) (by norm_num)]
  · linarith only [hg]

theorem Data.in_real (h : Data P) (hp : p ∈ band) :
    ‖P (emb p)‖ ≤ 3.2 ∧
    (∀ v : Plane, ‖fderiv ℂ P (emb p) (emb v)‖ ≤ 5.5 * ‖v‖) ∧
    (∀ v u : Plane, ‖fderiv ℂ (fderiv ℂ P) (emb p) (emb v) (emb u)‖ ≤ 90 * ‖v‖ * ‖u‖) := by
  obtain ⟨h₀,h₁,h₂⟩ := nearby (t := 55/1000) (d := 1/4000)
    h hp (mem_closedBall_self (ε := 0) le_rfl) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) exp_small
  have hg : gauge (emb p)^N ≤ 1.043 :=
    (pow_le_pow_left₀ (zero_le_one.trans (gauge_one _)) (gauge_band hp) N).trans (by norm_num [N])
  have hv : ‖proxy (emb p)‖ ≤ 3 * gauge (emb p)^N := by
    simpa only [Nat.cast_ofNat,proxy] using bounded.1.size (emb p)
  have hl (v : Plane) : ‖emb v‖ ≤ ‖v‖ :=
    (emb.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _)
      Submission.Lib.CliffordEllipse.Ellipse.emb_norm)
  refine ⟨(norm_le_insert' _ _).trans ((add_le_add hv h₀).trans (by linarith only [hg])),?_,?_⟩
  · intro v
    have hd := ContinuousLinearMap.le_of_opNorm_le _ h₁ (emb v)
    rw [sub_apply] at hd
    refine (norm_le_insert' _ _).trans
      ((add_le_add (proxy_first (emb p) (emb v)) hd).trans ?_)
    have hh := mul_le_mul hg (real_axes v) (by positivity) (by norm_num)
    linarith only [hh,hl v,norm_nonneg v]
  · intro v u
    have hd := ContinuousLinearMap.le_of_opNorm_le _ (ContinuousLinearMap.le_of_opNorm_le _ h₂
      (emb v)) (emb u)
    rw [sub_apply,sub_apply] at hd
    refine (norm_le_insert' _ _).trans
      ((add_le_add (proxy_second (emb p) (emb v) (emb u)) hd).trans ?_)
    have hh := mul_le_mul (mul_le_mul hg (real_axes v) (by positivity) (by norm_num))
      (real_axes u) (by positivity) (by positivity)
    linarith only [hh,mul_le_mul (hl v) (hl u) (norm_nonneg _) (norm_nonneg _),
      mul_nonneg (norm_nonneg v) (norm_nonneg u)]

end Submission.Lib.CliffordBernsteinFit
