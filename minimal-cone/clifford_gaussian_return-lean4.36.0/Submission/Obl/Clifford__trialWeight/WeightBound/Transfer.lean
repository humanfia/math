-- Adapted from o046 x0120 14384ee, WeightBound/Transfer.lean and Complex/Tube.lean
import Submission.Obl.Clifford__trialWeight.WeightBound.Bezier

/-! ## Transfer a lower bound from a triangular Bernstein approximant -/
open Real Set Metric Submission.Lib.CliffordEllipse.Ellipse
open Submission.Lib.CliffordJetTransport (band gauge_band)
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialWeight.Bezier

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

variable {z : Space} {p : Plane} {C : Net} {Q : Space → ℂ}

theorem nearby (hp : p ∈ band) :
    ∃ s y : ℝ, s ≤ 1 ∧ |y| ≤ s ∧ |p.1-s| ≤ 1/5000 ∧ |p.2-y| ≤ 1/5000 := by
  obtain ⟨h₁,h₂⟩ := hp
  refine ⟨min 1 (max p.1 |p.2|),min 1 (max (-1) p.2),min_le_left _ _,?_,?_,?_⟩
  all_goals
    simp only [abs_eq_max_neg,max_def,min_def] at *
    split_ifs at * <;> linarith

theorem side_dist {a b : Space} {δ : ℝ} (h : ‖a-b‖ ≤ δ) :
    ‖left a-left b‖ ≤ δ ∧ ‖right a-right b‖ ≤ δ ∧ ‖bottom a-bottom b‖ ≤ δ := by
  have h₁ : ‖a.1-b.1‖ ≤ δ := (norm_fst_le (a-b)).trans h
  have h₂ : ‖a.2-b.2‖ ≤ δ := (norm_snd_le (a-b)).trans h
  unfold left right bottom
  refine ⟨?_,?_,?_⟩
  · rw [← sub_div,show a.1+a.2-(b.1+b.2) = (a.1-b.1)+(a.2-b.2) by ring,
      norm_div,Complex.norm_ofNat]
    linarith only [norm_add_le (a.1-b.1) (a.2-b.2),h₁,h₂]
  · rw [← sub_div,show a.1-a.2-(b.1-b.2) = (a.1-b.1)-(a.2-b.2) by ring,
      norm_div,Complex.norm_ofNat]
    linarith only [norm_sub_le (a.1-b.1) (a.2-b.2),h₁,h₂]
  · rwa [show 1-a.1-(1-b.1) = -(a.1-b.1) by ring,norm_neg]

theorem small_gauge (hp : p ∈ band) (hz : z ∈ closedBall (emb p) (3/10000)) :
    gauge z ≤ 1001/1000 := by
  rw [mem_closedBall,dist_eq_norm] at hz
  have hr := (norm_fst_le _).trans hz
  have hy := (norm_snd_le _).trans hz
  have hsq : √(‖(z-emb p).1‖^2 + ‖(z-emb p).2‖^2) ≤ 44/100000 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hr 2,
      pow_le_pow_left₀ (norm_nonneg _) hy 2]
  have h := gauge_change (emb p) (z-emb p)
  rw [add_sub_cancel] at h
  linarith only [h,gauge_band hp,hr,hsq]

def Certified (C : Net) := Bounds 55 C (3/5) 40 (16/5)

theorem lower_on_balls (h : Certified C) (hp : p ∈ band)
    (hz : z ∈ closedBall (emb p) (3/10000)) : 41/100 ≤ (surface 55 C z).re := by
  have hg := small_gauge hp hz
  obtain ⟨s,y,hs,hy,h₁,h₂⟩ := nearby hp
  have hq : ‖emb p-((s,y) : Space)‖ ≤ 1/5000 := by
    change max ‖(p.1:ℂ)-s‖ ‖(p.2:ℂ)-y‖ ≤ _
    simp only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact max_le h₁ h₂
  have hd : ‖z-((s,y) : Space)‖ ≤ 1/2000 := by
    rw [mem_closedBall,dist_eq_norm] at hz
    linarith only [hz,hq,norm_sub_le_norm_sub_add_norm_sub z (emb p) ((s,y) : Space)]
  obtain ⟨hl,hr,_⟩ := side_dist hd
  have hh : ‖surface 55 C z-surface 55 C (s,y)‖ ≤ 19/100 := by
    refine (change (C := C) (k := 0) (d := 55) (i := 0) h (by decide) (by decide)
      hs hy hl hr (by positivity) (by norm_num)).trans ?_
    have ha : 0 ≤ gauge z := le_trans zero_le_one (gauge_one _)
    norm_num only [Nat.cast_ofNat]
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ha hg 55) (by norm_num : (0:ℝ) ≤ 55)) (by norm_num)) (by norm_num)
  have hx := Complex.re_le_norm (surface 55 C (s,y) - surface 55 C z)
  rw [Complex.sub_re,norm_sub_rev] at hx
  have hn : 3/5 ≤ (surface 55 C (s,y)).re := lower_node h (by decide) (by decide) hs hy
  linarith only [hh,hx,hn]

theorem large_room : (10:ℝ)^22 + (11/10)^55 * 40 ≤ 2/10^5 * exp (185*(17/50)) := by
  have h₁ : (271:ℝ)/100 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h₂ : (271/100:ℝ)^62 ≤ Real.exp (185*(17/50)) := by
    refine (pow_le_pow_left₀ (by positivity) h₁ 62).trans ?_
    rw [← Real.exp_nat_mul]
    exact exp_le_exp.mpr (by norm_num)
  exact le_trans (by norm_num : (10:ℝ)^22+(11/10)^55*40 ≤ 2/10^5*(271/100)^62)
    (mul_le_mul_of_nonneg_left h₂ (by positivity))

theorem small_room : (2:ℝ)/10^5 * exp (185*(9/200)) ≤ 11/100 := by
  have h₁ : Real.exp 1 ≤ (272:ℝ)/100 := by linarith [Real.exp_one_lt_d9]
  have h₂ : Real.exp (185*(9/200))^2 ≤ (272/100:ℝ)^17 := by
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le h₁ 17)
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    exact exp_le_exp.mpr (by norm_num)
  have h₃ : Real.exp (185*(9/200)) ≤ 5500 :=
    le_of_sq_le_sq (h₂.trans (by norm_num)) (by norm_num)
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℝ) ≤ 2/10^5)).trans (by norm_num)

/-- The target need only be approximated on the real triangle. -/
theorem transfer (h : Certified C) (hd : DifferentiableOn ℂ Q (tube (17/50)))
    (hb : ∀ w ∈ tube (17/50), ‖Q w‖ ≤ 10^22)
    (ha : OnTriangle (Q - surface 55 C) (2/10^5))
    (hp : p ∈ band) (hz : z ∈ closedBall (emb p) (3/10000)) : 3/10 ≤ (Q z).re := by
  have ht : z ∈ tube (9/200) := by
    change gauge z ≤ cosh (9/200)
    linarith only [small_gauge hp hz,cosh_lower (show (0:ℝ) ≤ 9/200 by norm_num)]
  have hs := ((smooth 55 C).differentiable (by simp)).differentiableOn (s := tube (17/50))
  have hq : ‖Q z - surface 55 C z‖ ≤ 11/100 := by
    refine (interpolate (N := 185) (by norm_num) (by positivity) (by norm_num) (hd.sub hs) ha
      ?_ (by norm_num) (by norm_num) ht).trans small_room
    intro w hw
    have hg : gauge w ≤ 11/10 := le_trans hw (le_trans
      (by linarith only [budget] : cosh (17/50) ≤ cosh (7/20)) width)
    refine (norm_sub_le _ _).trans ((add_le_add (hb w hw) ((norm_le h w).trans ?_)).trans large_room)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans (gauge_one w)) hg _)
      (by norm_num)
  have hm := Complex.re_le_norm (surface 55 C z - Q z)
  rw [Complex.sub_re,norm_sub_rev] at hm
  linarith only [lower_on_balls h hp hz,hm,hq]

end Submission.Obl.Clifford__trialWeight.Bezier
