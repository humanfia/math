import Submission.Lib.CliffordStripMass

/-! # Quantitative bounds on the core from a small weighted mass

The pair of samples is displaced into the domain in the positive radial
direction. Even at the tip we can therefore sample in every direction.
Errors in the locations cost a small fraction of the unknown gradient,
which is absorbed at the same point. -/

open Set
open scoped ContDiff
open Submission.Lib.CliffordStripDrive (mass Amplitude)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordStripMass (sample)
noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordReflection.Core

abbrev Point := ℝ × ℝ
variable {p : Point} {V : Function2} {h a e B K R : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Point → E}

theorem room (hp : p ∈ domain) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (v : Point) (hv : ‖v‖ ≤ h) :
    let x := p + (2*h+a,0) + v
    |x.2|+a ≤ x.1 ∧ x.1 ≤ p.1+3*h+a ∧ ‖x-p‖ ≤ 3*h+a := by
  have hp' := abs_le.mp hp.1
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_le,abs_le] at hv
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.norm_def,max_le_iff,
    Real.norm_eq_abs]
  rw [← le_sub_iff_add_le,abs_le,abs_le,abs_le]
  constructor
  · constructor <;> linarith
  constructor
  · linarith
  constructor <;> constructor <;> linarith

variable (hc : Convex ℝ domain)

include hc in
theorem probe (hp : p ∈ domain) (hf : ContDiff ℝ ∞ F)
    (hh : 0 < h) (ha : 0 ≤ a) (he : 0 ≤ e) (hk : 0 ≤ K)
    (hd : ∀ x ∈ domain, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K)
    (hs : ∀ w : Point, ‖w‖ ≤ h → ∃ y ∈ domain,
      ‖y - (p+(2*h+a,0)+w)‖ ≤ e ∧ ‖F y‖ ≤ B) :
    (h-e)*‖fderiv ℝ F p‖ ≤ B + K*(3*h+a+e)*(h+e) := by
  let c : Point := p+(2*h+a,0)
  let D := 3*h+a+e
  let T := domain ∩ Metric.closedBall p D
  have ht : Convex ℝ T := hc.inter (convex_closedBall _ _)
  have inside {w y : Point} (hw : ‖w‖ ≤ h) (hy : y ∈ domain) (hy' : ‖y-(c+w)‖ ≤ e) :
      y ∈ T := by
    refine ⟨hy,Metric.mem_closedBall.mpr ?_⟩
    rw [dist_eq_norm]
    have ht := (room hp hh.le ha w hw).2.2
    have hi := norm_sub_le_norm_sub_add_norm_sub y (c+w) p
    change ‖c+w-p‖ ≤ 3*h+a at ht
    dsimp only [D]
    linarith
  have hk' (x) (hx : x ∈ T) : ‖fderiv ℝ F x - fderiv ℝ F p‖ ≤ K*D := by
    have H := hc.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y) hd hp hx.1
    exact H.trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm];exact Metric.mem_closedBall.mp hx.2) hk)
  have hb : 0 ≤ B := by
    obtain ⟨y,_,_,hy⟩ := hs 0 (by simpa using hh.le)
    exact (norm_nonneg _).trans hy
  have hh' : 0 ≤ B + K*D*(h+e) := by dsimp only [D]; positivity
  have aux : h * ‖fderiv ℝ F p‖ ≤ B + K*D*(h+e) + ‖fderiv ℝ F p‖ * e := by
    rw [mul_comm,← le_div_iff₀ hh]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    let w := h • v
    have hw : ‖w‖ = h := by simp [w,norm_smul,abs_of_pos hh,hv]
    obtain ⟨x,hx',ex,bx⟩ := hs w hw.le
    obtain ⟨y,hy',ey,by'⟩ := hs (-w) (by rw [norm_neg,hw])
    have hxT := inside hw.le hx' ex
    have hyT := inside (w := -w) (by rw [norm_neg,hw]) hy' ey
    have H := ht.norm_image_sub_le_of_norm_fderiv_le' (φ := fderiv ℝ F p)
      (fun y _ => hf.differentiable (by simp) y) hk' hyT hxT
    have hloc : ‖(2*h) • v - (x-y)‖ ≤ 2*e := by
      have eq : (2*h) • v - (x-y) = (y-(c+ -w)) - (x-(c+w)) := by dsimp [w]; module
      rw [eq]
      exact (norm_sub_le _ _).trans ((add_le_add ey ex).trans (by linarith))
    have hxy : ‖x-y‖ ≤ 2*(h+e) := by
      have hl := norm_le_norm_add_norm_sub ((2*h) • v) (x-y)
      rw [norm_smul,hv,Real.norm_of_nonneg (by positivity : 0 ≤ 2*h)] at hl
      linarith
    have hφ := (norm_le_norm_add_norm_sub (F x-F y) (fderiv ℝ F p (x-y))).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add bx by'))
        (H.trans (mul_le_mul_of_nonneg_left hxy (by dsimp [D];positivity))))
    have hδ := (fderiv ℝ F p).le_opNorm ((2*h) • v - (x-y))
    have hg := hδ.trans (mul_le_mul_of_nonneg_left hloc (norm_nonneg _))
    rw [map_sub] at hg
    have hm := norm_le_norm_add_norm_sub (fderiv ℝ F p (x-y)) (fderiv ℝ F p ((2*h) • v))
    rw [norm_sub_rev] at hm
    have ht' := hm.trans (add_le_add hφ hg)
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*h)] at ht'
    rw [le_div_iff₀ hh]
    linarith only [ht']
  change _ ≤ B+K*D*(h+e)
  linarith only [aux]

theorem close_sample (hv : Amplitude V) (hr : 0 < R) (hm : mass V ≤ (1.1e-34 * R)^2)
    (hp : p ∈ domain) (hp' : p.1 ≤ 0.9443) (w : Point) (hw : ‖w‖ ≤ 4e-8) :
    ∃ y ∈ domain, ‖y - (p+(2*4e-8+8e-9,0)+w)‖ ≤ 1.2e-8 ∧ ‖V y‖ ≤ 4e-17*R := by
  have h := room hp (by norm_num) (show (0:ℝ) ≤ 8e-9 by norm_num) w hw
  have hb : mass V < (4e-9:ℝ)^4*(4e-17*R)^2/27 := by
    nlinarith only [hm,sq_pos_of_pos hr]
  obtain ⟨y,hy,hc,hs⟩ := sample hv (p := p+(2*4e-8+8e-9,0)+w)
    (by norm_num) (by linarith only [h.1]) (by linarith only [h.2.1,hp']) (by positivity) hb
  exact ⟨y,hy,by linarith only [hc],by rwa [Real.norm_eq_abs]⟩

include hc in
theorem first (hv : Amplitude V) (hr : 0 < R) (hm : mass V ≤ (1.1e-34 * R)^2)
    (hd : ∀ x ∈ domain, ‖iteratedFDeriv ℝ 2 V x‖ ≤ 0.01 * R)
    (hp : p ∈ domain) (hp' : p.1 ≤ 0.9443) :
    ‖fderiv ℝ V p‖ ≤ 5e-9*R := by
  have h := probe hc hp hv.1 (by norm_num) (show (0:ℝ) ≤ 8e-9 by norm_num)
    (by norm_num) (show 0 ≤ 0.01*R by positivity) (fun x hx => by
      rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
      exact hd _ hx) (close_sample hv hr hm hp hp')
  linarith only [h,hr]

include hc in
theorem second (hv : Amplitude V) (hr : 0 < R) (hm : mass V ≤ (1.1e-34 * R)^2)
    (hd : ∀ x ∈ domain, ‖iteratedFDeriv ℝ 2 V x‖ ≤ 0.01 * R)
    (ht : ∀ x ∈ domain, ‖iteratedFDeriv ℝ 3 V x‖ ≤ 100 * R)
    (hp : p ∈ domain) (hp' : p.1 ≤ 0.944) :
    ‖iteratedFDeriv ℝ 2 V p‖ ≤ 0.0025*R := by
  have h := probe hc hp (hv.1.fderiv_right (m := ∞) (by simp)) (show (0:ℝ) < 4e-6 by norm_num)
    (show (0:ℝ) ≤ 0 by norm_num) (show (0:ℝ) ≤ 0 by norm_num) (show 0 ≤ 100*R by positivity)
    (fun x hx => by
      rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
      exact ht _ hx) (B := 5e-9*R) (by
      intro w hw
      obtain ⟨hw₁,hw₂,_⟩ := room hp (by norm_num) (show (0:ℝ) ≤ 0 by norm_num) w hw
      have ha := show (p+(2*4e-6+0,0)+w).1 ≤ (0.9443:ℝ) by linarith
      exact ⟨p+(2*4e-6+0,0)+w,⟨by simpa using hw₁, by linarith⟩, by simp,
        first hc hv hr hm hd ⟨by simpa using hw₁,by linarith⟩ ha⟩)
  rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv] at h
  linarith only [h,hr]

include hc in
theorem value (hv : Amplitude V) (hr : 0 < R) (hm : mass V ≤ (1.1e-34 * R)^2)
    (hd : ∀ x ∈ domain, ‖iteratedFDeriv ℝ 2 V x‖ ≤ 0.01 * R)
    (hp : p ∈ domain) (hp' : p.1 ≤ 0.944) : ‖V p‖ ≤ 1e-15*R := by
  obtain ⟨x,hx,hdx,hx'⟩ := close_sample hv hr hm hp (by linarith) 0 (by norm_num)
  have he : ‖x-p‖ ≤ 1e-7 := by
    have hl := norm_sub_le_norm_sub_add_norm_sub x (p+(2*4e-8+8e-9,0)+0) p
    rw [add_zero,add_sub_cancel_left] at hl
    rw [show ‖((2*4e-8+8e-9:ℝ), (0:ℝ))‖ = 8.8e-8 by norm_num [Prod.norm_def]] at hl
    rw [add_zero] at hdx
    linarith
  have hy : Convex ℝ (domain ∩ Metric.closedBall p 1e-7) := hc.inter (convex_closedBall _ _)
  have hg := hy.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hv.1.differentiable (by simp) y)
    (C := 5e-9*R) (fun y (hy' : y ∈ domain ∩ Metric.closedBall p 1e-7) => first hc hv hr hm hd hy'.1 (by
      have hy'' := Metric.mem_closedBall.mp hy'.2
      rw [dist_eq_norm,Prod.norm_def,max_le_iff,Prod.fst_sub,Real.norm_eq_abs,abs_le] at hy''
      linarith))
    (show p ∈ domain ∩ Metric.closedBall p 1e-7 from ⟨hp,by norm_num⟩)
    (show x ∈ domain ∩ Metric.closedBall p 1e-7 from
      ⟨hx,Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])⟩)
  linarith only [norm_le_norm_add_norm_sub (V x) (V p),hx',hr,
    hg.trans (mul_le_mul_of_nonneg_left he (by positivity))]

end Submission.Lib.CliffordReflection.Core
