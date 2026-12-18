import Submission.Lib.CliffordStripMass

/-! # Excluding interior gradient peaks from the drive mass

A strip rectangle centered on each test point gives a better lower bound
for the mass away from the axis. Use a centered difference with the third
derivative remainder to estimate the derivative in the full max norm.
-/

open MeasureTheory Set Filter
open scoped ContDiff
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStripMass (Point density integrable mass_eq density_nonneg weight_lower)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordWindow (strip)
open Submission.Lib.CliffordEnergy (strip_measurable strip_subset)
noncomputable section
set_option autoImplicit false
namespace Submission.Obl.Clifford__gaussianDriveEnergy.Core

variable {p u : Point} {d a C S : ℝ} {V : Point → ℝ}

def box (p : Point) (d : ℝ) : Set Point :=
  Ioo (p.1-d/2) (p.1+d/2) ×ˢ Ioo (p.2/p.1-d/2) (p.2/p.1+d/2)

theorem volume_box (hd : 0 ≤ d) : volume.real (box p d) = d^2 := by
  change (volume.prod volume).real _ = _
  rw [box,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
  change volume.real _ * volume.real _ = _
  rw [Real.volume_real_Ioo,Real.volume_real_Ioo,show p.1+d/2-(p.1-d/2) = d by ring,
    show p.2/p.1+d/2-(p.2/p.1-d/2) = d by ring,max_eq_left hd,sq]

theorem geometry (hd : 0 < d) (he : |p.2| + d ≤ p.1) (hr : p.1 + d/2 ≤ 17/18)
    (hu : u ∈ box p d) :
    u ∈ strip ∧ u.1 ≤ 17/18 ∧ (u.1,u.1*u.2) ∈ domain ∧
      ‖(u.1,u.1*u.2) - p‖ ≤ d ∧ |p.2| - d ≤ |u.1*u.2| := by
  obtain ⟨⟨hu₁,hu₂⟩,hv₁,hv₂⟩ := hu
  have hp : 0 < p.1 := by linarith [abs_nonneg p.2]
  have hz : |p.2/p.1| ≤ 1 - d/2 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    nlinarith
  have h₁ : u.1 ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith [abs_nonneg p.2]
  have h₂ : u.2 ∈ Ioo (-1:ℝ) 1 := by constructor <;> linarith [abs_le.mp hz]
  have h₃ : |u.2| ≤ 1 := abs_le.mpr ⟨h₂.1.le,h₂.2.le⟩
  have hg : |u.1-p.1| ≤ d/2 := abs_le.mpr (by constructor <;> linarith)
  have ht : |u.2-p.2/p.1| ≤ d/2 := abs_le.mpr (by constructor <;> linarith)
  have hq : |u.1*u.2-p.2| ≤ d := by
    apply (abs_sub_le _ (p.1*u.2) _).trans
    nth_rw 1 [← sub_mul]
    rw [show p.1*u.2-p.2 = p.1*(u.2-p.2/p.1) by rw [mul_sub,mul_div_cancel₀ _ hp.ne'],
      abs_mul,abs_mul,abs_of_pos hp]
    calc
      _ ≤ d/2*1+1*(d/2) := by gcongr; linarith
      _ = _ := by ring
  refine ⟨⟨h₁,h₂⟩,by linarith,⟨?_,h₁.2.le⟩,?_,?_⟩
  · change |u.1*u.2| ≤ u.1
    rw [abs_mul,abs_of_pos h₁.1]
    exact mul_le_of_le_one_right h₁.1.le h₃
  · rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
    exact ⟨hg.trans (by linarith),hq⟩
  · rw [abs_sub_comm] at hq
    linarith only [hq,abs_sub_abs_le_abs_sub p.2 (u.1*u.2)]

theorem sample (hv : Amplitude V) (hd : 0 < d) (ha : 0 ≤ a) (hs : 0 ≤ S)
    (hq : a+d ≤ |p.2|) (he : |p.2|+d ≤ p.1) (hr : p.1+d/2 ≤ 17/18)
    (hm : mass V < d^2 * (1/27 * (a*S)^2)) :
    ∃ y ∈ domain, ‖y-p‖ ≤ d ∧ ‖V y‖ ≤ S := by
  by_contra! h
  have hsub : box p d ⊆ strip := fun _ hu => (geometry hd he hr hu).1
  have hb (x : Point) (hx : x ∈ box p d) : 1/27 * (a*S)^2 ≤ density V x := by
    obtain ⟨hu,ht,hx',hc,ha'⟩ := geometry hd he hr hx
    have h₁ := weight_lower hu.1.1.le ht
    have h₂ := (h _ hx' hc).le
    rw [Real.norm_eq_abs] at h₂
    refine mul_le_mul h₁ (sq_le_sq.mpr ?_) (sq_nonneg _) ((by norm_num : (0:ℝ) ≤ 1/27).trans h₁)
    rw [abs_of_nonneg (mul_nonneg ha hs),abs_mul]
    exact mul_le_mul (by linarith) h₂ hs (abs_nonneg _)
  have hi := integrable hv.1.continuous
  have hf : volume (box p d) ≠ ⊤ :=
    ((measure_mono (hsub.trans strip_subset)).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  have hl := setIntegral_mono_on (integrableOn_const hf) (hi.mono_set hsub)
    (measurableSet_Ioo.prod measurableSet_Ioo) hb
  have hu := setIntegral_mono_set hi
    ((ae_restrict_mem strip_measurable).mono (fun _ hx => density_nonneg V hx))
    (Eventually.of_forall hsub)
  rw [mass_eq] at hm
  rw [setIntegral_const,smul_eq_mul,volume_box hd.le] at hl
  exact hm.not_ge (hl.trans hu)

theorem value (hc : Convex ℝ domain) (hv : Amplitude V) (hs : Slow V) (hm : mass V ≤ 7/10^36)
    (hd : 0 < d) (ha : 0 ≤ a) (hS : 0 ≤ S) (hcst : 7/10^36 < d^2 * (1/27 * (a*S)^2))
    (hq : a+d ≤ |p.2|) (he : |p.2|+d ≤ p.1) (hr : p.1+d/2 ≤ 17/18) :
    ‖V p‖ ≤ S+5e-7*d := by
  obtain ⟨y,hy,hd',hy'⟩ := sample hv hd ha hS hq he hr (hm.trans_lt hcst)
  have hB (x) (hx : x ∈ domain) : ‖fderiv ℝ V x‖ ≤ 5e-7 := by
    rw [← norm_iteratedFDeriv_one]
    exact (hs 1 (by decide) x hx).trans (by norm_num [allowance])
  have hp : p ∈ domain := ⟨by linarith,by linarith⟩
  have h := hc.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hv.1.differentiable (by simp) x) hB hp hy
  linarith only [hd',h,hy',norm_le_norm_add_norm_sub (V y) (V p)]

def line (p v : Point) (t : ℝ) := p+t • v

theorem line_deriv (p v : Point) (t : ℝ) : HasDerivAt (line p v) v t := by
  simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const v).const_add p)

def sec (V : Point → ℝ) (p v w : Point) := fderiv ℝ (fderiv ℝ V) p v w

theorem sec_bound (hc : Convex ℝ domain) (hv : Amplitude V) (hs : Slow V)
    {v w : Point} (hn : ‖v‖ = 1) (hw : ‖w‖ = 1) (hp : p ∈ domain) (hu : u ∈ domain) :
    ‖sec V u v w - sec V p v w‖ ≤ 50*‖u-p‖ := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ V)) :=
    (hv.1.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  have hB (x) (hx : x ∈ domain) : ‖iteratedFDeriv ℝ 1 (fderiv ℝ (fderiv ℝ V)) x‖ ≤ 50 := by
    rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
    exact (hs 3 le_rfl x hx).trans (by norm_num [allowance])
  simp only [norm_iteratedFDeriv_one] at hB
  let L := fderiv ℝ (fderiv ℝ V) u - fderiv ℝ (fderiv ℝ V) p
  have hu' : ‖L‖ ≤ 50*‖u-p‖ :=
    hc.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hf.differentiable (by simp) x) hB hp hu
  have h₁ := L.le_opNorm v
  have h₂ := (L v).le_opNorm w
  rw [hn,mul_one] at h₁
  rw [hw,mul_one] at h₂
  exact h₂.trans (h₁.trans hu')

theorem direction (hc : Convex ℝ domain) (hv : Amplitude V) (hs : Slow V)
    {v w : Point} (hn : ‖v‖ = 1) (hw : ‖w‖ = 1) (hd : 0 ≤ d) (hp : ∀ t ∈ Icc 0 d, line p v t ∈ domain) :
    ∀ t ∈ Icc (0:ℝ) d, ‖fderiv ℝ V (line p v t) w - fderiv ℝ V p w - t*sec V p v w‖ ≤ 25*t^2 := by
  let g (t : ℝ) := fderiv ℝ V (line p v t) w
  let H (t : ℝ) := sec V (line p v t) v w
  have lp : line p v 0 = p := by simp [line]
  have h₀ : p ∈ domain := lp ▸ hp 0 ⟨le_rfl,hd⟩
  have hg (t : ℝ) : HasDerivAt g (H t) t := by
    have hf := (hv.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (line p v t)
    simpa only [map_zero,add_zero] using!
      (hf.hasFDerivAt.comp_hasDerivAt t (line_deriv p v t)).clm_apply (hasDerivAt_const t w)
  let F (t : ℝ) := g t - g 0 - t*sec V p v w
  have hF (t : ℝ) : HasDerivAt F (H t - sec V p v w) t := by
    simpa only [one_mul] using! ((hg t).sub_const (g 0)).sub
      ((hasDerivAt_id' t).mul_const (sec V p v w))
  have hB (t : ℝ) : HasDerivAt (fun x : ℝ => 25*x^2) (50*t) t :=
    (((hasDerivAt_id' t).fun_pow 2).const_mul 25).congr_deriv (by ring)
  have hE (t) (ht : t ∈ Icc 0 d) : ‖F t‖ ≤ 25*t^2 := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun x _ => (hF x).continuousAt.continuousWithinAt)
      (fun x _ => (hF x).hasDerivWithinAt) (by simp [F]) hB ?_ ht
    intro x hx
    have h := sec_bound hc hv hs hn hw h₀ (hp x ⟨hx.1,hx.2.le⟩)
    simpa only [H,line,add_sub_cancel_left,norm_smul,hn,mul_one,
      Real.norm_of_nonneg hx.1] using h

  simpa only [F,g,lp] using hE

theorem taylor (hc : Convex ℝ domain) (hv : Amplitude V) (hs : Slow V)
    {v : Point} (hn : ‖v‖ = 1) (hd : 0 ≤ d) (hp : ∀ t ∈ Icc 0 d, line p v t ∈ domain) :
    ‖V (line p v d) - V p - d*fderiv ℝ V p v - d^2/2*sec V p v v‖ ≤ 50*d^3/6 := by
  let g (t : ℝ) := fderiv ℝ V (line p v t) v
  have lp : line p v 0 = p := by simp [line]
  let F (t : ℝ) := g t - g 0 - t*sec V p v v
  have hE (t) (ht : t ∈ Icc 0 d) : ‖F t‖ ≤ 25*t^2 := by
    simpa only [F,g,lp] using direction hc hv hs hn hn hd hp t ht
  let R (t : ℝ) := V (line p v t) - V p - t*g 0 - t^2/2*sec V p v v
  have hR (t : ℝ) : HasDerivAt R (F t) t := by
    have h₁ : HasDerivAt (fun x => V (line p v x)) (g t) t :=
      (hv.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (line_deriv p v t)
    have h₂ := (((hasDerivAt_id' t).fun_pow 2).div_const 2).mul_const (sec V p v v)
    exact ((((h₁.sub_const (V p)).sub ((hasDerivAt_id' t).mul_const (g 0))).sub h₂)).congr_deriv
      (by dsimp only [F]; ring)
  have hD (t : ℝ) : HasDerivAt (fun x : ℝ => 50*x^3/6) (25*t^2) t :=
    ((((hasDerivAt_id' t).fun_pow 3).const_mul 50).div_const 6).congr_deriv (by ring)
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun x _ => (hR x).continuousAt.continuousWithinAt)
    (fun x _ => (hR x).hasDerivWithinAt) (by simp [R,lp]) hD
    (fun x hx => hE x ⟨hx.1,hx.2.le⟩) (right_mem_Icc.mpr hd)
  simpa only [R,g,lp] using h

/-- Physical triangle points at which both symmetric probes lie in the sampling zone. -/
def core : Set Point :=
  {p | 0.0142 ≤ |p.2| ∧ |p.2|+0.00033 ≤ p.1 ∧ p.1 ≤ 0.944}

theorem line_control {r : ℝ} (hc : Convex ℝ domain) (hv : Amplitude V) (hs : Slow V)
    (hm : mass V ≤ 7/10^36) (hd : 0 < d) (ha : 0 ≤ a) (hS : 0 ≤ S)
    (hcst : 7/10^36 < d^2 * (1/27 * (a*S)^2)) (h : 0 < r)
    (hq : a+d+r ≤ |p.2|) (he : |p.2|+d+2*r ≤ p.1) (hr : p.1+d/2+r ≤ 17/18)
    (v : Point) (hn : ‖v‖ = 1) :
    ‖V p + r*fderiv ℝ V p v + r^2/2*sec V p v v‖ ≤ S+5e-7*d+50*r^3/6 := by
  have ht (t : ℝ) (ht : t ∈ Icc (0:ℝ) r) :
      line p v t ∈ domain ∧ ‖V (line p v t)‖ ≤ S+5e-7*d := by
    let y := line p v t
    have hy : ‖y-p‖ ≤ r := by
      simpa only [y,line,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1,hn,mul_one]
        using ht.2
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hy
    change |y.1-p.1| ≤ r ∧ |y.2-p.2| ≤ r at hy
    have hy₁ : a+d ≤ |y.2| := by
      linarith only [hq,hy.2,abs_sub_abs_le_abs_sub p.2 y.2,abs_sub_comm p.2 y.2]
    have hy₂ : |y.2|+d ≤ y.1 := by
      linarith only [he,hy.2,abs_sub_abs_le_abs_sub y.2 p.2,(abs_le.mp hy.1).1]
    have hy₃ : y.1+d/2 ≤ 17/18 := by linarith only [hr,(abs_le.mp hy.1).2]
    exact ⟨⟨by change |y.2| ≤ y.1; linarith,by change y.1 ≤ 1; linarith⟩,
      value hc hv hs hm hd ha hS hcst hy₁ hy₂ hy₃⟩
  have h₁ := taylor hc hv hs hn h.le (fun t h => (ht t h).1)
  have h' := (ht _ (right_mem_Icc.mpr h.le)).2
  simp only [Real.norm_eq_abs,abs_le] at h₁ h' ⊢
  constructor <;> linarith only [h₁,h']


theorem gradient_of_box {r : ℝ} (hc : Convex ℝ domain) (hv : Amplitude V) (hs : Slow V)
    (hm : mass V ≤ 7/10^36) (hd : 0 < d) (ha : 0 ≤ a) (hS : 0 ≤ S)
    (hcst : 7/10^36 < d^2 * (1/27 * (a*S)^2)) (h : 0 < r)
    (hq : a+d+r ≤ |p.2|) (he : |p.2|+d+2*r ≤ p.1) (hr : p.1+d/2+r ≤ 17/18)
    (hC : 0 ≤ C) (hL : S+5e-7*d+50*r^3/6 ≤ r*C) :
    ‖fderiv ℝ V p‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro v hn
  have ht := line_control hc hv hs hm hd ha hS hcst h hq he hr
  have h₁ := ht v hn
  have h₂ := ht (-v) ((norm_neg v).trans hn)
  have hh : sec V p (-v) (-v) = sec V p v v := by simp [sec]
  rw [hh,map_neg] at h₂
  simp only [Real.norm_eq_abs,abs_le] at h₁ h₂ ⊢
  constructor <;> apply le_of_mul_le_mul_left _ h <;> linarith only [h₁,h₂,hL]

/-- Under the normalization from StripMass, no first derivative peak
occurs in the core. The sampled values need no sign condition. -/
theorem gradient (hc : Convex ℝ domain) (hv : Amplitude V) (hs : Slow V)
    (hm : mass V ≤ 7/10^36) (hp : p ∈ core) :
    ‖iteratedFDeriv ℝ 1 V p‖ ≤ 4.85e-7 := by
  rw [norm_iteratedFDeriv_one]
  obtain ⟨hq,he,hr⟩ := hp
  exact gradient_of_box hc hv hs hm (show (0:ℝ) < 0.000045 by norm_num)
    (show (0:ℝ) ≤ 0.014 by norm_num) (show (0:ℝ) ≤ 2.25e-11 by norm_num)
    (by norm_num) (show (0:ℝ) < 0.00014 by norm_num)
    (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)

/-- Smaller region in which the gradient bound controls the Hessian too. -/
def inner : Set Point :=
  {p | 0.1103 ≤ |p.2| ∧ |p.2|+0.00042 ≤ p.1 ∧ p.1 ≤ 0.944}

theorem inner_gradient (hc : Convex ℝ domain) (hv : Amplitude V) (hs : Slow V)
    (hm : mass V ≤ 7/10^36) (hp : p ∈ inner) (hu : ‖u-p‖ ≤ 0.0001) :
    u ∈ domain ∧ ‖fderiv ℝ V u‖ ≤ 2.44e-7 := by
  obtain ⟨hq,he,hr⟩ := hp
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hu
  change |u.1-p.1| ≤ 0.0001 ∧ |u.2-p.2| ≤ 0.0001 at hu
  have hu₁ : 0.1102 ≤ |u.2| := by
    linarith only [hq,hu.2,abs_sub_abs_le_abs_sub p.2 u.2,abs_sub_comm p.2 u.2]
  have hu₂ : |u.2|+0.00022 ≤ u.1 := by
    linarith only [he,hu.2,abs_sub_abs_le_abs_sub u.2 p.2,(abs_le.mp hu.1).1]
  have hu₃ : u.1 ≤ 0.9441 := by linarith only [hr,(abs_le.mp hu.1).2]
  refine ⟨⟨by linarith,by linarith⟩,?_⟩
  exact gradient_of_box hc hv hs hm (show (0:ℝ) < 0.000016 by norm_num)
    (show (0:ℝ) ≤ 0.11 by norm_num) (show (0:ℝ) ≤ 8e-12 by norm_num)
    (by norm_num) (show (0:ℝ) < 0.0001 by norm_num)
    (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)

theorem hessian (hc : Convex ℝ domain) (hv : Amplitude V) (hs : Slow V)
    (hm : mass V ≤ 7/10^36) (hp : p ∈ inner) :
    ‖iteratedFDeriv ℝ 2 V p‖ ≤ 0.00494 := by
  have hk (v w : Point) (hn : ‖v‖ = 1) (hw : ‖w‖ = 1) :
      ‖fderiv ℝ V p w + 0.0001 * sec V p v w‖ ≤ 4.94e-7 := by
    have ht (t) (ht : t ∈ Icc (0:ℝ) 0.0001) : ‖line p v t-p‖ ≤ 0.0001 := by
      simpa only [line,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1,hn,mul_one]
        using ht.2
    have h : (0.0001:ℝ) ∈ Icc 0 0.0001 := by norm_num
    have hu := (inner_gradient hc hv hs hm hp (ht _ h)).2
    have ha := direction hc hv hs hn hw h.1
      (fun x hx => (inner_gradient hc hv hs hm hp (ht x hx)).1) _ h
    have hb := (fderiv ℝ V (line p v 0.0001)).le_opNorm w
    rw [hw,mul_one] at hb
    have hb' := hb.trans hu
    simp only [Real.norm_eq_abs,abs_le] at ha hb' ⊢
    constructor <;> linarith only [ha,hb']
  rw [show (2:ℕ) = 1+1 by rfl,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num)
  intro v hn
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num)
  intro w hw
  have h₁ := hk v w hn hw
  have h₂ := hk (-v) w ((norm_neg v).trans hn) hw
  have he : sec V p (-v) w = -(sec V p v w) := by simp [sec]
  rw [he] at h₂
  change ‖sec V p v w‖ ≤ _
  simp only [Real.norm_eq_abs,abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

open Submission.Lib.CliffordStripMass (inside Peak)

/-- Counterexample required to block the Gaussian step, given the
scaled mass bound at all drive speeds. -/
theorem obstruction (hc : Convex ℝ domain) {k : ℕ} {f A : Point → ℝ} {t : ℝ}
    (hm : ∀ {U d}, Linearized k f t A U d → mass U ≤ 7/10^36*d^2)
    (hl : Linearized k f t A V 1) (h : ¬ Slow V) :
    ∃ d ∈ Ioo (0:ℝ) 1, ∃ U, Linearized k f t A U d ∧ mass U ≤ 7/10^36*d^2 ∧
      Slow U ∧ (∀ y ∈ domain, ‖U y‖ ≤ 3.53e-8) ∧
      (∀ y ∈ inside 0.004 0.058, ‖U y‖ ≤ 4.3e-9) ∧
      (∀ x ∈ core, ‖iteratedFDeriv ℝ 1 U x‖ ≤ 4.85e-7) ∧
      (∀ x ∈ inner, ‖iteratedFDeriv ℝ 2 U x‖ ≤ 0.00494) ∧
      ∃ x ∈ domain, (Peak U 1 x ∧ x ∉ core) ∨ (Peak U 2 x ∧ x ∉ inner) ∨ Peak U 3 x := by
  obtain ⟨d,hd,U,hu,_,hs,h₀,h₁,j,hj,x,hx,hp⟩ :=
    Lib.CliffordStripMass.obstruction hc hl ((hm hl).trans (by norm_num)) h
  have hU : mass U ≤ 7/10^36 := (hm hu).trans
    (mul_le_of_le_one_right (by norm_num) (by nlinarith [hd.1,hd.2]))
  have hg (y) (hy : y ∈ core) := gradient hc hu.1 hs hU hy
  have hh (y) (hy : y ∈ inner) := hessian hc hu.1 hs hU hy
  refine ⟨d,hd,U,hu,hm hu,hs,h₀,h₁,hg,hh,x,hx,?_⟩
  obtain ⟨hl',hr'⟩ := hj
  interval_cases j
  · refine .inl ⟨hp,fun hq => ?_⟩
    have ht := (hp.1.ge.trans (hg x hq))
    norm_num [allowance] at ht
  · refine .inr (.inl ⟨hp,fun hq => ?_⟩)
    have ht := (hp.1.ge.trans (hh x hq))
    norm_num [allowance] at ht
  · exact .inr (.inr hp)

end Submission.Obl.Clifford__gaussianDriveEnergy.Core
