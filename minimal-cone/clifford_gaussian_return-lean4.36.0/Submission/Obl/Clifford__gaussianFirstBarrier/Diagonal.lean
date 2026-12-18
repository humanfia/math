import Submission.Obl.Clifford__gaussianFirstBarrier.Vertex
import Submission.Obl.Clifford__gaussianFirstBarrier.Blend
import Submission.Lib.CliffordWindowChart
import Submission.Lib.CliffordStripContact

/-! ## A diagonal derivative maximum on the inner triangle -/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Function2 Jet jet dr dt)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive (Amplitude)
open Submission.Lib.CliffordStripCommute (dr_at dt_at)
open Submission.Lib.CliffordStripContact (norm_diag first)
open Submission.Lib.CliffordTriangle.Cylinder (D_split)
open Submission.Lib.CliffordSlicePositive (deriv_even)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
open Drive

variable {a A V f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {r q t σ s : ℝ}

def dx (V : Function2) (p : ℝ × ℝ) := dr V p + dt V p
def dy (V : Function2) (p : ℝ × ℝ) := dr V p - dt V p

theorem norm_eq (V : Function2) (p : ℝ × ℝ) :
    ‖fderiv ℝ V p‖ = max |dx V p| |dy V p| := by
  rw [norm_diag,Real.norm_eq_abs,Real.norm_eq_abs,
    show fderiv ℝ V p (1,1) = _ from D_split V (1,1) p,
    show fderiv ℝ V p (1,-1) = _ from D_split V (1,-1) p]
  simp [dx,dy,sub_eq_add_neg]

def patch (c : ℝ) : Set (ℝ × ℝ) := domain ∩ {p | |p.1-c| ≤ 0.0005}

theorem compact (c : ℝ) : IsCompact (patch c) :=
  Submission.Lib.CliffordWindowChart.compact.inter_right
    (isClosed_le ((continuous_fst.sub continuous_const).abs) continuous_const)

def κ (c : ℝ) := if c ≤ 0.0015 then (5e9 : ℝ) else 1e12
def μ (c : ℝ) := if c ≤ 0.0015 then (2e27 : ℝ) else 2e32
def loss (c : ℝ) := if c ≤ 0.0015 then (4e-9 : ℝ) else 2.8e-9
def level (c : ℝ) := if c ≤ 0.0015 then (1.8e-8 : ℝ) else 2.1e-8

variable {c : ℝ}

def prize (V : Function2) (c : ℝ) (p : ℝ × ℝ) := dx V p + κ c * V p
def extra (V : Function2) (c : ℝ) (p : ℝ × ℝ) := μ c/2 * (V p)^2 + 1e-12 * |p.2|
def cost (c : ℝ) (p : ℝ × ℝ) := 3.2 * (p.1-c)^2
def prizeAbs (V : Function2) (c : ℝ) (p : ℝ × ℝ) :=
  |prize V c p| + extra V c p - cost c p

def trial (V : Function2) (σ c : ℝ) (p : ℝ × ℝ) :=
  σ*prize V c p + μ c/2 * (V p)^2 - 3.2 * (p.1-c)^2

def tested (V : Function2) (σ c s : ℝ) (p : ℝ × ℝ) := trial V σ c p + 1e-12*s*p.2

theorem smooth_trial (ha : Amplitude V) (σ c : ℝ) : ContDiff ℝ ∞ (trial V σ c) := by
  have hr := contDiff_iff_contDiffAt.mpr fun _ => dr_at ha.1.contDiffAt
  have hq := contDiff_iff_contDiffAt.mpr fun _ => dt_at ha.1.contDiffAt
  have h := ha.1
  unfold trial prize dx
  fun_prop

theorem continuous_prize (c : ℝ) (ha : Amplitude V) : Continuous (prizeAbs V c) := by
  have hr := (contDiff_iff_contDiffAt.mpr fun _ => dr_at ha.1.contDiffAt).continuous
  have hq := (contDiff_iff_contDiffAt.mpr fun _ => dt_at ha.1.contDiffAt).continuous
  have h := ha.1.continuous
  unfold prizeAbs prize cost extra dx
  fun_prop

theorem symmetric (c : ℝ) (ha : Amplitude V) (p : ℝ × ℝ) :
    prizeAbs V c (p.1,-p.2) = |dy V p + κ c * V p| + extra V c p - cost c p := by
  obtain ⟨he,ho⟩ := deriv_even ha.1 ha.2 p.1 p.2
  simp only [prizeAbs,prize,dx,dy,extra,cost,he,ho,ha.2,abs_neg,sub_eq_add_neg]

theorem tilt_bound (ha : Control V) (hc : c ∈ Icc (0:ℝ) 0.93) (hp : p ∈ patch c) :
    |κ c*V p| ≤ loss c ∧ 0 ≤ extra V c p ∧ extra V c p ≤ 1e-9 := by
  have hq := hp.1.1.trans hp.1.2
  have hclose := abs_le.mp (show |p.1-c| ≤ 0.0005 from hp.2)
  have hr : p.1 ≤ 0.97 := by linarith [hc.2]
  by_cases he : c ≤ 0.0015
  · have h := ha.inner p hp.1 (by linarith)
    have hs : (V p)^2 ≤ (8e-19:ℝ)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    simp only [extra,κ,μ,loss,ite_eq_left he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<5e9)]
    exact ⟨by linarith,by positivity,by linarith⟩
  · have h := ha.middle p hp.1 ⟨by linarith,hr⟩
    have hs : (V p)^2 ≤ (2.8e-21:ℝ)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    simp only [extra,κ,μ,loss,ite_eq_right he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1e12)]
    exact ⟨by linarith,by positivity,by linarith⟩

theorem reflect (hp : p ∈ patch c) : (p.1,-p.2) ∈ patch c :=
  ⟨⟨by dsimp; rw [abs_neg]; exact hp.1.1,hp.1.2⟩,hp.2⟩

theorem witness (ha : Amplitude V) (hc : Control V) (hn : ¬ Central V) :
    ∃ c ∈ Icc (0:ℝ) 0.93, ∃ p ∈ patch c, 2.8e-8-loss c ≤ prizeAbs V c p := by
  unfold Central at hn
  push Not at hn
  obtain ⟨p,hp,hr,hh⟩ := hn
  have hx : p ∈ patch p.1 := ⟨hp,by norm_num⟩
  have hl : p.1 ∈ Icc (0:ℝ) 0.93 := ⟨(abs_nonneg _).trans hp.1,hr⟩
  obtain ⟨hv,he,_⟩ := tilt_bound hc hl hx
  have h₀ : cost p.1 p = 0 := by simp [cost]
  refine ⟨p.1,hl,?_⟩
  rw [norm_eq,lt_max_iff] at hh
  rcases hh with hh|hh
  · refine ⟨p,hx,?_⟩
    unfold prizeAbs prize
    rw [h₀]
    have h := abs_sub (dx V p+κ p.1*V p) (κ p.1*V p)
    rw [add_sub_cancel_right] at h
    linarith
  · refine ⟨_,reflect hx,?_⟩
    rw [symmetric _ ha,h₀]
    have h := abs_sub (dy V p+κ p.1*V p) (κ p.1*V p)
    rw [add_sub_cancel_right] at h
    linarith

theorem support (hm : IsMaxOn (prizeAbs V c) (patch c) p)
    (hr : |p.1-c| < 0.0005) (he : |prize V c p| = σ*prize V c p) (hσ : |σ| = 1)
    (hs : |s| = 1) (hq : |p.2| = s*p.2) :
    IsLocalMaxOn (tested V σ c s) domain p := by
  have ho : ∀ᶠ y in 𝓝 p, |y.1-c| < 0.0005 :=
    (continuous_fst.sub continuous_const).abs.continuousAt.eventually (gt_mem_nhds hr)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ho] with y hy hy'
  have ha := le_abs_self (σ*prize V c y)
  have ht := le_abs_self (s*y.2)
  rw [abs_mul,hσ,one_mul] at ha
  rw [abs_mul,hs,one_mul] at ht
  have hh : prizeAbs V c y ≤ prizeAbs V c p := hm ⟨hy,hy'.le⟩
  unfold prizeAbs extra cost at hh
  change tested _ _ _ _ _ ≤ tested _ _ _ _ _
  unfold tested trial
  linarith only [hh,he,hq,ha,ht]

theorem away (ha : Amplitude V) (hp : p ∈ domain) (hr : p.1 ∈ Ioo (0:ℝ) 0.95)
    (hm : ∀ s : ℝ, |s| = 1 → |p.2| = s*p.2 →
      IsLocalMaxOn (tested V σ c s) domain p) : p.2 ≠ 0 := by
  intro he
  have h (s : ℝ) (hs : |s| = 1) :
      s*(dt (trial V σ c) p + 1e-12*s) ≤ 0 := by
    have h₁ := smooth_trial ha σ c
    have h₂ : ContDiff ℝ ∞ (fun y : ℝ × ℝ => 1e-12*s*y.2) := by fun_prop
    have hu : ContDiffAt ℝ ∞ (tested V σ c s) p :=
      (h₁.add h₂).contDiffAt
    have hh := first (u := 0) (v := s) hp hu (hm s hs (by rw [he,abs_zero,mul_zero]))
      ⟨fun _ => le_rfl,fun h => by linarith [hr.1],fun h => by linarith [hr.1]⟩
    rw [zero_mul,zero_add,dt,show tested V σ c s =
        trial V σ c + (fun y => 1e-12*s*y.2) from rfl,
        fderiv_add (h₁.differentiable (by simp) _) (h₂.differentiable (by simp) _),
        add_apply] at hh
    have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul (1e-12*s)
    rw [hd.fderiv] at hh
    simpa only [dt,smul_apply,show (ContinuousLinearMap.snd ℝ ℝ ℝ) (0,1) = 1 from rfl,
      smul_eq_mul,mul_one] using hh
  linarith only [h 1 (by norm_num),h (-1) (by norm_num)]

structure Summit (V : Function2) (p : ℝ × ℝ) (σ s c : ℝ) : Prop where
  mem : p ∈ domain
  center : c ∈ Icc (0:ℝ) 0.93
  close : |p.1-c| < 0.0005
  radius : p.1 ∈ Ioo (0:ℝ) 0.95
  angle : p.2 ≠ 0
  sign : |σ| = 1
  side : |s| = 1
  points : |p.2| = s*p.2
  high : level c ≤ σ*dx V p
  ordered : 0 ≤ σ*dt V p
  other : |dy V p| ≤ σ*dx V p + 8e-9
  localMax : IsLocalMaxOn (tested V σ c s) domain p

theorem orient (x : ℝ) : ∃ s : ℝ, |s| = 1 ∧ |x| = s*x := by
  rcases le_total 0 x with h|h
  · exact ⟨1,by norm_num,by rw [abs_of_nonneg h,one_mul]⟩
  exact ⟨-1,by norm_num,by rw [abs_of_nonpos h,neg_one_mul]⟩

theorem locate (ha : Amplitude V) (hc : Control V)
    (hg : ∀ p ∈ domain, ‖fderiv ℝ V p‖ ≤ 5e-7)
    (hz : |dr V (0,0)| ≤ 1e-11 ∧ dt V (0,0) = 0)
    (hn : ¬ Central V) : ∃ p σ s c, Summit V p σ s c := by
  obtain ⟨c,hc',x,hx,hh⟩ := witness ha hc hn
  obtain ⟨p,hp,hm⟩ := (compact c).exists_isMaxOn ⟨x,hx⟩ (continuous_prize c ha).continuousOn
  obtain ⟨σ,hσ,he⟩ := orient (prize V c p)
  obtain ⟨s,hs,hsq⟩ := orient p.2
  obtain ⟨hv,_,ht⟩ := tilt_bound hc hc' hp
  have hl : 2.8e-8 - loss c ≤ prizeAbs V c p := hh.trans (hm hx)
  unfold prizeAbs at hl
  have hc₀ : 0 ≤ cost c p := by unfold cost; positivity
  have ha₀ := abs_add_le (dx V p) (κ c*V p)
  have hq := hg p hp.1
  rw [norm_eq,max_le_iff] at hq
  have hloss : loss c ≤ 4e-9 := by unfold loss; split <;> norm_num
  have hclose : |p.1-c| < 0.0005 := by
    by_contra! he'
    have hh' := pow_le_pow_left₀ (by norm_num) he' 2
    rw [sq_abs] at hh'
    unfold prize cost at hl
    linarith only [hl,ht,ha₀,hv,hq.1,hh',hloss]
  have hr : p.1 < 0.95 := by linarith [hc'.2,(abs_lt.mp hclose).2]
  have hu : level c ≤ σ*dx V p := by
    rw [he,prize,mul_add] at hl
    have he' := le_abs_self (σ*(κ c*V p))
    rw [abs_mul,hσ,one_mul] at he'
    have hlevel : level c ≤ 2.8e-8-2*loss c-1e-9 := by
      unfold level loss; split <;> norm_num
    linarith only [hl,he',hv,ht,hc₀,hlevel]
  have hp₀ : 0 < p.1 := by
    have h₀ := hp.1.1
    rcases ((abs_nonneg p.2).trans h₀).eq_or_lt with h|h
    · have he' : p = (0,0) := Prod.ext h.symm (abs_nonpos_iff.mp (h₀.trans_eq h.symm))
      have he'' := hu.trans (le_abs_self _)
      rw [abs_mul,hσ,one_mul,dx,he',hz.2,add_zero] at he''
      have hlevel : 1.8e-8 ≤ level c := by unfold level; split <;> norm_num
      linarith only [he'',hz.1,hlevel]
    exact h
  have hside : |dy V p+κ c*V p| ≤ σ*(dx V p+κ c*V p) := by
    have h : prizeAbs V c (p.1,-p.2) ≤ prizeAbs V c p := hm (reflect hp)
    rw [symmetric c ha,prizeAbs,he,prize] at h
    linarith only [h]
  have hb : 0 ≤ σ*dt V p := by
    have h := le_abs_self (σ*(dy V p+κ c*V p))
    rw [abs_mul,hσ,one_mul] at h
    unfold dx dy at hside
    unfold dy at h
    linarith only [h,hside]
  have hother : |dy V p| ≤ σ*dx V p+8e-9 := by
    have hd := abs_sub (dy V p+κ c*V p) (κ c*V p)
    rw [add_sub_cancel_right] at hd
    have he' := le_abs_self (σ*(κ c*V p))
    rw [abs_mul,hσ,one_mul] at he'
    linarith only [he',hv,hside,hd,hloss]
  have htest := fun s => support (s := s) hm hclose he hσ
  exact ⟨p,σ,s,c,hp.1,hc',hclose,⟨hp₀,hr⟩,away ha hp.1 ⟨hp₀,hr⟩ htest,
    hσ,hs,hsq,hu,hb,hother,htest s hs hsq⟩

theorem central (h : Prepared a f A t) (hf : ∀ p, |f p| ≤ 2/10^30 * |p.2|)
    (hn : ∀ p σ s c, Summit (A-a) p σ s c → False) : Central (A-a) := by
  by_contra hh
  obtain ⟨p,σ,s,c,hm⟩ := locate (Band.difference h.seed.amplitude h.amp) h.small
    (fun _ hp => narrow h.fits hp) (tip h hf) hh
  exact hn p σ s c hm

end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
