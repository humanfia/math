import Submission.Obl.Clifford__gaussianFirstBarrier.Verify
import Submission.Lib.CliffordStripVariation

/-! # A trial jet enclosure suffices to propagate the amplitude bound to the rim -/
open Set
open scoped ContDiff
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular (Function2 Jet dr dt jet)
open Submission.Lib.CliffordTriangle.Cylinder
open Submission.Lib.CliffordTriangle.Triangle (shape)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripVariation (line jet_const jet_line)
open Submission.Lib.CliffordThinTrial (Sharp)
open Submission.Lib.CliffordStripSeed (Seed)
open Submission.Lib.CliffordStripMaximum (region)
open Submission.Lib.CliffordStripModel.Scalar (shape_regular)
open Submission.Obl.Clifford__gaussianFirstBarrier.Arithmetic (Bounds)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Drive.Outer

variable {a f A : Function2} {b : Band} {r z ρ t : ℝ} {x : Pair}

def factor (ρ : ℝ) (x : Pair) := Real.exp (220 * (x.1-ρ))

theorem factor_jet (ρ : ℝ) (x : Pair) :
    jet (factor ρ) x = ⟨factor ρ x,220*factor ρ x,0,48400*factor ρ x,0,0⟩ := by
  have hd (y : Pair) := (Real.hasDerivAt_exp (220 * (y.1-ρ))).comp_hasFDerivAt y
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).sub_const ρ).const_mul 220)
  have hg (y v : Pair) : fderiv ℝ (factor ρ) y v = 220 * factor ρ y * v.1 := by
    change fderiv ℝ (Real.exp ∘ (fun p : Pair => 220 * (p.1-ρ))) y v = _
    rw [(hd y).fderiv]
    simp [factor]
    ring
  have hr : dr (factor ρ) = fun x => 220 * factor ρ x := by
    ext p
    rw [dr,hg,mul_one]
  have ht : dt (factor ρ) = fun _ => 0 := by
    ext p
    rw [dt,hg,mul_zero]
  have hv (v : Pair) : fderiv ℝ (dr (factor ρ)) x v = 48400 * factor ρ x * v.1 := by
    have hh : DifferentiableAt ℝ (factor ρ) x := (hd x).differentiableAt
    rw [hr,(hh.hasFDerivAt.const_mul 220).fderiv]
    simp [hg]
    ring
  simp only [jet,dr,dt] at hv ⊢
  simp only [hv,ht,hg,fderiv_const_apply,zero_apply]
  simp

theorem tilted (ha : Amplitude a) (hr : 0 < r) (hz : z ≤ 1) (c : ℝ) :
    jet (adjusted a ρ 220 c) (r,z) = move (jet (shape a) (r,z))
      (-1/(100-z)) (c * tilt ρ 220 (r,z)) := by
  let g : Function2 := (fun _ => 1) + (-1/100:ℝ) • Prod.snd
  have hg : ContDiff ℝ ∞ g := contDiff_const.add (contDiff_const.smul contDiff_snd)
  have hf : ContDiff ℝ ∞ (factor ρ) := by unfold factor; fun_prop
  have ht : tilt ρ 220 = fun x => factor ρ x * g x := by
    ext x
    simp [tilt,g,factor]
    ring
  rw [adjusted,jet_line (shape_regular ha.1 hr z) (regular ρ 220).contDiffAt,ht,
    jet_prod hf.contDiffAt hg.contDiffAt,factor_jet,
    show jet g (r,z) = _ from jet_line (F := fun _ => (1:ℝ)) contDiffAt_const
      (G := Prod.snd) contDiffAt_snd (-1/100),jet_snd,jet_const]
  have hz' : 100-z ≠ 0 := by linarith
  simp only [g,move,line,CliffordTriangle.Cylinder.prod,Jet.mk.injEq,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals first | trivial | ring1 | (field_simp; ring)

structure Enclosed (z : ℝ) (p : Jet) : Prop where
  amplitude : p.y ∈ Icc (96/100) (979/1000 + 14/100*(1-z*z))
  first : |p.a| ≤ 4/10
  slope : ∃ w ∈ Icc (-35/100:ℝ) (-5/100), p.b = z*w
  second : |p.c| ≤ 350
  mixed : |p.d| ≤ 40
  angular : |p.e| ≤ 14

def Verified (a : Function2) : Prop :=
  ∀ r ∈ Ioc (98/100:ℝ) 1, ∀ z ∈ Ioc (0:ℝ) 1, Enclosed z (jet (shape a) (r,z))

theorem parameters (hr : r ∈ Ioc (98/100:ℝ) 1) :
    radial 0 r ∈ Icc (0:ℝ) (16/10000) ∧
    driftR 0 r ∈ Icc (-2:ℝ) (-183/100) ∧ halfDeriv 0 r ∈ Icc (-1/10:ℝ) 0 := by
  have h₀ : 0 ≤ r := by linarith [hr.1]
  have h₁ := hr.2
  have h₂ : 0 ≤ 1-r := by linarith
  have h₃ : 1-r ≤ 2/100 := by linarith [hr.1]
  have h₄ : r^2 ≤ 1 := by nlinarith
  have h₅ : r^2 ≥ (98/100)^2 := pow_le_pow_left₀ (by norm_num) hr.1.le 2
  have h₆ := mul_le_mul h₁ h₃ h₂ (by norm_num)
  have h₇ := mul_le_mul h₆ h₃ h₂ (by norm_num)
  have h₈ := mul_le_mul h₄ h₃ h₂ (by norm_num)
  have h₉ := mul_le_mul h₈ h₃ h₂ (by norm_num)
  refine ⟨⟨radial_nn r,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · unfold radial
    linarith only [h₉]
  · unfold driftR
    linarith only [h₄,mul_nonneg h₀ h₂,mul_nonneg (mul_nonneg h₀ h₂) h₂]
  · unfold driftR
    linarith only [h₆,h₇,h₅]
  · unfold halfDeriv
    linarith only [h₈,mul_nonneg (mul_nonneg h₀ h₂) h₂]
  · unfold halfDeriv
    linarith only [mul_nonneg (mul_nonneg h₀ h₂) (show 0 ≤ 2*r-1 by linarith [hr.1])]

theorem test (h : Sharp a) (ha₀ : Seed a f) (he : Verified a) (ht : t ∈ Ioc (0:ℝ) 1)
    {K : ℝ} (hK : 2/10^27 ≤ K) : Test a f t (98/100) 220 K := by
  have ha := reference ha₀
  intro r hr z hz c hc hd
  have hr₀ : 0 < r := by linarith [hr.1]
  have hz' : |z| ≤ 1 := (abs_of_pos hz.1).trans_le hz.2
  rw [tilted ha.amplitude hr₀ hz.2]
  have hc' : 99/100 ≤ tilt (98/100) 220 (r,z) := by
    have hh := Real.one_le_exp_iff.mpr
      (show 0 ≤ 220 * (r-98/100) by linarith [hr.1])
    exact (by norm_num : (99:ℝ)/100 ≤ 1*(99/100)).trans
      (mul_le_mul hh (by dsimp; linarith [hz.2]) (by norm_num) (Real.exp_pos _).le)
  have hp : 0 < tilt (98/100) 220 (r,z) := lt_of_lt_of_le (by norm_num) hc'
  have hl : 1/10^27 < |c * tilt (98/100) 220 (r,z)| := by
    rw [abs_mul,abs_of_pos hp]
    exact lt_of_lt_of_le (by norm_num)
      (mul_le_mul (hK.trans hc.le) hc' (by norm_num) (abs_nonneg _))
  have hb := he r hr z hz
  obtain ⟨w,hw,hw'⟩ := hb.slope
  obtain ⟨hB,hD,hH⟩ := parameters hr
  refine pos_of_mul_pos_right ?_ hp.le
  rw [← mul_assoc, mul_comm (tilt _ _ _)]
  refine strict ha ⟨ht.1.le,ht.2⟩ ⟨hr₀,hr.2⟩ hz hw'
    (solved ha.amplitude ha.start hr₀ hr.2 hz')
    ⟨hB,hD,hH,⟨hz.1.le,hz.2⟩,hw,hb.amplitude,hb.first,hb.second,hb.mixed,hb.angular,hd,?_⟩
    (trial_size h ha₀ ⟨hr₀,hr.2⟩ hz) hl
  have h₀ : 0 < 100-z := by linarith [hz.2]
  rw [mem_Icc,le_div_iff₀ h₀,div_le_iff₀ h₀]
  constructor <;> linarith [hz.1,hz.2]

theorem diminish (h : Sharp a) (ha : Seed a f) (he : Verified a)
    (ht : t ∈ Ioc (0:ℝ) 1) (hA : Amplitude A) (hM : CliffordStripTrials.Margins (1/100) A)
    (hs : Solves 1 f t A) (hb : ∀ p ∈ domain, |(A-a) p| ≤ 1/10^6)
    (ho : ∀ p ∈ domain, p.1 ∈ Icc (0.9:ℝ) 0.98 → |(A-a) p| ≤ 2/10^20)
    (hr : r ∈ Icc (0.9:ℝ) 1) (hz : z ∈ Icc (-1:ℝ) 1) :
    |shape A (r,z)-shape a (r,z)| ≤ 5/10^18 := by
  have hi (u : ℝ) (hu : u ∈ Icc (0.9:ℝ) 0.98) (w : ℝ) (hw : w ∈ Icc (-1:ℝ) 1) :
      |shape A (u,w)-shape a (u,w)| ≤ 2/10^20 := by
    have h₀ : 0 ≤ u := by linarith [hu.1]
    have h₁ : u ≤ 1 := by linarith [hu.2]
    have hh : (u,u*w) ∈ domain :=
      ⟨by rw [abs_mul,abs_of_nonneg h₀]
          exact mul_le_of_le_one_right h₀ (abs_le.mpr hw),h₁⟩
    rw [shape,shape,← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.mpr h₁)).trans (ho _ hh hu)
  rcases le_total r (98/100) with h₀|h₀
  · exact (hi r ⟨hr.1,by linarith⟩ z hz).trans (by norm_num)
  have h₁ (w : ℝ) (hw : w ∈ Icc (-1:ℝ) 1) : |shape A (98/100,w)-shape a (98/100,w)| ≤
      3/10^20 * tilt (98/100) 220 (98/100,w) := by
    refine (hi _ (by norm_num) w hw).trans ?_
    simp only [tilt,sub_self,mul_zero,Real.exp_zero]
    linarith [hw.2]
  have hp : (r,z) ∈ region (98/100) := ⟨⟨h₀,hr.2⟩,hz⟩
  have hw := shape_bound hA h.amplitude hM hs (by norm_num) (by norm_num)
    h₁ hb (test h ha he ht (by norm_num)) hp
  have hu : Real.exp (220*(r-98/100)) ≤ 160 := by
    refine (Real.exp_le_exp.mpr (show 220*(r-98/100) ≤ (5:ℕ)*1 by
      norm_num; linarith [hr.2])).trans ?_
    rw [Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le (show Real.exp 1 ≤ 2.72 by
      linarith [Real.exp_one_lt_d9]) 5).trans (by norm_num)
  have hf : tilt (98/100) 220 (r,z) ≤ 160*(101/100) :=
    mul_le_mul hu (by linarith [hz.1]) (by linarith [hz.2]) (by norm_num)
  linarith only [hw,hf]

end Submission.Obl.Clifford__gaussianFirstBarrier.Drive.Outer
