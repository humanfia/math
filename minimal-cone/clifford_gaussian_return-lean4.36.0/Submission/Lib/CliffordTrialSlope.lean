-- Adapted from: here:o074
import Submission.Lib.CliffordTrialSlope.Table
import Submission.Lib.CliffordTrialSlope.RadialDeriv
import Submission.Lib.CliffordTrialSlope.FixedSmooth

/-! # A strict slope estimate on the thin collar for the Gaussian trial -/

open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordJetTable (Fits)
open Submission.Lib.CliffordAngular.Angular (dr dt Function2)
open Submission.Lib.CliffordJetWindow (radius_onto derivR derivZ squared_deriv square)
open Submission.Lib.CliffordTrialChart (K X Model pull range_band in_band)
open Submission.Lib.CliffordTriangle.Triangle (time)
open Submission.Lib.CliffordTriangle.Cylinder (D_split D)
open Submission.Lib.CliffordFixed (U)
open Submission.Lib.CliffordThinTrial (time_partial)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordStripTrials (domain)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordTrialSlope.Slope
open Lift (R v k' J R_deriv narrow K_wide J_pos K_deriv k'_range)

variable {s z : ℝ} {a g : Function2}

theorem inside (hs : s ∈ Icc (0:ℝ) 1) (hz : |z| ≤ 1) :
    (s,s*z) ∈ interior band := by
  apply in_band
  · change |s*z| < s + _
    rw [abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_right hs.1 hz).trans_lt (by norm_num)
  · dsimp
    linarith [hs.2]

theorem K_ge (hs : s ∈ Icc (0:ℝ) 1) : 1 ≤ K s := by
  have hl : 1 ≤ v s := by delta v; linarith [hs.1]
  have hu : v s ≤ 5/2 := by delta v; linarith [hs.2]
  change 1 ≤ s + 32*(1-s)/(5*v s^2)
  have h : 0 < v s := by linarith
  rw [add_comm,← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  have hq : 0 ≤ 32 - 5*v s^2 := by nlinarith
  linarith only [mul_nonneg (sub_nonneg.mpr hs.2) hq]

theorem value (ha : Model g a) (h : (s,s*z) ∈ band) :
    a (R s,R s*z) = √(K s)*pull g (s,z^2) := by
  have he := ha.value (s,s*z) h
  change a (s/K s,s*z/K s) = √(K s)*g (s,(s*z)^2) at he
  rw [mul_div_right_comm,mul_pow] at he
  exact he

set_option maxHeartbeats 600000 in
theorem derivatives (ha : Model g a) (hg : Differentiable ℝ (pull g))
    (hs : s ∈ Icc (0:ℝ) 1) (hz : |z| ≤ 1) :
    let f := pull g (s,z^2)
    let b := f + 2*z^2*dt (pull g) (s,z^2)
    let c := (f + K s/J s*(f+2*s*dr (pull g) (s,z^2)))/2
    let p := (R s,R s*z)
    dt (time a) p = √(K s)*b ∧ dr (time a) p = z*√(K s)*(c-b) := by
  have hb := inside hs hz
  have hs' : s ∈ Lift.wide := narrow (range_band (interior_subset hb))
  have hk := K_wide hs'
  have hj := J_pos hs'
  have hpos := Real.sqrt_pos.mpr hk
  have hu := (ha.amplitude.1.differentiable (by simp) (R s,R s*z)).hasFDerivAt
  have hr := R_deriv hs'
  have e₁ : (fun t => a (R s,R s*t)) =ᶠ[𝓝 z] fun t => √(K s)*pull g (s,t^2) := by
    have h : Continuous (fun t : ℝ => (s,s*t)) := by fun_prop
    filter_upwards [h.continuousAt (mem_interior_iff_mem_nhds.mp hb)] with t ht
    exact value ha ht
  have e₂ : (fun t => a (R t,R t*z)) =ᶠ[𝓝 s] fun t => √(K t)*pull g (t,z^2) := by
    have h : Continuous (fun t : ℝ => (t,t*z)) := by fun_prop
    filter_upwards [h.continuousAt (mem_interior_iff_mem_nhds.mp hb)] with t ht
    exact value ha ht
  have ez := hu.comp_hasDerivAt z
    ((hasDerivAt_const z (R s)).prodMk ((hasDerivAt_id' z).const_mul (R s)))
  have dz := ez.unique ((((derivZ (F := pull g) (r := s) (z := z^2) (hg (s,z^2))).comp (h₂ := fun t => pull g (s,t)) (h := fun t : ℝ => t^2) z (squared_deriv z)).const_mul
    (√(K s))).congr_of_eventuallyEq e₁)
  have es := hu.comp_hasDerivAt s (hr.prodMk (hr.mul_const z))
  have ds := es.unique ((((K_deriv hs').sqrt hk.ne').fun_mul
    (derivR (hg (s,z^2)))).congr_of_eventuallyEq e₂)
  change D a (0,R s*1) (R s,R s*z) = _ at dz
  change D a (J s/K s^2,J s/K s^2*z) (R s,R s*z) = _ at ds
  rw [D_split] at ds dz
  simp only [mul_one,zero_mul,zero_add] at ds dz
  dsimp only
  constructor
  · rw [time_partial ha.amplitude,value ha (interior_subset hb)]
    linear_combination z*dz
  have hdr : dr (time a) (R s,R s*z) = R s*z*dr a (R s,R s*z) := by
    have h := hasFDerivAt_snd (𝕜 := ℝ) |>.fun_mul hu
    delta dr time
    rw [h.fderiv]
    simp
  rw [hdr]
  have eq : K s = J s + s*k' s := (sub_add_cancel ..).symm
  calc
    _ = z * (s*K s/J s) * (k' s/(2*√(K s))*pull g (s,z^2) +
        √(K s)*dr (pull g) (s,z^2)) - z*z * (√(K s) *
          (dt (pull g) (s,z^2) * (2*z))) := by
      rw [← ds,← dz]
      delta R
      field_simp
      ring
    _ = _ := by
      field_simp
      rw [Real.sq_sqrt hk.le]
      linear_combination -z*K s*pull g (s,z^2)*eq

theorem from_square (ha : Model g a) (hg : Differentiable ℝ (pull g))
    (hf : Fits (pull g)) (hs : s ∈ Icc (0:ℝ) 1) (hz : |z| ≤ 1) :
    109/100 + |dr (time a) (R s,R s*z)| ≤ 2*dt (time a) (R s,R s*z) := by
  have hs' : s ∈ Lift.wide := narrow (range_band (interior_subset (inside hs hz)))
  have hk := K_wide hs'
  have hj := J_pos hs'
  have hn : k' s ≤ 0 := (k'_range (interior_subset (inside hs hz))).2
  have ht : K s/J s ∈ Icc (0:ℝ) 1 := by
    refine ⟨by positivity,(div_le_one hj).mpr ?_⟩
    delta J
    linarith [mul_nonpos_of_nonneg_of_nonpos hs.1 hn]
  have h := gradient hf hs (square hz) ht
  obtain ⟨e₁,e₂⟩ := derivatives ha hg hs hz
  rw [e₁,e₂,mul_assoc z,abs_mul]
  apply (add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hz)).trans
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  dsimp only at h
  linarith only [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (K s)),
    Real.one_le_sqrt.mpr (K_ge hs)]

theorem physical (ha : Model U a) (hf : Fits (pull U)) :
    ∀ p ∈ domain, 109/100 + |dr (time a) p| ≤ 2*dt (time a) p := by
  rintro ⟨r,q⟩ ⟨hq,hr⟩
  change |q| ≤ r at hq
  change r ≤ 1 at hr
  have hd := pull_smooth.differentiable (by simp)
  rcases ((abs_nonneg q).trans hq).eq_or_lt with he|hp
  · subst r
    obtain rfl : q = 0 := abs_nonpos_iff.mp hq
    simpa only [R,zero_div,zero_mul] using
      from_square ha hd hf (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) (z := 0) (by norm_num)
  have hz : |q/r| ≤ 1 := by rwa [abs_div,abs_of_pos hp,div_le_one hp]
  obtain ⟨s,hs,he⟩ := radius_onto hp hr
  have er : R s = r := (radius_eq hs).symm.trans he
  simpa only [er,mul_div_cancel₀ _ hp.ne'] using
    from_square ha hd hf ⟨hs.1.le,hs.2⟩ hz

open Submission.Lib.CliffordThinTrial (collar)

theorem collar_convex : Convex ℝ collar := by
  intro x hx y hy a b ha hb e
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hy₁,hy₂⟩ := hy
  change |a*x.2+b*y.2| < a*x.1+b*y.1+1/50000 ∧ a*x.1+b*y.1 < 1+1/50000
  have h {p q r : ℝ} (hp : p < r) (hq : q < r) : a*p+b*q < r := by
    rcases ha.eq_or_lt with h|h
    · subst a
      simpa [show b = 1 by linarith] using hq
    linarith only [mul_lt_mul_of_pos_left hp h, mul_le_mul_of_nonneg_left hq.le hb,
      congrArg (· * r) e]
  constructor
  · refine (abs_add_le ..).trans_lt ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    linarith only [h (sub_lt_iff_lt_add'.mpr hx₁) (sub_lt_iff_lt_add'.mpr hy₁)]
  · exact h hx₂ hy₂

theorem close {p : ℝ × ℝ} (hp : p ∈ collar) :
    ∃ q ∈ domain, ‖p-q‖ ≤ 4/100000 := by
  refine ⟨(min (p.1+1/50000) 1,max (-1) (min p.2 1)),?_,?_⟩
  · change |max (-1) (min p.2 1)| ≤ min (p.1+1/50000) 1 ∧ min (p.1+1/50000) 1 ≤ 1
    refine ⟨abs_le.mpr ?_,min_le_right ..⟩
    simp only [max_def,min_def]
    split_ifs <;> constructor <;> linarith [abs_lt.mp hp.1]
  · rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
    simp only [Prod.fst_sub,Prod.snd_sub,abs_le,min_def,max_def]
    split_ifs <;> constructor <;> constructor <;> linarith [abs_lt.mp hp.1,hp.2]

theorem collar_slope (ha : Model U a) (hf : Fits (pull U))
    (hh : ∀ p ∈ collar, ‖iteratedFDeriv ℝ 2 (time a) p‖ ≤ 1000) :
    ∀ p ∈ collar, 1 + |dr (time a) p| ≤ 2 * dt (time a) p := by
  intro p hp
  obtain ⟨q,hq,hpq⟩ := close hp
  have ht : ContDiff ℝ ∞ (time a) := contDiff_snd.mul ha.amplitude.1
  have hl : ‖fderiv ℝ (time a) p - fderiv ℝ (time a) q‖ ≤ 1000*‖p-q‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x _ => (ht.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
      (fun x hx => ?_) collar_convex (Submission.Lib.CliffordThinTrial.inside hq) hp
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact hh x hx
  have hd (t : ℝ) (h : |t| = 1) :
      t*dr (time a) p + 2*dt (time a) p ≥ t*dr (time a) q + 2*dt (time a) q - 8/100 := by
    let L := fderiv ℝ (time a) p - fderiv ℝ (time a) q
    have he : ‖(t,(2:ℝ))‖ ≤ 2 := by rw [Prod.norm_def,Real.norm_eq_abs,h]; norm_num
    have hn := (L.le_opNorm (t,2)).trans (mul_le_mul hl he (norm_nonneg _) (by positivity))
    rw [Real.norm_eq_abs,abs_le] at hn
    have h' : D (time a) (t,2) p - D (time a) (t,2) q ≥ -(1000*‖p-q‖*2) := hn.1
    rw [D_split,D_split] at h'
    dsimp only at h'
    linarith [hpq]
  have h := physical ha hf q hq
  rw [add_comm,← le_sub_iff_add_le,abs_le]
  constructor <;> linarith [hd 1 (by norm_num), hd (-1) (by norm_num),
    le_abs_self (dr (time a) q),neg_le_abs (dr (time a) q)]

end Submission.Lib.CliffordTrialSlope.Slope
