import Submission.Obl.Clifford__gaussianProfile.Sign
import Submission.Obl.Clifford__gaussianProfile.Touch
import Submission.Obl.Clifford__trialGrowth.Leading

/-! # The calculated polynomial is the change of curvature up to favorable drift -/
open Set
open scoped ContDiff
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular (Function2 Jet dr dt jet)
open Submission.Lib.CliffordTriangle.Cylinder
open Submission.Lib.CliffordTriangle.Triangle (shape op)
open Submission.Lib.CliffordStripPrincipal (P M h)
open Submission.Obl.Clifford__trialGrowth
open Submission.Obl.Clifford__gaussianProfile.Arithmetic (Bounds poly variation)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Drive.Outer

variable {r z w u t : ℝ} {p : Jet}

def move (p : Jet) (u t : ℝ) : Jet :=
  ⟨p.y+t,p.a+220*t,p.b+u*t,p.c+48400*t,p.d+440*u*t,p.e⟩

def scaled (r z w : ℝ) (p : Jet) :=
  poly (radial 0 r) (driftR 0 r) (halfDeriv 0 r) z w p.y p.a p.b p.c p.d p.e

def coef (r z : ℝ) (p : Jet) :=
  8 * h p * (P z p + Leading.speed (radial 0 r) z p) * (1-z^2)

set_option maxHeartbeats 1500000 in
theorem equation (r z w : ℝ) (p : Jet) :
    op 0 r z p = z * scaled r z w p - coef r z p * (p.b - z*w) := by
  have he : -op 0 r z p = Leading.h p * Leading.main (radial 0 r) (driftR 0 r) z p +
      z * Leading.residual (radial 0 r) (driftR 0 r) (halfDeriv 0 r) z p :=
    Leading.strip_eq _ _ _ _ _
  rw [neg_eq_iff_eq_neg.mp he]
  simp only [Leading.main,Leading.residual,Leading.h,Leading.m,Leading.gap,Leading.speed,
    Leading.v,latitude,CliffordTriangle.Cylinder.prod,tAxis,area,scaled,coef,h,P,poly]
  ring

theorem radial_nn (r : ℝ) : 0 ≤ radial 0 r := by
  rw [radial,zero_mul,add_zero,mul_assoc (4*r^2),← sq]
  positivity

theorem bounds_move
    (hb : Bounds (radial 0 r) (driftR 0 r) (halfDeriv 0 r) z w p.y p.a p.c p.d p.e t u) :
    0 ≤ P z (move p u t) := by
  have hl : 0 ≤ p.y+t := by linarith only [hb.amplitude.1,abs_le.mp hb.step]
  have hu : p.y+t ≤ 98/100 + 28/100*(1-z) := by
    nlinarith only [hb.amplitude.2,abs_le.mp hb.step,sq_nonneg (1-z)]
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu 2) hb.ang.1
  have hg : z*(p.y+t)^2 ≤ (98/100)^2 := by
    have he : 0 ≤ (1-z)*(1-z) := mul_self_nonneg _
    linarith only [hs,he,sub_nonneg.mpr hb.ang.2,
      mul_nonneg (sub_nonneg.mpr hb.ang.2) he]
  have hh := pow_le_pow_left₀ (mul_nonneg hb.ang.1 (sq_nonneg (p.y+t))) hg 2
  change 0 ≤ 1-z^2*(p.y+t)^4
  linarith only [hh]

theorem coef_nonneg (hr : 0 ≤ P z p) (hz : z ∈ Icc (0:ℝ) 1) :
    0 ≤ coef r z p := by
  have hw : 0 ≤ 1-z^2 := by nlinarith [hz.1,hz.2]
  have h₀ := radial_nn r
  have hs : 0 ≤ Leading.speed (radial 0 r) z p := by
    unfold Leading.speed Leading.h
    positivity
  unfold coef h
  positivity

theorem gain (hw : p.b = z*w)
    (hb : Bounds (radial 0 r) (driftR 0 r) (halfDeriv 0 r) z w p.y p.a p.c p.d p.e t u) :
    z*t^2 ≤ t * (op 0 r z (move p u t) - op 0 r z p) := by
  have hg : t^2 ≤ t * (scaled r z w (move p u t) - scaled r z w p) := by
    simp only [scaled,move,hw]
    exact variation hb
  have hu : u ≤ 0 := hb.rate.2.trans (by norm_num)
  have hc := coef_nonneg (r := r) (bounds_move hb) hb.ang
  rw [equation r z w (move p u t),equation r z w p,show (move p u t).b = p.b+u*t from rfl,hw]
  linarith only [mul_le_mul_of_nonneg_left hg hb.ang.1,
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc hu) (sq_nonneg t)]

open Submission.Lib.CliffordStripPrincipal (J area_split)

structure Range (r z : ℝ) (p : Jet) : Prop where
  gap : 0 ≤ P z p
  value : |p.y| ≤ 6/5
  time : |p.a| ≤ 1/2
  angular : |p.b| ≤ 7/20 + 1/100
  radial : radial 0 r ≤ 16/10000

theorem size (hw : p.b = z*w)
    (hb : Bounds (radial 0 r) (driftR 0 r) (halfDeriv 0 r) z w p.y p.a p.c p.d p.e t u) :
    Range r z (move p u t) := by
  have hx : |p.b| ≤ 35/100 := by
    rw [hw,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by
      rw [abs_of_nonneg hb.ang.1]; exact hb.ang.2)).trans
      (abs_le.mpr ⟨by linarith only [hb.slope.1],hb.slope.2.trans (by norm_num)⟩)
  refine ⟨bounds_move hb,?_,?_,?_,hb.radius.2⟩
  · change |p.y+t| ≤ _
    rw [abs_le]
    constructor <;> linarith only [hb.amplitude.1,hb.amplitude.2,abs_le.mp hb.step,sq_nonneg z]
  · change |p.a+220*t| ≤ _
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hb.first,abs_le.mp hb.step]
  · change |p.b+u*t| ≤ _
    refine (abs_add_le ..).trans (add_le_add (hx.trans (by norm_num)) ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
      ⟨by linarith [hb.rate.1],by linarith [hb.rate.2]⟩)).trans (hb.step.trans (by norm_num))

theorem area_bound (hz : z ∈ Icc (0:ℝ) 1) (hs : Range r z p) :
    M (radial 0 r) z p ≤ 16 := by
  have hh : h p ≤ 5/2 := by
    unfold h
    linarith only [show p.y^2 ≤ (6/5)^2 from sq_le_sq.mpr (hs.value.trans (le_abs_self _))]
  have hv : 0 ≤ h p := by unfold h; positivity
  have hq : P z p ≤ 1 := sub_le_self _ (by positivity)
  have hj : |J z p| ≤ 2 := by
    unfold J
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hz.1,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hs.value,hs.angular,mul_le_of_le_one_left (abs_nonneg p.b) hz.2]
  have h₀ := radial_nn r
  have h₁ : z^2 ≤ 1 := by nlinarith [hz.1,hz.2]
  have h₂ : p.a^2 ≤ (1/2)^2 := sq_le_sq.mpr (hs.time.trans (le_abs_self _))
  have h₃ : (J z p)^2 ≤ 2^2 := sq_le_sq.mpr (hj.trans (le_abs_self _))
  have h₄ := hs.gap
  have h₅ := hs.radial
  have h₆ : 0 ≤ 1 - z^2 := sub_nonneg.mpr h₁
  have h₇ : 1-z^2 ≤ 1 := sub_le_self _ (by positivity)
  rw [area_split]
  calc
    _ ≤ (5:ℝ)/2 * (1 + 1*2^2 + 16/10000*1*(5/2)*(1/2)^2) := by gcongr
    _ ≤ _ := by norm_num

variable {f : Function2} {τ : ℝ}

theorem charge (ha : ∀ x, |f x| ≤ 2/10^30 * |x.2|) (ht : τ ∈ Icc (0:ℝ) 1)
    (hr : r ∈ Ioc (0:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1) (hs : Range r z p) :
    |op 0 r z p - prescribed f τ r z p| ≤ 256/10^30*z := by
  have hw : √r ≤ 1 := Real.sqrt_le_one.mpr hr.2
  have hw' : |√r| ≤ 1 := by rwa [abs_of_nonneg (Real.sqrt_nonneg _)]
  have hv : |√r*z*p.y| ≤ z*2 := by
    rw [abs_mul,abs_mul,abs_of_pos hz.1]
    exact mul_le_mul (mul_le_of_le_one_left hz.1.le hw') (hs.value.trans (by norm_num))
      (abs_nonneg _) hz.1.le
  have hf := ha (r,√r*z*p.y)
  have hf' := hf.trans (mul_le_mul_of_nonneg_left hv (by norm_num))
  have hM : √(M (radial 0 r) z p) ≤ 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,(area_bound ⟨hz.1.le,hz.2⟩ hs).trans (by norm_num)⟩
  rw [prescribed,sub_sub_cancel,abs_mul,abs_pow,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_mul,abs_mul,abs_of_nonneg ht.1]
  have hz' := hz.1.le
  have ht₀ := ht.1
  have ht₁ := ht.2
  calc
    _ ≤ 1 * (1 * (2/10^30 * (z*2))) * 4^3 := by gcongr
    _ = _ := by ring

theorem strict (ha : ∀ x, |f x| ≤ 2/10^30 * |x.2|) (ht : τ ∈ Icc (0:ℝ) 1)
    (hr : r ∈ Ioc (0:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1)
    (hw : p.b = z*w) (he : prescribed f 1 r z p = 0)
    (hb : Bounds (radial 0 r) (driftR 0 r) (halfDeriv 0 r) z w p.y p.a p.c p.d p.e t u)
    (hl : 6/10^28 < |t|) :
    0 < t * prescribed f τ r z (move p u t) := by
  have hh : Range r z p := by
    have h₀ := size hw (t := 0) (u := u)
      (show Bounds (radial 0 r) (driftR 0 r) (halfDeriv 0 r) z w p.y p.a p.c p.d p.e 0 u from
        { hb with step := by norm_num })
    simpa [move] using h₀
  have h₁ := charge ha ⟨zero_le_one,le_rfl⟩ hr hz hh
  rw [he,sub_zero] at h₁
  have h₂ := charge ha ht hr hz (size hw hb)
  have h₃ := (abs_sub _ _).trans (add_le_add h₂ h₁)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (abs_nonneg t)
  rw [← abs_mul] at h₄
  have h₅ := mul_lt_mul_of_pos_left hl
    (mul_pos hz.1 (lt_trans (by norm_num : (0:ℝ) < 6/10^28) hl))
  rw [mul_assoc z |t| |t|, ← sq, sq_abs] at h₅
  linarith only [gain hw hb,h₄.trans' (le_abs_self _),h₅,mul_pos hz.1
    (lt_trans (by norm_num : (0:ℝ) < 6/10^28) hl)]

end Submission.Obl.Clifford__gaussianProfile.Drive.Outer
