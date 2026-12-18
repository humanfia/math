import Submission.Obl.Clifford__gaussianFirstBarrier.Square
import Submission.Obl.Clifford__gaussianFirstBarrier.Chart
import Submission.Obl.Clifford__gaussianFirstBarrier.Outer

/-! ## Verify the comparison assumptions for the fixed trial -/
open Set hiding prod
open Real
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle.Cylinder
open Submission.Lib.CliffordTriangle.Triangle (shape)
open Submission.Lib.CliffordTrialChart (Model in_band K_pos)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordStripModel.Scalar (shape_regular)
open Submission.Lib.CliffordFixed (U F)
open Submission.Obl.Clifford__trialComplexBound.RadialChart
open Submission.Obl.Clifford__trialComplexBound.ExtensionBound (triangle adjusted jet_triangle)
open Submission.Obl.Clifford__trialGrowth.Repair (fixed_smooth fixed_fits)
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Rim
open Drive.Outer (Verified Enclosed)

variable {s z v : ℝ} {a : Function2}

theorem height (ha : Model U a) (hs : s ∈ Icc (0.93:ℝ) 1)
    (hz : z ∈ Ioc (0:ℝ) 1) :
    composeR (deriv radius s) (deriv (deriv radius) s) (jet (shape a) (radius s,z)) =
    prod ⟨√s,1/(2*√s),0,-1/(4*(√s)^3),0,0⟩ (adjusted z (jet F (s,z^2))) := by
  have hs0 : 0 < s := by linarith [hs.1]
  have hp : (s,s*z) ∈ interior band := by
    apply in_band
    · change |s*z| < s + _
      rw [abs_of_pos (mul_pos hs0 hz.1)]
      linarith [mul_le_of_le_one_right hs0.le hz.2]
    · exact hs.2.trans_lt (by norm_num)
  have h := interior_subset hp
  have hk : 0 < Submission.Lib.CliffordTrialChart.K s := K_pos (p := (s,s*z)) h
  have hr : 0 < radius s := div_pos hs0 hk
  have hg : AnalyticAt ℝ radius s := analytic (p := (s,s*z)) h
  have he := jet_congr (height_formula ha hp hs0)
  rw [pulled_jet hg (shape_regular ha.amplitude.1 hr z)] at he
  have hb : ContDiffAt ℝ ∞ rootCoord (s,z) := contDiffAt_fst.sqrt hs0.ne'
  have ht : ContDiff ℝ ∞ (triangle F) :=
    fixed_smooth.2.2.comp (contDiff_fst.prodMk (contDiff_snd.pow 2))
  apply he.trans
  change jet (fun p => rootCoord p * triangle F p) (s,z) = _
  have he' := jet_root (T := z) (sqrt_pos.mpr hs0)
  rw [sq_sqrt hs0.le] at he'
  rw [jet_prod hb ht.contDiffAt,jet_triangle fixed_smooth.2.2,he']

theorem scaled_value {y : ℝ} (hv : 0.989 ≤ v) (hv' : v ≤ 1)
    (hz : z ∈ Ioc (0:ℝ) 1) (hy : 0.972 ≤ y)
    (hy' : y ≤ 0.9736 + 0.68*(1-v^2) + 0.135*(1-z^2)) :
    v*y ∈ Icc (96/100:ℝ) (979/1000 + 14/100*(1-z*z)) := by
  have hv0 : 0 ≤ v := by linarith
  have hz' : 0 ≤ 1-z^2 := by nlinarith [hz.1,hz.2]
  have hm : (1-v)*y ≥ (1-v)*0.972 :=
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hv')
  constructor
  · linarith only [mul_le_mul hv hy (by norm_num) hv0]
  · nlinarith [sq_nonneg (1-v),sub_nonneg.mpr hv']

structure Region (v z : ℝ) (J : Jet) : Prop where
  h : 0.989 ≤ v
  h' : v ≤ 1
  hz : z ∈ Ioc (0:ℝ) 1
  y : 0.972 ≤ J.y ∧ J.y ≤ 0.9736 + 0.68*(1-v^2) + 0.135*(1-z^2)
  a : -0.68 ≤ J.a ∧ J.a ≤ -0.38
  b : -0.135 ≤ J.b ∧ J.b ≤ -0.06
  c : |J.c| ≤ 245
  d : |J.d| ≤ 11
  e : |J.e| ≤ 3.1

theorem region (hs : s ∈ Icc (0.98:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1) :
    Region (√s) z (jet F (s,z^2)) := by
  have hx : z^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg z,by nlinarith [hz.1,hz.2]⟩
  have h0 : 0 ≤ s := by linarith [hs.1]
  have hv : (0.989:ℝ) ≤ √s := by nlinarith [sqrt_nonneg s,sq_sqrt h0,hs.1]
  have hv' : √s ≤ 1 := by nlinarith [sqrt_nonneg s,sq_sqrt h0,hs.2]
  have h := Weights.first fixed_fits hs hx
  have hh := Weights.second ⟨h0,hs.2⟩ hx
  refine ⟨hv,hv',hz,?_,h.1,h.2,hh.1,hh.2.1,hh.2.2⟩
  rw [sq_sqrt h0]
  exact Weights.values hs hx

variable {J p : Jet} {m n : ℝ}

def translate (v z : ℝ) (J : Jet) :=
    prod ⟨v,1/(2*v),0,-1/(4*v^3),0,0⟩ (adjusted z J)

theorem low (h : Region v z J) (hm : 0.95 ≤ m)
    (he : composeR m n p = translate v z J) :
    p.y ∈ Icc (96/100) (979/1000 + 14/100*(1-z*z)) ∧ |p.a| ≤ 4/10 ∧
    ∃ w ∈ Icc (-35/100:ℝ) (-5/100), p.b = z*w := by
  have hv0 : 0 < v := by linarith [h.h]
  have hx : J.y ≤ 1.14 := by nlinarith [h.y.2,h.h,sq_nonneg z]
  have h1 : 0.5 ≤ 1/(2*v) := by rw [le_div_iff₀ (by positivity)]; linarith [h.h']
  have h2 : 1/(2*v) ≤ 0.51 := by rw [div_le_iff₀ (by positivity)]; linarith [h.h]
  simp only [composeR,translate,prod,adjusted,Jet.mk.injEq] at he
  refine ⟨he.1.symm ▸ scaled_value h.h h.h' h.hz h.y.1 h.y.2,?_,?_⟩
  · have h3 := mul_le_mul h1 h.y.1 (by norm_num) (by positivity)
    have h4 := mul_le_mul h2 hx (by linarith [h.y.1]) (by norm_num)
    have h5 : v*J.a ≤ 0.989*(-0.38) := by
      nlinarith only [mul_le_mul_of_nonneg_left h.a.2 hv0.le,h.h]
    have h6 : -0.68 ≤ v*J.a := by
      nlinarith only [mul_le_mul_of_nonneg_left h.a.1 hv0.le,h.h']
    rw [abs_le]
    constructor <;> nlinarith only [he.2.1,hm,h3,h4,h5,h6]
  · refine ⟨v*2*J.b,⟨?_,?_⟩,?_⟩
    · linarith only [mul_le_mul_of_nonneg_left h.b.1 hv0.le,h.h']
    · linarith only [mul_le_mul_of_nonneg_left h.b.2 hv0.le,h.h]
    · rw [he.2.2.1]
      ring

theorem high (h : Region v z J) (hm : 0.95 ≤ m) (hn : |n| ≤ 60)
    (he : composeR m n p = translate v z J) : Enclosed z p := by
  obtain ⟨hy,ha,hb⟩ := low h hm he
  have hv0 : 0 < v := by linarith [h.h]
  have hm0 : 0 < m := by linarith
  have hz := h.hz.1
  have hz' := h.hz.2
  have hv := h.h'
  have h1 : |J.y| ≤ 1.14 := by
    rw [abs_le]
    constructor <;> nlinarith [h.y.1,h.y.2,h.h,sq_nonneg z]
  have h2 : |J.a| ≤ 0.68 := abs_le.mpr ⟨h.a.1,h.a.2.trans (by norm_num)⟩
  have h3 : |J.b| ≤ 0.135 := abs_le.mpr ⟨h.b.1,h.b.2.trans (by norm_num)⟩
  have h4 : 1/(2*v) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith [h.h]
  have h5 : |-1/(4*v^3)| ≤ 1 := by
    rw [abs_div,abs_of_pos (show 0 < 4*v^3 by positivity),div_le_iff₀ (by positivity)]
    norm_num
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.989) h.h 3]
  simp only [composeR,translate,prod,adjusted,Jet.mk.injEq,zero_mul,mul_zero,zero_add,add_zero] at he
  obtain ⟨_,_,_,hc,hd,he⟩ := he
  refine ⟨hy,ha,hb,?_,?_,?_⟩
  · have ht : |m^2*p.c| ≤ 280 := by
      rw [eq_sub_of_add_eq hc]
      apply (abs_sub ..).trans
      apply (add_le_add (abs_add_le ..) le_rfl).trans
      apply (add_le_add (add_le_add (abs_add_le ..) le_rfl) le_rfl).trans
      simp only [abs_mul,abs_of_pos hv0,abs_of_pos (show 0 < 1/(2*v) by positivity),
        abs_of_pos (show (0:ℝ) < 2 by norm_num)]
      calc
        _ ≤ 1*1.14 + 2*1*0.68 + 1*245 + 60*(4/10:ℝ) := by have := h.c; gcongr
        _ ≤ _ := by norm_num
    rw [abs_mul,abs_of_pos (sq_pos_of_pos hm0)] at ht
    linarith only [ht,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.95) hm 2) (abs_nonneg p.c)]
  · have ht : |m*p.d| ≤ 30 := by
      rw [hd]
      apply (abs_add_le ..).trans
      simp only [abs_mul,abs_of_pos hv0,abs_of_pos hz,abs_of_pos (show 0 < 1/(2*v) by positivity),
        abs_of_pos (show (0:ℝ) < 2 by norm_num)]
      calc
        _ ≤ 2*1*(2*1*0.135)+1*(2*1*(11:ℝ)) := by have := h.d; gcongr
        _ ≤ _ := by norm_num
    rw [abs_mul,abs_of_pos hm0] at ht
    linarith only [ht,mul_le_mul_of_nonneg_right hm (abs_nonneg p.d)]
  · rw [he,abs_mul,abs_of_pos hv0]
    apply (mul_le_mul_of_nonneg_left (abs_add_le ..) hv0.le).trans
    rw [abs_mul,abs_mul,abs_of_pos (show 0 < 4*z^2 by positivity),
      abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    calc
      _ ≤ 1*(2*0.135+4*1^2*(3.1:ℝ)) := by have := h.e; gcongr
      _ ≤ _ := by norm_num

theorem verified (ha : Model U a) : Verified a := by
  intro r hr z hz
  obtain ⟨s,hs₀,rfl⟩ := covers (by norm_num) hr
  have hs : s ∈ Icc (0.98:ℝ) 1 := ⟨by linarith [hs₀.1],hs₀.2⟩
  have hs' : s ∈ Icc (0.93:ℝ) 1 := ⟨by linarith [hs.1],hs.2⟩
  have hm := coefficients hs'
  exact high (region hs hz) hm.1 hm.2 (height ha hs' hz)

end Submission.Obl.Clifford__gaussianFirstBarrier.Rim
