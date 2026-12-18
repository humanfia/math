import Submission.Obl.Clifford__gaussianFirstBarrier.Finer
import Submission.Lib.CliffordSlicePositive.Parity

/-! # Transfer first derivatives between the triangle and the closed strip -/
open Set Real
open scoped ContDiff
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordTriangle.Triangle (shape)
open Submission.Lib.CliffordStripDrive (Amplitude)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripModel.Scalar (shape_regular)
open Submission.Lib.CliffordSquare (along_r along_x)
open Submission.Lib.CliffordStripVariation (strip_mem)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Drive
open Angle (Zone)

variable {r z t L : ℝ} {A V a f : Function2} {q : ℝ × ℝ}

def Central (V : Function2) : Prop :=
  ∀ p ∈ domain, p.1 ≤ 0.93 → ‖fderiv ℝ V p‖ ≤ 2.8e-8

theorem derivatives (hV : Amplitude V) (hr : 0 < r) (z : ℝ) :
    dr (shape V) (r,z) = shape V (r,z)/(2*r) + √r * fderiv ℝ V (r,r*z) (1,z) ∧
    dt (shape V) (r,z) = √r * fderiv ℝ V (r,r*z) (0,r) := by
  have hd := (hV.1.differentiable (by simp) (r,r*z)).hasFDerivAt
  have hs := shape_regular hV.1 hr z
  have e : (1:ℝ)/(2*√r) = √r/(2*r) := by
    have hu := sqrt_pos.mpr hr
    field_simp
    nlinarith [sq_sqrt hr.le]
  constructor
  · have ha : HasDerivAt (fun x => V (x,x*z)) (fderiv ℝ V (r,r*z) (1,z)) r :=
      hd.comp_hasDerivAt (f := fun x => (x,x*z)) r
        ((hasDerivAt_id' r).prodMk (hasDerivAt_id' r |>.mul_const z |>.congr_deriv (one_mul z)))
    rw [(along_r hs).unique (((hasDerivAt_id' r).sqrt hr.ne').fun_mul ha),e]
    dsimp [shape]
    ring
  · have ha : HasDerivAt (fun x => V (r,r*x)) (fderiv ℝ V (r,r*z) (0,r)) z :=
      hd.comp_hasDerivAt (f := fun x => (r,r*x)) z
        ((hasDerivAt_const z r).prodMk (hasDerivAt_id' z |>.const_mul r |>.congr_deriv (mul_one r)))
    exact (along_x hs).unique (ha.const_mul (√r))

theorem along_bound (hd : ‖fderiv ℝ V (r,r*z)‖ ≤ L) (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1)
    (hr : r ≤ 1) : |√r * fderiv ℝ V (r,r*z) v| ≤ L := by
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),← Real.norm_eq_abs]
  apply (mul_le_of_le_one_left (norm_nonneg _) (sqrt_le_one.mpr hr)).trans
  exact ((fderiv ℝ V (r,r*z)).le_opNorm v).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hd)

theorem coordinates (hq : (r,z) ∈ Zone) :
    0 < r ∧ (r,r*z) ∈ domain ∧ ‖((1,z) : ℝ × ℝ)‖ ≤ 1 ∧ ‖((0,r) : ℝ × ℝ)‖ ≤ 1 := by
  obtain ⟨⟨hr,hr'⟩,hz,hz'⟩ : r ∈ Icc (0.93:ℝ) 1 ∧ z ∈ Icc (0:ℝ) 1 := hq
  have h : 0 < r := by linarith
  refine ⟨h,strip_mem h hr' (by rwa [abs_of_nonneg hz]),?_⟩
  simp [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hz,abs_of_pos h,hr',hz']

theorem split (A a : Function2) : shape A-shape a = shape (A-a) := by
  ext p
  simp [shape,mul_sub]

theorem tiny (h : Prepared a f A t) (hq : (r,z) ∈ Zone) :
    |shape (A-a) (r,z)/(2*r)| ≤ 3e-18 := by
  obtain ⟨⟨hr,hr'⟩,hz,hz'⟩ : r ∈ Icc (0.93:ℝ) 1 ∧ z ∈ Icc (0:ℝ) 1 := hq
  rw [← split,abs_div,abs_of_pos (by linarith : 0 < 2*r),div_le_iff₀ (by linarith : 0 < 2*r)]
  exact (h.shape_error r ⟨by linarith,hr'⟩ z ⟨by linarith,hz'⟩).trans (by linarith)

theorem slopes (h : Prepared a f A t) (hq : (r,z) ∈ Zone)
    (hd : ‖fderiv ℝ (A-a) (r,r*z)‖ ≤ L) :
    |dr (shape A-shape a) (r,z)| ≤ 3e-18 + L ∧ |dt (shape A-shape a) (r,z)| ≤ L := by
  obtain ⟨hr,_,hu,hv⟩ := coordinates hq
  obtain ⟨e,g⟩ := derivatives (Band.difference h.seed.amplitude h.amp) hr z
  rw [split,e,g]
  exact ⟨(abs_add_le ..).trans (add_le_add (tiny h hq) (along_bound hd _ hu hq.1.2)),
    along_bound hd _ hv hq.1.2⟩

theorem collar (h : Prepared a f A t) (hc : Central (A-a)) :
    Angle.Controlled (shape A-shape a) := by
  constructor
  · rintro ⟨r,z⟩ hq
    obtain ⟨_,hp,_,_⟩ := coordinates hq
    obtain ⟨hr,hz⟩ := slopes h hq (narrow h.fits hp)
    have hv := h.shape_error r ⟨le_trans (by norm_num) hq.1.1,hq.1.2⟩ z
      ⟨le_trans (by norm_num) hq.2.1,hq.2.2⟩
    exact ⟨hv.trans (by norm_num),hr.trans (by norm_num),hz.trans (by norm_num)⟩
  · intro z hz
    have hq : ((0.93,z) : ℝ × ℝ) ∈ Zone := ⟨⟨le_rfl,by norm_num⟩,hz⟩
    have hd := hc _ (coordinates hq).2.1 le_rfl
    rw [split,(derivatives (Band.difference h.seed.amplitude h.amp) (by norm_num : (0:ℝ)<0.93) z).2]
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),← Real.norm_eq_abs]
    apply (mul_le_of_le_one_left (norm_nonneg _) (sqrt_le_one.mpr (by norm_num))).trans
    apply ((fderiv ℝ (A-a) (0.93,0.93*z)).le_opNorm (0,0.93)).trans
    apply (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans
    norm_num [Prod.norm_def,Real.norm_eq_abs]

theorem transverse (h : Prepared a f A t) (hc : Central (A-a)) (hq : q ∈ Zone) :
    |dt (shape A-shape a) q| < 5e-8 :=
  (Angle.angular (reference h.seed) (Rim.ready h.model) ⟨h.param.1.le,h.param.2⟩
    h.amp h.margin h.eqn (collar h hc) hq).trans_le (by norm_num)

def Radial (W : Function2) : Prop := ∀ p ∈ Zone, |dr W p| < 3e-7

theorem lift (h : Prepared a f A t) (hc : Central (A-a))
    (hd : Radial (shape A-shape a)) (hq : (r,z) ∈ Zone) :
    |dr (A-a) (r,r*z)| < 4e-7 ∧ |dt (A-a) (r,r*z)| < 1e-7 := by
  have hu := hd _ hq
  have hv := transverse h hc hq
  have hr : 0.93 ≤ r := hq.1.1
  have hs : 0.96 ≤ √r := Real.le_sqrt_of_sq_le (by linarith)
  have hx := (coordinates hq).1
  obtain ⟨e,g⟩ := derivatives (Band.difference h.seed.amplitude h.amp) hx z
  have hs' (v : ℝ × ℝ) : fderiv ℝ (A-a) (r,r*z) v =
      v.1 * dr (A-a) (r,r*z) + v.2 * dt (A-a) (r,r*z) :=
    CliffordTriangle.Cylinder.D_split _ v _
  rw [split,e,hs'] at hu
  rw [split,g,hs'] at hv
  simp only [one_mul,zero_mul,zero_add] at hu hv
  rw [abs_mul,abs_mul,abs_of_pos hx,abs_of_nonneg (sqrt_nonneg _)] at hv
  have hv' : |dt (A-a) (r,r*z)| < 6e-8 := by
    by_contra! he
    have h₁ := mul_le_mul hr he (by norm_num) hx.le
    linarith [mul_le_mul hs h₁ (by norm_num) (sqrt_nonneg _)]
  have hb := tiny h hq
  have hu' : |√r * (dr (A-a) (r,r*z) + z * dt (A-a) (r,r*z))| < 3.01e-7 := by
    rw [abs_lt] at hu ⊢
    constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2]
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hu'
  have hw : |dr (A-a) (r,r*z) + z * dt (A-a) (r,r*z)| < 3.2e-7 := by
    by_contra! he
    linarith [mul_le_mul hs he (by norm_num) (sqrt_nonneg _)]
  have hj : |z * dt (A-a) (r,r*z)| < 6e-8 := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ z from hq.2.1)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hq.2.2).trans_lt hv'
  refine ⟨?_,hv'.trans (by norm_num)⟩
  rw [abs_lt] at hw hj ⊢
  constructor <;> linarith

theorem inside (h : Prepared a f A t) (hc : Central (A-a))
    (hd : Radial (shape A-shape a)) : thin.Inner (A-a) := by
  rintro ⟨r,q⟩ hp
  change |dr (A-a) (r,q)| < 4e-7 ∧ |dt (A-a) (r,q)| < 1e-7
  by_cases hr : r ≤ 0.93
  · have hb (v : ℝ × ℝ) (hv : ‖v‖ = 1) : |fderiv ℝ (A-a) (r,q) v| ≤ 2.8e-8 := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (A-a) (r,q)).le_opNorm v).trans (by
        rw [hv,mul_one]
        exact hc _ hp hr)
    exact ⟨(hb (1,0) (by simp)).trans_lt (by norm_num),(hb (0,1) (by simp)).trans_lt (by norm_num)⟩
  have hr' : 0 < r := by linarith
  have hm : (r,|q|/r) ∈ Zone := by
    refine ⟨⟨(not_le.mp hr).le,hp.2⟩,div_nonneg (abs_nonneg _) hr'.le,?_⟩
    exact (div_le_one hr').mpr hp.1
  have hl := lift h hc hd hm
  rw [mul_div_cancel₀ _ hr'.ne'] at hl
  rcases le_total 0 q with hq|hq
  · rwa [abs_of_nonneg hq] at hl
  have hv := Band.difference h.seed.amplitude h.amp
  obtain ⟨he,ho⟩ := CliffordSlicePositive.deriv_even hv.1 hv.2 r q
  rwa [abs_of_nonpos hq,he,ho,abs_neg] at hl

open Submission.Lib.CliffordThinTrial (Sharp)
open Submission.Lib.CliffordTrialChart (Model)
open Submission.Lib.CliffordFixed (U)

end Submission.Obl.Clifford__gaussianFirstBarrier.Drive
