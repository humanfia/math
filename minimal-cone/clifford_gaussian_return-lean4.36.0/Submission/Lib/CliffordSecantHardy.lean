-- Adapted from: here:o046
import Submission.Lib.CliffordSecantHardy.Integral
import Submission.Lib.CliffordStripSigned

/-! # Pointwise Gaussian secant bounds from first derivatives

Integrate in a small rectangle displaced radially outwards. At the tip
the cost of passing from the integral to a supremum involves three
powers of the displacement radius. Away from the tip it involves two.
-/
open MeasureTheory Set
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordStripDrive (Amplitude Reference)
open Submission.Lib.CliffordEnergy (Point weight amp)
open Submission.Lib.CliffordWindow (strip)
open Submission.Lib.CliffordAxisHardy (plain plain_eq row half_row row_cont)
open Submission.Lib.CliffordStripSigned (domain_convex)
open Submission.Lib.CliffordGradientMass (weight_nonneg weight_test)
open Submission.Lib.CliffordStripMass (weight_lower)
open Submission.Lib.CliffordTriangle.Triangle (Data)
open Submission.Lib.CliffordReflection (Represents force height)

set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordSecantHardy

variable {U a f A B : Function2} {p : Point} {r q h m K L H d δ : ℝ}

theorem plain_smul (U : Function2) (d : ℝ) : plain (d • U) = d^2 * plain U := by
  delta plain
  rw [← integral_const_mul]
  apply setIntegral_congr_fun Submission.Lib.CliffordEnergy.strip_measurable
  intro p _
  dsimp only [amp,Pi.smul_apply,smul_eq_mul]
  ring

theorem plain_congr (h : EqOn A B domain) : plain A = plain B := by
  apply setIntegral_congr_fun Submission.Lib.CliffordEnergy.strip_measurable
  intro p hp
  have hm : (p.1,p.1*p.2) ∈ domain := by
    refine ⟨?_,hp.1.2.le⟩
    change |p.1*p.2| ≤ p.1
    rw [abs_mul,abs_of_pos hp.1.1]
    exact mul_le_of_le_one_right hp.1.1.le (abs_le.mpr (Ioo_subset_Icc_self hp.2))
  dsimp only [amp]
  rw [h hm]

theorem normalized (href : Reference 1 a f) (ha : Data A) (hb : Data B)
    (ma : Margins (1/100) A) (mb : Margins (1/100) B)
    (hi : Represents A (force f 1 A)) (hj : Represents B (force f (1-r*d) B))
    (hf : ∀ p ∈ strip, |f (p.1,height A p)| ≤ δ)
    (hr : r ∈ Ioc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1)
    (he : EqOn (B-A) ((2*r) • U) domain) :
    plain U ≤ 3e11 * δ^2 := by
  have ht : |1-r*d| ≤ 1 := by
    rw [abs_le]
    have e := mul_le_mul hr.2 hd.2 hd.1 zero_le_one
    constructor <;> linarith [mul_nonneg hr.1.le hd.1]
  have hh := path href ha hb ma mb hi hj ht hf
  rw [plain_congr he,plain_smul] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (mul_pos (by norm_num : (0:ℝ) < 2) hr.1))
  refine hh.trans ?_
  have h₁ : d^2 ≤ 1 := by nlinarith [hd.1,hd.2]
  linear_combination 1.2e12 * (mul_le_mul_of_nonneg_left h₁ (sq_nonneg (δ*r)))

theorem rectangle (hu : ContDiff ℝ ∞ U) (hp : (r,q) ∈ domain)
    (hh : 0 < h) (hr : r+2*h ≤ 1) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (hw : ∀ x ∈ Icc (r+h) (r+2*h), K ≤ x * weight x)
    (hd : ∀ p ∈ domain, ‖fderiv ℝ U p‖ ≤ L)
    (hm : 0 ≤ m) (he : m + 2*h*L ≤ ‖U (r,q)‖) :
    K * h^2 * m^2 ≤ plain U := by
  have hq : |q| ≤ r := hp.1
  have hr' := (abs_nonneg _).trans hq
  have h₁ : 0 ≤ r+h := by positivity
  have h₂ : r+h ≤ r+2*h := by linarith
  have h₃ : (∫ x in r+h..r+2*h, row U x) ≤ plain U := by
    rw [plain_eq hu.continuous]
    refine intervalIntegral.integral_mono_interval h₁ h₂ hr ?_
      ((row_cont hu.continuous).intervalIntegrable ..)
    refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
    have hx' := Ioc_subset_Icc_self hx
    exact mul_nonneg (mul_nonneg hx'.1 (weight_nonneg hx'))
      (intervalIntegral.integral_nonneg (neg_le_self hx'.1) fun _ _ => sq_nonneg _)
  refine le_trans ?_ h₃
  have hc : K * h^2 * m^2 = ∫ _ in r+h..r+2*h, K * (∫ _ in (0:ℝ)..h, m^2) := by
    simp only [intervalIntegral.integral_const,smul_eq_mul]
    ring
  rw [hc]
  refine intervalIntegral.integral_mono_on h₂ intervalIntegrable_const
    ((row_cont hu.continuous).intervalIntegrable ..) ?_
  intro x hx
  have hb : |q|+h ≤ x := by linarith [hx.1]
  refine le_trans ?_ (half_row hu.continuous hh.le hb (s := 1) (Or.inl rfl) (hw x hx) hk)
  apply mul_le_mul_of_nonneg_left _ hk
  have hg : Continuous (fun y : ℝ => U (x,q+1*y)^2) := by
    have hcu : Continuous (fun p : Point => U p) := hu.continuous
    exact (hcu.comp (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id')))).pow 2
  refine intervalIntegral.integral_mono_on hh.le intervalIntegrable_const
    (hg.intervalIntegrable ..) ?_
  intro y hy
  have hD : (x,q+1*y) ∈ domain := by
    change |q+1*y| ≤ x ∧ x ≤ 1
    refine ⟨(abs_add_le _ _).trans ?_,hx.2.trans hr⟩
    rw [one_mul,abs_of_nonneg hy.1]
    linarith [hy.2]
  have hnorm : ‖((x,q+1*y):Point)-(r,q)‖ ≤ 2*h := by
    rw [Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_le,abs_le]
    constructor <;> constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have H := (domain_convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hu.differentiable (by simp) z) hd hp hD).trans
      (mul_le_mul_of_nonneg_left hnorm hl)
  have he' : m ≤ ‖U (x,q+1*y)‖ := by
    linarith only [he,H,norm_sub_norm_le (U (r,q)) (U (x,q+1*y)),
      norm_sub_rev (U (r,q)) (U (x,q+1*y))]
  rw [← sq_abs (U _)]
  exact pow_le_pow_left₀ hm he' _

theorem value (hu : ContDiff ℝ ∞ U) (hp : (r,q) ∈ domain)
    (hd : ∀ p ∈ domain, ‖fderiv ℝ U p‖ ≤ L) (hM : plain U ≤ H)
    (hh : 0 < h) (hr : r+2*h ≤ 1) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (hw : ∀ x ∈ Icc (r+h) (r+2*h), K ≤ x * weight x)
    (hm : 0 ≤ m) (he : H < K * h^2 * m^2) : ‖U (r,q)‖ < m + 2*h*L := by
  exact lt_of_not_ge fun h' => he.not_ge
    ((rectangle hu hp hh hr hk hl hw hd hm h').trans hM)

theorem middle_weight {x : ℝ} (hl : 0.001 ≤ x) (hh : x ≤ 0.9701) :
    0.00003 ≤ x * weight x := by
  rcases le_total x (17/18) with h|h
  · exact (by norm_num : (0.00003:ℝ) ≤ 0.001*(1/27)).trans
      (mul_le_mul hl (weight_lower (by linarith) h) (by norm_num) (by linarith))
  have hw : 0.0001 ≤ weight x :=
    weight_test (i := 9) (j := 17) (by decide) (by decide) (by norm_num)
      (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  exact (by norm_num : (0.00003:ℝ) ≤ 17/18*0.0001).trans
    (mul_le_mul h hw (by norm_num) (by linarith))

theorem core_tip (hu : ContDiff ℝ ∞ U) (hp : (r,q) ∈ domain)
    (hd : ∀ p ∈ domain, ‖fderiv ℝ U p‖ ≤ 5e-7)
    (hM : plain U ≤ 4.8e-78) (hr : r ≤ 0.94) : ‖U (r,q)‖ < 4e-19 := by
  refine lt_of_lt_of_le (value hu hp hd hM (h := 2e-13) (K := 7e-15) (m := 2e-19)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num)) (by norm_num)
  intro x hx
  have h : 2e-13 ≤ x := by linarith [hx.1,show 0 ≤ r from (abs_nonneg _).trans hp.1]
  exact (by norm_num : (7e-15:ℝ) ≤ 2e-13*(1/27)).trans
    (mul_le_mul h (weight_lower (by linarith) (by linarith [hx.2]))
      (by norm_num) (by linarith))

theorem middle (hu : ContDiff ℝ ∞ U) (hp : (r,q) ∈ domain)
    (hd : ∀ p ∈ domain, ‖fderiv ℝ U p‖ ≤ 5e-7)
    (hM : plain U ≤ 4.8e-78) (hr : r ∈ Icc 0.001 0.97) : ‖U (r,q)‖ < 1.4e-21 := by
  refine lt_of_lt_of_le (value hu hp hd hM (h := 7e-16) (K := 0.00003) (m := 7e-22)
    (by norm_num) (by linarith [hr.2]) (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num)) (by norm_num)
  intro x hx
  exact middle_weight (by linarith [hx.1,hr.1]) (by linarith [hx.2,hr.2])

theorem outer (hu : ContDiff ℝ ∞ U) (hp : (r,q) ∈ domain)
    (hd : ∀ p ∈ domain, ‖fderiv ℝ U p‖ ≤ 5e-7)
    (hM : plain U ≤ 4.8e-78) (hr : r ∈ Icc 0.9 0.98) : ‖U (r,q)‖ < 1e-20 := by
  refine lt_of_lt_of_le (value hu hp hd hM (h := 5e-15) (K := 1e-8) (m := 5e-21)
    (by norm_num) (by linarith [hr.2]) (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num)) (by norm_num)
  intro x hx
  have hw : 2e-8 ≤ weight x :=
    weight_test (i := 5) (j := 27) (by decide) (by decide) (by norm_num)
      (by norm_num) (by norm_num) (by push_cast; linarith [hr.1,hx.1])
      (by push_cast; linarith [hr.2,hx.2])
  exact (by norm_num : (1e-8:ℝ) ≤ 0.9*2e-8).trans
    (mul_le_mul (by linarith [hx.1,hr.1]) hw (by norm_num) (by linarith [hx.1,hr.1]))

theorem core (hu : ContDiff ℝ ∞ U) (hp : p ∈ domain)
    (hd : ∀ p ∈ domain, ‖fderiv ℝ U p‖ ≤ 5e-7)
    (hM : plain U ≤ 4.8e-78) (hr : p.1 ≤ 0.98) : ‖U p‖ < 4e-19 := by
  rcases le_total p.1 0.94 with h|h
  · exact core_tip hu hp hd hM h
  exact (outer hu hp hd hM ⟨by linarith,hr⟩).trans (by norm_num)

end Submission.Lib.CliffordSecantHardy
