import Submission.Lib.CliffordGradientMass
import Submission.Lib.CliffordScaleEnergy

/-! # Sampling gradients through the axis

Integrate a central Taylor difference with respect to the full strip
density. This works for squares straddling the axis and both signs of q.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordEnergy (Point Space base amp vel weight hess strip_measurable strip_subset)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordScaleEnergy
open Submission.Lib.CliffordStripTrials (Margins domain)
open Submission.Lib.CliffordWindow (Window strip energy variation center coeff)

noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordAxisHardy

open intervalIntegral
open Submission.Lib.CliffordEnergy (weight_cont)
open Submission.Lib.CliffordStripContact (norm_diag)
open Submission.Lib.CliffordStripMass (Peak)
open Submission.Lib.CliffordGradientMass (weight_nonneg probe minor part inner outer weight_test)
variable {U : ℝ × ℝ → ℝ} {r q a B s : ℝ}

def plain (U : Function2) := ∫ p in strip, p.1^2*weight p.1*(amp U p)^2

def row (U : Function2) (r : ℝ) := r*weight r * ∫ y in -r..r, U (r,y)^2

theorem row_cont (h : Continuous U) : Continuous (row U) := by
  apply (continuous_id'.mul weight_cont).mul
  have ha : Continuous (fun r => ∫ y in (0:ℝ)..-r, U (r,y)^2) := by
    apply continuous_parametric_intervalIntegral_of_continuous _ continuous_id'.neg
    exact h.pow 2
  have hb : Continuous (fun r => ∫ y in (0:ℝ)..r, U (r,y)^2) := by
    apply continuous_parametric_intervalIntegral_of_continuous _ continuous_id'
    exact h.pow 2
  apply (hb.sub ha).congr
  intro r
  have hc : Continuous (fun y => U (r,y)^2) :=
    (h.comp (continuous_const.prodMk continuous_id')).pow 2
  dsimp only [Pi.sub_apply]
  rw [sub_eq_add_neg,← integral_symm,add_comm,
    integral_add_adjacent_intervals (hc.intervalIntegrable ..) (hc.intervalIntegrable ..)]

theorem plain_int (h : Continuous U) :
    IntegrableOn (fun p => p.1^2*weight p.1*(amp U p)^2) strip :=
  on_strip ((((continuous_fst.pow 2).mul (weight_cont.comp continuous_fst)).mul
    ((h.comp (continuous_fst.prodMk (continuous_fst.mul continuous_snd))).pow 2)).continuousOn)

theorem plain_eq (h : Continuous U) : plain U = ∫ r in (0:ℝ)..1, row U r := by
  have hi : IntegrableOn (fun p => p.1^2*weight p.1*(amp U p)^2)
      (Ioo (0:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1) (volume.prod volume) := plain_int h
  change (∫ p in Ioo (0:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1, p.1^2*weight p.1*(amp U p)^2
    ∂volume.prod volume) = _
  rw [setIntegral_prod _ hi,integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  dsimp only [amp,row]
  rw [← integral_Ioc_eq_integral_Ioo,← integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_const_mul,
    integral_comp_mul_left (fun y => U (r,y)^2) hr.1.ne',smul_eq_mul,mul_neg_one,mul_one]
  field_simp [hr.1.ne']

theorem half_row (hu : Continuous U) (ha : 0 ≤ a) (hq : |q|+a ≤ r)
    (hs : s = 1 ∨ s = -1) (hw : B ≤ r*weight r) (hb : 0 ≤ B) :
    B * (∫ u in (0:ℝ)..a, U (r,q+s*u)^2) ≤ row U r := by
  have hc : Continuous (fun y => U (r,y)^2) :=
    (hu.comp (continuous_const.prodMk continuous_id')).pow 2
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (-r) r)] fun y => U (r,y)^2 :=
    Eventually.of_forall fun _ => sq_nonneg _
  have hi : (∫ u in (0:ℝ)..a, U (r,q+s*u)^2) ≤ ∫ y in -r..r, U (r,y)^2 := by
    have h₁ := le_abs_self q
    have h₂ := neg_le_abs q
    rcases hs with rfl|rfl
    · simp only [one_mul]
      rw [integral_comp_add_left (fun y => U (r,y)^2),add_zero]
      exact integral_mono_interval (by linarith) (by linarith) (by linarith) hn (hc.intervalIntegrable ..)
    · simp only [neg_one_mul,← sub_eq_add_neg]
      rw [integral_comp_sub_left (fun y => U (r,y)^2),sub_zero]
      exact integral_mono_interval (by linarith) (by linarith) (by linarith) hn (hc.intervalIntegrable ..)
  exact mul_le_mul hw hi (integral_nonneg ha (fun _ _ => sq_nonneg _)) (hb.trans hw)

theorem paired (hu : Continuous U) (ha : 0 ≤ a) (hr : 0 ≤ r-a) (hr' : r+a ≤ 1) :
    (∫ t in (0:ℝ)..a, row U (r+t) + row U (r-t)) ≤ plain U := by
  have hc := row_cont hu
  rw [plain_eq hu, intervalIntegral.integral_add (f := fun t => row U (r+t)) (g := fun t => row U (r-t))
    ((hc.comp (continuous_const.add continuous_id')).intervalIntegrable ..)
    ((hc.comp (continuous_const.sub continuous_id')).intervalIntegrable ..),
    integral_comp_add_left,integral_comp_sub_left,add_zero,sub_zero,add_comm,
    integral_add_adjacent_intervals (hc.intervalIntegrable ..) (hc.intervalIntegrable ..)]
  apply integral_mono_interval hr (by linarith) hr' _ (hc.intervalIntegrable ..)
  refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
  have hx' := Ioc_subset_Icc_self hx
  exact mul_nonneg (mul_nonneg hx'.1 (weight_nonneg hx'))
    (integral_nonneg (neg_le_self hx'.1) (fun _ _ => sq_nonneg _))


structure Square (r q a B : ℝ) : Prop where
  size : 0 < a
  side : |q|+2*a ≤ r
  rim : r+a ≤ 1
  nonneg : 0 ≤ B
  lower : ∀ x ∈ Icc (r-a) (r+a), B ≤ x*weight x

-- Apply the integrated dual probes from CliffordGradientMass to full rows.
theorem Square.segment (h : Square r q a B) (hs : s = 1 ∨ s = -1) {t u : ℝ}
    (ht : t ∈ Icc 0 a) (hu : u ∈ Icc 0 a) {z : ℝ} (hz : |z| ≤ 1) :
    (r,q)+z • ((t,s*u) : Point) ∈ domain := by
  have H : |z*t| ≤ a := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left ht.1 hz).trans ht.2
  have K : |z*(s*u)| ≤ a := by
    rw [abs_mul,abs_mul,abs_of_nonneg hu.1,show |s| = 1 by rcases hs with rfl|rfl <;> norm_num,one_mul]
    exact (mul_le_of_le_one_left hu.1 hz).trans hu.2
  change |q+z*(s*u)| ≤ r+z*t ∧ r+z*t ≤ 1
  rw [abs_le]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith [abs_le.mp H,abs_le.mp K,h.side,h.rim,abs_le.mp (le_refl |q|),h.size]

theorem Square.minorant (h : Square r q a B) (hu : Amplitude U) (hu' : Slow U)
    (hs : s = 1 ∨ s = -1) {t : ℝ} (ht : t ∈ Icc 0 a) (m : ℝ) :
    let D := fderiv ℝ U (r,q)
    B * part a m (D (1,0)) (D (0,s)) t ≤ row U (r+t) + row U (r-t) := by
  intro D
  have hp : r+t ∈ Icc (r-a) (r+a) := by constructor <;> linarith [ht.1,ht.2]
  have hn : r-t ∈ Icc (r-a) (r+a) := by constructor <;> linarith [ht.1,ht.2]
  have hl := half_row hu.1.continuous h.size.le
    (by linarith [h.side,hp.1] : |q|+a ≤ r+t) hs (h.lower _ hp) h.nonneg
  have hs' : -s = 1 ∨ -s = -1 := by rcases hs with rfl|rfl <;> norm_num
  have hr := half_row hu.1.continuous h.size.le
    (by linarith [h.side,hn.1] : |q|+a ≤ r-t) hs' (h.lower _ hn) h.nonneg
  refine le_trans ?_ (add_le_add hl hr)
  rw [← mul_add,← intervalIntegral.integral_add,← inner _ _ _ ht]
  case hf => exact Continuous.intervalIntegrable (by have H := hu.1.continuous; fun_prop) _ _
  case hg => exact Continuous.intervalIntegrable (by have H := hu.1.continuous; fun_prop) _ _
  refine mul_le_mul_of_nonneg_left ?_ (h.nonneg)
  apply integral_mono_on h.size.le
  · delta minor
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by have H := hu.1.continuous; fun_prop) _ _
  intro u hU
  have he := probe hu.1 hu' (fun z hz => h.segment hs ht hU hz) m
  have hv : D (t,s*u) = D (1,0)*t+D (0,s)*u := by
    have e : ((t,s*u) : Point) = t • ((1,0) : Point) + u • ((0,s) : Point) := by
      ext <;> simp [mul_comm]
    rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm t,mul_comm u]
  have hv' : ‖((t,s*u) : Point)‖ = max t u := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.1,
      abs_of_nonneg hU.1,show |s| = 1 by rcases hs with rfl|rfl <;> norm_num,one_mul]
  dsimp only [D] at hv
  rw [hv,hv'] at he
  rw [neg_mul,← sub_eq_add_neg]
  exact he


theorem Square.integrated (h : Square r q a B) (hu : Amplitude U) (hu' : Slow U)
    (hs : s = 1 ∨ s = -1) (m : ℝ) :
    2*B*a^2*(m*a*fderiv ℝ U (r,q) (1,s) - 20/3*|m| *a^3 - m^2) ≤ plain U := by
  let D := fderiv ℝ U (r,q)
  have hd : D (1,s) = D (1,0) + D (0,s) := by
    rw [← map_add]
    simp
  have hm (t : ℝ) (ht : t ∈ Icc 0 a) := h.minorant hu hu' hs ht m
  have hl : Continuous (fun t => B*part a m (D (1,0)) (D (0,s)) t) := by
    delta part
    fun_prop
  have hr : Continuous (fun t => row U (r+t) + row U (r-t)) :=
    ((row_cont hu.1.continuous).comp (continuous_const.add continuous_id')).add
      ((row_cont hu.1.continuous).comp (continuous_const.sub continuous_id'))
  have H := (integral_mono_on h.size.le (hl.intervalIntegrable ..) (hr.intervalIntegrable ..) hm).trans
    (paired hu.1.continuous h.size.le (by linarith [abs_nonneg q,h.side,h.size]) h.rim)
  rw [intervalIntegral.integral_const_mul,outer,← hd] at H
  dsimp only [D] at H
  linarith only [H]

theorem Square.gradient (h : Square r q a B) (hu : Amplitude U) (hs : Slow U)
    {m : ℝ} (hm : 0 ≤ m) :
    2*B*a^2*(m*a*‖fderiv ℝ U (r,q)‖ - 20/3*m*a^3 - m^2) ≤ plain U := by
  let D := fderiv ℝ U (r,q)
  obtain ⟨s,h₁,h₂⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ‖D‖ = |D (1,s)| := by
    rw [norm_diag,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (le_total |D (1,-1)| |D (1,1)|).elim
      (fun k => ⟨1,Or.inl rfl,max_eq_left k⟩)
      (fun k => ⟨-1,Or.inr rfl,max_eq_right k⟩)
  dsimp only [D] at h₂
  rw [h₂]
  rcases le_total 0 (fderiv ℝ U (r,q) (1,s)) with ht|ht
  · rw [abs_of_nonneg ht]
    simpa only [abs_of_nonneg hm] using h.integrated hu hs h₁ m
  · rw [abs_of_nonpos ht]
    have H := h.integrated hu hs h₁ (-m)
    rw [abs_neg,abs_of_nonneg hm] at H
    linarith only [H]

theorem no_first (hu : Amplitude U) (hs : Slow U) (hm : plain U ≤ 1/10^29)
    (hr : r ∈ Icc 0.7502 0.9283) (hq : |q| + 0.0004 ≤ r) : ¬Peak U 1 (r,q) := by
  have h : Square r q 0.0002 0.23 := by
    refine ⟨by norm_num,by linarith,by linarith [hr.2],by norm_num,?_⟩
    intro x hx
    have he : 0.31 ≤ weight x :=
      weight_test (i := 1) (j := 7) (by decide) (by decide) (by norm_num)
        (by norm_num) (by norm_num) (by linarith [hr.1,hx.1]) (by linarith [hr.2,hx.2])
    have ht : 0.75 ≤ x := by linarith [hr.1,hx.1]
    exact le_trans (by norm_num) (mul_le_mul ht he (by norm_num) (by linarith))
  intro hp
  have he := hp.1
  rw [norm_iteratedFDeriv_one] at he
  have hg := (h.gradient hu hs (m := 23/10^12) (by norm_num)).trans hm
  rw [he] at hg
  delta allowance at hg
  norm_num at hg

end Submission.Lib.CliffordAxisHardy

